/-
A cell code with the cells of its diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Fill
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.Surface.PolygonSurface.Basic

/-!
# The cells of a cell code

A cell code is read off a diagram with explicit crossings and charts.  A model of its cells keeps
besides these one arc for every end, run backwards from the other end, and knows the diagram near
the arcs, the regions of the corners and the closed discs of the faces with corners at different
crossings.

## Main results

* `FloerAnalysis.BDC.IsReadOff.isCellCode`, `FloerAnalysis.BDC.exists_isReadOff`: the explicit
  form of a cell code.
* `FloerAnalysis.BDC.CellModel.region_of_mem_closure`: the regions beside an arc.
* `FloerAnalysis.BDC.exists_scale_notMem`: a strip avoids a closed set that its bottom avoids.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open CodeDarts (endColour)

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y}

/-! ### Points of the corners -/

/-- A point of the quarter `j` of the disc on its middle line. -/
def cornerDir (j : ZMod 4) : ℂ :=
  (1 + Complex.I) / 2 * Complex.I ^ j.val

/-- The point of the middle line is in the quarter. -/
theorem cornerDir_mem_sector (j : ZMod 4) : cornerDir j ∈ sector j := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rw [Manifold3.mem_sector_iff, cornerDir, Complex.norm_def, Real.sqrt_lt' one_pos,
    Complex.normSq_apply]
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    norm_num [h1, h2, h3, pow_succ]

/-- The region of a corner. -/
def cornerRegion (C : Set Y) (c : Fin m → OpenPartialHomeomorph S ℂ) (d : Fin m × ZMod 4) :
    Set Y :=
  region S C (((c d.1).symm (cornerDir d.2) : S) : Y)

/-! ### The explicit form of a cell code -/

/-- The code is read off the diagram with the crossings `pt` and the charts `c`. -/
structure IsReadOff (S : Set Y) (a b : Fin g × Circle → Y) (w : Y)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g)
    (P : Finset (Fin m × ZMod 4)) (pt : Fin m → Y)
    (c : Fin m → OpenPartialHomeomorph S ℂ) : Prop where
  /-- The crossings are the common points of the circles, each once. -/
  crossings : Injective pt ∧ ∀ y, y ∈ range pt ↔ y ∈ range a ∧ y ∈ range b
  /-- The circles through a crossing. -/
  circles : ∀ p, (∃ u, a (circ (p, false), u) = pt p) ∧ ∃ u, b (circ (p, true), u) = pt p
  /-- The charts at the crossings. -/
  chart : ∀ p, (c p).target = ball 0 1 ∧ (((c p).symm 0 : S) : Y) = pt p ∧
    ∀ z ∈ ball (0 : ℂ) 1, ((((c p).symm z : S) : Y) ∈ range a ↔ z.im = 0) ∧
      ((((c p).symm z : S) : Y) ∈ range b ↔ z.re = 0)
  /-- They induce one orientation. -/
  coherent : AreCoherentlyOriented c
  /-- The strips along the arcs. -/
  strips : ∀ d, edge (edge d) = d ∧ edge d ≠ d ∧ ∃ h : ℝ → ℝ → Y,
    ContinuousOn (uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
    h 0 0 = pt d.1 ∧ h 1 0 = pt (edge d).1 ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ range a ∪ range b ∧ h t 0 ∉ range pt) ∧
    (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      h t 0 = (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : Y)) ∧
    (∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      h t 0 = (((c (edge d).1).symm (r * Complex.I ^ (edge d).2.val) : S) : Y)) ∧
    ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (c d.1) d.2 ∧
      h 1 s ∈ cornerSet (c (faceNext edge d).1) (faceNext edge d).2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ S \ (range a ∪ range b)
  /-- The basepoint and its corners. -/
  base : w ∈ S \ (range a ∪ range b) ∧
    ∀ d, d ∈ P ↔ cornerSet (c d.1) d.2 ⊆ region S (range a ∪ range b) w
  /-- The other corners lie in discs. -/
  disc : ∀ d, d ∉ P → ∃ y, cornerSet (c d.1) d.2 ⊆ region S (range a ∪ range b) y ∧
    Nonempty (region S (range a ∪ range b) y ≃ₜ ball (0 : ℂ) 1)
  /-- The regions without the basepoint have corners. -/
  exists_corner : ∀ y ∈ S \ (range a ∪ range b), w ∉ region S (range a ∪ range b) y →
    ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region S (range a ∪ range b) y

/-- A code that is read off a diagram is a code of it. -/
theorem IsReadOff.isCellCode (h : IsReadOff S a b w edge circ P pt c) :
    IsCellCode S a b w edge circ P :=
  ⟨pt, c, h.crossings, h.circles, h.chart, h.coherent, h.strips, h.base, h.disc, h.exists_corner⟩

/-- A code of a diagram is read off it. -/
theorem exists_isReadOff (h : IsCellCode S a b w edge circ P) :
    ∃ pt c, IsReadOff S a b w edge circ P pt c :=
  let ⟨pt, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ⟨pt, c, h1, h2, h3, h4, h5, h6, h7, h8⟩

namespace IsReadOff

variable (h : IsReadOff S a b w edge circ P pt c)
include h

theorem edge_edge (d : Fin m × ZMod 4) : edge (edge d) = d :=
  (h.strips d).1

theorem isCrossingChart (p : Fin m) :
    Manifold3.IsCrossingChart S (range a) (range b) (pt p) (c p) :=
  h.chart p

/-- A corner lies off the circles. -/
theorem cornerSet_subset (d : Fin m × ZMod 4) :
    cornerSet (c d.1) d.2 ⊆ S \ (range a ∪ range b) :=
  (h.isCrossingChart d.1).cornerSet_subset d.2

/-- A corner lies in its region. -/
theorem cornerSet_subset_cornerRegion (d : Fin m × ZMod 4) :
    cornerSet (c d.1) d.2 ⊆ cornerRegion (range a ∪ range b) c d :=
  ((h.isCrossingChart d.1).isPreconnected_cornerSet d.2).subset_connectedComponentIn
    ⟨_, cornerDir_mem_sector d.2, rfl⟩ (h.cornerSet_subset d)

/-- The regions of a point that contain a corner are its region. -/
theorem cornerSet_subset_iff (d : Fin m × ZMod 4) (y : Y) :
    cornerSet (c d.1) d.2 ⊆ region S (range a ∪ range b) y ↔
      cornerRegion (range a ∪ range b) c d = region S (range a ∪ range b) y := by
  refine ⟨fun hy => ?_, fun hy => hy ▸ h.cornerSet_subset_cornerRegion d⟩
  exact (connectedComponentIn_eq (hy ⟨_, cornerDir_mem_sector d.2, rfl⟩)).symm

/-- A point of a corner names its region. -/
theorem region_eq_of_mem {d : Fin m × ZMod 4} {y : Y}
    (hy : y ∈ cornerSet (c d.1) d.2) :
    region S (range a ∪ range b) y = cornerRegion (range a ∪ range b) c d :=
  (connectedComponentIn_eq (h.cornerSet_subset_cornerRegion d hy)).symm

/-- The corners at the basepoint. -/
theorem mem_base_iff (d : Fin m × ZMod 4) :
    d ∈ P ↔ cornerRegion (range a ∪ range b) c d = region S (range a ∪ range b) w := by
  rw [h.base.2, h.cornerSet_subset_iff]

/-- A step along the boundary keeps the region. -/
theorem cornerRegion_faceNext (d : Fin m × ZMod 4) :
    cornerRegion (range a ∪ range b) c (faceNext edge d) =
      cornerRegion (range a ∪ range b) c d := by
  obtain ⟨-, -, H, hH, -, -, -, -, -, hside⟩ := h.strips d
  obtain ⟨h0, h1, hmid⟩ := hside 1 (right_mem_Ioc.2 zero_lt_one)
  have hsub : (fun t => H t 1) '' Icc 0 1 ⊆ S \ (range a ∪ range b) := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmid t ht
  have hconn : IsPreconnected ((fun t => H t 1) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (hH.comp (f := fun t : ℝ => (t, (1 : ℝ))) (by fun_prop)
      fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩)
  have e := hconn.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ hsub
    ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  rw [← h.region_eq_of_mem h0, ← h.region_eq_of_mem h1]
  exact (connectedComponentIn_eq e).symm

/-- The corners of one face have one region. -/
theorem cornerRegion_of_mem_faceOf {d d' : Fin m × ZMod 4} (hd : d' ∈ faceOf edge d) :
    cornerRegion (range a ∪ range b) c d' = cornerRegion (range a ∪ range b) c d := by
  obtain ⟨n, rfl⟩ := (mem_faceOf_iff h.edge_edge).1 hd
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', h.cornerRegion_faceNext, ih ((mem_faceOf_iff h.edge_edge).2 ⟨n, rfl⟩)]

/-- Near a crossing a point off the circles is in one of its corners. -/
theorem eventually_mem_cornerSet (p : Fin m) :
    ∀ᶠ y in 𝓝[S] pt p, y ∉ range a ∪ range b → ∃ j, y ∈ cornerSet (c p) j := by
  obtain ⟨ht, h0, hax⟩ := h.chart p
  have h0t : (0 : ℂ) ∈ (c p).target := by rw [ht]; exact mem_ball_self one_pos
  rw [← h0, nhdsWithin_eq_map_subtype_coe ((c p).symm 0).2, Subtype.coe_eta, eventually_map]
  filter_upwards [(c p).open_source.mem_nhds ((c p).map_target h0t)] with u hu hoff
  have hz : (c p) u ∈ ball (0 : ℂ) 1 := ht ▸ (c p).map_source hu
  obtain ⟨ha, hb⟩ := hax _ hz
  rw [(c p).left_inv hu] at ha hb
  obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz)
    (fun e => hoff (Or.inr (hb.2 e))) (fun e => hoff (Or.inl (ha.2 e)))
  exact ⟨j, _, hj, congrArg Subtype.val ((c p).left_inv hu)⟩

end IsReadOff

/-! ### The cells -/

/-- The cells of a code read off a diagram: the arc of every end, the regions and the closed
discs. -/
structure CellModel (S : Set Y) (a b : Fin g × Circle → Y) (w : Y)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g)
    (P : Finset (Fin m × ZMod 4)) (pt : Fin m → Y) (c : Fin m → OpenPartialHomeomorph S ℂ)
    (arc : Fin m × ZMod 4 → ℝ → Y) : Prop where
  /-- The code is read off the diagram. -/
  readOff : IsReadOff S a b w edge circ P pt c
  /-- The circles lie on the surface. -/
  subset : range a ∪ range b ⊆ S
  /-- The arcs are continuous. -/
  continuous_arc : ∀ d, ContinuousOn (arc d) (Icc 0 1)
  /-- An arc starts at its crossing. -/
  arc_zero : ∀ d, arc d 0 = pt d.1
  /-- The arc of the other end is the arc run backwards. -/
  arc_edge : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, arc (edge d) t = arc d (1 - t)
  /-- An open arc does not return. -/
  injOn_arc : ∀ d, InjOn (arc d) (Ioo 0 1)
  /-- Open arcs of different edges are disjoint. -/
  disjoint_arc : ∀ d d', d' ≠ d → d' ≠ edge d →
    Disjoint (arc d '' Ioo 0 1) (arc d' '' Ioo 0 1)
  /-- An arc lies in its family. -/
  arc_mem : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, arc d t ∈ range (bif endColour d then b else a)
  /-- An open arc passes no crossing. -/
  arc_notMem : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, arc d t ∉ range pt
  /-- The arcs cover the circles. -/
  cover : range a ∪ range b ⊆ range pt ∪ ⋃ d, arc d '' Ioo 0 1
  /-- An arc leaves along its end. -/
  start : ∀ d, ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
    arc d t = (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : Y)
  /-- A strip beside every arc. -/
  strip : ∀ d, ∃ h : ℝ → ℝ → Y, ContinuousOn (uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, h t 0 = arc d t) ∧
    ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (c d.1) d.2 ∧
      h 1 s ∈ cornerSet (c (faceNext edge d).1) (faceNext edge d).2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ S \ (range a ∪ range b)
  /-- The regions are open in the surface. -/
  region_mem : ∀ y ∈ S \ (range a ∪ range b), region S (range a ∪ range b) y ∈ 𝓝[S] y
  /-- An arc has only its two sides beside it. -/
  near_arc : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ y in 𝓝[S] arc d t, y ∈ range a ∪ range b ∨
    y ∈ cornerRegion (range a ∪ range b) c d ∨ y ∈ cornerRegion (range a ∪ range b) c (edge d)
  /-- The corners of a region off the basepoint make one face. -/
  face : ∀ d d', d ∉ P →
    cornerRegion (range a ∪ range b) c d' = cornerRegion (range a ∪ range b) c d →
    d' ∈ faceOf edge d
  /-- A face with corners at different crossings is a closed disc. -/
  cell : ∀ d, d ∉ P → InjOn Prod.fst (faceOf edge d : Set (Fin m × ZMod 4)) →
    ∃ G : ℂ → Y, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' ball 0 1 = cornerRegion (range a ∪ range b) c d ∧
      ∀ k < (faceOf edge d).card, ∀ t ∈ Icc (0 : ℝ) 1,
        G (Surface.rim (faceOf edge d).card (k + t)) = arc ((faceNext edge)^[k] d) t

namespace CellModel

variable (C : CellModel S a b w edge circ P pt c arc)
include C

theorem edge_edge (d : Fin m × ZMod 4) : edge (edge d) = d :=
  C.readOff.edge_edge d

/-- An arc ends at the crossing of the other end. -/
theorem arc_one (d : Fin m × ZMod 4) : arc d 1 = pt (edge d).1 := by
  have h := C.arc_edge d 0 (left_mem_Icc.2 zero_le_one)
  rw [C.arc_zero, sub_zero] at h
  exact h.symm

/-- An open arc of the lower circles misses the upper ones, and conversely. -/
theorem arc_notMem_other {d : Fin m × ZMod 4} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    arc d t ∉ range (bif endColour d then a else b) := by
  intro h
  refine C.arc_notMem d t ht ((C.readOff.crossings.2 _).2 ?_)
  have h' := C.arc_mem d t (Ioo_subset_Icc_self ht)
  cases hd : endColour d <;> simp only [hd, cond_true, cond_false] at h h'
  exacts [⟨h', h⟩, ⟨h, h'⟩]

/-- Two open arcs meet only when they are arcs of one edge. -/
theorem eq_of_arc_eq {d d' : Fin m × ZMod 4} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (e : arc d t = arc d' t') :
    (d' = d ∧ t' = t) ∨ (d' = edge d ∧ t' = 1 - t) := by
  by_cases h1 : d' = d
  · subst h1
    exact Or.inl ⟨rfl, (C.injOn_arc d' ht ht' e).symm⟩
  by_cases h2 : d' = edge d
  · subst h2
    have ht1 : 1 - t' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    rw [C.arc_edge d t' (Ioo_subset_Icc_self ht')] at e
    have := C.injOn_arc d ht ht1 e
    exact Or.inr ⟨rfl, by linarith⟩
  exact absurd e fun e => disjoint_left.1 (C.disjoint_arc d d' h1 h2) ⟨t, ht, rfl⟩ ⟨t', ht', e.symm⟩

/-- A region beside an arc is the region of one of its two sides. -/
theorem region_of_mem_closure {d : Fin m × ZMod 4} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {y : Y}
    (hy : arc d t ∈ closure (region S (range a ∪ range b) y)) :
    cornerRegion (range a ∪ range b) c d = region S (range a ∪ range b) y ∨
      cornerRegion (range a ∪ range b) c (edge d) = region S (range a ∪ range b) y := by
  obtain ⟨V, hV, hxV, hsub⟩ := mem_nhdsWithin.1 (C.near_arc d t ht)
  obtain ⟨x, hxV', hx⟩ := mem_closure_iff.1 hy V hV hxV
  have hxS := connectedComponentIn_subset _ _ hx
  rw [region, connectedComponentIn_eq hx]
  rcases hsub ⟨hxV', hxS.1⟩ with h | h | h
  · exact absurd h hxS.2
  · exact Or.inl (connectedComponentIn_eq h)
  · exact Or.inr (connectedComponentIn_eq h)

/-- A point off the circles in the closure of a region is in it. -/
theorem mem_region_of_mem_closure {x y : Y} (hx : x ∈ S \ (range a ∪ range b))
    (h : x ∈ closure (region S (range a ∪ range b) y)) :
    x ∈ region S (range a ∪ range b) y := by
  obtain ⟨V, hV, hxV, hsub⟩ := mem_nhdsWithin.1 (C.region_mem x hx)
  obtain ⟨z, hzV, hz⟩ := mem_closure_iff.1 h V hV hxV
  have hz' := hsub ⟨hzV, (connectedComponentIn_subset _ _ hz).1⟩
  rw [region, connectedComponentIn_eq hz, ← connectedComponentIn_eq hz']
  exact mem_connectedComponentIn hx

/-- A strip off the circles stays in the region of its first corner. -/
theorem strip_mem {d : Fin m × ZMod 4} {h : ℝ → ℝ → Y}
    (hh : ContinuousOn (uncurry h) (Icc 0 1 ×ˢ Icc 0 1))
    (hside : ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (c d.1) d.2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ S \ (range a ∪ range b))
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    h t s ∈ cornerRegion (range a ∪ range b) c d := by
  have hsub : (fun u => h u s) '' Icc 0 1 ⊆ S \ (range a ∪ range b) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hside s hs).2 u hu
  have hconn : IsPreconnected ((fun u => h u s) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (hh.comp (f := fun u : ℝ => (u, s)) (by fun_prop)
      fun u hu => ⟨hu, Ioc_subset_Icc_self hs⟩)
  have e := hconn.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ hsub
    ⟨t, ht, rfl⟩
  rw [← C.readOff.region_eq_of_mem (hside s hs).1]
  exact e

end CellModel

/-! ### Shrinking -/

/-- **A strip avoids a closed set that its bottom avoids**, when it is made narrower. -/
theorem exists_scale_notMem {h : ℝ → ℝ → Y} (hh : ContinuousOn (uncurry h) (Icc 0 1 ×ˢ Icc 0 1))
    {W : Set Y} (hW : IsClosed W) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, h t 0 ∉ W) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) r, h t s ∉ W := by
  have hK : IsCompact ((Icc 0 1 ×ˢ Icc 0 1) ∩ uncurry h ⁻¹' W : Set (ℝ × ℝ)) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hh.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hW) inter_subset_left
  rcases eq_empty_or_nonempty ((Icc 0 1 ×ˢ Icc 0 1) ∩ uncurry h ⁻¹' W : Set (ℝ × ℝ)) with he | hne
  · refine ⟨1, right_mem_Ioc.2 one_pos, fun t ht s hs hmem => ?_⟩
    exact (he.subset (show (t, s) ∈ _ from ⟨⟨ht, hs⟩, hmem⟩)).elim
  obtain ⟨⟨t₀, s₀⟩, ⟨⟨ht₀, hs₀⟩, hW₀⟩, hmin⟩ :=
    hK.exists_isMinOn hne (f := Prod.snd) continuous_snd.continuousOn
  have hpos : 0 < s₀ := hs₀.1.lt_of_ne fun e => h0 t₀ ht₀ (by rw [e]; exact hW₀)
  refine ⟨s₀ / 2, ⟨by positivity, by linarith [hs₀.2]⟩, fun t ht s hs hmem => ?_⟩
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2, hs₀.2]⟩
  have := isMinOn_iff.1 hmin (t, s) ⟨⟨ht, hs1⟩, hmem⟩
  simp only at this
  linarith [hs.2]

end FloerAnalysis.BDC
