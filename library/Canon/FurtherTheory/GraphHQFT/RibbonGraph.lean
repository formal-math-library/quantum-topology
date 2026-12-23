/-
Ribbon graphs in compact oriented 3-manifolds with pointed boundary.
-/
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph

/-!
# Ribbon graphs in 3-manifolds with pointed boundary

A ribbon graph consists of arcs and coupons with a framing.  It is given here by its strata
thickened along the framing: the image of a box `[0, 1] × [0, 1] × [-1, 1]` for every arc and
every coupon.  The coordinates of a box are to the right, upwards and along the framing; the
coupon is the square at height `0`, the arc the middle line at height `0`, run downwards, and the
parallel copy of the graph is at height `1`.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph`: ribbon graphs in a 3-dimensional cobordism.
* `FurtherTheory.GraphHQFT.RibbonGraph.support`: the points of a ribbon graph.
* `FurtherTheory.GraphHQFT.RibbonGraph.copy`, `legPath`, `meridian`: points and paths near the
  strata, in the complement of the graph.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- The base points of the boundary of a cobordism. -/
def boundaryPoints (W : HQFT.Cobordism.{0} 2) : Set W.W :=
  W.incl₀ '' W.base₀.basepoints ∪ W.incl₁ '' W.base₁.basepoints

/-- The points of space not beyond those of the levels `t = 0` and `t = 1` that are in `F`. -/
def within (F : Set Bool) : Set (ℝ × ℝ × ℝ) :=
  {p | (false ∈ F → 0 ≤ p.2.1) ∧ (true ∈ F → p.2.1 ≤ 1)}

/-- The orientation of space given by a coupon, turned from upwards to the right, and then the
framing. -/
def couponOrientation :
    Orientation ℝ (ℝ × ℝ × ℝ) (Fin (Module.finrank ℝ (ℝ × ℝ × ℝ))) :=
  ((Module.Basis.ofEquivFun spaceCoord).reindex
    ((Equiv.swap 0 1).trans (finCongr finrank_space.symm))).orientation

/-- The map `f` embeds the box into `W`: near the box it is a smooth embedding, is not used beyond
the levels in `F` and meets the boundary in these alone.  The coupon, followed by the framing, is
negative in `W`. -/
def IsThick (W : HQFT.Cobordism.{0} 2) (F : Set Bool) (f : ℝ × ℝ × ℝ → W.W) : Prop :=
  ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ box ⊆ U ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f (U ∩ within F) ∧ InjOn f (U ∩ within F) ∧
    ∀ p ∈ U ∩ within F,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (within F) p) ∧
      (f p ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ ∃ e ∈ F, p.2.1 = level e) ∧
      (f p ∈ (𝓡∂ (2 + 1)).interior W.W →
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) couponOrientation).PreservesAt
          (-W.orientation.toOrientation) f p)

/-- The point of the box of a coupon at the `i`-th of the `n` arcs on its base `top`, given by its
coordinates in the box of this arc, `t` being counted from the end `e` of the arc.  An arc whose
upper end is on a top base, or whose lower end is on a bottom base, is upside down there. -/
def joint (n i : ℕ) (e top : Bool) (s t z : ℝ) : ℝ × ℝ × ℝ :=
  if e = top then (portPlace n i (1 - s), level top - 3 * t, z)
  else (portPlace n i s, level top + 3 * t, z)

/-- A **ribbon graph** in the compact oriented 3-manifold `W` with pointed boundary: finitely many
arcs and coupons with a framing, as thickened strata.  Every union of arcs and coupons with a field
of tangent directions (`FurtherTheory.GraphHQFT.FramedGraph`) is isotopic to one with such strata
(`FurtherTheory.GraphHQFT.FramedGraph.exists_isotopic_thickens`), and every thickened graph gives
one (`FurtherTheory.GraphHQFT.RibbonGraph.exists_thickens`).

The coordinates `(s, t, z)` of the boxes run to the right, upwards and along the framing.  A coupon
is oriented from `t` to `s`, against the orientation that `W` has around the framing.  An arc runs
down its box, from its end `true` to its end `false`.  The list `legs c top` holds the ends of arcs
on the bottom (`top = false`) or the top base of the coupon `c`, from left to right.  Near an
attached end the box of an arc continues that of the coupon, a coupon being a third as long as an
arc, and otherwise the boxes are disjoint.  All other ends lie on the boundary, away from its base
points.

See more: turaev-virelizier-3-dimensional-homotopy p.10
Convention: smooth strata, thickened along the framing, the third coordinate; coupons are oriented from `t` to `s`, with the framing opposite to `W`; arcs run down, from `t = 1`, and are attached straight at equally spaced places, listed from left to right, where the source numbers arcs from right to left. -/
structure RibbonGraph (W : HQFT.Cobordism.{0} 2) where
  /-- The number of arcs. -/
  arcs : ℕ
  /-- The number of coupons. -/
  coupons : ℕ
  /-- The ends of arcs on the bottom or top base of a coupon, from left to right. -/
  legs : Fin coupons → Bool → List (Fin arcs × Bool)
  /-- The thickened arc. -/
  arc : Fin arcs → ℝ × ℝ × ℝ → W.W
  /-- The thickened coupon. -/
  coupon : Fin coupons → ℝ × ℝ × ℝ → W.W
  /-- An arc lies in the interior but for the ends that are on no coupon. -/
  isThick_arc : ∀ r, IsThick W {e | ∀ c top, (r, e) ∉ legs c top} (arc r)
  isThick_coupon : ∀ c, IsThick W ∅ (coupon c)
  /-- An attached arc continues the coupon straight. -/
  arc_eq_coupon : ∀ c top (i : Fin (legs c top).length), ∃ δ > 0,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      arc ((legs c top).get i).1 (s, level ((legs c top).get i).2 + t, z) =
        coupon c (joint (legs c top).length i ((legs c top).get i).2 top s t z)
  coupon_disjoint : ∀ c c', c ≠ c' → Disjoint (coupon c '' box) (coupon c' '' box)
  arc_disjoint : ∀ r r', r ≠ r' → Disjoint (arc r '' box) (arc r' '' box)
  /-- An arc meets a coupon only in an attached end. -/
  arc_coupon : ∀ r c, ∀ p ∈ box, ∀ q ∈ box, arc r p = coupon c q →
    ∃ e top, (r, e) ∈ legs c top ∧ p.2.1 = level e
  /-- The ends on the boundary are not at its base points. -/
  end_notMem : ∀ r e, (∀ c top, (r, e) ∉ legs c top) →
    arc r (1 / 2, level e, 0) ∉ boundaryPoints W

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- A stratum: an arc or a coupon. -/
abbrev Stratum : Type :=
  Fin Γ.arcs ⊕ Fin Γ.coupons

/-- The thickened stratum. -/
def thick : Γ.Stratum → ℝ × ℝ × ℝ → W.W :=
  Sum.elim Γ.arc Γ.coupon

/-- The points of the graph: the coupons and the arcs, without their thickening. -/
def support : Set W.W :=
  (⋃ c, Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) ∪
    ⋃ r, Γ.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})

theorem exists_isThick (e : Γ.Stratum) : ∃ F, IsThick W F (Γ.thick e) := by
  cases e with
  | inl r => exact ⟨_, Γ.isThick_arc r⟩
  | inr c => exact ⟨_, Γ.isThick_coupon c⟩

theorem injOn_thick (e : Γ.Stratum) : InjOn (Γ.thick e) box := by
  obtain ⟨F, U, -, hU, -, hi, -⟩ := Γ.exists_isThick e
  refine hi.mono ?_
  exact fun p hp => ⟨hU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩

theorem continuousOn_thick (e : Γ.Stratum) : ContinuousOn (Γ.thick e) box := by
  obtain ⟨F, U, -, hU, hs, -⟩ := Γ.exists_isThick e
  exact hs.continuousOn.mono fun _ hp => ⟨hU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩

theorem portPlace_mem {n : ℕ} (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    portPlace n i s ∈ Icc (0 : ℝ) 1 := by
  have h' : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h'' : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  obtain ⟨h₀, h₁⟩ := hs
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem level_mem (e : Bool) : level e ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [level]

theorem joint_mem {n : ℕ} (i : Fin n) (e top : Bool) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : joint n i e top s 0 z ∈ box := by
  unfold joint
  split_ifs
  · exact ⟨portPlace_mem i ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      by simpa using level_mem top, hz⟩
  · exact ⟨portPlace_mem i hs, by simpa using level_mem top, hz⟩

/-- An attached end of an arc is on the coupon. -/
theorem arc_level (c : Fin Γ.coupons) (top : Bool) (i : Fin (Γ.legs c top).length)
    {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ.arc ((Γ.legs c top).get i).1 (s, level ((Γ.legs c top).get i).2, z) =
      Γ.coupon c (joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top s 0 z) := by
  obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c top i
  simpa using H s hs z hz 0 (by simpa using hδ)

/-- A point of a thickened arc is on a coupon only at the same height. -/
theorem height_eq {r : Fin Γ.arcs} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ box) (hq : q ∈ box) (h : Γ.arc r p = Γ.coupon c q) : p.2.2 = q.2.2 := by
  obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon r c p hp q hq h
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  have h' := Γ.arc_level c top i hp.1 hp.2.2
  rw [hi, ← he] at h'
  have hq' := Γ.injOn_thick (.inr c) hq (joint_mem i _ top hp.1 hp.2.2) (h.symm.trans h')
  rw [hq', joint]
  split_ifs <;> rfl

/-- A point of a thickened stratum above or below the stratum is off the graph. -/
theorem thick_notMem (e : Γ.Stratum) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hz : p.2.2 ≠ 0) :
    Γ.thick e p ∈ Γ.supportᶜ := by
  have hinj := Γ.injOn_thick e
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, h⟩ := h
    have hq : (s, t, (0 : ℝ)) ∈ box := ⟨hs, ht, by norm_num⟩
    rcases e with r | c'
    · exact hz (Γ.height_eq hp hq h.symm)
    by_cases hc : c = c'
    · subst hc
      exact hz (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hinj hq hp h)).symm
    · exact (Γ.coupon_disjoint c c' hc).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) h
  · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩ := h
    have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    rcases e with r' | c
    · by_cases hr : r = r'
      · subst hr
        exact hz (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hinj hq hp h)).symm
      · exact (Γ.arc_disjoint r r' hr).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) h
    · exact hz (Γ.height_eq hq hp h).symm

/-- A point of a thickened arc between its ends is off the graph, unless it is on the middle
line. -/
theorem arc_notMem (r : Fin Γ.arcs) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (ht : p.2.1 ∈ Ioo (0 : ℝ) 1) (hs : (p.1, p.2.2) ≠ (1 / 2, 0)) : Γ.arc r p ∈ Γ.supportᶜ := by
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht', rfl : z = 0⟩, h⟩ := h
    obtain ⟨a, top, -, ha⟩ := Γ.arc_coupon r c p hp _ ⟨hs, ht', by norm_num⟩ h.symm
    cases a <;> simp [level] at ha <;> simp [ha] at ht
  · obtain ⟨r', ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩ := h
    have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    by_cases hr : r' = r
    · subst hr
      exact hs (by rw [← Γ.injOn_thick (.inl r') hq hp h])
    · exact (Γ.arc_disjoint r' r hr).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) h

/-- A point of the parallel copy of a stratum. -/
def copyPoint (e : Γ.Stratum) (a : unitSquare) : ↥Γ.supportᶜ :=
  ⟨Γ.thick e (a.1.1, a.1.2, 1), Γ.thick_notMem e ⟨a.2.1, a.2.2, by norm_num⟩ one_ne_zero⟩

theorem continuous_copyPoint (e : Γ.Stratum) : Continuous (Γ.copyPoint e) :=
  ((Γ.continuousOn_thick e).comp_continuous
    (f := fun a : unitSquare => (a.1.1, a.1.2, (1 : ℝ))) (by fun_prop)
    fun a => ⟨a.2.1, a.2.2, by norm_num⟩).subtype_mk _

/-- The straight path between two points of the parallel copy of a stratum. -/
def copyPath (e : Γ.Stratum) (a b : unitSquare) : Path (Γ.copyPoint e a) (Γ.copyPoint e b) where
  toFun s := Γ.copyPoint e ⟨AffineMap.lineMap a.1 b.1 (s : ℝ),
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).lineMap_mem a.2 b.2 s.2⟩
  continuous_toFun := (Γ.continuous_copyPoint e).comp (by fun_prop)
  source' := by simp
  target' := by simp

/-- The middle of the unit square. -/
def centre : unitSquare :=
  ⟨(1 / 2, 1 / 2), by norm_num [unitSquare]⟩

/-- The middle of the parallel copy of a stratum. -/
abbrev copy (e : Γ.Stratum) : ↥Γ.supportᶜ :=
  Γ.copyPoint e centre

/-- The place of the `i`-th of `n` arcs on a base of a coupon. -/
def legPlace {n : ℕ} (i : Fin n) (top : Bool) : unitSquare :=
  ⟨(portPlace n i (1 / 2), level top), by
    rw [unitSquare]; exact mk_mem_prod (portPlace_mem i (by norm_num)) (level_mem top)⟩

/-- The end of the middle line of the unit square. -/
def endPlace (e : Bool) : unitSquare :=
  ⟨(1 / 2, level e), by cases e <;> norm_num [unitSquare, level]⟩

theorem copyPoint_endPlace (c : Fin Γ.coupons) (top : Bool) (i : Fin (Γ.legs c top).length) :
    Γ.copyPoint (.inr c) (legPlace i top) =
      Γ.copyPoint (.inl ((Γ.legs c top).get i).1) (endPlace ((Γ.legs c top).get i).2) := by
  refine Subtype.ext (Eq.trans ?_ (Γ.arc_level c top i (s := 1 / 2) (z := 1)
    (by norm_num) (by norm_num)).symm)
  unfold joint
  split_ifs <;> norm_num [copyPoint, thick, legPlace]

/-- The path in the parallel copy from the middle of a coupon to that of the `i`-th arc on one of
its bases. -/
def legPath (c : Fin Γ.coupons) (top : Bool) (i : Fin (Γ.legs c top).length) :
    Path (Γ.copy (.inr c)) (Γ.copy (.inl ((Γ.legs c top).get i).1)) :=
  (Γ.copyPath (.inr c) centre (legPlace i top)).trans
    ((Γ.copyPath (.inl ((Γ.legs c top).get i).1) (endPlace ((Γ.legs c top).get i).2) centre).cast
      (Γ.copyPoint_endPlace c top i) rfl)

theorem meridian_mem_box (s : ℝ) : ((1 / 2 - Real.sin (2 * Real.pi * s) / 2, 1 / 2,
    Real.cos (2 * Real.pi * s)) : ℝ × ℝ × ℝ) ∈ box := by
  have h₁ := Real.neg_one_le_sin (2 * Real.pi * s)
  have h₂ := Real.sin_le_one (2 * Real.pi * s)
  exact ⟨⟨by linarith, by linarith⟩, by norm_num, Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- The loop around an arc that starts at the parallel copy and goes first to the left, so that it
has linking number `+1` with the arc. -/
def meridian (r : Fin Γ.arcs) : Path (Γ.copy (.inl r)) (Γ.copy (.inl r)) where
  toFun s := ⟨Γ.arc r (1 / 2 - Real.sin (2 * Real.pi * s) / 2, 1 / 2, Real.cos (2 * Real.pi * s)),
    Γ.arc_notMem r (meridian_mem_box s) (by norm_num) fun h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : Real.sin (2 * Real.pi * s) = 0 := by simpa using h₁
      have h₂ : Real.cos (2 * Real.pi * s) = 0 := h₂
      simpa [h₁, h₂] using Real.sin_sq_add_cos_sq (2 * Real.pi * s)⟩
  continuous_toFun := ((Γ.continuousOn_thick (.inl r)).comp_continuous
    (f := fun s : I => (1 / 2 - Real.sin (2 * Real.pi * s) / 2, 1 / 2, Real.cos (2 * Real.pi * s)))
      (by fun_prop) fun s => meridian_mem_box s).subtype_mk _
  source' := by simp [copyPoint, centre, thick]
  target' := by simp [copyPoint, centre, thick]

end RibbonGraph

end FurtherTheory.GraphHQFT
