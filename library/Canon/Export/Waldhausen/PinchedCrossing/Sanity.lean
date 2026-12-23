/-
Tests for transversely crossing surfaces and pinched product regions.
-/
import Canon.Export.Waldhausen.PinchedCrossing
import Canon.Lemmas.TopManifold.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Tactic

/-!
# An annulus crossing another twice, and properties of crossings

In `S¹ × ℝ²` the annulus `y = 0` and the roof `y = 1 - |x|` cross along two circles, the edge
`|x| = 1` passing through both as a diagonal; the space between them is a pinched product region.
-/

namespace Export.PinchedCrossingTest

open Set Topology Filter TopManifold

open SurfaceCrossing

section Properties

variable {X : Type} [TopologicalSpace X] {S T O : Set X} (C : SurfaceCrossing S T O)

/-- The product neighbourhood stays in the set. -/
theorem tube_mem (q) : C.tube q ∈ O := by
  obtain ⟨h, he⟩ := C.left_tube q.1 q.2.1 q.2.2
  exact he ▸ C.range_left (mem_range_self _)

/-- The first bicollar meets the first surface on its middle level alone. -/
theorem left_mem_iff (q) : C.left.toFun q ∈ S ↔ q.2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg Prod.snd (C.left.isOpenEmbedding.injective (a₁ := q)
      (a₂ := (⟨C.left.toFun q, h, C.range_left (mem_range_self q)⟩, 0))
      (C.left.zero ⟨C.left.toFun q, h, C.range_left (mem_range_self q)⟩).symm)
  · obtain ⟨x, t⟩ := q
    obtain rfl : t = 0 := h
    rw [C.left.zero]
    exact x.2.1

/-- The second bicollar meets the second surface on its middle level alone. -/
theorem right_mem_iff (q) : C.right.toFun q ∈ T ↔ q.2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg Prod.snd (C.right.isOpenEmbedding.injective (a₁ := q)
      (a₂ := (⟨C.right.toFun q, h, C.range_right (mem_range_self q)⟩, 0))
      (C.right.zero ⟨C.right.toFun q, h, C.range_right (mem_range_self q)⟩).symm)
  · obtain ⟨x, t⟩ := q
    obtain rfl : t = 0 := h
    rw [C.right.zero]
    exact x.2.1

/-- The surfaces are the coordinate planes of the product neighbourhood. -/
theorem tube_mem_iff (p a b) :
    (C.tube (p, a, b) ∈ S ↔ a = 0) ∧ (C.tube (p, a, b) ∈ T ↔ b = 0) := by
  obtain ⟨_, hl⟩ := C.left_tube p a b
  obtain ⟨_, hr⟩ := C.right_tube p a b
  exact ⟨hl ▸ left_mem_iff C _, hr ▸ right_mem_iff C _⟩

/-- Off the common part the first surface leaves the second: coordinates in it are unique and
only the middle one lies in the second surface. -/
theorem crossLeft_spec {p p' : (S ∩ T ∩ O : Set X)} {b b' : ℝ} :
    (C.crossLeft p b = C.crossLeft p' b' ↔ p = p' ∧ b = b') ∧
      ((C.crossLeft p b : X) ∈ T ↔ b = 0) ∧ (C.crossLeft p 0 : X) = p := by
  refine ⟨⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩, (tube_mem_iff C p 0 b).2, C.tube_zero p⟩
  have := C.isOpenEmbedding_tube.injective (congrArg Subtype.val h)
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1, this.2.2⟩

/-- A set does not cross itself, for a crossing leaves the second surface along the first. -/
theorem isEmpty_crossing_self (h : (S ∩ O).Nonempty) : IsEmpty (SurfaceCrossing S S O) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨x, hxS, hxO⟩ := h
  exact one_ne_zero ((crossLeft_spec D (p := ⟨x, ⟨hxS, hxS⟩, hxO⟩) (p' := ⟨x, ⟨hxS, hxS⟩, hxO⟩)
    (b := 1) (b' := 1)).2.1.1 (D.crossLeft _ 1).2.1)

/-- Sets with a common part that is not compact do not cross. -/
theorem isEmpty_crossing_of_not_isCompact (h : ¬ IsCompact (S ∩ T ∩ O)) :
    IsEmpty (SurfaceCrossing S T O) :=
  ⟨fun D => h D.isCompact_inter⟩

/-- A curve is no surface: a set whose trace is a line crosses nothing. -/
theorem isEmpty_crossing_of_line (e : ℝ ≃ₜ (S ∩ O : Set X)) : IsEmpty (SurfaceCrossing S T O) :=
  ⟨fun D => by
    have : Nonempty (S ∩ O : Set X) := ⟨e 0⟩
    exact absurd ((isTopologicalManifold_real.of_homeomorph e).dim_unique D.isSurface_left)
      (by norm_num)⟩

/-- A surface with boundary crosses nothing: a set whose trace is a half-plane. -/
theorem isEmpty_crossing_of_halfPlane (e : EuclideanHalfSpace 2 ≃ₜ (S ∩ O : Set X)) :
    IsEmpty (SurfaceCrossing S T O) :=
  ⟨fun D => by
    have h := D.boundary_left
    rw [← image_boundary e, boundary_halfSpace, image_eq_empty] at h
    exact eq_empty_iff_forall_notMem.1 h ⟨0, le_rfl⟩ rfl⟩

include C in
/-- The surfaces meet along curves: no common point is isolated. -/
theorem not_isOpen_singleton (p : (S ∩ T ∩ O : Set X)) : ¬ IsOpen {p} := fun hp => by
  let i : ℝ → (S ∩ O : Set X) := C.crossLeft p
  have hi : IsOpenEmbedding i := by
    refine .of_continuous_injective_isOpenMap ((C.isOpenEmbedding_tube.continuous.comp
      (by fun_prop)).subtype_mk _) (fun b b' e => ((crossLeft_spec C).1.1 e).2) fun U hU => ?_
    refine isOpen_induced_iff.2 ⟨C.tube '' ({p} ×ˢ (univ ×ˢ U)),
      C.isOpenEmbedding_tube.isOpenMap _ (hp.prod (isOpen_univ.prod hU)), ?_⟩
    ext y
    constructor
    · rintro ⟨⟨q, a, b⟩, ⟨rfl, -, hb⟩, he⟩
      obtain rfl : a = 0 := (tube_mem_iff C q a b).1.1 (he ▸ y.2.1)
      exact ⟨b, hb, Subtype.ext he⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(p, 0, b), ⟨rfl, trivial, hb⟩, rfl⟩
  exact absurd ((C.isSurface_left.of_isOpenEmbedding hi).dim_unique isTopologicalManifold_real)
    (by norm_num)

include C in
/-- Crossing is symmetric. -/
theorem nonempty_crossing_swap : Nonempty (SurfaceCrossing T S O) := by
  have e : T ∩ S ∩ O = S ∩ T ∩ O := by rw [inter_comm T S]
  let g : (T ∩ S ∩ O : Set X) ≃ₜ (S ∩ T ∩ O : Set X) := Homeomorph.setCongr e
  exact ⟨{
    isSurface_left := C.isSurface_right
    boundary_left := C.boundary_right
    isSurface_right := C.isSurface_left
    boundary_right := C.boundary_left
    left := C.right
    right := C.left
    tube := fun q => C.tube (g q.1, q.2.2, q.2.1)
    isCompact_inter := e ▸ C.isCompact_inter
    isOpenEmbedding_tube := C.isOpenEmbedding_tube.comp
      (g.prodCongr (Homeomorph.prodComm ℝ ℝ)).isOpenEmbedding
    tube_zero := fun p => C.tube_zero _
    range_left := C.range_right
    range_right := C.range_left
    left_tube := fun p a b => C.right_tube _ b a
    right_tube := fun p a b => C.left_tube _ b a }⟩

/-- A function negative at a common point has no edge to which the crossing is transverse. -/
theorem not_isTransverseRelEdge_of_neg {h : X → ℝ} (p : (S ∩ T ∩ O : Set X)) (hp : h p < 0) :
    ¬ C.IsTransverseRelEdge h :=
  fun hC => (hC.nonneg p).not_gt hp

/-- At a point on the edge the edge meets the product neighbourhood in a diagonal. -/
theorem edge_diagonal {h : X → ℝ} (hC : C.IsTransverseRelEdge h) {p : (S ∩ T ∩ O : Set X)}
    (hp : h (p : X) = 0) {a b} (he : h (C.tube (p, a, b)) = 0) : |a| = |b| := by
  obtain ⟨l, r, hl, hr, hs⟩ := hC.exists_signs p hp
  have := sign_eq_zero_iff.1 ((hs a b).symm.trans (sign_eq_zero_iff.2 he))
  rw [abs_eq_abs]
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;>
    first | (left; linarith) | (right; linarith)

/-- Near a point on the edge each surface is on both sides of the edge, so it crosses it. -/
theorem exists_left_neg {h : X → ℝ} (hC : C.IsTransverseRelEdge h) {p : (S ∩ T ∩ O : Set X)}
    (hp : h (p : X) = 0) : ∃ b, h (C.crossLeft p b) < 0 := by
  obtain ⟨l, r, -, hr, hs⟩ := hC.exists_signs p hp
  have := hs 0 (-r)
  rcases hr with rfl | rfl <;> exact ⟨_, sign_eq_neg_one_iff.1 (this.trans (by simp))⟩

/-- A common curve lies wholly on the edge or wholly off it. -/
theorem edge_or_not [PreconnectedSpace (S ∩ T ∩ O : Set X)] {h : X → ℝ}
    (hC : C.IsTransverseRelEdge h) :
    (∀ p : (S ∩ T ∩ O : Set X), h p = 0) ∨ ∀ p : (S ∩ T ∩ O : Set X), h p ≠ 0 := by
  rcases isClopen_iff.1 hC.isClopen_edge with e | e
  · exact .inr fun p hp => eq_empty_iff_forall_notMem.1 e p hp
  · exact .inl fun p => e.superset (mem_univ p)

variable (P : C.ProductRegion)

/-- The region is the continuous image of the product. -/
theorem continuous_map : Continuous P.map :=
  continuous_subtype_val.comp P.isQuotientMap.continuous

/-- Over the rim the product is one point, the common point itself. -/
theorem rim_fixed {p} (hp : p ∈ P.rim) :
    ∃ hb : C.crossLeft p 0 ∈ P.base, ∀ t, P.map (⟨_, hb⟩, t) = p := by
  have hb : C.crossLeft p 0 ∈ P.base := (P.mem_base_iff p hp 0 (by simpa using P.width_pos)).2 le_rfl
  refine ⟨hb, fun t => ?_⟩
  rw [(P.map_eq_map_iff _ _ t 0).2 ⟨rfl, .inr ⟨p, hp, rfl⟩⟩, P.map_zero]
  exact C.tube_zero p

/-- The rim is the whole frontier of the base. -/
theorem frontier_base_eq : frontier P.base = (C.crossLeft · 0) '' P.rim := by
  refine P.frontier_base.antisymm ?_
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨subset_closure (rim_fixed C P hp).1, fun h => ?_⟩
  have hc : Continuous (C.crossLeft p) :=
    (C.isOpenEmbedding_tube.continuous.comp (by fun_prop)).subtype_mk _
  have hev : ∀ᶠ b in 𝓝[<] (0 : ℝ), C.crossLeft p b ∈ P.base :=
    nhdsWithin_le_nhds ((hc.tendsto 0).eventually (mem_interior_iff_mem_nhds.1 h))
  obtain ⟨b, hb, hb0⟩ := (hev.and (Ioo_mem_nhdsLT (neg_lt_zero.2 P.width_pos))).exists
  exact hb0.2.not_ge ((P.mem_base_iff p hp b (by rw [abs_of_neg hb0.2]; linarith [hb0.1])).1 hb)

/-- Top and bottom meet in the rim alone, and the lines over the other points are intervals. -/
theorem injective_line {y : P.base} (h : ∀ p ∈ P.rim, C.crossLeft p 0 ≠ y) :
    Function.Injective fun t => P.map (y, t) :=
  fun t t' e => ((P.map_eq_map_iff _ _ _ _).1 e).2.resolve_right fun ⟨p, hp, hy⟩ => h p hp hy

/-- The bottom lies in the first surface and the top in the second. -/
theorem map_zero_mem (y : P.base) : P.map (y, 0) ∈ S ∧ P.map (y, 1) ∈ T :=
  ⟨(P.map_zero y).symm ▸ y.1.2.1, (P.map_one y).1⟩

/-- In a Hausdorff space the region is closed, and without rim it is an embedded product. -/
theorem isClosed_range [T2Space X] :
    IsClosed (range P.map) ∧ (P.rim = ∅ → IsClosedEmbedding P.map) := by
  have : CompactSpace P.base := isCompact_iff_compactSpace.1 P.isCompact_base
  refine ⟨(isCompact_range (continuous_map C P)).isClosed, fun h => ?_⟩
  refine (continuous_map C P).isClosedEmbedding fun q q' e => ?_
  obtain ⟨hy, ht⟩ := (P.map_eq_map_iff _ _ _ _).1 e
  exact Prod.ext hy (ht.resolve_right fun ⟨p, hp, _⟩ => by simp [h] at hp)

end Properties

section Roof

/-- Three-dimensional space made periodic in one direction. -/
abbrev Space := Circle × ℝ × ℝ

/-- The height of the roof. -/
def roof (x : ℝ) : ℝ := 1 - |x|

/-- The floor. -/
def floorSet : Set Space := {q | q.2.2 = 0}

/-- The roof as a set. -/
def roofSet : Set Space := {q | q.2.2 = roof q.2.1}

/-- The increasing odd map of the line onto `(-1, 1)`. -/
noncomputable def squeeze : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph

theorem squeeze_coe (x : ℝ) : (squeeze x : ℝ) = x / (1 + |x|) := by
  simp [squeeze, orderIsoIooNegOneOne]
  rfl

theorem squeeze_zero : (squeeze 0 : ℝ) = 0 := by simp [squeeze_coe]

theorem squeeze_neg (x : ℝ) : (squeeze (-x) : ℝ) = -squeeze x := by
  rw [squeeze_coe, squeeze_coe, abs_neg, neg_div]

theorem squeeze_lt_iff {x y : ℝ} : (squeeze x : ℝ) < squeeze y ↔ x < y :=
  (orderIsoIooNegOneOne ℝ).lt_iff_lt

theorem squeeze_nonneg_iff {x : ℝ} : 0 ≤ (squeeze x : ℝ) ↔ 0 ≤ x := by
  rw [← not_lt, ← not_lt (a := x), ← squeeze_lt_iff (x := x), squeeze_zero]

/-- The identity near `0`, clamped to `[-1, 1]`. -/
def clamp (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  rw [clamp, min_eq_left h, max_eq_right (by norm_num)]

theorem clamp_of_le_neg_one {x : ℝ} (h : x ≤ -1) : clamp x = -1 := by
  rw [clamp, min_eq_right (by linarith), max_eq_left h]

theorem clamp_of_abs_le {x : ℝ} (h : |x| ≤ 1) : clamp x = x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [clamp, min_eq_right h₂, max_eq_right h₁]

/-- The slanted move of the point `x` by the height `t`. -/
noncomputable def slant (x t : ℝ) : ℝ := x - t / 8 * clamp (2 * x)

/-- Its inverse in `x`. -/
noncomputable def unslant (y t : ℝ) : ℝ := y + t / 8 * clamp (2 * y / (1 - t / 4))

theorem unslant_slant {x t : ℝ} (ht : |t| < 1) : unslant (slant x t) t = x := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  have hp : (0 : ℝ) < 1 - t / 4 := by linarith
  rcases le_or_gt 1 (2 * x) with hx | hx
  · rw [slant, clamp_of_one_le hx, unslant, clamp_of_one_le ((one_le_div hp).2 (by linarith))]
    ring
  rcases le_or_gt (2 * x) (-1) with hx' | hx'
  · rw [slant, clamp_of_le_neg_one hx', unslant,
      clamp_of_le_neg_one ((div_le_iff₀ hp).2 (by linarith))]
    ring
  · rw [slant, clamp_of_abs_le (abs_le.2 ⟨hx'.le, hx.le⟩), unslant]
    have e : 2 * (x - t / 8 * (2 * x)) / (1 - t / 4) = 2 * x := by
      rw [div_eq_iff hp.ne']
      ring
    rw [e, clamp_of_abs_le (abs_le.2 ⟨hx'.le, hx.le⟩)]
    ring

theorem slant_unslant {y t : ℝ} (ht : |t| < 1) : slant (unslant y t) t = y := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  have hp : (0 : ℝ) < 1 - t / 4 := by linarith
  rcases le_or_gt 1 (2 * y / (1 - t / 4)) with hy | hy
  · have := (one_le_div hp).1 hy
    rw [unslant, clamp_of_one_le hy, slant, clamp_of_one_le (by linarith)]
    ring
  rcases le_or_gt (2 * y / (1 - t / 4)) (-1) with hy' | hy'
  · have := (div_le_iff₀ hp).1 hy'
    rw [unslant, clamp_of_le_neg_one hy', slant, clamp_of_le_neg_one (by linarith)]
    ring
  · rw [unslant, clamp_of_abs_le (abs_le.2 ⟨hy'.le, hy.le⟩), slant]
    have e : 2 * (y + t / 8 * (2 * y / (1 - t / 4))) = 2 * y / (1 - t / 4) := by
      rw [eq_div_iff hp.ne']
      linear_combination (t / 4) * div_mul_cancel₀ (2 * y) hp.ne'
    rw [e, clamp_of_abs_le (abs_le.2 ⟨hy'.le, hy.le⟩)]
    ring

/-- The vertical band of the floor, slanted towards the middle. -/
noncomputable def floorBand (q : (floorSet ∩ univ : Set Space) × Ioo (-1 : ℝ) 1) : Space :=
  (q.1.1.1, slant q.1.1.2.1 q.2, (q.2 : ℝ) / 8)

/-- The slab that the band of the floor fills. -/
def slab : Set Space := {q | |q.2.2| < 1 / 8}

/-- The band of the floor as a homeomorphism onto the slab. -/
noncomputable def floorHomeo : (floorSet ∩ univ : Set Space) × Ioo (-1 : ℝ) 1 ≃ₜ slab where
  toFun q := ⟨floorBand q, show |(q.2 : ℝ) / 8| < 1 / 8 by
    have := abs_lt.2 q.2.2; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith⟩
  invFun z := (⟨(z.1.1, unslant z.1.2.1 (8 * z.1.2.2), 0), rfl, trivial⟩,
    ⟨8 * z.1.2.2, by have h := abs_lt.1 (show |z.1.2.2| < 1 / 8 from z.2); constructor <;> linarith⟩)
  left_inv q := by
    obtain ⟨⟨⟨u, x, y⟩, hy, -⟩, t⟩ := q
    cases (show y = 0 from hy)
    have e : 8 * ((t : ℝ) / 8) = t := by ring
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext e)
    show (u, unslant (slant x t) (8 * ((t : ℝ) / 8)), (0 : ℝ)) = (u, x, 0)
    rw [e, unslant_slant (abs_lt.2 t.2)]
  right_inv z := by
    obtain ⟨⟨u, x, y⟩, hy⟩ := z
    refine Subtype.ext ?_
    have hy' : |(8 : ℝ) * y| < 1 := by
      have : |y| < 1 / 8 := hy
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    show (u, slant (unslant x (8 * y)) (8 * y), 8 * y / 8) = (u, x, y)
    rw [slant_unslant hy']
    norm_num
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold floorBand slant clamp
    fun_prop
  continuous_invFun := by
    have hne : ∀ z : slab, 1 - 8 * z.1.2.2 / 4 ≠ 0 := fun z => by
      have h := abs_lt.1 (show |z.1.2.2| < 1 / 8 from z.2)
      linarith
    refine ((Continuous.prodMk (by fun_prop) (Continuous.prodMk ?_ continuous_const)).subtype_mk
      _).prodMk (Continuous.subtype_mk (by fun_prop) _)
    unfold unslant clamp
    fun_prop (disch := exact hne)

theorem isOpenEmbedding_floorBand : IsOpenEmbedding floorBand :=
  ((isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd))
    continuous_const : IsOpen slab).isOpenEmbedding_subtypeVal).comp floorHomeo.isOpenEmbedding

/-- The homeomorphism of space that turns the floor over and lifts it to the roof. -/
def lift : Space ≃ₜ Space where
  toFun q := (q.1, q.2.1, roof q.2.1 - q.2.2)
  invFun q := (q.1, q.2.1, roof q.2.1 - q.2.2)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by unfold roof; fun_prop
  continuous_invFun := by unfold roof; fun_prop

/-- The roof read on the floor. -/
def dropRoof : (roofSet ∩ univ : Set Space) ≃ₜ (floorSet ∩ univ : Set Space) where
  toFun q := ⟨(q.1.1, q.1.2.1, 0), rfl, trivial⟩
  invFun q := ⟨(q.1.1, q.1.2.1, roof q.1.2.1), rfl, trivial⟩
  left_inv q := Subtype.ext (Prod.ext rfl (Prod.ext rfl q.2.1.symm))
  right_inv q := Subtype.ext (Prod.ext rfl (Prod.ext rfl q.2.1.symm))
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold roof; fun_prop

theorem abs_of_mem {q : Space} (h : q ∈ floorSet ∩ roofSet ∩ univ) : |q.2.1| = 1 := by
  have h1 : q.2.2 = 0 := h.1.1
  have h2 : q.2.2 = roof q.2.1 := h.1.2
  rw [h1, roof] at h2
  linarith

theorem eq_one_or_of_mem {q : Space} (h : q ∈ floorSet ∩ roofSet ∩ univ) :
    q.2.1 = 1 ∨ q.2.1 = -1 :=
  (abs_eq (by norm_num)).1 (abs_of_mem h)

/-- The product neighbourhood of the two circles, in coordinates of absolute value below one. -/
noncomputable def roofTube
    (q : (floorSet ∩ roofSet ∩ univ : Set Space) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1) : Space :=
  (q.1.1.1, q.1.1.2.1 * (1 - q.2.1 / 8 - q.2.2 / 8), (q.2.1 : ℝ) / 8)

/-- The neighbourhood of the circles that the tube fills. -/
def squares : Set Space := {q | |q.2.2| < 1 / 8 ∧ |roof q.2.1 - q.2.2| < 1 / 8}

theorem ne_zero_of_mem_squares (z : squares) : z.1.2.1 ≠ 0 := fun h => by
  have h1 := abs_lt.1 z.2.1
  have h2 := abs_lt.1 z.2.2
  rw [roof, h, abs_zero] at h2
  linarith

/-- The tube as a homeomorphism onto that neighbourhood. -/
noncomputable def tubeHomeo :
    (floorSet ∩ roofSet ∩ univ : Set Space) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 ≃ₜ squares where
  toFun q := ⟨roofTube q, by
    have ha := abs_lt.2 q.2.1.2
    have hb := abs_lt.2 q.2.2.2
    refine ⟨show |(q.2.1 : ℝ) / 8| < 1 / 8 by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith, ?_⟩
    have ha' := abs_lt.1 ha
    have hb' := abs_lt.1 hb
    show |roof (q.1.1.2.1 * (1 - q.2.1 / 8 - q.2.2 / 8)) - (q.2.1 : ℝ) / 8| < 1 / 8
    rw [roof, abs_mul, abs_of_mem q.1.2, one_mul,
      abs_of_pos (by linarith : (0 : ℝ) < 1 - q.2.1 / 8 - q.2.2 / 8), abs_lt]
    constructor <;> linarith⟩
  invFun z := (⟨(z.1.1, z.1.2.1 / |z.1.2.1|, 0), ⟨rfl, by
        show (0 : ℝ) = roof (z.1.2.1 / |z.1.2.1|)
        rw [roof, abs_div, abs_abs, div_self (abs_ne_zero.2 (ne_zero_of_mem_squares z)), sub_self]⟩,
      trivial⟩,
    ⟨8 * z.1.2.2, by have h := abs_lt.1 z.2.1; constructor <;> linarith⟩,
    ⟨8 * (roof z.1.2.1 - z.1.2.2), by have h := abs_lt.1 z.2.2; constructor <;> linarith⟩)
  left_inv q := by
    obtain ⟨⟨⟨u, x, y⟩, hp⟩, a, b⟩ := q
    have hc : (0 : ℝ) < 1 - a / 8 - b / 8 := by linarith [a.2.2, b.2.2]
    cases (show y = 0 from hp.1.1)
    have hx : |x| = 1 := abs_of_mem hp
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · show (u, x * (1 - a / 8 - b / 8) / |x * (1 - a / 8 - b / 8)|, (0 : ℝ)) = (u, x, 0)
      rw [abs_mul, hx, one_mul, abs_of_pos hc, mul_div_assoc, div_self hc.ne', mul_one]
    · show 8 * ((a : ℝ) / 8) = a
      ring
    · show 8 * (roof (x * (1 - a / 8 - b / 8)) - (a : ℝ) / 8) = b
      rw [roof, abs_mul, hx, one_mul, abs_of_pos hc]
      ring
  right_inv z := by
    obtain ⟨⟨u, x, y⟩, hz⟩ := z
    have hx : x ≠ 0 := ne_zero_of_mem_squares ⟨(u, x, y), hz⟩
    refine Subtype.ext ?_
    show (u, x / |x| * (1 - 8 * y / 8 - 8 * (roof x - y) / 8), 8 * y / 8) = (u, x, y)
    have e : 1 - 8 * y / 8 - 8 * (roof x - y) / 8 = |x| := by rw [roof]; ring
    rw [e, div_mul_cancel₀ x (abs_ne_zero.2 hx)]
    norm_num
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold roofTube
    fun_prop
  continuous_invFun := by
    refine ((Continuous.prodMk (by fun_prop) (Continuous.prodMk ?_ continuous_const)).subtype_mk
      _).prodMk ((Continuous.subtype_mk (by fun_prop) _).prodMk (Continuous.subtype_mk ?_ _))
    · exact Continuous.div (by fun_prop) (by fun_prop)
        fun z => abs_ne_zero.2 (ne_zero_of_mem_squares z)
    · unfold roof; fun_prop

theorem isOpen_squares : IsOpen squares := by
  unfold squares roof
  refine IsOpen.and ?_ ?_ <;> refine isOpen_lt ?_ continuous_const <;> fun_prop

/-- The floor is the annulus `S¹ × ℝ`. -/
def floorModel : Circle × ℝ ≃ₜ (floorSet ∩ univ : Set Space) where
  toFun q := ⟨(q.1, q.2, 0), rfl, trivial⟩
  invFun q := (q.1.1, q.1.2.1)
  left_inv _ := rfl
  right_inv q := Subtype.ext (Prod.ext rfl (Prod.ext rfl q.2.1.symm))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem exists_chart_circle_prod_real (p : Circle × ℝ) :
    ∃ φ : OpenPartialHomeomorph (Circle × ℝ) (EuclideanSpace ℝ (Fin 2)), p ∈ φ.source :=
  exists_chart_prod (k := 1) (m := 1) (exists_chart_circle p.1)
    ⟨(Homeomorph.funUnique (Fin 1) ℝ).symm.toOpenPartialHomeomorph.trans
      (PiLp.homeomorph 2 _).symm.toOpenPartialHomeomorph, by simp⟩

/-- The floor is a surface without boundary. -/
theorem surface_floor : IsTopologicalManifold 2 (floorSet ∩ univ : Set Space) ∧
    boundary 2 (floorSet ∩ univ : Set Space) = ∅ := by
  refine ⟨(isTopologicalManifold_of_forall_exists_euclidean_chart
    exists_chart_circle_prod_real).of_homeomorph floorModel, ?_⟩
  rw [← image_boundary floorModel,
    boundary_eq_empty_of_forall_exists_chart exists_chart_circle_prod_real, image_empty]

/-- The roof is a surface without boundary. -/
theorem surface_roof : IsTopologicalManifold 2 (roofSet ∩ univ : Set Space) ∧
    boundary 2 (roofSet ∩ univ : Set Space) = ∅ := by
  refine ⟨surface_floor.1.of_homeomorph dropRoof.symm, ?_⟩
  rw [← image_boundary dropRoof.symm, surface_floor.2, image_empty]

/-- The floor crosses the roof along the two circles `|x| = 1`. -/
noncomputable def roofCrossing : SurfaceCrossing floorSet roofSet (univ : Set Space) where
  isSurface_left := surface_floor.1
  boundary_left := surface_floor.2
  isSurface_right := surface_roof.1
  boundary_right := surface_roof.2
  left :=
    { toFun := ⟨fun q => floorBand (q.1, squeeze q.2),
        isOpenEmbedding_floorBand.continuous.comp (by fun_prop)⟩
      isOpenEmbedding := isOpenEmbedding_floorBand.comp
        ((Homeomorph.refl _).prodCongr squeeze).isOpenEmbedding
      zero := fun x => by
        obtain ⟨⟨u, a, y⟩, hy, -⟩ := x
        cases (show y = 0 from hy)
        simp [floorBand, slant, squeeze_zero] }
  right :=
    { toFun := ⟨fun q => lift (floorBand (dropRoof q.1, squeeze q.2)),
        lift.continuous.comp (isOpenEmbedding_floorBand.continuous.comp (by fun_prop))⟩
      isOpenEmbedding := lift.isOpenEmbedding.comp (isOpenEmbedding_floorBand.comp
        (dropRoof.prodCongr squeeze).isOpenEmbedding)
      zero := fun x => by
        obtain ⟨⟨u, a, y⟩, hy, -⟩ := x
        cases (show y = roof a from hy)
        simp [floorBand, slant, dropRoof, lift, squeeze_zero] }
  tube q := roofTube (q.1, squeeze q.2.1, squeeze q.2.2)
  isCompact_inter := by
    have e : floorSet ∩ roofSet ∩ univ =
        (univ : Set Circle) ×ˢ (({-1, 1} : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
      ext q
      constructor
      · exact fun h => ⟨trivial, (eq_one_or_of_mem h).symm, h.1.1⟩
      · rintro ⟨-, hx, hy⟩
        have hy0 : q.2.2 = 0 := hy
        refine ⟨⟨hy0, show q.2.2 = roof q.2.1 from ?_⟩, trivial⟩
        rcases hx with h | h <;> simp [roof, hy0, show q.2.1 = _ from h]
    rw [e]
    exact isCompact_univ.prod ((Set.toFinite _).isCompact.prod isCompact_singleton)
  isOpenEmbedding_tube := isOpen_squares.isOpenEmbedding_subtypeVal.comp (tubeHomeo.isOpenEmbedding.comp
    ((Homeomorph.refl _).prodCongr (squeeze.prodCongr squeeze)).isOpenEmbedding)
  tube_zero p := by
    obtain ⟨⟨u, a, y⟩, hp⟩ := p
    cases (show y = 0 from hp.1.1)
    simp [roofTube, squeeze_zero]
  range_left := subset_univ _
  range_right := subset_univ _
  left_tube p a b := by
    refine ⟨⟨by simp [floorSet, roofTube, squeeze_zero], trivial⟩, ?_⟩
    have hb := abs_lt.1 (abs_lt.2 (squeeze b).2)
    show (p.1.1, slant (p.1.2.1 * (1 - (squeeze 0 : ℝ) / 8 - squeeze b / 8)) (squeeze a),
      (squeeze a : ℝ) / 8) = _
    rw [squeeze_zero, roofTube, slant]
    rcases eq_one_or_of_mem p.2 with h | h <;> rw [h]
    · rw [clamp_of_one_le (by linarith)]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show _ = (1 : ℝ) * (1 - squeeze a / 8 - squeeze b / 8)
      ring
    · rw [clamp_of_le_neg_one (by linarith)]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show _ = (-1 : ℝ) * (1 - squeeze a / 8 - squeeze b / 8)
      ring
  right_tube p a b := by
    have ha := abs_lt.1 (abs_lt.2 (squeeze a).2)
    have hb := abs_lt.1 (abs_lt.2 (squeeze b).2)
    refine ⟨⟨?_, trivial⟩, ?_⟩
    · show (squeeze a : ℝ) / 8 = roof (p.1.2.1 * (1 - squeeze a / 8 - (squeeze 0 : ℝ) / 8))
      rw [squeeze_zero, roof, abs_mul, abs_of_mem p.2, one_mul, abs_of_pos (by linarith)]
      ring
    · show (p.1.1, slant (p.1.2.1 * (1 - squeeze a / 8 - (squeeze 0 : ℝ) / 8)) (squeeze b),
        roof (slant (p.1.2.1 * (1 - squeeze a / 8 - (squeeze 0 : ℝ) / 8)) (squeeze b))
          - (squeeze b : ℝ) / 8) = _
      rw [squeeze_zero, roofTube, slant]
      rcases eq_one_or_of_mem p.2 with h | h <;> rw [h]
      · rw [clamp_of_one_le (by linarith)]
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · show _ = (1 : ℝ) * (1 - squeeze a / 8 - squeeze b / 8)
          ring
        · show _ = (squeeze a : ℝ) / 8
          rw [roof, abs_of_pos (by linarith)]
          ring
      · rw [clamp_of_le_neg_one (by linarith)]
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · show _ = (-1 : ℝ) * (1 - squeeze a / 8 - squeeze b / 8)
          ring
        · show _ = (squeeze a : ℝ) / 8
          rw [roof, abs_of_neg (by linarith)]
          ring

theorem roof_tube (p : (floorSet ∩ roofSet ∩ univ : Set Space)) (a b : ℝ) :
    roof (roofCrossing.tube (p, a, b)).2.1 = (squeeze a : ℝ) / 8 + (squeeze b : ℝ) / 8 := by
  have h : (0 : ℝ) < 1 - squeeze a / 8 - squeeze b / 8 := by
    linarith [(squeeze a).2.2, (squeeze b).2.2]
  show roof (p.1.2.1 * (1 - squeeze a / 8 - squeeze b / 8)) = _
  rw [roof, abs_mul, abs_of_mem p.2, one_mul, abs_of_pos h]
  ring

/-- The edge `|x| = 1` goes through both circles as a diagonal. -/
theorem isTransverseRelEdge_roof :
    roofCrossing.IsTransverseRelEdge fun q : Space => roof q.2.1 := by
  have h0 : ∀ p : (floorSet ∩ roofSet ∩ univ : Set Space), roof p.1.2.1 = 0 := fun p => by
    rw [roof, abs_of_mem p.2, sub_self]
  refine ⟨fun p => (h0 p).ge, by simpa [h0] using isClopen_univ, fun p _ =>
    ⟨1, 1, .inl rfl, .inl rfl, fun a b => ?_⟩⟩
  show SignType.sign (roof (roofCrossing.tube (p, a, b)).2.1) = _
  rw [roof_tube]
  rcases lt_trichotomy a (-b) with h | h | h
  · have h' := squeeze_lt_iff.2 h
    rw [squeeze_neg] at h'
    rw [sign_neg (by linarith), sign_neg (by linarith)]
  · rw [h, squeeze_neg, show -(squeeze b : ℝ) / 8 + (squeeze b : ℝ) / 8 = 0 by ring,
      show (1 : ℝ) * -b + 1 * b = 0 by ring]
  · have h' := squeeze_lt_iff.2 h
    rw [squeeze_neg] at h'
    rw [sign_pos (by linarith), sign_pos (by linarith)]

/-- A function positive on the whole common part gives an edge, an empty one. -/
theorem isTransverseRelEdge_one : roofCrossing.IsTransverseRelEdge fun _ => 1 :=
  ⟨fun _ => zero_le_one, by simpa using isClopen_empty, fun _ h => absurd h one_ne_zero⟩

/-- The edge `y = 0` is the floor itself, so the crossing is not transverse to it. -/
theorem not_isTransverseRelEdge_floor :
    ¬ roofCrossing.IsTransverseRelEdge fun q : Space => q.2.2 := by
  intro h
  let p : (floorSet ∩ roofSet ∩ univ : Set Space) :=
    ⟨(1, 1, 0), ⟨rfl, by simp [roofSet, roof]⟩, trivial⟩
  obtain ⟨l, r, -, hr, hs⟩ := h.exists_signs p rfl
  have := sign_eq_zero_iff.1 ((hs 0 1).symm.trans
    (sign_eq_zero_iff.2 (by simp [roofCrossing, roofTube, squeeze_zero])))
  rcases hr with rfl | rfl <;> norm_num at this

/-- The signs of a diagonal are units: half the height does not give such an edge. -/
theorem not_isTransverseRelEdge_halved :
    ¬ roofCrossing.IsTransverseRelEdge fun q : Space => roof q.2.1 - q.2.2 / 2 := by
  intro h
  let p : (floorSet ∩ roofSet ∩ univ : Set Space) :=
    ⟨(1, 1, 0), ⟨rfl, by simp [roofSet, roof]⟩, trivial⟩
  obtain ⟨l, r, hl, hr, hs⟩ := h.exists_signs p (by simp [p, roof])
  have := sign_eq_zero_iff.1 ((hs 1 (-1 / 3)).symm.trans (sign_eq_zero_iff.2 (by
      show roof (roofCrossing.tube (p, _, _)).2.1 - (squeeze 1 : ℝ) / 8 / 2 = 0
      rw [roof_tube, squeeze_coe, squeeze_coe]
      norm_num [abs_div])))
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num at this

/-- The floor over `|x| ≤ 1`. -/
def middle : Set (floorSet ∩ univ : Set Space) := {y | |y.1.2.1| ≤ 1}

theorem roof_nonneg (y : middle) : 0 ≤ roof y.1.1.2.1 := sub_nonneg.2 y.2

/-- The point at height `t` of the way from the floor to the roof. -/
def between (q : middle × unitInterval) : Space :=
  (q.1.1.1.1, q.1.1.1.2.1, (q.2 : ℝ) * roof q.1.1.1.2.1)

/-- Every point between the floor and the roof is in the region. -/
theorem mem_range_between {u : Circle} {x z : ℝ} (h0 : 0 ≤ z) (hz : z ≤ roof x) :
    (u, x, z) ∈ range between := by
  have hx : |x| ≤ 1 := by linarith [show roof x = 1 - |x| from rfl]
  let y : middle := ⟨⟨(u, x, 0), rfl, trivial⟩, hx⟩
  rcases (h0.trans hz).eq_or_lt with h | h
  · exact ⟨(y, 0), Prod.ext rfl (Prod.ext rfl (show (0 : ℝ) * roof x = z by linarith))⟩
  · exact ⟨(y, ⟨z / roof x, div_nonneg h0 h.le, (div_le_one h).2 hz⟩),
      Prod.ext rfl (Prod.ext rfl (div_mul_cancel₀ z h.ne'))⟩

theorem crossLeft_mem_middle_iff (p : (floorSet ∩ roofSet ∩ univ : Set Space)) (b : ℝ) :
    roofCrossing.crossLeft p b ∈ middle ↔ 0 ≤ b := by
  rw [← squeeze_nonneg_iff]
  show |(roofCrossing.tube (p, 0, b)).2.1| ≤ 1 ↔ _
  have := roof_tube p 0 b
  rw [squeeze_zero, roof] at this
  constructor <;> intro h <;> linarith

/-- A point of the middle under the edge of the roof is a point of the rim. -/
theorem exists_crossLeft_eq (y : (floorSet ∩ univ : Set Space)) (h : roof y.1.2.1 = 0) :
    ∃ p, roofCrossing.crossLeft p 0 = y :=
  ⟨⟨y.1, ⟨y.2.1, show y.1.2.2 = roof y.1.2.1 by rw [h]; exact y.2.1⟩, trivial⟩,
    Subtype.ext (roofCrossing.tube_zero _)⟩

theorem isCompact_middle : IsCompact middle := by
  rw [Subtype.isCompact_iff]
  convert (isCompact_univ (X := Circle)).prod
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_singleton (x := (0 : ℝ)))) using 1
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨trivial, abs_le.1 hy, y.2.1⟩
  · rintro ⟨-, hx, hy⟩
    exact ⟨⟨q, hy, trivial⟩, abs_le.2 hx, rfl⟩

theorem continuous_between : Continuous between := by
  unfold between roof; fun_prop

/-- The space between floor and roof is a pinched product region of the crossing, with both
circles as rim. -/
noncomputable def roofRegion : roofCrossing.ProductRegion where
  rim := univ
  width := 1
  width_pos := one_pos
  base := middle
  isCompact_base := isCompact_middle
  mem_base_iff p _ b _ := crossLeft_mem_middle_iff p b
  frontier_base := by
    intro y hy
    have h : |y.1.2.1| = 1 := frontier_le_subset_eq
      (f := fun y : (floorSet ∩ univ : Set Space) => |y.1.2.1|) (g := fun _ => (1 : ℝ)) (by fun_prop)
      continuous_const hy
    obtain ⟨p, hp⟩ := exists_crossLeft_eq y (by rw [roof, h, sub_self])
    exact ⟨p, trivial, hp⟩
  map := between
  isQuotientMap := by
    have : CompactSpace middle := isCompact_iff_compactSpace.1 isCompact_middle
    have hc : Continuous (rangeFactorization between) := continuous_between.subtype_mk _
    exact hc.isClosedMap.isQuotientMap hc rangeFactorization_surjective
  map_eq_map_iff y y' t t' := by
    constructor
    · intro h
      simp only [between, Prod.mk.injEq] at h
      obtain ⟨hu, hx, ht⟩ := h
      refine ⟨Subtype.ext (Subtype.ext (Prod.ext hu
        (Prod.ext hx (y.1.2.1.out.trans y'.1.2.1.out.symm)))), ?_⟩
      rw [← hx] at ht
      by_cases h0 : roof y.1.1.2.1 = 0
      · obtain ⟨p, hp⟩ := exists_crossLeft_eq y.1 h0
        exact .inr ⟨p, trivial, hp⟩
      · exact .inl (Subtype.ext (mul_right_cancel₀ h0 ht))
    · rintro ⟨rfl, rfl | ⟨p, -, hp⟩⟩
      · rfl
      · have h0 := roof_tube p 0 0
        rw [show roofCrossing.tube (p, 0, 0) = y.1.1 from congrArg Subtype.val hp,
          squeeze_zero] at h0
        simp [between, h0]
  range_map := subset_univ _
  map_zero y := Prod.ext rfl (Prod.ext rfl (show (0 : ℝ) * _ = y.1.1.2.2 by
    rw [y.1.2.1.out, zero_mul]))
  map_one y := ⟨show (1 : ℝ) * _ = roof y.1.1.2.1 from one_mul _, trivial⟩
  map_crossLeft p _ b _ _ := by
    have h := roof_tube p 0 b
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show p.1.2.1 * (1 - (squeeze 0 : ℝ) / 8 - squeeze b / 8) =
        p.1.2.1 * (1 - squeeze b / 8 - (squeeze 0 : ℝ) / 8)
      ring
    · show (1 : ℝ) * roof (roofCrossing.tube (p, 0, b)).2.1 = (squeeze b : ℝ) / 8
      rw [h, squeeze_zero]; ring
  left_mem y hy := by
    have hr : 0 < roof y.1.1.2.1 := (roof_nonneg y).lt_of_ne fun e => by
      obtain ⟨p, hp⟩ := exists_crossLeft_eq y.1 e.symm
      exact hy p trivial hp
    have hc : Continuous fun a : ℝ => roof (slant y.1.1.2.1 (squeeze a)) - (squeeze a : ℝ) / 8 := by
      unfold roof slant clamp; fun_prop
    have : ∀ᶠ a : ℝ in 𝓝 0, 0 < roof (slant y.1.1.2.1 (squeeze a)) - (squeeze a : ℝ) / 8 :=
      hc.continuousAt.eventually (lt_mem_nhds (by simpa [squeeze_zero, slant] using hr))
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with a ha ha'
    have ha0 : (0 : ℝ) ≤ squeeze a := squeeze_nonneg_iff.2 (le_of_lt ha')
    exact mem_range_between (by positivity) (by linarith)
  right_mem y hy := by
    have hr : 0 < roof y.1.1.2.1 := (roof_nonneg y).lt_of_ne fun e => by
      obtain ⟨p, hp⟩ := exists_crossLeft_eq y.1 e.symm
      exact hy p trivial hp
    have hc : Continuous fun a : ℝ => roof (slant y.1.1.2.1 (squeeze a)) - (squeeze a : ℝ) / 8 := by
      unfold roof slant clamp; fun_prop
    have : ∀ᶠ a : ℝ in 𝓝 0, 0 < roof (slant y.1.1.2.1 (squeeze a)) - (squeeze a : ℝ) / 8 :=
      hc.continuousAt.eventually (lt_mem_nhds (by simpa [squeeze_zero, slant] using hr))
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with a ha ha'
    have ha0 : (0 : ℝ) ≤ squeeze a := squeeze_nonneg_iff.2 (le_of_lt ha')
    show (y.1.1.1, slant y.1.1.2.1 (squeeze a),
      roof (slant y.1.1.2.1 (squeeze a)) - (squeeze a : ℝ) / 8) ∈ _
    exact mem_range_between ha.le (by linarith)

/-- The region is what lies between the floor and the roof. -/
theorem range_roofRegion :
    range roofRegion.map = {q : Space | 0 ≤ q.2.2 ∧ q.2.2 ≤ roof q.2.1} := by
  refine subset_antisymm ?_ fun q hq => mem_range_between hq.1 hq.2
  rintro _ ⟨⟨y, t⟩, rfl⟩
  exact ⟨mul_nonneg t.2.1 (roof_nonneg y), mul_le_of_le_one_left (roof_nonneg y) t.2.2⟩

/-- The region lies in the side of the edge and meets it in the rim alone. -/
theorem region_meets_edge : ∀ x ∈ range roofRegion.map,
    0 ≤ roof x.2.1 ∧ (roof x.2.1 = 0 → ∃ p ∈ roofRegion.rim, (p : Space) = x) := by
  rw [range_roofRegion]
  rintro x ⟨h0, h1⟩
  refine ⟨h0.trans h1, fun he => ⟨⟨x, ⟨le_antisymm (he ▸ h1) h0, ?_⟩, trivial⟩, trivial, rfl⟩⟩
  show x.2.2 = roof x.2.1
  linarith

/-- No product region of this crossing lies over the outside `1 ≤ |x|`, which is not compact. -/
theorem not_exists_region_outside :
    ¬ ∃ P : roofCrossing.ProductRegion, P.base = {y | 1 ≤ |y.1.2.1|} := by
  rintro ⟨P, hP⟩
  have hb := ((hP ▸ P.isCompact_base).image
    (f := fun y : (floorSet ∩ univ : Set Space) => y.1.2.1) (by fun_prop)).isBounded
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  have h := hR (|R| + 1) ⟨⟨((1 : Circle), |R| + 1, 0), rfl, trivial⟩,
    show 1 ≤ |(|R| + 1)| from (le_add_of_nonneg_left (abs_nonneg R)).trans (le_abs_self _), rfl⟩
  rw [Real.norm_eq_abs] at h
  linarith [le_abs_self R, le_abs_self (|R| + 1)]

/-- A region never collapses to its bottom: over the middle circle top and bottom differ. -/
theorem map_one_ne (P : roofCrossing.ProductRegion)
    (y : P.base) (hy : y.1.1.2.1 = 0) : P.map (y, 1) ≠ P.map (y, 0) := fun e => by
  rcases ((P.map_eq_map_iff _ _ _ _).1 e).2 with h | ⟨p, -, hp⟩
  · exact one_ne_zero h
  · have := roof_tube p 0 0
    rw [show roofCrossing.tube (p, 0, 0) = y.1.1 from congrArg Subtype.val hp, hy, squeeze_zero,
      roof] at this
    norm_num at this

end Roof

end Export.PinchedCrossingTest
