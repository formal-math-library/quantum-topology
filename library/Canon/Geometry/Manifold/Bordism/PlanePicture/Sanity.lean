/-
Tests of the pictures in the plane of the framed bordism 2-category and of their identification.
-/
import Canon.Geometry.Manifold.Bordism.PlanePicture
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests of `Bordism.PlanePicture`

* The codimension of a point is well defined, so the strata are disjoint, and the tangent
  vectors of a stratum are pinned by any chart.
* Examples: a framed point, the unit interval and the unit square, the square with its two
  vertical sides as intervals of constancy.
* Points of a picture of dimension zero are isolated, so finite in number; a picture has at most
  two arrows at a point and two at a corner, orthonormal frames; on the interval an interior
  arrow is vertical and so, by compatibility, is the first arrow at an end; the middle of an
  interval of constancy of the square carries both arrows of its corners.
* Identification: reflexive and symmetric; translations and the two reflections identify
  points, with the framing and arrows carried vector by vector; the half turn and the quarter
  turn do not; the square is identified with its mirror image, whose intervals of constancy are
  exchanged; squares that differ in their intervals of constancy alone are different.
-/

namespace Bordism.PlanePictureSanity

open scoped ContDiff InnerProductSpace unitInterval
open Set Filter Topology

open PlanePicture

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

noncomputable section

/-! ### Tangent vectors and codimension -/

/-- In a chart the coordinate line of a free coordinate stays, near the origin, in the set. -/
theorem eventually_symm_single_mem {d k : ℕ} {S : Set Plane} {x : Plane}
    {φ : OpenPartialHomeomorph Plane Plane} (h : IsCornerChart d k S x φ) (i : Fin 2) (hki : k ≤ i.val)
    (hid : i.val < d) : ∀ᶠ t : ℝ in 𝓝 0, φ.symm (t • EuclideanSpace.single i (1 : ℝ)) ∈ S := by
  have h0 : (0 : Plane) ∈ φ.target := h.2.1 ▸ φ.map_source h.1
  have hc : Continuous fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ) := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0, t • EuclideanSpace.single i (1 : ℝ) ∈ φ.target :=
    hc.continuousAt.preimage_mem_nhds (by simpa using φ.open_target.mem_nhds h0)
  filter_upwards [hev] with t ht
  have hmem : t • EuclideanSpace.single i (1 : ℝ) ∈
      {y : Plane | ∀ j : Fin 2, (d ≤ j.val → y j = 0) ∧ (j.val < k → 0 ≤ y j)} ∩ φ.target := by
    refine ⟨fun j => ⟨fun hj => ?_, fun hj => ?_⟩, ht⟩
    · have hne : j ≠ i := fun e => by omega
      simp [hne]
    · have hne : j ≠ i := fun e => by omega
      simp [hne]
  rw [← h.2.2.2.2] at hmem
  obtain ⟨y, hy, hyt⟩ := hmem
  rw [← hyt, φ.left_inv hy.2]
  exact hy.1

/-- The coordinate line of a free coordinate has the derivative of the inverse chart as its
velocity. -/
theorem hasDerivAt_symm_single {d k : ℕ} {S : Set Plane} {x : Plane}
    {φ : OpenPartialHomeomorph Plane Plane} (h : IsCornerChart d k S x φ) (v : Plane) :
    HasDerivAt (fun t : ℝ => φ.symm (t • v)) (fderiv ℝ φ.symm 0 v) 0 := by
  have h0 : (0 : Plane) ∈ φ.target := h.2.1 ▸ φ.map_source h.1
  have h1 : DifferentiableAt ℝ φ.symm 0 :=
    ((h.2.2.2.1 0 h0).contDiffAt (φ.open_target.mem_nhds h0)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    have := ((1 : ℝ →L[ℝ] ℝ).smulRight v).hasFDerivAt.hasDerivAt (x := (0 : ℝ))
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at this
    exact this
  exact h1.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (zero_smul ℝ v).symm

/-- A function that has, along the free coordinate lines, an extremum on the set at the point
has derivative zero on the tangent vectors of the stratum. -/
theorem apply_fderiv_symm_eq_zero {d k : ℕ} {S : Set Plane} {x : Plane}
    {φ : OpenPartialHomeomorph Plane Plane} (h : IsCornerChart d k S x φ) (L : Plane →L[ℝ] ℝ)
    (hL : (∀ y ∈ S, L x ≤ L y) ∨ ∀ y ∈ S, L y ≤ L x) (i : Fin 2) (hki : k ≤ i.val)
    (hid : i.val < d) : L (fderiv ℝ φ.symm 0 (EuclideanSpace.single i (1 : ℝ))) = 0 := by
  have hd := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_symm_single h (EuclideanSpace.single i (1 : ℝ)))
  have hx : φ.symm 0 = x := by rw [← h.2.1, φ.left_inv h.1]
  have hev := eventually_symm_single_mem h i hki hid
  rcases hL with hL | hL
  · refine IsLocalMin.hasDerivAt_eq_zero ?_ hd
    filter_upwards [hev] with t ht
    simpa [hx] using hL _ ht
  · refine IsLocalMax.hasDerivAt_eq_zero ?_ hd
    filter_upwards [hev] with t ht
    simpa [hx] using hL _ ht

/-- The transition between two charts at a point sends the tangent vectors of the stratum in
the first to those of the stratum in the second. -/
theorem transition_apply_eq_zero {d k k' : ℕ} {S : Set Plane} {x : Plane}
    {φ φ' : OpenPartialHomeomorph Plane Plane} (h : IsCornerChart d k S x φ)
    (h' : IsCornerChart d k' S x φ') (i j : Fin 2) (hki : k ≤ i.val) (hid : i.val < d)
    (hj : j.val < k') :
    fderiv ℝ φ' x (fderiv ℝ φ.symm 0 (EuclideanSpace.single i (1 : ℝ))) j = 0 := by
  have hx : φ.symm ((0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = x := by
    rw [zero_smul, ← h.2.1, φ.left_inv h.1]
  have h1 : DifferentiableAt ℝ φ' x :=
    ((h'.2.2.1 x h'.1).contDiffAt (φ'.open_source.mem_nhds h'.1)).differentiableAt (by simp)
  have hd := (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h1.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_symm_single h (EuclideanSpace.single i (1 : ℝ))) hx.symm)
  have hx1 : φ.symm 0 = x := by rw [← h.2.1, φ.left_inv h.1]
  have hc := (hasDerivAt_symm_single h (EuclideanSpace.single i (1 : ℝ))).continuousAt
  have hev : ∀ᶠ t : ℝ in 𝓝 0, φ.symm (t • EuclideanSpace.single i (1 : ℝ)) ∈ φ'.source :=
    hc.preimage_mem_nhds (φ'.open_source.mem_nhds (hx.symm ▸ h'.1))
  refine IsLocalMin.hasDerivAt_eq_zero ?_ hd
  filter_upwards [hev, eventually_symm_single_mem h i hki hid] with t ht htS
  have hm : φ' (φ.symm (t • EuclideanSpace.single i (1 : ℝ))) ∈
      φ' '' (S ∩ φ'.source) := mem_image_of_mem _ ⟨htS, ht⟩
  rw [h'.2.2.2.2] at hm
  simpa [hx1, h'.2.1] using (hm.1 j).2 hj

/-- The derivatives of a chart and of its inverse are inverse to each other. -/
theorem fderiv_fderiv_symm {d k : ℕ} {S : Set Plane} {x : Plane} {φ : OpenPartialHomeomorph Plane Plane}
    (h : IsCornerChart d k S x φ) (v : Plane) : fderiv ℝ φ x (fderiv ℝ φ.symm 0 v) = v := by
  have h0 : (0 : Plane) ∈ φ.target := h.2.1 ▸ φ.map_source h.1
  have hx : φ.symm 0 = x := by rw [← h.2.1, φ.left_inv h.1]
  have h1 : DifferentiableAt ℝ φ (φ.symm 0) :=
    hx ▸ ((h.2.2.1 x h.1).contDiffAt (φ.open_source.mem_nhds h.1)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ φ.symm 0 :=
    ((h.2.2.2.1 0 h0).contDiffAt (φ.open_target.mem_nhds h0)).differentiableAt (by simp)
  have he : φ ∘ φ.symm =ᶠ[𝓝 0] id := by
    filter_upwards [φ.open_target.mem_nhds h0] with y hy using φ.right_inv hy
  have := fderiv_comp (0 : Plane) h1 h2
  rw [he.fderiv_eq, fderiv_id, hx] at this
  exact (congrArg (fun f : Plane →L[ℝ] Plane => f v) this).symm

/-- The derivatives of a chart and of its inverse are inverse to each other. -/
theorem fderiv_symm_fderiv {d k : ℕ} {S : Set Plane} {x : Plane} {φ : OpenPartialHomeomorph Plane Plane}
    (h : IsCornerChart d k S x φ) (v : Plane) : fderiv ℝ φ.symm 0 (fderiv ℝ φ x v) = v := by
  have h0 : (0 : Plane) ∈ φ.target := h.2.1 ▸ φ.map_source h.1
  have h1 : DifferentiableAt ℝ φ x :=
    ((h.2.2.1 x h.1).contDiffAt (φ.open_source.mem_nhds h.1)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ φ.symm (φ x) :=
    h.2.1.symm ▸ ((h.2.2.2.1 0 h0).contDiffAt (φ.open_target.mem_nhds h0)).differentiableAt
      (by simp)
  have he : φ.symm ∘ φ =ᶠ[𝓝 x] id := by
    filter_upwards [φ.open_source.mem_nhds h.1] with y hy using φ.left_inv hy
  have := fderiv_comp x h2 h1
  rw [he.fderiv_eq, fderiv_id, h.2.1] at this
  exact (congrArg (fun f : Plane →L[ℝ] Plane => f v) this).symm

/-- The codimension of a point of a manifold with corners is well defined. -/
theorem stratum_unique {d k k' : ℕ} (hd : d ≤ 2) {S : Set Plane} {x : S} (hx : x ∈ stratum d k S)
    (hx' : x ∈ stratum d k' S) : k = k' := by
  suffices H : ∀ {k k' : ℕ}, x ∈ stratum d k S → x ∈ stratum d k' S → ¬ k < k' by
    rcases lt_trichotomy k k' with h | h | h
    exacts [absurd h (H hx hx'), h, absurd h (H hx' hx)]
  rintro k k' ⟨hk, φ, h⟩ ⟨hk', φ', h'⟩ hlt
  let D : Plane →L[ℝ] Plane := (fderiv ℝ φ' x).comp (fderiv ℝ φ.symm 0)
  have hinj : Function.Injective D := fun a b e => by
    have h1 := congrArg (⇑(fderiv ℝ φ'.symm 0)) e
    simp only [D, ContinuousLinearMap.comp_apply, fderiv_symm_fderiv h'] at h1
    have h2 := congrArg (⇑(fderiv ℝ φ x)) h1
    simpa [fderiv_fderiv_symm h] using h2
  have h0 : ∀ i j : Fin 2, k ≤ i.val → i.val < d → j.val < k' →
      D (EuclideanSpace.single i (1 : ℝ)) j = 0 := fun i j hi hi' hj =>
    transition_apply_eq_zero h h' i j hi hi' hj
  rcases le_or_gt 2 k' with h2 | h2
  · obtain ⟨i, hi, hi'⟩ : ∃ i : Fin 2, k ≤ i.val ∧ i.val < d :=
      ⟨⟨k, by omega⟩, le_rfl, lt_of_lt_of_le hlt hk'⟩
    have : D (EuclideanSpace.single i (1 : ℝ)) = D 0 := by
      rw [map_zero]
      ext j
      simpa using h0 i j hi hi' (by omega)
    simpa using congrFun (congrArg (⇑) (hinj this)) i
  · obtain ⟨rfl, rfl⟩ : k' = 1 ∧ k = 0 := by omega
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · have hc : D (EuclideanSpace.single 0 (1 : ℝ)) 0 = 0 := h0 0 0 le_rfl one_pos one_pos
      have h1 : D (EuclideanSpace.single 0 (1 : ℝ)) 1 = 0 := by
        have hx0 : φ.symm ((0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = x := by
          rw [zero_smul, ← h.2.1, φ.left_inv h.1]
        have h1' : DifferentiableAt ℝ φ' x :=
          ((h'.2.2.1 x h'.1).contDiffAt (φ'.open_source.mem_nhds h'.1)).differentiableAt
            (by simp)
        have hd := (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) (h1'.hasFDerivAt.comp_hasDerivAt_of_eq 0
            (hasDerivAt_symm_single h (EuclideanSpace.single 0 (1 : ℝ))) hx0.symm)
        have hev : ∀ᶠ t : ℝ in 𝓝 0,
            φ.symm (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ φ'.source :=
          (hasDerivAt_symm_single h _).continuousAt.preimage_mem_nhds
            (φ'.open_source.mem_nhds (hx0.symm ▸ h'.1))
        refine IsLocalMin.hasDerivAt_eq_zero ?_ hd
        filter_upwards [hev, eventually_symm_single_mem h 0 le_rfl one_pos] with t ht htS
        have hm : φ' (φ.symm (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) ∈
            φ' '' ((S : Set Plane) ∩ φ'.source) := mem_image_of_mem _ ⟨htS, ht⟩
        rw [h'.2.2.2.2] at hm
        have hx1 : φ.symm 0 = x := by rw [← h.2.1, φ.left_inv h.1]
        simp [hx1, h'.2.1, (hm.1 1).1 le_rfl]
      have : D (EuclideanSpace.single 0 (1 : ℝ)) = D 0 := by
        rw [map_zero]
        ext j
        fin_cases j <;> simp [hc, h1]
      simpa using congrFun (congrArg (⇑) (hinj this)) 0
    · have ha : D (EuclideanSpace.single 0 (1 : ℝ)) 0 = 0 := h0 0 0 le_rfl two_pos one_pos
      have hb : D (EuclideanSpace.single 1 (1 : ℝ)) 0 = 0 :=
        h0 1 0 zero_le_one one_lt_two one_pos
      set a := D (EuclideanSpace.single 0 (1 : ℝ)) 1
      set b := D (EuclideanSpace.single 1 (1 : ℝ)) 1
      have : D (b • EuclideanSpace.single 0 (1 : ℝ) - a • EuclideanSpace.single 1 (1 : ℝ)) =
          D 0 := by
        rw [map_zero, map_sub, map_smul, map_smul]
        ext j
        fin_cases j
        · simp [ha, hb]
        · simp [a, b, mul_comm]
      have hz := hinj this
      have hb0 : b = 0 := by simpa using congrFun (congrArg (⇑) hz) 0
      have : D (EuclideanSpace.single 1 (1 : ℝ)) = D 0 := by
        rw [map_zero]
        ext j
        fin_cases j
        · simpa using hb
        · simpa [b] using hb0
      simpa using congrFun (congrArg (⇑) (hinj this)) 1

/-- The strata of different codimension are disjoint. -/
theorem disjoint_stratum (P : PlanePicture) {k k' : ℕ} (h : k ≠ k') :
    Disjoint (stratum P.dim k P.support) (stratum P.dim k' P.support) :=
  Set.disjoint_left.2 fun _ hx hx' => h (stratum_unique P.dim_le hx hx')

/-! ### The point, the interval and the square -/

/-- The unit cube of dimension `d` in the first `d` coordinates of the plane: the origin, the
unit interval, the unit square. -/
def cube (d : ℕ) : Set Plane :=
  {x | ∀ i : Fin 2, if i.val < d then x i ∈ Icc (0 : ℝ) 1 else x i = 0}

/-- A coordinate is extreme at a point of the cube when the cube does not contain a segment
through the point in that direction. -/
def IsExtreme (d : ℕ) (x : Plane) (i : Fin 2) : Prop :=
  d ≤ i.val ∨ x i = 0 ∨ x i = 1

open Classical in
/-- The codimension of a point of the cube. -/
def codim (d : ℕ) (x : Plane) : ℕ :=
  (Finset.univ.filter fun i : Fin 2 => i.val < d ∧ (x i = 0 ∨ x i = 1)).card

theorem codim_eq (d : ℕ) (x : Plane) [Decidable (0 < d ∧ (x 0 = 0 ∨ x 0 = 1))]
    [Decidable (1 < d ∧ (x 1 = 0 ∨ x 1 = 1))] :
    codim d x = (if 0 < d ∧ (x 0 = 0 ∨ x 0 = 1) then 1 else 0) +
      if 1 < d ∧ (x 1 = 0 ∨ x 1 = 1) then 1 else 0 := by
  classical
  rw [codim, Finset.card_filter, Fin.sum_univ_two]
  congr

theorem codim_le {d : ℕ} (hd : d ≤ 2) (x : Plane) : codim d x ≤ d := by
  classical
  refine le_trans (Finset.card_le_card (t := Finset.univ.filter fun i : Fin 2 => i.val < d)
    fun i => by simp +contextual) ?_
  interval_cases d <;> decide

theorem isCompact_cube (d : ℕ) : IsCompact (cube d) := by
  have h : cube d = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
      Set.pi univ fun i : Fin 2 => if i.val < d then Icc (0 : ℝ) 1 else {0} := by
    ext x
    constructor
    · intro hx
      refine ⟨EuclideanSpace.equiv (Fin 2) ℝ x, fun i _ => ?_, by simp⟩
      have := hx i
      dsimp only
      by_cases hi : i.val < d
      · rw [if_pos hi] at this ⊢
        simpa using this
      · rw [if_neg hi] at this ⊢
        simpa using this
    · rintro ⟨y, hy, rfl⟩ i
      have := hy i trivial
      dsimp only at this
      by_cases hi : i.val < d
      · rw [if_pos hi] at this ⊢
        simpa using this
      · rw [if_neg hi] at this ⊢
        simpa using this
  rw [h]
  refine (isCompact_univ_pi fun i => ?_).image (ContinuousLinearEquiv.continuous _)
  split_ifs
  exacts [isCompact_Icc, isCompact_singleton]

/-- The linear isometry that permutes the coordinates by `π` and changes the sign of those with
`s i = true`. -/
def signedPerm (π : Equiv.Perm (Fin 2)) (s : Fin 2 → Bool) : Plane ≃ₗᵢ[ℝ] Plane :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun i =>
      if s i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem signedPerm_apply (π : Equiv.Perm (Fin 2)) (s : Fin 2 → Bool) (y : Plane) (i : Fin 2) :
    signedPerm π s y i = if s i then -y (π.symm i) else y (π.symm i) := by
  simp only [signedPerm, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrRight_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  split_ifs <;> simp

/-- An affine isometry restricted to an open set is a chart as soon as it carries the set to the
model there. -/
theorem isCornerChart_affine {d k : ℕ} {S U : Set Plane} {x : Plane} (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hU : IsOpen U) (hx : x ∈ U) (h : ∀ y ∈ U, y ∈ S ↔
      ∀ i : Fin 2, (d ≤ i.val → A (y - x) i = 0) ∧ (i.val < k → 0 ≤ A (y - x) i)) :
    ∃ φ, IsCornerChart d k S x φ := by
  let e : Plane ≃ₜ Plane := (Homeomorph.addRight (-x)).trans A.toHomeomorph
  have he : ∀ y, e y = A (y - x) := fun y => by simp [e, sub_eq_add_neg]
  have hes : ∀ z, e.symm z = A.symm z + x := fun z => e.injective (by rw [e.apply_symm_apply, he]; simp)
  refine ⟨e.toOpenPartialHomeomorph.restrOpen U hU, ⟨trivial, hx⟩, ?_, ?_, ?_, ?_⟩
  · simp [he]
  · refine ContDiff.contDiffOn ?_
    change ContDiff ℝ ∞ e
    rw [funext he]
    fun_prop
  · refine ContDiff.contDiffOn ?_
    change ContDiff ℝ ∞ e.symm
    rw [funext hes]
    fun_prop
  · ext z
    constructor
    · rintro ⟨y, ⟨hyS, -, hyU⟩, rfl⟩
      refine ⟨?_, trivial, ?_⟩
      · simpa [he] using (h y hyU).1 hyS
      · simpa using hyU
    · rintro ⟨hz, -, hzU⟩
      refine ⟨e.symm z, ⟨(h _ (by simpa using hzU)).2 ?_, trivial, by simpa using hzU⟩, by simp⟩
      rw [hes, add_sub_cancel_right, A.apply_symm_apply]
      exact hz

/-- The cube is a manifold with corners, a point with `k` coordinates at an end having
codimension `k`. -/
theorem mem_stratum_cube {d : ℕ} (hd : d ≤ 2) (x : cube d) :
    x ∈ stratum d (codim d x) (cube d) := by
  classical
  refine ⟨codim_le hd _, ?_⟩
  obtain ⟨x, hx⟩ := x
  let U : Set Plane := {y | ∀ i : Fin 2, i.val < d →
    (x i ≠ 1 → y i < 1) ∧ (x i ≠ 0 → 0 < y i)}
  have hU : IsOpen U := by
    have : U = ⋂ i : Fin 2, {y : Plane | i.val < d →
        (x i ≠ 1 → y i < 1) ∧ (x i ≠ 0 → 0 < y i)} := by ext; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases h1 : i.val < d
    · by_cases h2 : x i = 1 <;> by_cases h3 : x i = 0 <;>
        simp only [h1, h2, h3, ne_eq, not_true_eq_false, not_false_eq_true, false_implies,
          true_implies, true_and, and_true, zero_ne_one, one_ne_zero] <;>
        first
          | exact isOpen_univ
          | exact (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const).and
              (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i))
          | exact isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const
          | exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
    · simp [h1]
  have hxU : x ∈ U := fun i hi => by
    have := hx i
    rw [if_pos hi] at this
    exact ⟨fun h => lt_of_le_of_ne this.2 h, fun h => lt_of_le_of_ne this.1 (Ne.symm h)⟩
  let π : Equiv.Perm (Fin 2) :=
    if (1 < d ∧ ¬(x 0 = 0 ∨ x 0 = 1) ∧ (x 1 = 0 ∨ x 1 = 1)) then Equiv.swap 0 1 else Equiv.refl _
  let s : Fin 2 → Bool := fun i => decide (x (π.symm i) = 1)
  refine isCornerChart_affine (signedPerm π s) hU hxU fun y hy => ?_
  have h0 := hx 0
  have h1 := hx 1
  have hy0 := hy 0
  have hy1 := hy 1
  simp only [cube, mem_ofPred_eq, Fin.forall_fin_two, signedPerm_apply, PiLp.sub_apply, s, π,
    codim_eq, decide_eq_true_eq]
  interval_cases d
  · simp_all
  · by_cases a0 : x 0 = 0 <;> by_cases a1 : x 0 = 1 <;> simp_all [mem_Icc] <;>
      intros <;> (repeat' apply And.intro) <;> linarith
  · by_cases a0 : x 0 = 0 <;> by_cases a1 : x 0 = 1 <;> by_cases b0 : x 1 = 0 <;>
      by_cases b1 : x 1 = 1 <;> simp_all [mem_Icc] <;>
      (try refine ⟨fun h => ?_, fun h => ?_⟩) <;> (repeat' apply And.intro) <;> linarith

/-- The only codimension of a point of the cube. -/
theorem eq_codim {d k : ℕ} (hd : d ≤ 2) {x : cube d} (h : x ∈ stratum d k (cube d)) :
    k = codim d x :=
  stratum_unique hd h (mem_stratum_cube hd x)

open Classical in
/-- The arrows of time on the cube: the vertical unit vector where the first or the second
coordinate is extreme, followed by the horizontal one where the first is. -/
def cubeArrows (d : ℕ) (x : cube d) : List Plane :=
  if IsExtreme d x 0 then [EuclideanSpace.single 1 1, EuclideanSpace.single 0 1]
  else if IsExtreme d x 1 then [EuclideanSpace.single 1 1] else []

/-- The same extreme coordinates give the same arrows. -/
theorem cubeArrows_congr {d : ℕ} {x y : cube d} (h : ∀ i, IsExtreme d x i ↔ IsExtreme d y i) :
    cubeArrows d x = cubeArrows d y := by
  simp only [cubeArrows]
  split_ifs <;> simp_all

/-- The side points: those on the two vertical sides of the square that are not corners. -/
def IsSide (d : ℕ) (x : cube d) : Prop :=
  d = 2 ∧ ((x : Plane) 0 = 0 ∨ (x : Plane) 0 = 1) ∧ ¬((x : Plane) 1 = 0 ∨ (x : Plane) 1 = 1)

theorem length_cubeArrows {d : ℕ} (hd : d ≤ 2) (x : cube d) (hx : ¬ IsSide d x) :
    (cubeArrows d x).length = 2 - (d - codim d x) := by
  classical
  simp only [cubeArrows, codim_eq, IsExtreme]
  interval_cases d
  · simp
  · by_cases a : (x : Plane) 0 = 0 ∨ (x : Plane) 0 = 1 <;> simp [a]
  · by_cases a : (x : Plane) 0 = 0 ∨ (x : Plane) 0 = 1 <;>
      by_cases b : (x : Plane) 1 = 0 ∨ (x : Plane) 1 = 1 <;> simp_all [IsSide]

theorem mem_cubeArrows {d : ℕ} {x : cube d} {w : Plane} (hw : w ∈ cubeArrows d x) :
    ∃ i, w = EuclideanSpace.single i 1 := by
  unfold cubeArrows at hw
  split_ifs at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  · rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩
  · exact ⟨_, hw⟩

/-- The last arrows at a point are those of extreme coordinates. -/
theorem mem_drop_cubeArrows {d : ℕ} (hd : d ≤ 2) {x : cube d} {w : Plane}
    (hw : w ∈ (cubeArrows d x).drop ((cubeArrows d x).length - (2 - (d - codim d x)))) :
    ∃ i, IsExtreme d x i ∧ w = EuclideanSpace.single i 1 := by
  classical
  by_cases h0 : IsExtreme d x 0
  · by_cases h1 : IsExtreme d x 1
    · have hw' := List.mem_of_mem_drop hw
      simp only [cubeArrows, if_pos h0, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      exacts [⟨1, h1, rfl⟩, ⟨0, h0, rfl⟩]
    · simp only [IsExtreme, not_or, Fin.isValue, Fin.val_one] at h1
      obtain rfl : d = 2 := by omega
      have hc : codim 2 x = 1 := by
        have a : (x : Plane) 0 = 0 ∨ (x : Plane) 0 = 1 := by simpa [IsExtreme] using h0
        simp [codim_eq, h1, a]
      rw [cubeArrows, if_pos h0, hc] at hw
      simp at hw
      exact ⟨0, h0, hw⟩
  · have hw' := List.mem_of_mem_drop hw
    unfold cubeArrows at hw'
    rw [if_neg h0] at hw'
    split_ifs at hw' with h1
    · exact ⟨1, h1, by simpa using hw'⟩
    · simp at hw'

theorem linearIndependent_cubeArrows (d : ℕ) (x : cube d) :
    LinearIndependent ℝ fun i : Fin (cubeArrows d x).length => (cubeArrows d x).get i := by
  have key : ∀ (l : List Plane) (f : Fin l.length → Fin 2), Function.Injective f →
      (∀ i, l.get i = EuclideanSpace.single (f i) 1) →
      LinearIndependent ℝ fun i : Fin l.length => l.get i := fun l f hf h => by
    rw [funext h]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).linearIndependent.comp f hf
  have hl : cubeArrows d x = [EuclideanSpace.single 1 1, EuclideanSpace.single 0 1] ∨
      cubeArrows d x = [EuclideanSpace.single 1 1] ∨ cubeArrows d x = [] := by
    unfold cubeArrows
    split_ifs <;> simp
  generalize cubeArrows d x = l at hl
  rcases hl with rfl | rfl | rfl
  · exact key _ ![1, 0] (by decide) fun i => by fin_cases i <;> rfl
  · exact key _ ![1] (by decide) fun i => by fin_cases i; rfl
  · exact key _ ![] (by decide) fun i => i.elim0

theorem inner_cubeArrows {d : ℕ} (hd : d ≤ 2) (k : ℕ) (hk : k ≤ d) (x : cube d)
    (φ : OpenPartialHomeomorph Plane Plane) (h : IsCornerChart d k (cube d) x φ) (w : Plane)
    (hw : w ∈ (cubeArrows d x).drop ((cubeArrows d x).length - (2 - (d - k)))) (i : Fin 2)
    (hki : k ≤ i.val) (hid : i.val < d) :
    ⟪w, fderiv ℝ φ.symm 0 (EuclideanSpace.single i 1)⟫_ℝ = 0 := by
  rw [eq_codim hd (show x ∈ stratum d k (cube d) from ⟨hk, φ, h⟩)] at hw
  obtain ⟨j, hj, rfl⟩ := mem_drop_cubeArrows hd hw
  rw [EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  refine apply_fderiv_symm_eq_zero h (EuclideanSpace.proj j) ?_ i hki hid
  have hx := x.2 j
  rcases hj with hj | hj | hj
  · refine Or.inl fun y hy => ?_
    have := hy j
    rw [if_neg (not_lt.2 hj)] at this hx
    simp [this, hx]
  · refine Or.inl fun y hy => ?_
    have := hy j
    split_ifs at this with hd
    · simpa [hj] using this.1
    · simp [hj, this]
  · refine Or.inr fun y hy => ?_
    have := hy j
    split_ifs at this with hd
    · simpa [hj] using this.2
    · simp [hj, this]

/-- Wherever some coordinate is extreme, the first arrow is the vertical one. -/
theorem getD_cubeArrows {d : ℕ} (x : cube d) (h : IsExtreme d x 0 ∨ IsExtreme d x 1) :
    (cubeArrows d x).getD 0 0 = EuclideanSpace.single 1 1 := by
  unfold cubeArrows
  split_ifs with h0 h1
  exacts [rfl, rfl, (h.elim h0 h1).elim]

theorem isExtreme_of_arrows {d : ℕ} (hd : d ≤ 2) {k : ℕ} {x : cube d}
    (hx : x ∈ stratum d k (cube d)) (hk : 0 < 2 - (d - k)) :
    IsExtreme d x 0 ∨ IsExtreme d x 1 := by
  classical
  by_contra h
  simp only [IsExtreme, not_or, Fin.isValue, Fin.val_one, Fin.val_zero, not_le] at h
  have := eq_codim hd hx
  rw [codim_eq] at this
  simp [h] at this
  omega

theorem compatible_cubeArrows {d : ℕ} (hd : d ≤ 2) (s : Set (cube d)) (k : ℕ) (x : cube d)
    (hx : x ∈ stratum d (k + 1) (cube d)) (j : ℕ) (hj : j < 2 - (d - k)) :
    ContinuousWithinAt (fun y => (cubeArrows d y).getD j 0) (stratum d k (cube d) \ s) x := by
  obtain rfl : j = 0 := by have := hx.1; omega
  refine continuousWithinAt_const.congr (fun y hy => getD_cubeArrows y ?_) (getD_cubeArrows x ?_)
  · exact isExtreme_of_arrows hd hy.1 hj
  · exact isExtreme_of_arrows hd hx (by omega)

open Classical in
theorem continuousOn_cubeArrows {d : ℕ} (hd : d ≤ 2) (k j : ℕ) :
    ContinuousOn (fun x => (cubeArrows d x).getD j 0) (stratum d k (cube d)) := by
  intro x hx
  refine (continuousWithinAt_const (b := (cubeArrows d x).getD j 0)).congr_of_eventuallyEq ?_ rfl
  have hev : ∀ᶠ y : cube d in 𝓝 x, ∀ i, IsExtreme d y i → IsExtreme d x i := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : IsExtreme d x i
    · exact .of_forall fun _ _ => hi
    · simp only [IsExtreme, not_or] at hi
      have hc : Continuous fun y : cube d => (y : Plane) i :=
        (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
      filter_upwards [hc.continuousAt.eventually_ne hi.2.1, hc.continuousAt.eventually_ne hi.2.2]
        with y h0 h1 hy
      rcases hy with hy | hy | hy
      exacts [absurd hy hi.1, absurd hy h0, absurd hy h1]
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy hyk
  have hc : codim d y = codim d x := (eq_codim hd hyk).symm.trans (eq_codim hd hx)
  have hf : (Finset.univ.filter fun i : Fin 2 => i.val < d ∧ ((y : Plane) i = 0 ∨ (y : Plane) i = 1)) =
      Finset.univ.filter fun i : Fin 2 => i.val < d ∧ ((x : Plane) i = 0 ∨ (x : Plane) i = 1) := by
    refine Finset.eq_of_subset_of_card_le (fun i => ?_) hc.ge
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hi, h⟩
    exact ⟨hi, (hy i (Or.inr h)).resolve_left (not_le.2 hi)⟩
  congr 1
  refine cubeArrows_congr fun i => ⟨hy i, fun h => ?_⟩
  rcases le_or_gt d i.val with hi | hi
  · exact Or.inl hi
  · have := (Finset.ext_iff.1 hf i).2 (by simp [hi, h.resolve_left (not_le.2 hi)])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Or.inr this.2

theorem corner_cube {d : ℕ} (hd : d ≤ 2) {c : cube d} (hc : c ∈ stratum d 2 (cube d)) :
    d = 2 ∧ ∀ i, (c : Plane) i = 0 ∨ (c : Plane) i = 1 := by
  classical
  have h2 : d = 2 := le_antisymm hd hc.1
  subst h2
  have := eq_codim le_rfl hc
  rw [codim_eq] at this
  refine ⟨rfl, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> by_contra h <;> simp [h] at this <;>
    split_ifs at this <;> omega

/-- The point of the square on the vertical line through `c` at distance `t` from the height of
`c`, for `c` on the bottom or top side. -/
def sidePoint (c : cube 2) (t : I) : cube 2 :=
  ⟨WithLp.toLp 2 ![(c : Plane) 0, if (c : Plane) 1 = 0 then (t : ℝ) else 1 - t], fun i => by
    fin_cases i
    · simpa using c.2 0
    · rcases t.2 with ⟨h, h'⟩
      by_cases h1 : (c : Plane) 1 = 0 <;> simp [h1, h, h']⟩

theorem sidePoint_fst (c : cube 2) (t : I) : (sidePoint c t : Plane) 0 = (c : Plane) 0 := by
  simp [sidePoint]

theorem sidePoint_snd (c : cube 2) (t : I) :
    (sidePoint c t : Plane) 1 = if (c : Plane) 1 = 0 then (t : ℝ) else 1 - t := by
  simp [sidePoint]

theorem sidePoint_mem (c : cube 2) (hc : c ∈ stratum 2 2 (cube 2)) (t : I) :
    sidePoint c t ∈ stratum 2 1 (cube 2) ∪ stratum 2 2 (cube 2) := by
  classical
  have h0 := (corner_cube le_rfl hc).2 0
  have hp := mem_stratum_cube le_rfl (sidePoint c t)
  have : codim 2 (sidePoint c t) = 1 ∨ codim 2 (sidePoint c t) = 2 := by
    rw [codim_eq, sidePoint_fst]
    split_ifs <;> simp_all
  rcases this with e | e <;> rw [e] at hp
  exacts [Or.inl hp, Or.inr hp]

theorem sidePoint_one_mem (c : cube 2) (hc : c ∈ stratum 2 2 (cube 2)) :
    sidePoint c 1 ∈ stratum 2 2 (cube 2) := by
  classical
  obtain ⟨-, h⟩ := corner_cube le_rfl hc
  have hp := mem_stratum_cube le_rfl (sidePoint c 1)
  have : codim 2 (sidePoint c 1) = 2 := by
    rw [codim_eq, sidePoint_fst, sidePoint_snd]
    rcases h 0 with a | a <;> rcases h 1 with b | b <;> simp [a, b]
  rw [this] at hp
  exact hp

theorem cube_ext {d : ℕ} {x y : cube d} (h0 : (x : Plane) 0 = (y : Plane) 0)
    (h1 : (x : Plane) 1 = (y : Plane) 1) : x = y :=
  Subtype.ext (by ext i; fin_cases i <;> assumption)

theorem sidePoint_injective {c c' : cube 2} (hc : c ∈ stratum 2 2 (cube 2))
    (hc' : c' ∈ stratum 2 2 (cube 2)) {t t' : I} (e : sidePoint c t = sidePoint c' t') :
    c' = c ∧ t' = t ∨ c' = sidePoint c 1 ∧ t' = σ t := by
  have e0 := congrArg (fun p : cube 2 => (p : Plane) 0) e
  have e1 := congrArg (fun p : cube 2 => (p : Plane) 1) e
  simp only [sidePoint_fst, sidePoint_snd] at e0 e1
  rcases (corner_cube le_rfl hc).2 1 with h | h <;>
    rcases (corner_cube le_rfl hc').2 1 with h' | h' <;> simp [h, h'] at e1
  · exact Or.inl ⟨cube_ext e0.symm (by rw [h, h']), Subtype.ext e1.symm⟩
  · exact Or.inr ⟨cube_ext (by simp [sidePoint_fst, e0]) (by simp [sidePoint_snd, h, h']),
      Subtype.ext (by simp [e1])⟩
  · exact Or.inr ⟨cube_ext (by simp [sidePoint_fst, e0]) (by simp [sidePoint_snd, h, h']),
      Subtype.ext (by simp [e1])⟩
  · exact Or.inl ⟨cube_ext e0.symm (by rw [h, h']), Subtype.ext e1.symm⟩

/-- The path along the vertical side through `c`, run through by `r`. -/
def sidePath (c : cube 2) (r : C(I, I)) : C(I, cube 2) :=
  ⟨fun t => sidePoint c (r t), by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact continuous_const
    · by_cases h1 : (c : Plane) 1 = 0 <;> simp [h1] <;> fun_prop⟩

theorem sidePath_apply (c : cube 2) (r : C(I, I)) (t : I) :
    sidePath c r t = sidePoint c (r t) :=
  rfl

/-- The intervals of constancy of the square: its two vertical sides, run through by `r`. -/
def squareConstancy (r : C(I, I)) (h0 : r 0 = 0) (hs : ∀ t, r (σ t) = σ (r t))
    (hr : Function.Injective r) :
    ConstancyData (stratum 2 2 (cube 2)) (stratum 2 1 (cube 2)) (cubeArrows 2) where
  swap c := ⟨sidePoint c 1, sidePoint_one_mem _ c.2⟩
  swap_swap c := by
    refine Subtype.ext (cube_ext ?_ ?_)
    · simp [sidePoint_fst]
    · rcases (corner_cube le_rfl c.2).2 1 with h | h <;> simp [sidePoint_snd, h]
  swap_ne c e := by
    have := congrArg (fun p : stratum 2 2 (cube 2) => (p.1 : Plane) 1) e
    rcases (corner_cube le_rfl c.2).2 1 with h | h <;> simp [sidePoint_snd, h] at this
  path c := sidePath c r
  path_zero c := by
    refine cube_ext ?_ ?_
    · simp [sidePath_apply, sidePoint_fst]
    · rcases (corner_cube le_rfl c.2).2 1 with h | h <;> simp [sidePath_apply, sidePoint_snd, h0, h]
  path_swap c t := by
    refine cube_ext ?_ ?_
    · simp [sidePath_apply, sidePoint_fst]
    · rcases (corner_cube le_rfl c.2).2 1 with h | h <;> simp [sidePath_apply, sidePoint_snd, hs, h]
  path_mem c t := sidePoint_mem _ c.2 (r t)
  path_injective c c' t t' e := by
    rcases sidePoint_injective c.2 c'.2 e with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨Subtype.ext h, hr h'⟩
    · exact Or.inr ⟨Subtype.ext h, hr (h'.trans (hs t).symm)⟩
  arrows_path c t := by
    classical
    have h := (corner_cube le_rfl c.2).2 0
    simp [cubeArrows, IsExtreme, sidePath_apply, sidePoint_fst, h]

theorem no_corners {d : ℕ} (hd : d < 2) {S : Set Plane} (c : stratum d 2 S) : False :=
  absurd c.2.1 (not_le.2 hd)

/-- A picture without corners has only the empty constancy data. -/
def noCornersConstancy {d : ℕ} (hd : d < 2) {S : Set Plane} (arrows : S → List Plane) :
    ConstancyData (stratum d 2 S) (stratum d 1 S) arrows where
  swap c := (no_corners hd c).elim
  swap_swap c := (no_corners hd c).elim
  swap_ne c := (no_corners hd c).elim
  path c := (no_corners hd c).elim
  path_zero c := (no_corners hd c).elim
  path_swap c := (no_corners hd c).elim
  path_mem c := (no_corners hd c).elim
  path_injective c := (no_corners hd c).elim
  arrows_path c := (no_corners hd c).elim

/-- The standard framing. -/
def stdFrame : Fin 2 → Plane := fun i => EuclideanSpace.single i 1

theorem orthonormal_stdFrame : Orthonormal ℝ stdFrame := EuclideanSpace.orthonormal_single

/-- A path that fixes `0` and commutes with `σ` runs through the whole interval. -/
theorem surjective_of_symm (r : C(I, I)) (h0 : r 0 = 0) (hs : ∀ t, r (σ t) = σ (r t)) :
    Function.Surjective r := fun u => by
  have h1 : r 1 = 1 := by
    have := hs 0
    rw [h0] at this
    simpa using this
  have hf : Continuous fun t : I => (r t : ℝ) := continuous_subtype_val.comp r.continuous
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one) hf.continuousOn
    (show (u : ℝ) ∈ Icc ((r 0 : I) : ℝ) ((r 1 : I) : ℝ) by simpa [h0, h1] using u.2)
  exact ⟨t, Subtype.ext ht⟩

/-- Every side point of the square is on an interval of constancy. -/
theorem side_mem_range (r : C(I, I)) (h0 : r 0 = 0) (hs : ∀ t, r (σ t) = σ (r t))
    (hr : Function.Injective r) (x : cube 2) (hx : IsSide 2 x) :
    x ∈ ⋃ c, Set.range ((squareConstancy r h0 hs hr).path c) := by
  classical
  have hb : (WithLp.toLp 2 ![(x : Plane) 0, 0] : Plane) ∈ cube 2 := fun i => by
    have := x.2 0
    fin_cases i <;> simp_all
  have hp := mem_stratum_cube le_rfl (⟨_, hb⟩ : cube 2)
  have hc : codim 2 (WithLp.toLp 2 ![(x : Plane) 0, 0] : Plane) = 2 := by simp [codim_eq, hx.2.1]
  rw [hc] at hp
  have h1 : (x : Plane) 1 ∈ I := by simpa using x.2 1
  obtain ⟨t, ht⟩ := surjective_of_symm r h0 hs ⟨_, h1⟩
  refine mem_iUnion.2 ⟨⟨⟨_, hb⟩, hp⟩, t, cube_ext ?_ ?_⟩
  · simp [squareConstancy, sidePath_apply, sidePoint_fst]
  · simp [squareConstancy, sidePath_apply, sidePoint_snd, ht]

/-- The cube of dimension `d` with the standard framing, the positive unit vectors as arrows of
time, and given constancy data through all side points. -/
def cubePicture (d : ℕ) (hd : d ≤ 2)
    (C : ConstancyData (stratum d 2 (cube d)) (stratum d 1 (cube d)) (cubeArrows d))
    (hC : ∀ x : cube d, IsSide d x → x ∈ ⋃ c, Set.range (C.path c)) : PlanePicture where
  dim := d
  dim_le := hd
  support := cube d
  isCompact_support := isCompact_cube d
  exists_chart x := ⟨_, mem_stratum_cube hd x⟩
  arrows := cubeArrows d
  norm_arrows x w hw := by
    obtain ⟨i, rfl⟩ := mem_cubeArrows hw
    simp
  linearIndependent_arrows := linearIndependent_cubeArrows d
  constancy := C
  length_arrows k x hx hk := by
    classical
    refine eq_codim hd hx ▸ length_cubeArrows hd x fun hside => ?_
    rcases hk with rfl | hk
    · exact hside.2.2 ((corner_cube hd hx).2 1)
    · exact hk (hC x hside)
  inner_arrows := inner_cubeArrows hd
  continuousOn_arrows := continuousOn_cubeArrows hd
  compatible_arrows := compatible_cubeArrows hd _
  frame := ContinuousMap.const _ stdFrame
  orthonormal_frame _ := orthonormal_stdFrame

/-- Example: the standard interval, a 1-morphism. -/
def interval : PlanePicture :=
  cubePicture 1 one_le_two (noCornersConstancy one_lt_two _) fun _ h => absurd h.1 (by norm_num)

/-- Example: the standard square, a 2-morphism with two intervals of constancy. -/
def square : PlanePicture :=
  cubePicture 2 le_rfl
    (squareConstancy (ContinuousMap.id I) rfl (fun _ => rfl) Function.injective_id)
    (side_mem_range _ _ _ _)

/-- The origin as a point of the cube. -/
def origin (d : ℕ) : cube d := ⟨0, fun i => by split_ifs <;> simp⟩

/-- Value: the ends of the interval and the corners of the square have as arrows of time the
vertical unit vector, that of the adjacent stratum, and then the horizontal one. -/
theorem arrows_origin :
    interval.arrows (origin 1) = [EuclideanSpace.single 1 1, EuclideanSpace.single 0 1] ∧
      square.arrows (origin 2) = [EuclideanSpace.single 1 1, EuclideanSpace.single 0 1] := by
  classical
  constructor <;> simp [interval, square, cubePicture, cubeArrows, IsExtreme, origin]

/-- Value: the middle of the interval is interior and has the vertical arrow. -/
theorem interval_middle :
    ∃ x : cube 1, x ∈ stratum 1 0 (cube 1) ∧
      interval.arrows x = [EuclideanSpace.single 1 1] := by
  classical
  have hx : (EuclideanSpace.single 0 (1/2 : ℝ) : Plane) ∈ cube 1 := fun i => by
    fin_cases i <;> simp <;> norm_num
  have hp := mem_stratum_cube one_le_two ⟨_, hx⟩
  have h0 : codim 1 (EuclideanSpace.single 0 (1/2 : ℝ) : Plane) = 0 := by simp [codim_eq]
  rw [h0] at hp
  exact ⟨⟨_, hx⟩, hp, by simp [interval, cubePicture, cubeArrows, IsExtreme]⟩

/-- The origin is a corner of the square. -/
theorem origin_mem_corners : origin 2 ∈ stratum 2 2 (cube 2) := by
  classical
  have hp := mem_stratum_cube le_rfl (origin 2)
  have h : codim 2 (origin 2) = 2 := by simp [codim_eq, origin]
  rw [h] at hp
  exact hp

/-- Value: the interval of constancy from the origin ends at `(0, 1)`. -/
theorem square_constancy :
    (square.constancy.swap ⟨origin 2, origin_mem_corners⟩).1.1 =
      EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;>
    simp [square, cubePicture, squareConstancy, origin, sidePoint_fst, sidePoint_snd]

/-- Value: the middle of the left side of the square carries both arrows of its corners. -/
theorem square_side :
    square.arrows (sidePoint (origin 2) ⟨1 / 2, by constructor <;> norm_num⟩) =
      [EuclideanSpace.single 1 1, EuclideanSpace.single 0 1] := by
  classical
  simp [square, cubePicture, cubeArrows, IsExtreme, sidePoint_fst, origin]

/-! ### Properties of all pictures -/

/-- A picture of dimension zero has only isolated points. -/
theorem isolated_of_dim_eq_zero (P : PlanePicture) (hP : P.dim = 0) (x : P.support) :
    ∃ U : Set Plane, IsOpen U ∧ P.support ∩ U = {(x : Plane)} := by
  obtain ⟨k, hk, φ, hx, hx0, -, -, hS⟩ := P.exists_chart x
  refine ⟨φ.source, φ.open_source, Subset.antisymm (fun y hy => ?_) ?_⟩
  · have := mem_image_of_mem φ hy
    rw [hS] at this
    have h0 : φ y = φ x := by
      rw [hx0]
      ext i
      exact (this.1 i).1 (by omega)
    exact φ.injOn hy.2 hx h0
  · rintro _ rfl
    exact ⟨x.2, hx⟩

/-- Non-example: no picture of dimension zero has the unit interval as its support. -/
theorem support_ne_interval (P : PlanePicture) (hP : P.dim = 0) : P.support ≠ cube 1 := by
  intro h
  obtain ⟨U, hU, hUx⟩ := isolated_of_dim_eq_zero P hP ⟨0, h ▸ (origin 1).2⟩
  have h0 : (0 : Plane) ∈ U := (hUx.ge rfl).2
  have hc : Continuous fun t : ℝ => EuclideanSpace.single (0 : Fin 2) t := by
    have : (fun t : ℝ => EuclideanSpace.single (0 : Fin 2) t) =
        fun t => t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      funext t
      ext i
      fin_cases i <;> simp
    rw [this]
    fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0, EuclideanSpace.single (0 : Fin 2) t ∈ U :=
    hc.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by convert h0; ext i; fin_cases i <;> simp))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set t := min (ε / 2) 1
  have ht : 0 < t := by positivity
  have hmem : EuclideanSpace.single (0 : Fin 2) t ∈ P.support ∩ U := by
    refine ⟨h ▸ fun i => ?_, hball ?_⟩
    · fin_cases i <;> simp [ht.le, t]
    · rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  rw [hUx] at hmem
  exact ht.ne' (by simpa using congrFun (congrArg (⇑) (mem_singleton_iff.1 hmem)) 0)

/-- A point of a picture has at most two arrows of time, and exactly two at a corner and at
the points of dimension zero. -/
theorem length_arrows_le_two (P : PlanePicture) (x : P.support) :
    (P.arrows x).length ≤ 2 ∧
      (x ∈ stratum P.dim 2 P.support ∨ P.dim = 0 → (P.arrows x).length = 2) := by
  refine ⟨by simpa using (P.linearIndependent_arrows x).fintype_card_le_finrank, ?_⟩
  rintro (h | h)
  · have := P.length_arrows 2 x h (Or.inl rfl)
    have := h.1
    have := P.dim_le
    omega
  · obtain ⟨k, hk⟩ := P.exists_chart x
    rw [P.length_arrows k x hk (Or.inr fun hx => ?_), h, Nat.zero_sub, Nat.sub_zero]
    obtain ⟨c, -⟩ := mem_iUnion.1 hx
    have := c.2.1
    omega

/-- A single point is a manifold of dimension zero, and the point has codimension zero in it. -/
theorem mem_stratum_singleton :
    ∀ p : Plane, (⟨p, rfl⟩ : ({p} : Set Plane)) ∈ stratum 0 0 ({p} : Set Plane) := fun p =>
  ⟨le_rfl, isCornerChart_affine (LinearIsometryEquiv.refl ℝ Plane) isOpen_univ trivial fun y _ => by
    rw [mem_singleton_iff]
    constructor
    · rintro rfl i
      simp
    · intro h
      ext i
      simpa [sub_eq_zero] using (h i).1 (Nat.zero_le _)⟩

/-- No point has a codimension greater than the dimension. -/
theorem stratum_eq_empty_of_lt :
    ∀ (d k : ℕ) (S : Set Plane), d < k → stratum d k S = ∅ := fun _ _ _ h =>
  eq_empty_of_forall_notMem fun _ hx => absurd hx.1 (not_le.2 h)

/-- Pictures in the plane are pictures of objects, 1-morphisms or 2-morphisms. -/
theorem dim_cases : ∀ P : PlanePicture, P.dim = 0 ∨ P.dim = 1 ∨ P.dim = 2 := fun P => by
  have := P.dim_le
  omega

/-- A picture of an object has finitely many points. -/
theorem finite_of_dim_eq_zero :
    ∀ P : PlanePicture, P.dim = 0 → P.support.Finite := fun P hP => by
  refine P.isCompact_support.finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨U, hU, hUx⟩ := isolated_of_dim_eq_zero P hP x
  refine ⟨U, hU, ?_⟩
  ext y
  constructor
  · intro hy
    have : (y : Plane) ∈ P.support ∩ U := ⟨y.2, hy⟩
    rw [hUx] at this
    exact Subtype.ext this
  · rintro rfl
    exact (hUx.ge rfl).2

/-- The two vectors of the framing are unit vectors at right angles. -/
theorem frame_values (P : PlanePicture) (x : P.support) :
    ‖P.frame x 0‖ = 1 ∧ ‖P.frame x 1‖ = 1 ∧ ⟪P.frame x 0, P.frame x 1⟫_ℝ = 0 :=
  ⟨(P.orthonormal_frame x).1 0, (P.orthonormal_frame x).1 1,
    (P.orthonormal_frame x).2 (by decide)⟩

/-- The framing is a pair of rectangular axes: every vector of the plane is the sum of its
orthogonal projections on the two vectors of the framing, so that its squared length is the sum
of the squares of its two coordinates. -/
theorem frame_expansion (P : PlanePicture) (x : P.support) (v : Plane) :
    v = ⟪P.frame x 0, v⟫_ℝ • P.frame x 0 + ⟪P.frame x 1, v⟫_ℝ • P.frame x 1 := by
  have hb := (P.orthonormal_frame x).linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  let b := OrthonormalBasis.mk (P.orthonormal_frame x) (le_of_eq hb.symm)
  have h := (b.sum_repr' v).symm
  simpa [b, Fin.sum_univ_two] using h

/-- An interior arrow of the unit interval is vertical, in every picture on it. -/
theorem arrows_vertical (P : PlanePicture) (hd : P.dim = 1) (hS : P.support = cube 1)
    (x : P.support) (hx : x ∈ stratum P.dim 0 P.support) (w : Plane) (hw : w ∈ P.arrows x) :
    w 0 = 0 := by
  obtain ⟨-, φ, h⟩ := hx
  have hlen : (P.arrows x).length = 2 - (P.dim - 0) := by
    refine P.length_arrows 0 x ⟨Nat.zero_le _, φ, h⟩ (Or.inr fun hc => ?_)
    obtain ⟨c, -⟩ := mem_iUnion.1 hc
    have := c.2.1
    omega
  have h1 := P.inner_arrows 0 (Nat.zero_le _) x φ h w (by simpa [hlen] using hw) 0 le_rfl
    (by simp [hd])
  set u := fderiv ℝ φ.symm 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) with hu
  have hu1 : u 1 = 0 := by
    refine apply_fderiv_symm_eq_zero h (EuclideanSpace.proj (1 : Fin 2)) (Or.inl fun y hy => ?_) 0
      le_rfl (by simp [hd])
    have h2 : ∀ z ∈ P.support, (z : Plane) 1 = 0 := fun z hz => by
      have := (hS ▸ hz : z ∈ cube 1) 1
      simpa using this
    simp [h2 y hy, h2 x x.2]
  have hu0 : u 0 ≠ 0 := fun e => by
    have : u = 0 := by ext i; fin_cases i <;> simp [e, hu1]
    have := congrArg (fderiv ℝ φ x) this
    rw [hu, fderiv_fderiv_symm h, map_zero] at this
    simpa using congrFun (congrArg (⇑) this) 0
  rw [PiLp.inner_apply, Fin.sum_univ_two, hu1] at h1
  simpa [hu0] using h1

/-- In every picture on the unit interval the first arrow at the end `0` is vertical: it is the
limit of the arrows of the interior. -/
theorem first_arrow_end_vertical : ∀ P : PlanePicture, P.dim = 1 → P.support = cube 1 →
    ∀ x : P.support, (x : Plane) = 0 → (P.arrows x).getD 0 0 0 = 0 := by
  intro P hd hS
  obtain ⟨d, hd2, S, hcpt, hchart, A, h1, h2, C, h4, h5, h6, h7, F, hF⟩ := P
  dsimp only at *
  subst hd hS
  rintro x hx
  classical
  set P : PlanePicture := ⟨1, hd2, cube 1, hcpt, hchart, A, h1, h2, C, h4, h5, h6, h7, F, hF⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, EuclideanSpace.single (0 : Fin 2) t ∈ cube 1 := fun t ht i => by
    fin_cases i <;> simp [ht.1, ht.2]
  set u : ℕ → cube 1 := fun n => ⟨_, hmem (1 / ((n : ℝ) + 2))
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩⟩
  have hu : Tendsto u atTop (𝓝 x) := by
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      squeeze_zero (fun n => by positivity)
        (fun n => one_div_le_one_div_of_le (by positivity) (by linarith))
        tendsto_one_div_add_atTop_nhds_zero_nat
    rw [tendsto_subtype_rng, hx]
    have hcont : Continuous fun t : ℝ => t • (EuclideanSpace.single 0 1 : Plane) := by fun_prop
    have := (hcont.tendsto 0).comp ht
    rw [zero_smul] at this
    convert this using 1
    funext n
    ext i
    fin_cases i <;> simp [u]
  have hu0 : ∀ n, u n ∈ stratum 1 0 (cube 1) \ ⋃ c, Set.range (C.path c) := fun n => by
    refine ⟨?_, fun hc => ?_⟩
    · have hp := mem_stratum_cube one_le_two (u n)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
      have h0 : codim 1 (u n : Plane) = 0 := by
        have h1 : (u n : Plane) 0 = 1 / ((n : ℝ) + 2) := by simp [u]
        simp only [codim_eq, h1, hpos.ne', hlt.ne, or_self, and_false, if_false, zero_add]
        simp
      rwa [h0] at hp
    · obtain ⟨c, -⟩ := mem_iUnion.1 hc
      exact no_corners one_lt_two c
  have hxs : x ∈ stratum 1 1 (cube 1) := by
    have hp := mem_stratum_cube one_le_two x
    have h0 : codim 1 (x : Plane) = 1 := by simp [codim_eq, hx]
    rwa [h0] at hp
  have hlim := (P.compatible_arrows 0 x hxs 0 (by simp [P])).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall hu0⟩)
  have hc0 := ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).tendsto _).comp hlim
  refine (tendsto_nhds_unique hc0 ?_)
  refine tendsto_const_nhds.congr fun n => ?_
  simp only [Function.comp_apply, P]
  cases hA : A (u n) with
  | nil => simp
  | cons a l =>
    exact (arrows_vertical P rfl rfl (u n) (hu0 n).1 a (by simp [P, hA])).symm

/-! ### The identification -/

theorem axisReflection_apply (j i : Fin 2) (x : Plane) :
    axisReflection j x i = if i = j then -x i else x i := by
  rw [axisReflection, LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs <;> simp_all

theorem linearPart_involutive {A : Plane ≃ₗᵢ[ℝ] Plane}
    (hA : A ∈ insert (LinearIsometryEquiv.refl ℝ Plane) (Set.range axisReflection)) (x : Plane) :
    A (A x) = x := by
  rcases hA with rfl | ⟨j, rfl⟩
  · rfl
  · ext i
    simp [axisReflection_apply]
    split_ifs <;> simp

/-- The identification is reflexive. -/
theorem related_refl (P : PlanePicture) : P.Related P := by
  refine ⟨rfl, LinearIsometryEquiv.refl ℝ Plane, mem_insert _ _, 0, by simp, fun x y e => ?_,
    fun c c' e t => ?_⟩
  · obtain rfl : y = x := Subtype.ext (by simpa using e)
    exact ⟨rfl, (List.map_id _).symm⟩
  · obtain rfl : c' = c := Subtype.ext (Subtype.ext (by simpa using e))
    simp

/-- The identification is symmetric. -/
theorem related_symm {P Q : PlanePicture} (h : P.Related Q) : Q.Related P := by
  obtain ⟨hd, A, hA, v, hS, hxy, hc⟩ := h
  have hAA := linearPart_involutive hA
  have key : ∀ a b : Plane, a = A b + v → b = A a + -A v := fun a b e => by
    simp [e, map_add, hAA]
  have key' : ∀ a b : Plane, a = A b + -A v → b = A a + v := fun a b e => by
    simp [e, map_add, hAA]
  refine ⟨hd.symm, A, hA, -A v, ?_, fun y x e => ?_, fun c' c e t => key _ _ (hc c c' (key' _ _ e) t)⟩
  · rw [hS, image_image]
    simp [map_add, hAA]
  · obtain ⟨h1, h2⟩ := hxy x y (key' _ _ e)
    exact ⟨by rw [h1]; funext i; simp [hAA],
      by rw [h2, List.map_map]; exact ((List.map_congr_left fun a _ => hAA a).trans
        (List.map_id _)).symm⟩

/-- A picture of one point at `p`, with framing `F` and arrows of time `G`. -/
def point (p : Plane) (F G : Fin 2 → Plane) (hF : Orthonormal ℝ F) (hG : Orthonormal ℝ G) :
    PlanePicture where
  dim := 0
  dim_le := Nat.zero_le _
  support := {p}
  isCompact_support := isCompact_singleton
  exists_chart x := ⟨0, le_rfl, by
    refine isCornerChart_affine (LinearIsometryEquiv.refl ℝ Plane) isOpen_univ trivial fun y _ => ?_
    rw [show (x : Plane) = p from x.2, mem_singleton_iff]
    constructor
    · rintro rfl i
      simp
    · intro h
      ext i
      simpa [sub_eq_zero] using (h i).1 (Nat.zero_le _)⟩
  arrows _ := [G 0, G 1]
  norm_arrows _ w hw := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact hG.1 _
  linearIndependent_arrows _ := by
    have h2 : (fun i : Fin [G 0, G 1].length => [G 0, G 1].get i) = G := by
      funext i
      fin_cases i <;> rfl
    exact h2.symm ▸ hG.linearIndependent
  inner_arrows _ _ _ _ _ _ _ i _ hi := absurd hi (Nat.not_lt_zero _)
  continuousOn_arrows _ _ := continuousOn_const
  compatible_arrows k x hx := absurd hx.1 (Nat.not_succ_le_zero k)
  frame := ContinuousMap.const _ F
  orthonormal_frame _ := hF
  length_arrows k _ _ _ := by simp
  constancy :=
    { swap := fun c => absurd c.2.1 (by decide)
      swap_swap := fun c => absurd c.2.1 (by decide)
      swap_ne := fun c => absurd c.2.1 (by decide)
      path := fun c => absurd c.2.1 (by decide)
      path_zero := fun c => absurd c.2.1 (by decide)
      path_swap := fun c => absurd c.2.1 (by decide)
      path_mem := fun c => absurd c.2.1 (by decide)
      path_injective := fun c => absurd c.2.1 (by decide)
      arrows_path := fun c => absurd c.2.1 (by decide) }

/-- The rule for two one-point pictures. -/
theorem related_point_iff (p q : Plane) (F G F' G' : Fin 2 → Plane) (hF : Orthonormal ℝ F)
    (hG : Orthonormal ℝ G) (hF' : Orthonormal ℝ F') (hG' : Orthonormal ℝ G') :
    (point p F G hF hG).Related (point q F' G' hF' hG') ↔
      ∃ A ∈ insert (LinearIsometryEquiv.refl ℝ Plane) (Set.range axisReflection),
        F' = A ∘ F ∧ G' 0 = A (G 0) ∧ G' 1 = A (G 1) := by
  constructor
  · rintro ⟨-, A, hA, v, hS, h, -⟩
    obtain ⟨h1, h2⟩ := h ⟨p, rfl⟩ ⟨q, rfl⟩ (by
      have : q ∈ (fun x => A x + v) '' {p} := hS ▸ rfl
      simpa [point] using this)
    exact ⟨A, hA, h1, by simpa [point] using h2⟩
  · rintro ⟨A, hA, h1, h2, h3⟩
    refine ⟨rfl, A, hA, q - A p, by simp [point], fun x y _ => ⟨h1, ?_⟩,
      fun c => absurd c.2.1 (by simp [point])⟩
    simp [point, h2, h3]

/-- Translations identify: the standard points at any two places are the same. -/
theorem related_translate (p q : Plane) :
    (point p stdFrame stdFrame orthonormal_stdFrame orthonormal_stdFrame).Related
      (point q stdFrame stdFrame orthonormal_stdFrame orthonormal_stdFrame) :=
  (related_point_iff ..).2 ⟨_, mem_insert _ _, rfl, rfl, rfl⟩

/-- The framing turned a quarter turn, `(e₂, -e₁)`. -/
def quarterFrame : Fin 2 → Plane := ![EuclideanSpace.single 1 1, -EuclideanSpace.single 0 1]

theorem orthonormal_quarterFrame : Orthonormal ℝ quarterFrame := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [quarterFrame, EuclideanSpace.inner_single_left, inner_neg_left]

/-- A reflection in a horizontal line acts on each vector of the framing and on each arrow: it
takes `(e₂, -e₁)` to `(-e₂, -e₁)` and the arrows `(e₁, e₂)` to `(e₁, -e₂)`. -/
theorem related_reflect :
    (point 0 quarterFrame stdFrame orthonormal_quarterFrame orthonormal_stdFrame).Related
      (point 0 (axisReflection 1 ∘ quarterFrame) (axisReflection 1 ∘ stdFrame)
        (orthonormal_quarterFrame.comp_linearIsometryEquiv _)
        (orthonormal_stdFrame.comp_linearIsometryEquiv _)) ∧
      axisReflection 1 (quarterFrame 0) = -EuclideanSpace.single 1 (1 : ℝ) ∧
      axisReflection 1 (stdFrame 0) = EuclideanSpace.single 0 (1 : ℝ) := by
  refine ⟨(related_point_iff ..).2 ⟨_, Or.inr ⟨1, rfl⟩, rfl, rfl, rfl⟩, ?_, ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [axisReflection_apply, quarterFrame, stdFrame]

/-- A reflection in a vertical line identifies `(e₁, e₂)` with `(-e₁, e₂)`. -/
theorem related_reflect_vertical :
    (point 0 stdFrame stdFrame orthonormal_stdFrame orthonormal_stdFrame).Related
      (point 0 (axisReflection 0 ∘ stdFrame) (axisReflection 0 ∘ stdFrame)
        (orthonormal_stdFrame.comp_linearIsometryEquiv _)
        (orthonormal_stdFrame.comp_linearIsometryEquiv _)) :=
  (related_point_iff ..).2 ⟨_, Or.inr ⟨0, rfl⟩, rfl, rfl, rfl⟩

/-- Non-example: a half turn is not among the identifying maps. -/
theorem not_related_half_turn :
    ¬ (point 0 stdFrame stdFrame orthonormal_stdFrame orthonormal_stdFrame).Related
      (point 0 (LinearIsometryEquiv.neg ℝ ∘ stdFrame) (LinearIsometryEquiv.neg ℝ ∘ stdFrame)
        (orthonormal_stdFrame.comp_linearIsometryEquiv _)
        (orthonormal_stdFrame.comp_linearIsometryEquiv _)) := by
  rw [related_point_iff]
  rintro ⟨A, rfl | ⟨j, rfl⟩, h, -, -⟩
  · exact absurd (congrFun (congrArg (⇑) (congrFun h 0)) 0) (by simp [stdFrame]; norm_num)
  · have h0 := congrFun (congrArg (⇑) (congrFun h 0)) 0
    have h1 := congrFun (congrArg (⇑) (congrFun h 1)) 1
    fin_cases j <;> simp [stdFrame, axisReflection_apply] at h0 h1 <;>
      norm_num at *

/-- The equivalence generated by the one-step identification does contain the half turn: it is a
reflection in a horizontal line followed by one in a vertical line, through an intermediate
picture. So being the same object, which is the generated equivalence, is strictly wider than
being carried to one another by a single map. -/
theorem eqvGen_related_half_turn :
    Relation.EqvGen PlanePicture.Related
      (point 0 stdFrame stdFrame orthonormal_stdFrame orthonormal_stdFrame)
      (point 0 (LinearIsometryEquiv.neg ℝ ∘ stdFrame) (LinearIsometryEquiv.neg ℝ ∘ stdFrame)
        (orthonormal_stdFrame.comp_linearIsometryEquiv _)
        (orthonormal_stdFrame.comp_linearIsometryEquiv _)) := by
  have key : ∀ i : Fin 2, axisReflection 0 (axisReflection 1 (stdFrame i)) = -stdFrame i := by
    intro i
    ext j
    fin_cases i <;> fin_cases j <;> simp [axisReflection_apply, stdFrame]
  refine .trans _ (point 0 (axisReflection 1 ∘ stdFrame) (axisReflection 1 ∘ stdFrame)
    (orthonormal_stdFrame.comp_linearIsometryEquiv _)
    (orthonormal_stdFrame.comp_linearIsometryEquiv _)) _ (.rel _ _ ?_) (.rel _ _ ?_)
  · exact (related_point_iff ..).2 ⟨_, Or.inr ⟨1, rfl⟩, rfl, rfl, rfl⟩
  · refine (related_point_iff ..).2 ⟨_, Or.inr ⟨0, rfl⟩, ?_, (key 0).symm, (key 1).symm⟩
    funext i
    exact (key i).symm

/-- Non-example: the framing matters on its own, not only the arrows of time. -/
theorem not_related_frame :
    ¬ (point 0 stdFrame stdFrame orthonormal_stdFrame orthonormal_stdFrame).Related
      (point 0 quarterFrame stdFrame orthonormal_quarterFrame orthonormal_stdFrame) := by
  rw [related_point_iff]
  rintro ⟨A, hA, h, h0, h1⟩
  have e : A (stdFrame 0) = stdFrame 0 := h0.symm
  have := congrFun (congrArg (⇑) ((congrFun h 0).trans e)) 0
  simp [quarterFrame, stdFrame] at this

/-- The smooth step `3 t² - 2 t³`, which runs through the interval at another speed. -/
def smoothStep : C(I, I) :=
  ⟨fun t => ⟨3 * (t : ℝ) ^ 2 - 2 * (t : ℝ) ^ 3, by
      have h := t.2
      constructor <;>
        nlinarith [h.1, h.2, sq_nonneg (t : ℝ), sq_nonneg (1 - (t : ℝ)),
          mul_nonneg h.1 (sub_nonneg.2 h.2)]⟩,
    by fun_prop⟩

theorem smoothStep_symm (t : I) : smoothStep (σ t) = σ (smoothStep t) :=
  Subtype.ext (by simp [smoothStep]; ring)

theorem smoothStep_injective : Function.Injective smoothStep := by
  have hmono : StrictMono smoothStep := fun a b h => by
    have ha := a.2
    have hb := b.2
    have h' : (a : ℝ) < b := h
    change 3 * (a : ℝ) ^ 2 - 2 * (a : ℝ) ^ 3 < 3 * (b : ℝ) ^ 2 - 2 * (b : ℝ) ^ 3
    nlinarith [mul_pos (sub_pos.2 h') (lt_of_le_of_lt ha.1 h'),
      mul_nonneg (mul_nonneg ha.1 (sub_nonneg.2 ha.2)) (sub_pos.2 h').le,
      mul_nonneg (mul_nonneg hb.1 (sub_nonneg.2 hb.2)) (sub_pos.2 h').le,
      pow_pos (sub_pos.2 h') 3, pow_pos (sub_pos.2 h') 2]
  exact hmono.injective

/-- The list of a vertical reflection's images has the images as entries. -/
theorem getD_map_axisReflection (l : List Plane) (j : ℕ) :
    (l.map (axisReflection 0)).getD j 0 = axisReflection 0 (l.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp

/-- The reflection in a vertical line sends the `i`-th unit vector to itself or to its
negative. -/
theorem axisReflection_single (i : Fin 2) :
    axisReflection 0 (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i 1 ∨
      axisReflection 0 (EuclideanSpace.single i (1 : ℝ)) = -EuclideanSpace.single i 1 := by
  fin_cases i
  · refine Or.inr (PiLp.ext fun k => ?_)
    fin_cases k <;> simp [axisReflection_apply]
  · refine Or.inl (PiLp.ext fun k => ?_)
    fin_cases k <;> simp [axisReflection_apply]

/-- Example: the mirror image of the standard square in its vertical axis of symmetry, with the
same support, the horizontal framing vector and the horizontal arrows reversed. -/
def mirrorSquare : PlanePicture where
  dim := 2
  dim_le := le_rfl
  support := cube 2
  isCompact_support := isCompact_cube 2
  exists_chart x := ⟨_, mem_stratum_cube le_rfl x⟩
  arrows x := (cubeArrows 2 x).map (axisReflection 0)
  norm_arrows x w hw := by
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    rw [LinearIsometryEquiv.norm_map]
    exact square.norm_arrows x w' hw'
  linearIndependent_arrows x := by
    have h := ((linearIndependent_cubeArrows 2 x).map'
      (axisReflection 0).toLinearEquiv.toLinearMap (LinearEquiv.ker _)).comp
        (Fin.cast (List.length_map (as := cubeArrows 2 x) (axisReflection 0))) (Fin.cast_injective _)
    convert h using 1 <;> first | rfl | (funext i; simp)
  constancy :=
    { swap := square.constancy.swap
      swap_swap := square.constancy.swap_swap
      swap_ne := square.constancy.swap_ne
      path := square.constancy.path
      path_zero := square.constancy.path_zero
      path_swap := square.constancy.path_swap
      path_mem := square.constancy.path_mem
      path_injective := square.constancy.path_injective
      arrows_path := fun c t => congrArg (List.map _) (square.constancy.arrows_path c t) }
  length_arrows k x hx h := by
    rw [List.length_map]
    exact square.length_arrows k x hx h
  inner_arrows k hk x φ h w hw i hki hid := by
    rw [List.length_map, ← List.map_drop] at hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    have h0 := inner_cubeArrows le_rfl k hk x φ h w' hw' i hki hid
    obtain ⟨j, rfl⟩ := mem_cubeArrows (List.mem_of_mem_drop hw')
    rcases axisReflection_single j with e | e <;> simp only [e, inner_neg_left, h0, neg_zero]
  continuousOn_arrows k j := by
    simp only [getD_map_axisReflection]
    exact (axisReflection 0).continuous.comp_continuousOn (square.continuousOn_arrows k j)
  compatible_arrows k x hx j hj := by
    simp only [getD_map_axisReflection]
    exact (axisReflection 0).continuous.continuousAt.comp_continuousWithinAt
      (square.compatible_arrows k x hx j hj)
  frame := ContinuousMap.const _ (axisReflection 0 ∘ stdFrame)
  orthonormal_frame _ := orthonormal_stdFrame.comp_linearIsometryEquiv _

/-- Example: the square is identified with its mirror image, the identifying map exchanging the
two intervals of constancy and carrying the parameter of each to that of the other. -/
theorem related_square_mirrorSquare : square.Related mirrorSquare := by
  let g : Plane → Plane := fun y => axisReflection 0 y + EuclideanSpace.single 0 1
  have h0 : ∀ y : Plane, g y 0 = 1 - y 0 := fun y => by simp [g, axisReflection_apply]; ring
  have h1 : ∀ y : Plane, g y 1 = y 1 := fun y => by simp [g, axisReflection_apply]
  have hgg : ∀ y : Plane, g (g y) = y := fun y => PiLp.ext fun i => by
    fin_cases i <;> simp [h0, h1]
  have hmem : ∀ y ∈ cube 2, g y ∈ cube 2 := fun y hy i => by
    have a := hy 0
    have b := hy 1
    fin_cases i <;> simp at a b ⊢
    · rw [h0]; constructor <;> linarith [a.1, a.2]
    · rw [h1]; exact b
  refine ⟨rfl, axisReflection 0, Or.inr ⟨0, rfl⟩, EuclideanSpace.single 0 1,
    Subset.antisymm (fun y hy => ⟨g y, hmem y hy, hgg y⟩) ?_, fun x y e => ⟨rfl, ?_⟩,
    fun c c' e t => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hmem y hy
  · change (cubeArrows 2 y).map _ = (cubeArrows 2 x).map _
    refine congrArg (List.map _) (cubeArrows_congr fun i => ?_)
    have e0 : (y : Plane) 0 = 1 - (x : Plane) 0 := by rw [e]; exact h0 _
    have e1 : (y : Plane) 1 = (x : Plane) 1 := by rw [e]; exact h1 _
    fin_cases i <;> simp only [IsExtreme, Fin.zero_eta, Fin.mk_one, e0, e1]
    constructor <;> rintro (h | h | h) <;>
      first | exact Or.inl h | exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith))
  · have e0 : (c'.1 : Plane) 0 = 1 - (c.1 : Plane) 0 := by rw [e]; exact h0 _
    have e1 : (c'.1 : Plane) 1 = (c.1 : Plane) 1 := by rw [e]; exact h1 _
    refine PiLp.ext fun i => ?_
    change (sidePoint c'.1 t : Plane) i = g (sidePoint c.1 t : Plane) i
    fin_cases i
    · exact (sidePoint_fst c'.1 t).trans (e0.trans
        ((congrArg (1 - ·) (sidePoint_fst c.1 t).symm).trans (h0 _).symm))
    · refine (sidePoint_snd c'.1 t).trans ?_
      rw [e1]
      exact (sidePoint_snd c.1 t).symm.trans (h1 _).symm

/-- Non-example: two squares that differ only in their intervals of constancy are not the same
picture, the only identifying map between the supports and framings being the identity. -/
theorem not_related_constancy :
    ¬ square.Related
      (cubePicture 2 le_rfl (squareConstancy smoothStep
        (Subtype.ext (by simp [smoothStep])) smoothStep_symm smoothStep_injective)
        (side_mem_range _ _ _ _)) := by
  rintro ⟨-, A, hA, v, hS, hx, hc⟩
  have hz : ∀ y ∈ cube 2, A y + v ∈ cube 2 := fun y hy =>
    (show cube 2 = _ from hS) ▸ mem_image_of_mem _ hy
  have hid : ∀ y : cube 2, A (stdFrame 0) = stdFrame 0 ∧ A (stdFrame 1) = stdFrame 1 := fun y => by
    obtain ⟨h, -⟩ := hx y ⟨_, hz y y.2⟩ rfl
    exact ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩
  have hA1 : A = LinearIsometryEquiv.refl ℝ Plane := by
    rcases hA with rfl | ⟨j, rfl⟩
    · rfl
    · exfalso
      have h0 := congrFun (congrArg (⇑) (hid (origin 2)).1) 0
      have h1 := congrFun (congrArg (⇑) (hid (origin 2)).2) 1
      fin_cases j <;> simp [stdFrame, axisReflection_apply] at h0 h1 <;>
      norm_num at *
  subst hA1
  have hv : v = 0 := by
    have h1 : (WithLp.toLp 2 ![1, 1] : Plane) ∈ cube 2 := fun i => by fin_cases i <;> simp
    ext i
    have a := hz 0 (origin 2).2 i
    have b := hz _ h1 i
    fin_cases i <;> simp at a b ⊢ <;> linarith [a.1, a.2, b.1, b.2]
  subst hv
  have := hc ⟨origin 2, origin_mem_corners⟩ ⟨origin 2, origin_mem_corners⟩ (by simp [origin])
    ⟨1 / 4, by constructor <;> norm_num⟩
  have := congrFun (congrArg (⇑) this) 1
  change (sidePoint (origin 2) (smoothStep ⟨1 / 4, _⟩) : Plane) 1 =
    (LinearIsometryEquiv.refl ℝ Plane (sidePoint (origin 2) ⟨1 / 4, _⟩ : Plane) + 0) 1 at this
  simp [sidePoint_snd, origin, smoothStep] at this
  norm_num at this

end

end Bordism.PlanePictureSanity
