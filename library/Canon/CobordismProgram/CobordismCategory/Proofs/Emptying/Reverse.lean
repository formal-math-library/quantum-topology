import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Bordant
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Bordisms can be run backwards

When `Y` has a unit vector `τ` orthogonal to the direction `η` of a bordism, the bordism is turned
round by the rotation by `π` in the plane of `η` and `τ`.  The members it then joins are the two
ends with values carried by the rotation, and these are joined to the ends themselves by rotating
slowly along `η`: an invariant member is not moved by rotations inside `Y`, only its values are.

## Main definitions

* `CobordismProgram.Emptying.rotation`, `CobordismProgram.Emptying.rotate`: rotations in a plane
  and their action on the values of members.

## Main results

* `CobordismProgram.Emptying.IsBordant.symm`: bordisms run backwards.
* `CobordismProgram.Emptying.IsBordant.isSliced_left`, `IsBordant.isSliced_right`: the ends of a
  bordism are sliced families.
-/

open Set Filter Canon.Bordism
open CobordismProgram.Submanifolds
open scoped Topology InnerProductSpace ContDiff

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {Y : Submodule ℝ E} {η τ : E} {P : Type} [TopologicalSpace P]
  {v v' : P → Member D}

/-- The rotation by the angle `φ` in the plane of `η` and `τ`. -/
def rotation (η τ : E) (φ : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (innerSL ℝ η).smulRight ((Real.cos φ - 1) • η + Real.sin φ • τ) +
    (innerSL ℝ τ).smulRight ((-Real.sin φ) • η + (Real.cos φ - 1) • τ)

omit [FiniteDimensional ℝ E] in
/-- The formula for a rotation. -/
theorem rotation_apply (φ : ℝ) (x : E) : rotation η τ φ x =
    x + ⟪η, x⟫_ℝ • ((Real.cos φ - 1) • η + Real.sin φ • τ) +
      ⟪τ, x⟫_ℝ • ((-Real.sin φ) • η + (Real.cos φ - 1) • τ) := by
  simp [rotation]

omit [FiniteDimensional ℝ E] in
/-- The rotation by the angle zero moves nothing. -/
theorem rotation_zero : rotation η τ 0 = ContinuousLinearMap.id ℝ E := by
  ext x
  simp [rotation_apply]

omit [FiniteDimensional ℝ E] in
/-- Rotations depend continuously on the angle. -/
theorem continuous_rotation : Continuous (rotation η τ) := by
  refine (continuous_const.add ?_).add ?_ <;>
    exact (ContinuousLinearMap.smulRightL ℝ E E _).continuous.comp (by fun_prop)

omit [FiniteDimensional ℝ E] in
/-- Rotations in `Y` move points along `Y`. -/
theorem rotation_sub_mem (hηY : η ∈ Y) (hτY : τ ∈ Y) (φ : ℝ) (x : E) :
    rotation η τ φ x - x ∈ Y := by
  rw [rotation_apply, add_assoc, add_sub_cancel_left]
  exact Y.add_mem (Y.smul_mem _ (Y.add_mem (Y.smul_mem _ hηY) (Y.smul_mem _ hτY)))
    (Y.smul_mem _ (Y.add_mem (Y.smul_mem _ hηY) (Y.smul_mem _ hτY)))

omit [FiniteDimensional ℝ E] in
/-- The component of a rotated vector along `η`. -/
theorem inner_rotation (hη : ‖η‖ = 1) (hητ : ⟪η, τ⟫_ℝ = 0) (φ : ℝ) (x : E) :
    ⟪η, rotation η τ φ x⟫_ℝ = Real.cos φ * ⟪η, x⟫_ℝ - Real.sin φ * ⟪τ, x⟫_ℝ := by
  have h : ⟪η, η⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hη, one_pow]
  simp only [rotation_apply, inner_add_right, real_inner_smul_right, h, hητ]
  ring

omit [FiniteDimensional ℝ E] in
/-- Rotations are injective. -/
theorem eq_zero_of_rotation_eq_zero (hη : ‖η‖ = 1) (hτ : ‖τ‖ = 1) (hητ : ⟪η, τ⟫_ℝ = 0)
    {φ : ℝ} {x : E} (h : rotation η τ φ x = 0) : x = 0 := by
  have hτη : ⟪τ, η⟫_ℝ = 0 := by rw [real_inner_comm, hητ]
  have hττ : ⟪τ, τ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hτ, one_pow]
  have h₁ := inner_rotation hη hητ φ x
  have h₂ : ⟪τ, rotation η τ φ x⟫_ℝ = Real.sin φ * ⟪η, x⟫_ℝ + Real.cos φ * ⟪τ, x⟫_ℝ := by
    simp only [rotation_apply, inner_add_right, real_inner_smul_right, hττ, hτη]
    ring
  rw [h, inner_zero_right] at h₁ h₂
  have hη₀ : ⟪η, x⟫_ℝ = 0 := by
    linear_combination -(Real.cos φ * h₁) - Real.sin φ * h₂ -
      ⟪η, x⟫_ℝ * Real.sin_sq_add_cos_sq φ
  have hτ₀ : ⟪τ, x⟫_ℝ = 0 := by
    linear_combination Real.sin φ * h₁ - Real.cos φ * h₂ -
      ⟪τ, x⟫_ℝ * Real.sin_sq_add_cos_sq φ
  simpa [rotation_apply, hη₀, hτ₀] using h

/-- Rotations in `Y` commute with the projection to `Y`. -/
theorem starProjection_rotation (hηY : η ∈ Y) (hτY : τ ∈ Y) (φ : ℝ) (x : E) :
    Y.starProjection (rotation η τ φ x) = rotation η τ φ (Y.starProjection x) := by
  have h : ∀ y ∈ Y, ⟪y, Y.starProjection x⟫_ℝ = ⟪y, x⟫_ℝ := fun y hy ↦ by
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 hy]
  simp only [rotation_apply, map_add, map_smul, h η hηY, h τ hτY,
    Submodule.starProjection_eq_self_iff.2 hηY, Submodule.starProjection_eq_self_iff.2 hτY]

/-- The member with its values moved by a linear map. -/
def rotate (R : E →L[ℝ] E) (μ : Member D) : Member D :=
  transfer (carrier μ) id (fun _ ↦ R) fun _ ↦ μ

/-- A member stays invariant when only its values are moved. -/
theorem isInvariant_rotate {μ : Member D} (h : IsInvariant Y μ) (R : E →L[ℝ] E) :
    IsInvariant Y (rotate R μ) := by
  intro y hy e
  have hC : ∀ x, x + y ∈ carrier μ ↔ x ∈ carrier μ := fun x ↦ h.mem_carrier_add hy
  rw [rotate]
  by_cases he : e ∈ carrier μ
  · rw [transfer_of_mem he, transfer_of_mem ((hC e).2 he), tangentSpan_add hC]
    simp only [id, tangentSpan_add hC, h y hy e]
  · rw [transfer, transfer, if_neg he, if_neg fun h' ↦ he ((hC e).1 h')]

/-- A sliced family is one which is locally a translate of a sliced family. -/
theorem IsSliced.of_translates {B : P → Member D} (hB : IsSliced D d Y B)
    (h : ∀ R, ∃ c ∈ Y, ∀ s e, |⟪η, e⟫_ℝ| ≤ R → v s e = B s (e - c)) (hηY : η ∈ Y)
    (hη : ‖η‖ = 1) : IsSliced D d Y v := by
  refine ⟨IsFamily.of_local (fun _ ↦ subset_univ _) fun e₀ _ s₀ ↦ ?_, fun s₀ R ↦ ?_⟩
  · obtain ⟨c, hc, hcv⟩ := h (|⟪η, e₀⟫_ℝ| + 1)
    refine ⟨{q : E × P | |⟪η, q.1⟫_ℝ| < |⟪η, e₀⟫_ℝ| + 1}, _, univ,
      isOpen_lt (continuous_const.inner continuous_fst).abs continuous_const,
      show |⟪η, e₀⟫_ℝ| < |⟪η, e₀⟫_ℝ| + 1 from lt_add_one _,
      (hB.translate hc).isFamily, trivial, fun q hq ↦ hcv q.2 q.1 (le_of_lt hq)⟩
  · obtain ⟨c, hc, hcv⟩ := h R
    obtain ⟨C, hC⟩ := (hB.translate hc).bounded s₀ R
    refine ⟨C, hC.mono fun s hs e he hR ↦ hs e ?_ hR⟩
    have hηe : |⟪η, e⟫_ℝ| ≤ R := by
      refine le_trans ?_ hR
      rw [show ⟪η, e⟫_ℝ = ⟪η, Y.starProjection e⟫_ℝ by
        rw [← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 hηY]]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hη, one_mul]
    show (B s (e - c)).isSome = true
    rw [← hcv s e hηe]
    exact he

namespace IsBordant

/-- The lower end of a bordism is a sliced family. -/
theorem isSliced_left (h : IsBordant D d Y η v v') (hηY : η ∈ Y) (hη : ‖η‖ = 1) :
    IsSliced D d Y v := by
  obtain ⟨hinv, B, a, b, hB, -, hBv⟩ := h
  refine hB.of_translates (fun R ↦ ⟨(R - a) • η, Y.smul_mem _ hηY, fun s e he ↦ ?_⟩) hηY hη
  rw [(hBv s _).1 (by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hη]
    linarith [(abs_le.1 he).2]), sub_eq_add_neg,
    (hinv s).1 _ (Y.neg_mem (Y.smul_mem _ hηY))]

/-- The upper end of a bordism is a sliced family. -/
theorem isSliced_right (h : IsBordant D d Y η v v') (hηY : η ∈ Y) (hη : ‖η‖ = 1) :
    IsSliced D d Y v' := by
  obtain ⟨hinv, B, a, b, hB, -, hBv⟩ := h
  refine hB.of_translates (fun R ↦ ⟨(-R - b) • η, Y.smul_mem _ hηY, fun s e he ↦ ?_⟩) hηY hη
  rw [(hBv s _).2 (by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hη]
    linarith [(abs_le.1 he).1]), sub_eq_add_neg,
    (hinv s).2 _ (Y.neg_mem (Y.smul_mem _ hηY))]

/-- Rotating the values slowly along `η` is a bordism. -/
theorem rotate_path (hv : IsSliced D d Y v) (hinv : ∀ s, IsInvariant Y (v s)) (hηY : η ∈ Y)
    (hτY : τ ∈ Y) (hη : ‖η‖ = 1) (hτ : ‖τ‖ = 1) (hητ : ⟪η, τ⟫_ℝ = 0) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {φ₀ φ₁ : ℝ} (h₀ : ∀ t ≤ 0, φ t = φ₀) (h₁ : ∀ t, 1 ≤ t → φ t = φ₁) :
    IsBordant D d Y η (fun s ↦ rotate (rotation η τ φ₀) (v s))
      fun s ↦ rotate (rotation η τ φ₁) (v s) := by
  let K : E → E →L[ℝ] E := fun e ↦ rotation η τ (φ ⟪η, e⟫_ℝ)
  let B : P → Member D := fun s ↦ transfer (carrier (v s)) id K fun _ ↦ v s
  have hfam : IsFamily D d univ B := by
    refine hv.isFamily.transfer_preimage (g := fun q ↦ q.1) (f := fun s ↦ s) (K := fun q ↦ K q.1)
      (IsSmoothAlongFibres.of_contDiff (g := fun e ↦ e) contDiff_id) continuous_id
      ((continuous_rotation.comp (hφ.comp ((innerSL ℝ η).continuous.comp
        continuous_fst))).continuousOn) (fun q _ ↦ ?_) fun q hq w hw hKw ↦ ?_
    · rw [show fibreDeriv (fun q : E × P ↦ q.1) q = ContinuousLinearMap.id ℝ E from
        (hasFDerivAt_id q.1).fderiv]
      refine eq_top_iff.2 fun x _ ↦ Submodule.mem_sup_left ⟨x, ?_⟩
      rfl
    · rw [show fibreDeriv (fun q : E × P ↦ q.1) q = ContinuousLinearMap.id ℝ E from
        (hasFDerivAt_id q.1).fderiv, ContinuousLinearMap.id_apply] at hw
      refine eq_zero_of_rotation_eq_zero hη hτ hητ (φ := φ ⟪η, q.1⟫_ℝ) ?_
      refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
      refine Submodule.inner_right_of_mem_orthogonal ?_ hKw
      show K q.1 w ∈ _
      rw [← sub_add_cancel (K q.1 w) w]
      exact Submodule.add_mem _ ((hinv q.2).le_tangentSpan hq
        (rotation_sub_mem hηY hτY _ w)) hw
  refine ⟨fun s ↦ ⟨isInvariant_rotate (hinv s) _, isInvariant_rotate (hinv s) _⟩, B, -1, 2,
    hv.of_map hfam continuous_id (g := fun _ e ↦ e)
      (fun s e he ↦ (carrier_transfer (g := id) (μ := fun _ ↦ v s) fun _ h ↦ h).le he)
      (fun _ _ ↦ rfl) fun _ R ↦ ⟨R, Eventually.of_forall fun _ _ he ↦ he⟩,
    fun s y hy e ↦ ?_, fun s e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
  · have hy₀ : ⟪η, y⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy.2
    have hC : ∀ x, x + y ∈ carrier (v s) ↔ x ∈ carrier (v s) := fun x ↦
      (hinv s).mem_carrier_add hy.1
    simp only [B]
    by_cases he : e ∈ carrier (v s)
    · rw [transfer_of_mem he, transfer_of_mem ((hC e).2 he), tangentSpan_add hC]
      simp only [id, tangentSpan_add hC, hinv s y hy.1 e, K, inner_add_right, hy₀, add_zero]
    · rw [transfer, transfer, if_neg he, if_neg fun h ↦ he ((hC e).1 h)]
  · exact transfer_congr EventuallyEq.rfl rfl
      (congrArg (rotation η τ) (h₀ _ (by linarith))) rfl
  · exact transfer_congr EventuallyEq.rfl rfl
      (congrArg (rotation η τ) (h₁ _ (by linarith))) rfl

omit [TopologicalSpace P] in
/-- The rotated pullback of a bordism agrees with the rotated end where the bordism is the end. -/
theorem transfer_rotation_eq {m μ : Member D} (hμ : IsInvariant Y μ) (hηY : η ∈ Y) (hτY : τ ∈ Y)
    {φ : ℝ} {e : E} (h : m =ᶠ[𝓝 (rotation η τ φ e)] μ) :
    transfer (rotation η τ φ ⁻¹' carrier m) (rotation η τ φ) (fun _ ↦ rotation η τ φ)
      (fun _ ↦ m) e = rotate (rotation η τ φ) μ e := by
  set R := rotation η τ φ
  have hv : ∀ x, μ (R x) = μ x := fun x ↦ by
    rw [← add_sub_cancel x (R x), hμ _ (rotation_sub_mem hηY hτY φ x)]
  have hC : R ⁻¹' carrier m =ᶠ[𝓝 e] carrier μ := eventuallyEq_set.2 <| by
    filter_upwards [R.continuous.continuousAt.eventually h] with x hx
    show (m (R x)).isSome = true ↔ (μ x).isSome = true
    rw [hx, hv]
  have hT : tangentSpan (carrier m) (R e) = tangentSpan (carrier μ) e := by
    rw [show tangentSpan (carrier m) (R e) = tangentSpan (carrier μ) (R e) from
      congrArg (Submodule.span ℝ) (tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2
        (eventuallyEq_set.2 (h.mono fun x hx ↦ by
          show (m x).isSome = true ↔ (μ x).isSome = true
          rw [hx])))), ← add_sub_cancel e (R e)]
    exact tangentSpan_add fun x ↦ hμ.mem_carrier_add (rotation_sub_mem hηY hτY φ e)
  have hTC : tangentSpan (R ⁻¹' carrier m) e = tangentSpan (carrier μ) e :=
    congrArg (Submodule.span ℝ) (tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 hC))
  rw [rotate]
  by_cases he : e ∈ R ⁻¹' carrier m
  · rw [transfer_of_mem he, transfer_of_mem (show e ∈ carrier μ from hC.eq_of_nhds.mp he), hTC,
      hT, h.eq_of_nhds, hv]
    rfl
  · rw [transfer, transfer, if_neg he, if_neg fun h' : e ∈ carrier μ ↦ he (hC.eq_of_nhds.mpr h')]

/-- Bordisms run backwards. -/
theorem symm (h : IsBordant D d Y η v v') (hηY : η ∈ Y) (hη : ‖η‖ = 1) (hτY : τ ∈ Y)
    (hτ : ‖τ‖ = 1) (hητ : ⟪η, τ⟫_ℝ = 0) : IsBordant D d Y η v' v := by
  have hv := h.isSliced_left hηY hη
  have hv' := h.isSliced_right hηY hη
  obtain ⟨hinv, B, a, b, hB, hBi, hBv⟩ := h
  have hθ : Continuous fun t ↦ Real.pi * Real.smoothTransition t :=
    continuous_const.mul Real.smoothTransition.continuous
  have hzero : ∀ {w : P → Member D}, IsFamily D d univ w →
      (fun s ↦ rotate (rotation η τ 0) (w s)) = w := fun {w} hw ↦ by
    funext s e
    exact transfer_eq_self (fun h ↦ hw.isAdmissible ⟨(e, s), h⟩) rfl EventuallyEq.rfl rfl
      fun _ x _ ↦ by rw [rotation_zero]; rfl
  have hleft : IsBordant D d Y η v' fun s ↦ rotate (rotation η τ Real.pi) (v' s) := by
    have := rotate_path hv' (fun s ↦ (hinv s).2) hηY hτY hη hτ hητ hθ (φ₀ := 0) (φ₁ := Real.pi)
      (fun t ht ↦ by rw [Real.smoothTransition.zero_of_nonpos ht, mul_zero])
      fun t ht ↦ by rw [Real.smoothTransition.one_of_one_le ht, mul_one]
    rwa [hzero hv'.isFamily] at this
  have hright : IsBordant D d Y η (fun s ↦ rotate (rotation η τ Real.pi) (v s)) v := by
    have := rotate_path hv (fun s ↦ (hinv s).1) hηY hτY hη hτ hητ
      (φ := fun t ↦ Real.pi - Real.pi * Real.smoothTransition t) (continuous_const.sub hθ)
      (φ₀ := Real.pi) (φ₁ := 0)
      (fun t ht ↦ by rw [Real.smoothTransition.zero_of_nonpos ht, mul_zero, sub_zero])
      fun t ht ↦ by rw [Real.smoothTransition.one_of_one_le ht, mul_one, sub_self]
    rwa [hzero hv.isFamily] at this
  refine (hleft.trans ?_ hηY hη).trans hright hηY hη
  set R := rotation η τ Real.pi with hR
  have hflip : ∀ x, ⟪η, R x⟫_ℝ = -⟪η, x⟫_ℝ := fun x ↦ by
    simp [hR, inner_rotation hη hητ]
  let B' : P → Member D := fun s ↦ transfer (R ⁻¹' carrier (B s)) R (fun _ ↦ R) fun _ ↦ B s
  have hd : ∀ q : E × P, fibreDeriv (fun q : E × P ↦ R q.1) q = R := fun q ↦
    R.hasFDerivAt.fderiv
  have hinj : ∀ x, R x = 0 → x = 0 := fun x hx ↦ eq_zero_of_rotation_eq_zero hη hτ hητ hx
  have hfam : IsFamily D d univ B' := by
    refine hB.isFamily.transfer_preimage (g := fun q ↦ R q.1) (f := fun s ↦ s) (K := fun _ ↦ R)
      (IsSmoothAlongFibres.of_contDiff (g := fun e ↦ R e) R.contDiff) continuous_id
      continuousOn_const (fun q _ ↦ ?_) fun q _ w hw hKw ↦ ?_
    · rw [hd]
      refine eq_top_iff.2 (le_sup_of_le_left fun x _ ↦ ?_)
      exact LinearMap.injective_iff_surjective (f := R.toLinearMap).1
        ((injective_iff_map_eq_zero R.toLinearMap).2 hinj) x
    · rw [hd] at hw
      exact hinj w ((inner_self_eq_zero (𝕜 := ℝ)).1
        (Submodule.inner_right_of_mem_orthogonal hw hKw))
  refine ⟨fun s ↦ ⟨isInvariant_rotate (hinv s).2 _, isInvariant_rotate (hinv s).1 _⟩, B',
    -b - 1, -a + 1, hB.of_map hfam continuous_id (g := fun _ e ↦ R e)
      (fun s e he ↦ (carrier_transfer (g := R) (μ := fun _ ↦ B s) fun _ h ↦ h).le he)
      (fun _ e ↦ ?_) fun _ r ↦ ⟨‖R‖ * r, Eventually.of_forall fun _ e he ↦ ?_⟩,
    fun s y hy e ↦ ?_, fun s e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
  · rw [hR, starProjection_rotation hηY hτY, ← map_sub]
    have h₀ := Y.sub_starProjection_mem_orthogonal e
    simp [rotation_apply, Submodule.inner_right_of_mem_orthogonal hηY h₀,
      Submodule.inner_right_of_mem_orthogonal hτY h₀]
  · rw [starProjection_rotation hηY hτY]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  · have hRy : R y ∈ Y ⊓ (ℝ ∙ η)ᗮ := by
      refine ⟨?_, Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_⟩
      · rw [← sub_add_cancel (R y) y]
        exact Y.add_mem (rotation_sub_mem hηY hτY _ y) hy.1
      · rw [hflip, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy.2, neg_zero]
    have hB₀ : IsInvariant (Y ⊓ (ℝ ∙ η)ᗮ) (B s) := hBi s
    have hC : ∀ x, x + y ∈ R ⁻¹' carrier (B s) ↔ x ∈ R ⁻¹' carrier (B s) := fun x ↦ by
      simp only [mem_preimage, map_add]
      exact hB₀.mem_carrier_add hRy
    simp only [B']
    by_cases he : e ∈ R ⁻¹' carrier (B s)
    · rw [transfer_of_mem he, transfer_of_mem ((hC e).2 he), tangentSpan_add hC, map_add,
        hB₀ _ hRy, tangentSpan_add fun x ↦ hB₀.mem_carrier_add hRy]
    · rw [transfer, transfer, if_neg he, if_neg fun h ↦ he ((hC e).1 h)]
  · refine transfer_rotation_eq (hinv s).2 hηY hτY ?_
    filter_upwards [(innerSL ℝ η).continuous.continuousAt.eventually
      (eventually_gt_nhds (show b < ⟪η, R e⟫_ℝ by rw [hflip]; linarith))]
      with x (hx : b < ⟪η, x⟫_ℝ)
    exact (hBv s x).2 hx.le
  · refine transfer_rotation_eq (hinv s).1 hηY hτY ?_
    filter_upwards [(innerSL ℝ η).continuous.continuousAt.eventually
      (eventually_lt_nhds (show ⟪η, R e⟫_ℝ < a by rw [hflip]; linarith))]
      with x (hx : ⟪η, x⟫_ℝ < a)
    exact (hBv s x).1 hx.le

end IsBordant

end CobordismProgram.Emptying
