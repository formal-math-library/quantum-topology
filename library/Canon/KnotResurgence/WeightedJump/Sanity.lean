/-
Tests for the Stokes matrices of transseries with powers of the variable.
-/
import Canon.KnotResurgence.Stokes.Sanity
import Canon.KnotResurgence.WeightedJump
import Canon.Lemmas.KnotResurgence.StokesChains

/-!
# Tests: Stokes matrices with powers of `τ`

* common powers give back the Stokes constants of the family, and its matrices `S⁺` and `S⁻`;
* `S⁺` consists of series in `q̃`, `S⁻` of series in `q̃⁻¹`, and there may be infinitely many terms;
* on two copies of the series `1` the matrix of halves connects the sums like the identity, but only
  the identity is a Stokes matrix;
* a branch point seen against `τ^(-1) X` gives the entry `-2πi` and no other, and without the powers
  there is no matrix;
* in the examples the matrices connect the sums on the two sides of their half-planes;
* on the rays of the lower half-plane: the powers are the principal ones up to a factor, the origin
  carries no constant, and singularities off the lattice are excluded.
-/

noncomputable section

open Complex Filter Set

open scoped Real Topology

namespace Resurgence.WeightedJumpSanity

open PowerSeries PowerSeries.LogLaplace ExponentialFamily HalfPlaneSums StokesSanity StatementNotions
  StatementNotions.MirrorBranch StokesChains

/-! ### Common powers -/

/-- The law of the Stokes constants on the ray of direction `θ`, without powers of `τ`. -/
def RayLaw {J : Type*} (F : ExponentialFamily J) (S : J → J → ℤ → ℂ) (θ : ℝ) : Prop :=
  ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, ∃ upper lower : J → ℂ,
    (∀ σ, (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[>] 0) (upper σ) ∧
      (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[<] 0) (lower σ)) ∧
    ∀ σ, HasSum
      (fun p : F.onRay σ θ => S σ p.1.1 p.1.2 *
        cexp (-F.singularPoint σ p.1.1 p.1.2 / ((t : ℂ) * Circle.exp θ)) * lower p.1.1)
      (upper σ - lower σ)

/-- A common factor does not change the law of a ray. -/
theorem rayLaw_iff {J : Type*} (F : ExponentialFamily J) (S : J → J → ℤ → ℂ) (θ : ℝ)
    {f : ℝ → ℂ} (hf : ∀ t, 0 < t → f t ≠ 0) :
    RayLaw F S θ ↔ ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, ∃ upper lower : J → ℂ,
      (∀ σ, (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[>] 0) (upper σ) ∧
        (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[<] 0) (lower σ)) ∧
      ∀ σ, HasSum
        (fun p : F.onRay σ θ => S σ p.1.1 p.1.2 *
          cexp (-F.singularPoint σ p.1.1 p.1.2 / ((t : ℂ) * Circle.exp θ)) *
            (f t * lower p.1.1))
        (f t * (upper σ - lower σ)) := by
  refine exists_congr fun r => and_congr_right fun _ => forall₂_congr fun t ht =>
    exists₂_congr fun u l => and_congr_right fun _ => forall_congr' fun σ => ?_
  refine (hasSum_mul_left_iff (hf t ht.1)).symm.trans ?_
  simp only [mul_left_comm]

/-- The law of a ray of the lower half-plane for the lateral sums of the series: the exponentials of
the transseries give the factors `exp (-ι/τ)`, as on the rays of the upper half-plane. -/
theorem isLowerWeightedStokesData_iff {J : Type*} (F : ExponentialFamily J) (w : J → ℂ)
    (S : J → J → ℤ → ℂ) :
    F.IsLowerWeightedStokesData w S ↔
      (∀ σ, (F.series σ).ContinuesOutside {ι | ∃ σ' k, F.singularPoint σ σ' k = ι}) ∧
      (∀ σ σ' k, F.singularPoint σ σ' k = 0 → S σ σ' k = 0) ∧
      ∀ θ ∈ Ico π (2 * π), ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, ∃ upper lower : J → ℂ,
        (∀ σ, (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[>] 0) (upper σ) ∧
          (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[<] 0) (lower σ)) ∧
        ∀ σ, HasSum
          (fun p : F.onRay σ θ => S σ p.1.1 p.1.2 *
            cexp (-F.singularPoint σ p.1.1 p.1.2 / ((t : ℂ) * Circle.exp θ)) *
              (cexp (w p.1.1 * (Real.log t + θ * I)) * lower p.1.1))
          (cexp (w σ * (Real.log t + θ * I)) * (upper σ - lower σ)) := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun θ _ =>
    exists_congr fun r => and_congr_right fun _ => forall₂_congr fun t _ =>
      exists₂_congr fun u l => and_congr_right fun _ => forall_congr' fun σ => ?_
  set τ := (t : ℂ) * Circle.exp θ
  refine Iff.trans ?_ (hasSum_mul_left_iff (exp_ne_zero (F.action σ / (2 * π * I * τ))))
  refine iff_of_eq (congrArg₂ (fun f v => HasSum f v _) (funext fun p => ?_) (by ring))
  have h : cexp (F.action σ / (2 * π * I * τ)) * cexp (-F.singularPoint σ p.1.1 p.1.2 / τ) =
      cexp (-2 * π * I / τ) ^ p.1.2 * cexp (F.action p.1.1 / (2 * π * I * τ)) := by
    rw [← exp_int_mul, ← exp_add, ← exp_add, ExponentialFamily.singularPoint]
    congr 1
    ring
  linear_combination (-S σ p.1.1 p.1.2 * cexp (w p.1.1 * (Real.log t + θ * I)) * l p.1.1) * h

/-- With a common power the constants of the transseries obey the laws without powers, on the rays
of arguments in `[0, π)` for the upper half-plane and in `[π, 2π)` for the lower one. -/
theorem weightedStokesData_const_iff {J : Type*} (F : ExponentialFamily J) (c : ℂ)
    (S : J → J → ℤ → ℂ) :
    (IsUpperWeightedStokesData F (fun _ => c) S ↔
        (∀ σ, (F.series σ).ContinuesOutside {ι | ∃ σ' k, F.singularPoint σ σ' k = ι}) ∧
        (∀ σ σ' k, F.singularPoint σ σ' k = 0 → S σ σ' k = 0) ∧ ∀ θ ∈ Ico 0 π, RayLaw F S θ) ∧
      (F.IsLowerWeightedStokesData (fun _ => c) S ↔
        (∀ σ, (F.series σ).ContinuesOutside {ι | ∃ σ' k, F.singularPoint σ σ' k = ι}) ∧
        (∀ σ σ' k, F.singularPoint σ σ' k = 0 → S σ σ' k = 0) ∧
          ∀ θ ∈ Ico π (2 * π), RayLaw F S θ) :=
  ⟨and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun θ _ =>
      (rayLaw_iff F S θ (f := fun t => ((t : ℂ) * Circle.exp θ) ^ c) fun t ht =>
        (cpow_ne_zero_iff (x := (_ : ℂ)) (y := c)).mpr
          (.inl (mul_ne_zero (by exact_mod_cast ht.ne') (Circle.coe_ne_zero _)))).symm,
    (isLowerWeightedStokesData_iff F _ S).trans <| and_congr_right fun _ =>
      and_congr_right fun _ => forall₂_congr fun θ _ =>
        (rayLaw_iff F S θ (f := fun t => cexp (c * (Real.log t + θ * I)))
          fun t _ => exp_ne_zero _).symm⟩

/-- The law of a ray depends on the ray alone. -/
theorem rayLaw_congr {J : Type*} {F : ExponentialFamily J} {S : J → J → ℤ → ℂ} {θ θ' : ℝ}
    (h : Circle.exp θ = Circle.exp θ') (hS : RayLaw F S θ) : RayLaw F S θ' := by
  have hray : ∀ σ, F.onRay σ θ = F.onRay σ θ' := fun σ => by
    simp only [ExponentialFamily.onRay, h]
  obtain ⟨r, hr, hS⟩ := hS
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨u, l, hl, hs⟩ := hS t ht
  rw [h] at hl hs
  exact ⟨u, l, hl, fun σ => by rw [← hray σ]; exact hs σ⟩

/-- **Common powers give the Stokes constants back**: those of a family are the arrays that are
constants of its transseries in both half-planes. -/
theorem isStokesData_iff {J : Type*} (F : ExponentialFamily J) (c c' : ℂ) (S : J → J → ℤ → ℂ) :
    F.IsStokesData S ↔ IsUpperWeightedStokesData F (fun _ => c) S ∧
      F.IsLowerWeightedStokesData (fun _ => c') S := by
  rw [(weightedStokesData_const_iff F c S).1, (weightedStokesData_const_iff F c' S).2]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, fun θ _ => h3 θ⟩, h1, h2, fun θ _ => h3 θ⟩,
    fun ⟨⟨h1, h2, h3⟩, _, _, h4⟩ => ⟨h1, h2, fun θ => ?_⟩⟩
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
  have he : Circle.exp (toIcoMod Real.two_pi_pos 0 θ) = Circle.exp θ := by
    rw [toIcoMod, zsmul_eq_mul, Circle.exp_sub]
    simp
  refine rayLaw_congr he ?_
  rcases lt_or_ge (toIcoMod Real.two_pi_pos 0 θ) π with h | h
  · exact h3 _ ⟨hmem.1, h⟩
  · exact h4 _ ⟨h, by linarith [hmem.2]⟩

/-- The law of a ray reads the constants at its points alone. -/
theorem rayLaw_of_eq {J : Type*} {F : ExponentialFamily J} {S S' : J → J → ℤ → ℂ} {θ : ℝ}
    (h : ∀ σ, ∀ p ∈ F.onRay σ θ, S' σ p.1 p.2 = S σ p.1 p.2) (hS : RayLaw F S θ) :
    RayLaw F S' θ := by
  obtain ⟨r, hr, hS⟩ := hS
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨u, l, hl, hs⟩ := hS t ht
  exact ⟨u, l, hl, fun σ => (hs σ).congr_fun fun p => by rw [h _ _ p.2]⟩

/-- The points of the rays of arguments in `[0, π)` form the upper half-plane, those of the rays
of arguments in `[π, 2π)` the lower one. -/
theorem mem_half_of_mem_onRay {J : Type*} {F : ExponentialFamily J} {σ : J} {p : J × ℤ} {θ : ℝ}
    (hp : p ∈ F.onRay σ θ) :
    (θ ∈ Ico 0 π → F.singularPoint σ p.1 p.2 ∈ upperHalf) ∧
      (θ ∈ Ico π (2 * π) → F.singularPoint σ p.1 p.2 ∈ lowerHalf) := by
  obtain ⟨s, hs, hp⟩ := hp
  rw [hp]
  simp only [upperHalf, lowerHalf, mem_ofPred_eq, im_ofReal_mul, re_ofReal_mul, im_circle,
    re_circle]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h.1.eq_or_lt with rfl | h0
    · exact .inr (by simp [hs])
    · exact .inl (mul_pos hs (Real.sin_pos_of_mem_Ioo ⟨h0, h.2⟩))
  · rcases h.1.eq_or_lt with rfl | h0
    · exact .inr (by simp [hs])
    · exact .inl (mul_neg_of_pos_of_neg hs (sin_neg_of_mem_Ioo ⟨h0, h.2⟩))

open Classical in
/-- **Without powers, or with common ones, the two matrices are the source's**: the matrices `S⁺`
and `S⁻` of Stokes constants of the family. -/
theorem hasWeightedJumps_const_iff {J : Type*} (F : ExponentialFamily J) (c c' : ℂ)
    (M M' : J → J → ℤ → ℂ) :
    F.HasWeightedUpperJump (fun _ => c) M ∧ F.HasWeightedLowerJump (fun _ => c') M' ↔
      ∃ S, F.IsStokesData S ∧ M = F.upperStokesMatrix S ∧ M' = F.lowerStokesMatrix S := by
  constructor
  · rintro ⟨⟨S, hS, rfl⟩, S', hS', rfl⟩
    rw [(weightedStokesData_const_iff F c S).1] at hS
    rw [(weightedStokesData_const_iff F c' S').2] at hS'
    let T : J → J → ℤ → ℂ := fun σ σ' k =>
      if F.singularPoint σ σ' k ∈ upperHalf then S σ σ' k else S' σ σ' k
    have hT : ∀ σ σ' k, F.singularPoint σ σ' k ∈ lowerHalf → T σ σ' k = S' σ σ' k :=
      fun σ σ' k h => if_neg fun h' => (mem_halves_iff _).2 ⟨h', h⟩
    have h0 : ∀ σ σ' k, F.singularPoint σ σ' k = 0 → T σ σ' k = 0 := fun σ σ' k h => by
      simp only [T, hS.2.1 σ σ' k h, hS'.2.1 σ σ' k h, ite_self]
    refine ⟨T, (isStokesData_iff F c c' T).2 ⟨(weightedStokesData_const_iff F c T).1.2
        ⟨hS.1, h0, fun θ hθ => rayLaw_of_eq (fun σ p hp => if_pos ((mem_half_of_mem_onRay hp).1 hθ))
          (hS.2.2 θ hθ)⟩, (weightedStokesData_const_iff F c' T).2.2
        ⟨hS.1, h0, fun θ hθ => rayLaw_of_eq
          (fun σ p hp => hT _ _ _ ((mem_half_of_mem_onRay hp).2 hθ)) (hS'.2.2 θ hθ)⟩⟩, ?_, ?_⟩
    · exact stokesMatrix_congr F fun σ σ' k h => (if_pos h).symm
    · exact stokesMatrix_congr F fun σ σ' k h => (hT σ σ' k h).symm
  · rintro ⟨S, hS, rfl, rfl⟩
    have h := (isStokesData_iff F c c' S).1 hS
    exact ⟨⟨S, h.1, rfl⟩, S, h.2, rfl⟩

/-! ### Powers of `q̃` -/

/-- **`S⁺` consists of series in `q̃` and `S⁻` of series in `q̃⁻¹`**, with finitely many further
terms. -/
theorem exists_bound {J : Type*} {F : ExponentialFamily J} {w : J → ℂ} {M : J → J → ℤ → ℂ} :
    (F.HasWeightedUpperJump w M → ∀ a b, ∃ n₀ : ℤ, ∀ n < n₀, M a b n = 0) ∧
      (F.HasWeightedLowerJump w M → ∀ a b, ∃ n₀ : ℤ, ∀ n > n₀, M a b n = 0) := by
  constructor
  · rintro ⟨S, -, rfl⟩
    exact FurtherProofs.StokesIntegrality.exists_forall_lt_upperStokesMatrix_eq_zero F S
  · rintro ⟨S, -, rfl⟩
    exact FurtherProofs.StokesIntegrality.exists_forall_gt_lowerStokesMatrix_eq_zero F S

/-- **Infinitely many powers of `q̃`**: the Stokes matrices of Stirling's series, with the entries
`log (1 - q̃)` and `-log (1 - q̃⁻¹)`, for any common power of `τ`.  They connect the sums on the two
sides of the half-planes. -/
theorem hasWeightedJumps_stirling (c : ℂ) :
    let M := Branch.stirlingFamily.upperStokesMatrix Branch.stirlingConstants
    let M' := Branch.stirlingFamily.lowerStokesMatrix Branch.stirlingConstants
    (Branch.stirlingFamily.HasWeightedUpperJump (fun _ => c) M ∧
        Branch.stirlingFamily.HasWeightedLowerJump (fun _ => c) M') ∧
      Branch.stirlingFamily.HasUpperHalfPlaneJump M ∧
        Branch.stirlingFamily.HasLowerHalfPlaneJump M' :=
  ⟨(hasWeightedJumps_const_iff _ c c _ _).2 ⟨_, Branch.isStokesData_stirlingFamily, rfl, rfl⟩,
    Branch.halfPlaneJumps_stirlingFamily⟩

/-! ### Two copies of a series -/

/-- **A matrix that connects the sums need not be a Stokes matrix**: on two copies of the series
`1`, which has no singularities, the identity and the matrix of halves both do, but only the
identity is a Stokes matrix. -/
theorem hasWeightedJumps_twin (c : ℂ) :
    let one : Fin 2 → Fin 2 → ℤ → ℂ := fun a b n => if a = b ∧ n = 0 then 1 else 0
    let half : Fin 2 → Fin 2 → ℤ → ℂ := fun _ _ n => if n = 0 then 1 / 2 else 0
    (twin.HasUpperHalfPlaneJump half ∧ twin.HasLowerHalfPlaneJump half) ∧
      (twin.HasWeightedUpperJump (fun _ => c) one ∧ twin.HasWeightedLowerJump (fun _ => c) one) ∧
        ¬ twin.HasWeightedUpperJump (fun _ => c) half ∧
          ¬ twin.HasWeightedLowerJump (fun _ => c) half := by
  intro one half
  have h2 : ∀ H, twin.stokesMatrix 0 H = one := fun H => by
    funext a b n
    rw [stokesMatrix_of_terminal twin (S := 0) fun _ _ _ _ _ _ => rfl]
    simp [one]
  have h0 : twin.singularPoint 0 1 0 = 0 := by simp [twin, ExponentialFamily.singularPoint]
  refine ⟨⟨⟨1, one_pos, hasHalfPlaneJump_rows (A := fun _ _ => 1 / 2) (fun _ => by norm_num) _
      (zero_notMem_horodisc one_pos).1⟩, 1, one_pos, hasHalfPlaneJump_rows (A := fun _ _ => 1 / 2)
      (fun _ => by norm_num) _ (zero_notMem_horodisc one_pos).2⟩,
    (hasWeightedJumps_const_iff twin c c _ _).2
      ⟨0, isStokesData_twin, (h2 upperHalf).symm, (h2 lowerHalf).symm⟩, ?_, ?_⟩
  · rintro ⟨S, -, hS⟩
    have h := congrFun (congrFun (congrFun hS 0) 1) 0
    rw [(stokesMatrix_zero twin S zero_ne_one (by simp [h0])).1] at h
    simp [half, h0] at h
  · rintro ⟨S, -, hS⟩
    have h := congrFun (congrFun (congrFun hS 0) 1) 0
    rw [(stokesMatrix_zero twin S zero_ne_one (by simp [h0])).2] at h
    simp [half, h0] at h

/-! ### A branch point seen against `τ^(-1) X` -/

/-- **The constant `-2πi` at the branch point** `1` of `mirrorX`, and `-1` of `branchX`, against
`τ^(-1) X`. -/
theorem weightedStokesData_branch :
    IsUpperWeightedStokesData mirrorX ![0, -1] mirrorConstants ∧
      branchX.IsLowerWeightedStokesData ![0, -1] mirrorConstants := by
  have h0 : ∀ F : ExponentialFamily (Fin 2), F.singularPoint 0 1 0 ≠ 0 → ∀ a b k,
      F.singularPoint a b k = 0 → mirrorConstants a b k = 0 := fun F hF a b k h => by
    rw [mirrorConstants, if_neg]
    rintro ⟨rfl, rfl, rfl⟩
    exact hF h
  constructor
  · refine ⟨fun σ => ?_, h0 _ (by simp [singularPoint_branchX.2]), fun θ hθ =>
      ⟨1, one_pos, fun t ht => ?_⟩⟩
    · fin_cases σ
      · exact continuesOutside_rescale_neg ⟨1, 0, singularPoint_branchX.2⟩
      · exact (continuesOutside_one_X _).2
    set τ := (t : ℂ) * Circle.exp θ with hτ
    have hne : τ ≠ 0 := mul_ne_zero (by exact_mod_cast ht.1.ne') (Circle.coe_ne_zero _)
    obtain ⟨a, b, ha, hb, hab⟩ := exists_lateralLimits ht.1 hθ
    rw [← hτ] at ha hb hab
    refine ⟨![a, τ], ![b, τ], Fin.forall_fin_two.2 ⟨⟨ha, hb⟩, lateralLimit_X τ nhdsWithin_le_nhds,
      lateralLimit_X τ nhdsWithin_le_nhds⟩, fun σ => ?_⟩
    simp only [mul_assoc]
    refine hasSum_mirrorConstants mirrorX σ θ (fun p =>
      cexp (-mirrorX.singularPoint σ p.1 p.2 / τ) * (τ ^ (![0, -1] p.1 : ℂ) * ![b, τ] p.1)) _
      (fun hσ h => ?_) fun h => ?_
    · subst hσ
      simp [hab, (mem_onRay_branch.1 hθ).1 h, singularPoint_branchX.2, cpow_neg_one, hne]
    · fin_cases σ
      · have : θ ≠ 0 := fun h' => h ⟨rfl, (mem_onRay_branch.1 hθ).2 h'⟩
        simp [hab, this]
      · simp
  · refine (isLowerWeightedStokesData_iff _ _ _).2 ⟨fun σ => ?_,
      h0 _ (by simp [singularPoint_branchX.1]), fun θ hθ => ⟨1, one_pos, fun t ht => ?_⟩⟩
    · fin_cases σ
      · exact continuesOutside_logSeries ⟨1, 0, singularPoint_branchX.1⟩
      · exact (continuesOutside_one_X _).2
    set τ := (t : ℂ) * Circle.exp θ with hτ
    have hne : τ ≠ 0 := mul_ne_zero (by exact_mod_cast ht.1.ne') (Circle.coe_ne_zero _)
    have hE : cexp (-1 * (Real.log t + θ * I)) = τ⁻¹ := by
      rw [neg_one_mul, exp_neg, exp_log_add ht.1]
    obtain ⟨a, b, ha, hb, hab⟩ := exists_lateralLimits_lower ht.1 hθ
    rw [← hτ] at ha hb hab
    refine ⟨![a, τ], ![b, τ], Fin.forall_fin_two.2 ⟨⟨ha, hb⟩, lateralLimit_X τ nhdsWithin_le_nhds,
      lateralLimit_X τ nhdsWithin_le_nhds⟩, fun σ => ?_⟩
    simp only [mul_assoc]
    refine hasSum_mirrorConstants branchX σ θ (fun p =>
      cexp (-branchX.singularPoint σ p.1 p.2 / τ) *
        (cexp (![0, -1] p.1 * (Real.log t + θ * I)) * ![b, τ] p.1)) _ (fun hσ h => ?_) fun h => ?_
    · subst hσ
      simp [hab, if_pos ((mem_onRay_branch.2 hθ).1 h), singularPoint_branchX.1, -neg_mul,
        -neg_add_rev, hE, hne]
    · fin_cases σ
      · have : θ ≠ π := fun h' => h ⟨rfl, (mem_onRay_branch.2 hθ).2 h'⟩
        simp [hab, this]
      · simp

/-- **The example in the lower half-plane**: the branch point at `-1` gives `-2πi` against
`τ^(-1) X`. -/
theorem hasWeightedLowerJump_branchX :
    branchX.HasWeightedLowerJump ![0, -1] branchMatrix :=
  ⟨_, weightedStokesData_branch.2, stokesMatrix_branch.2.symm⟩

/-- **The example in the upper half-plane**: the branch point at `1` gives `-2πi` against
`τ^(-1) X`. -/
theorem hasWeightedUpperJump_mirrorX :
    mirrorX.HasWeightedUpperJump ![0, -1] branchMatrix :=
  ⟨_, weightedStokesData_branch.1, stokesMatrix_branch.1.symm⟩

/-- `M` connects the sums just below `θ` and just below `θ + π` of the series with the powers
`τ^(w σ)`, continued to `U`. -/
def Connects {J : Type*} (F : ExponentialFamily J) (w : J → ℂ) (M : J → J → ℤ → ℂ) (θ : ℝ)
    (U : Set ℂ) : Prop :=
  ∃ after before : J → ℂ → ℂ,
    (∀ σ, (F.series σ).ContinuesSumsBelow (θ + π) U (after σ) ∧
      (F.series σ).ContinuesSumsBelow θ U (before σ)) ∧
    ∀ τ ∈ U, ∀ σ, HasSum
      (fun p : J × ℤ =>
        M σ p.1 p.2 * cexp (-F.singularPoint σ p.1 p.2 / τ) * (τ ^ w p.1 * before p.1 τ))
      (τ ^ w σ * after σ τ)

/-- **The Stokes matrices connect the sums** on the two sides of the half-planes, here `S⁺` of
`mirrorX` and `S⁻` of `branchX`. -/
theorem connects_branch :
    Connects mirrorX ![0, -1] branchMatrix 0 {τ | 1 < (-1 / τ).im} ∧
      Connects branchX ![0, -1] branchMatrix π {τ | (-1 / τ).im < -1} := by
  have h0 := zero_notMem_horodisc one_pos
  refine ⟨⟨![fun τ => laplace 1 (-τ), fun τ => τ],
      ![fun τ => laplace 1 (-τ) + 2 * π * I * cexp (1 / -τ), fun τ => τ], fun σ => ?_,
      fun τ hτ σ => ?_⟩, ![fun τ => laplace 1 τ, fun τ => τ],
    ![fun τ => laplace 1 τ + 2 * π * I * cexp (1 / τ), fun τ => τ], fun σ => ?_, fun τ hτ σ => ?_⟩
  · fin_cases σ
    · exact continuesSumsBelow_logSeries_neg
    · exact ⟨continuesSumsBelow_X h0.1 _, continuesSumsBelow_X h0.1 _⟩
  · have hne : τ ≠ 0 := fun h => h0.1 (h ▸ hτ)
    simp only [mul_assoc]
    convert hasSum_branchMatrix _ σ using 1
    revert σ
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp [mirrorX, ExponentialFamily.singularPoint, cpow_neg_one, hne, mul_assoc, neg_div,
        div_neg]
  · fin_cases σ
    · exact continuesSumsBelow_logSeries
    · exact ⟨continuesSumsBelow_X h0.2 _, continuesSumsBelow_X h0.2 _⟩
  · have hne : τ ≠ 0 := fun h => h0.2 (h ▸ hτ)
    simp only [mul_assoc]
    convert hasSum_branchMatrix _ σ using 1
    revert σ
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp [branchX, ExponentialFamily.singularPoint, cpow_neg_one, hne, mul_assoc]

/-- **The constant depends on the powers**: for powers `0`, `w` the constant of the branch point,
times `τ^w τ`, is `-2πi` at all small `τ` on its axis. -/
theorem constant_branch {w : ℂ} {S : Fin 2 → Fin 2 → ℤ → ℂ} :
    (IsUpperWeightedStokesData mirrorX ![0, w] S → ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r,
        S 0 1 0 * ((t : ℂ) ^ w * t) = -(2 * π * I)) ∧
      (branchX.IsLowerWeightedStokesData ![0, w] S → ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r,
        S 0 1 0 * (cexp (w * (Real.log t + π * I)) * -t) = -(2 * π * I)) := by
  constructor
  · intro hS
    have h0 : (0 : ℝ) ∈ Ico 0 π := ⟨le_rfl, Real.pi_pos⟩
    obtain ⟨r, hr, hS⟩ := hS.2.2 0 h0
    refine ⟨r, hr, fun t ht => ?_⟩
    obtain ⟨u, l, hlat, hsum⟩ := hS t ht
    obtain ⟨a, b, ha, hb, hab⟩ := exists_lateralLimits ht.1 h0
    have key := (hasSum_single (⟨(1, 0), (mem_onRay_branch.1 h0).2 rfl⟩ : mirrorX.onRay 0 0)
      fun p hp => absurd (Subtype.ext (onRay_branch.1 p p.2)) hp).unique (hsum 0)
    rw [lateralLimit_unique (hlat 0).1 ha, lateralLimit_unique (hlat 0).2 hb, hab,
      lateralLimit_unique (hlat 1).2 (lateralLimit_X _ nhdsWithin_le_nhds)] at key
    simp only [singularPoint_branchX.2, Circle.exp_zero, Circle.coe_one, mul_one, if_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, cpow_zero, one_mul] at key
    refine mul_right_cancel₀ (exp_ne_zero (-1 / (t : ℂ))) ?_
    linear_combination key
  · intro hS
    obtain ⟨r, hr, hS⟩ := ((isLowerWeightedStokesData_iff _ _ _).1 hS).2.2 π
      ⟨le_rfl, by linarith [Real.pi_pos]⟩
    refine ⟨r, hr, fun t ht => ?_⟩
    obtain ⟨u, l, hlat, hsum⟩ := hS t ht
    obtain ⟨h1, h2, _, key⟩ := law_branchX ht.1 hlat (hsum 0)
    have hτ : (t : ℂ) * Circle.exp π = -t := by simp
    rw [h1, h2, hτ] at key
    simp only [singularPoint_branchX.1, neg_neg, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, exp_zero, one_mul, neg_mul] at key
    refine mul_right_cancel₀ (exp_ne_zero (1 / -(t : ℂ))) ?_
    linear_combination -key

/-- **The constant is unique**: with the powers `0` and `-1` it is `-2πi`.  Without powers there are
no constants. -/
theorem constant_branch_eq {S : Fin 2 → Fin 2 → ℤ → ℂ} :
    (IsUpperWeightedStokesData mirrorX ![0, -1] S → S 0 1 0 = -(2 * π * I)) ∧
      (branchX.IsLowerWeightedStokesData ![0, -1] S → S 0 1 0 = -(2 * π * I)) ∧
        ¬ IsUpperWeightedStokesData mirrorX ![0, 0] S ∧
          ¬ branchX.IsLowerWeightedStokesData ![0, 0] S := by
  have hne : ∀ {t : ℝ}, 0 < t → (t : ℂ) ≠ 0 := fun ht => by exact_mod_cast ht.ne'
  have hlin : ∀ {m : ℂ} {r : ℝ}, 0 < r → ¬ ∀ t ∈ Ioo 0 r, m * (t : ℂ) = 2 * π * I := by
    intro m r hr h
    have h1 := h (r / 2) ⟨half_pos hr, half_lt_self hr⟩
    have h2 := h (r / 2 / 2) ⟨half_pos (half_pos hr), by linarith⟩
    push_cast at h1 h2
    exact two_pi_I_ne_zero (by linear_combination h1 - 2 * h2)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, hr, he⟩ := constant_branch.1 h
    have h1 := he (r / 2) ⟨half_pos hr, half_lt_self hr⟩
    rwa [cpow_neg_one, inv_mul_cancel₀ (hne (half_pos hr)), mul_one] at h1
  · obtain ⟨r, hr, he⟩ := constant_branch.2 h
    have h1 := he (r / 2) ⟨half_pos hr, half_lt_self hr⟩
    have h2 : cexp (-1 * (Real.log (r / 2) + π * I)) * -((r / 2 : ℝ) : ℂ) = 1 := by
      rw [neg_one_mul, exp_neg, exp_add, ← ofReal_exp, Real.exp_log (half_pos hr), exp_pi_mul_I,
        mul_neg_one, inv_neg, neg_mul_neg, inv_mul_cancel₀ (hne (half_pos hr))]
    rwa [h2, mul_one] at h1
  · obtain ⟨r, hr, he⟩ := constant_branch.1 h
    exact hlin (m := -S 0 1 0) hr fun t ht => by
      have := he t ht
      rw [cpow_zero, one_mul] at this
      linear_combination -this
  · obtain ⟨r, hr, he⟩ := constant_branch.2 h
    exact hlin (m := S 0 1 0) hr fun t ht => by
      have := he t ht
      rw [zero_mul, exp_zero, one_mul] at this
      linear_combination -this

/-- **The entry is unique**: whatever the matrix `S⁺` of `mirrorX` or `S⁻` of `branchX`, its entry
`(0, 1)` has the constant term `-2πi`; so neither the identity nor the matrix of the opposite sign
is one.  Without powers there is no Stokes matrix. -/
theorem entry_branch {M : Fin 2 → Fin 2 → ℤ → ℂ} :
    (mirrorX.HasWeightedUpperJump ![0, -1] M → M 0 1 0 = -(2 * π * I)) ∧
      (branchX.HasWeightedLowerJump ![0, -1] M → M 0 1 0 = -(2 * π * I)) ∧
        ¬ mirrorX.HasWeightedUpperJump ![0, 0] M ∧ ¬ branchX.HasWeightedLowerJump ![0, 0] M := by
  refine ⟨?_, ?_, fun ⟨_, hS, _⟩ => constant_branch_eq.2.2.1 hS,
    fun ⟨_, hS, _⟩ => constant_branch_eq.2.2.2 hS⟩
  · rintro ⟨S, hS, rfl⟩
    rw [(stokesMatrix_zero _ S zero_ne_one (by simp [singularPoint_branchX.2])).1,
      if_pos (by simp [singularPoint_branchX.2]), constant_branch_eq.1 hS]
  · rintro ⟨S, hS, rfl⟩
    rw [(stokesMatrix_zero _ S zero_ne_one (by simp [singularPoint_branchX.1])).2,
      if_pos (by simp [singularPoint_branchX.1]), constant_branch_eq.2.1 hS]

/-! ### The rays of the lower half-plane -/

/-- Off the negative axis the powers are the principal ones, up to the factor `exp (2πi w)`. -/
theorem power_eq_cpow {t θ : ℝ} (ht : 0 < t) (hθ : θ ∈ Ioo π (2 * π)) (w : ℂ) :
    cexp (w * (Real.log t + θ * I)) =
      cexp (2 * π * I * w) * ((t : ℂ) * Circle.exp θ) ^ w := by
  have h : (t : ℂ) * Circle.exp θ = cexp (Real.log t + (θ - 2 * π : ℝ) * I) := by
    rw [← exp_log_add ht, ← exp_periodic.sub_eq]
    push_cast
    ring_nf
  rw [h, cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simpa using by linarith [hθ.1])
    (by simpa using by linarith [hθ.2, Real.pi_pos]), ← exp_add]
  push_cast
  ring_nf

/-- The branch point of `mirrorX` lies on no ray of the lower half-plane, so it needs no constant
there. -/
theorem isLowerWeightedStokesData_mirrorX : mirrorX.IsLowerWeightedStokesData ![0, -1] 0 := by
  refine ⟨fun σ => ?_, fun _ _ _ _ => rfl, fun θ hθ => ⟨1, one_pos, fun t ht => ?_⟩⟩
  · fin_cases σ
    · exact continuesOutside_rescale_neg ⟨1, 0, singularPoint_branchX.2⟩
    · exact (continuesOutside_one_X _).2
  have hs := eventually_hasBorelSumAlong
    (mem_slitPlane_upper ht.1 (θ := θ - π) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  have hτ : (t : ℂ) * Circle.exp (θ - π) = -(t * Circle.exp θ) := by
    simp [Circle.exp_sub, div_neg]
  rw [hτ] at hs
  refine ⟨![_, _], ![_, _], Fin.forall_fin_two.2
    ⟨⟨lateralLimit_rescale_neg (hs.filter_mono nhdsWithin_le_nhds),
      lateralLimit_rescale_neg (hs.filter_mono nhdsWithin_le_nhds)⟩,
      lateralLimit_X _ nhdsWithin_le_nhds, lateralLimit_X _ nhdsWithin_le_nhds⟩, fun σ => ?_⟩
  rw [sub_self]
  exact hasSum_zero.congr_fun fun p => by simp

/-- A constant at the origin of the Borel plane is none. -/
theorem not_constant_origin (c : ℂ) :
    ¬ twin.IsLowerWeightedStokesData (fun _ => c) fun _ _ k => if k = 0 then 1 else 0 := by
  rintro ⟨-, h, -⟩
  simpa using h 0 0 0 (by simp [ExponentialFamily.singularPoint])

/-- The transform `log (1 - ζ)` does not continue along the positive axis to `1`. -/
theorem not_continuesOutside_rescale {Ω : Set ℂ} (hΩ : ∀ t : ℝ, t ≠ 0 → (t : ℂ) ∉ Ω) :
    ¬ (rescale (-1) logSeries).ContinuesOutside Ω := by
  intro hc
  let γ : C(unitInterval, ℂ) := ⟨fun t => ((t : ℝ) : ℂ), by fun_prop⟩
  have h0 : γ 0 = 0 := by simp [γ]
  obtain ⟨g, hg, hga, hgc⟩ := hc.2 γ h0 fun t ht => hΩ t fun h => ht (Subtype.ext h)
  have hlt : ∀ t : unitInterval, t < 1 → 1 - γ t ∈ slitPlane := fun t ht =>
    mem_slitPlane_iff.mpr <| .inl <| by
      simpa [γ] using (show (t : ℝ) < 1 from ht)
  have hgerm : HasFPowerSeriesAt (fun z => log (1 - z))
      (borelSeries (rescale (-1) logSeries)) 0 := by
    refine hasFPowerSeriesAt_iff_hasSum.mpr ?_
    filter_upwards [(continuous_neg.tendsto' (0 : ℂ) 0 neg_zero).eventually
      (hasFPowerSeriesAt_iff_hasSum.mp hasFPowerSeriesAt_logSeries)] with z hz
    rw [← sub_eq_add_neg] at hz
    refine hz.congr_fun fun n => ?_
    rw [coeff_rescale, neg_pow z]
    ring
  have heq := PowerSeries.BorelSummationSanity.continuation_eq_before_one
    (h := fun z => log (1 - z)) h0 hgerm
    (fun t ht => (analyticAt_const.sub analyticAt_id).clog (hlt t ht)) hg hga hgc
  have : (𝓝[<] (1 : unitInterval)).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0, Set.mem_Iio.mpr zero_lt_one⟩
  have hlim : Tendsto (fun t : unitInterval => cexp (g 1 (γ t))) (𝓝[<] 1)
      (𝓝 (cexp (g 1 (γ 1)))) :=
    (((hga 1).continuousAt.cexp).comp γ.continuous.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim' : Tendsto (fun t : unitInterval => cexp (g 1 (γ t))) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun t : unitInterval => 1 - γ t) (𝓝[<] 1) (𝓝 0) :=
      ((continuous_const.sub γ.continuous).tendsto' 1 0 (by simp [γ])).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hgc 1), self_mem_nhdsWithin] with t h2 h3
    rw [(h2.symm.trans (heq t h3)).eq_of_nhds, exp_log]
    exact slitPlane_ne_zero (hlt t h3)
  exact exp_ne_zero _ (tendsto_nhds_unique hlim hlim')

/-- The series with transform `log (1 - ζ)` by itself has no constants, though its singularity `1`
does not lie on a ray of the lower half-plane: it is off the lattice. -/
theorem not_branch_alone (c : ℂ) (S : Unit → Unit → ℤ → ℂ) :
    ¬ IsLowerWeightedStokesData ⟨fun _ => 0, fun _ => rescale (-1) logSeries⟩ (fun _ => c) S := by
  rintro ⟨h, -, -⟩
  refine not_continuesOutside_rescale ?_ (h ())
  rintro t ht ⟨_, k, hk⟩
  have := congrArg Complex.re hk
  simp [ExponentialFamily.singularPoint] at this
  exact ht this.symm

end Resurgence.WeightedJumpSanity

end
