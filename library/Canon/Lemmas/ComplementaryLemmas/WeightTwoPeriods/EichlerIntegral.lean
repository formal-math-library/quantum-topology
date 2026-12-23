import Canon.NumberTheory.ModularForms.ModularParametrization
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# The Eichler integral of a cusp form of weight two

The Eichler integral of `f ∈ S₂(Γ₀(N))` is a primitive of `2πi f`. Hence its periods do not depend
on the base point and are additive, and if `g = f ∣[2] α` then a period of `g` at `γ` is the period
of `f` at `α γ α⁻¹`. So the transpose of `f ↦ f ∣[2] α` maps the lattice of periods of one level
into that of the other.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.hasDerivAt_eichlerIntegral`
* `ComplementaryLemmas.WeightTwoPeriods.eichlerIntegral_smul_sub`
* `ComplementaryLemmas.WeightTwoPeriods.mem_jacobianPeriodLattice_iff`
* `ComplementaryLemmas.WeightTwoPeriods.eichlerPeriod_slash`
* `ComplementaryLemmas.WeightTwoPeriods.comp_mem_jacobianPeriodLattice`, with
  `ComplementaryLemmas.WeightTwoPeriods.exists_fricke_mul_eq` for the Atkin–Lehner involution and
  `ComplementaryLemmas.WeightTwoPeriods.exists_diagonal_mul_eq` for the degeneracy maps
-/

noncomputable section

open UpperHalfPlane hiding I
open CongruenceSubgroup Complex Filter Topology
open scoped MatrixGroups ModularForm

namespace ComplementaryLemmas.WeightTwoPeriods

variable {N M : ℕ}

/-- The translation by `1` is a strict period of `Γ₀(N)`. -/
theorem one_mem_strictPeriods_gamma0 (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp only [strictPeriods_Gamma0, AddSubgroup.mem_zmultiples]

/-- The Eichler integral is a primitive of `2πi f`. -/
theorem hasDerivAt_eichlerIntegral (f : CuspForm (Gamma0 N) 2) (z : ℍ) :
    HasDerivAt (fun w => f.eichlerIntegral (ofComplex w)) (2 * Real.pi * I * f z) z := by
  have h1 := one_mem_strictPeriods_gamma0 N
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hz := z.im_pos
  let z₀ : ℍ := ⟨(z.im / 2 : ℝ) * I, by simpa using hz⟩
  have hs := (ModularForm.hasSum_qExpansion (f := f) one_pos h1 z₀).summable.norm
  have key := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (F := ℂ)
    (t := {w : ℂ | z.im / 2 < w.im}) (y₀ := z) (y := z)
    (g := fun n w => f.eichlerQExpansion.coeff n * Function.Periodic.qParam 1 w ^ n)
    (g' := fun n w => 2 * Real.pi * I *
      ((qExpansion 1 f).coeff n * Function.Periodic.qParam 1 w ^ n))
    (hs.mul_left (2 * Real.pi)) (isOpen_lt continuous_const continuous_im)
    (convex_halfSpace_im_gt _).isPreconnected (fun n w _ => ?_) (fun n w hw => ?_)
    (by simpa using hz) ?_ (by simpa using hz)
  · rw [tsum_mul_left] at key
    rw [(ModularForm.hasSum_qExpansion (f := f) one_pos h1 z).tsum_eq] at key
    refine key.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    rw [CuspForm.eichlerIntegral, ofComplex_apply_of_im_pos hw]
  · have hq : HasDerivAt (fun w : ℂ => Function.Periodic.qParam 1 w)
        (Function.Periodic.qParam 1 w * (2 * Real.pi * I)) w := by
      unfold Function.Periodic.qParam
      simpa using (((hasDerivAt_id w).const_mul (2 * Real.pi * I)).div_const ((1 : ℝ) : ℂ)).cexp
    refine ((hq.pow n).const_mul _).congr_deriv ?_
    rcases n with _ | n
    · simp [CuspFormClass.qExpansion_coeff_zero f one_pos h1]
    · rw [CuspForm.eichlerQExpansion, PowerSeries.coeff_mk, Nat.add_sub_cancel]
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
      field_simp
      ring
  · have hle : ‖Function.Periodic.qParam 1 w‖ ≤ ‖Function.Periodic.qParam 1 (z₀ : ℂ)‖ := by
      rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, Real.exp_le_exp]
      have him : (z₀ : ℂ).im = z.im / 2 := by simp [z₀]
      rw [him]
      have hw' : z.im / 2 < w.im := hw
      simp only [div_one]
      nlinarith [Real.pi_pos]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_pow, norm_mul, norm_pow,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    gcongr
  · refine Summable.of_norm_bounded
      (ModularForm.hasSum_qExpansion (f := f) one_pos h1 z).summable.norm fun n => ?_
    rw [CuspForm.eichlerQExpansion, PowerSeries.coeff_mk, norm_mul, norm_mul, norm_div]
    gcongr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) (Nat.one_le_cast.2 hn)

/-- Every primitive of `2πi f` differs from the Eichler integral by a constant. -/
theorem sub_eq_eichlerIntegral_sub (f : CuspForm (Gamma0 N) 2) {F : ℂ → ℂ}
    (hF : ∀ u : ℍ, HasDerivAt F (2 * Real.pi * I * f u) u) (z w : ℍ) :
    F z - F w = f.eichlerIntegral z - f.eichlerIntegral w := by
  have hd : ∀ u : ℍ, HasDerivAt (fun v => F v - f.eichlerIntegral (ofComplex v)) 0 u := fun u =>
    ((hF u).sub (hasDerivAt_eichlerIntegral f u)).congr_deriv (sub_self _)
  have hc := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun v hv => (hd ⟨v, hv⟩).differentiableAt.differentiableWithinAt)
    (fun v hv => (hd ⟨v, hv⟩).deriv) z.im_pos w.im_pos
  simp only [ofComplex_apply] at hc
  linear_combination hc

variable {f : CuspForm (Gamma0 N) 2} {g : CuspForm (Gamma0 M) 2} {α : GL (Fin 2) ℝ}

/-- The Eichler integral of `f ∣[2] α` is that of `f` at `α z`, up to a constant. -/
theorem eichlerIntegral_smul_sub (hα : 0 < α.val.det) (h : ⇑g = ⇑f ∣[(2 : ℤ)] α) (z w : ℍ) :
    f.eichlerIntegral (α • z) - f.eichlerIntegral (α • w) =
      g.eichlerIntegral z - g.eichlerIntegral w := by
  have key := sub_eq_eichlerIntegral_sub g (F := fun v => f.eichlerIntegral (α • ofComplex v))
    (fun u => ?_) z w
  · simpa only [ofComplex_apply] using key
  have hu := HasDerivAt.comp (u : ℂ) (h₂ := fun w => f.eichlerIntegral (ofComplex w))
    (h := fun v => ((α • ofComplex v : ℍ) : ℂ))
    (by rw [ofComplex_apply]; exact hasDerivAt_eichlerIntegral f (α • u))
    (hasStrictDerivAt_smul hα u).hasDerivAt
  simp only [Function.comp_def, ofComplex_apply] at hu
  refine hu.congr_deriv ?_
  have hdet : α.det.val = α.val.det := Matrix.GeneralLinearGroup.val_det_apply α
  have hσ : σ α (f (α • u)) = f (α • u) := by simp [σ, hdet, hα]
  rw [h, ModularForm.slash_apply, hσ, hdet, abs_of_pos hα, show (2 : ℤ) - 1 = 1 by norm_num,
    zpow_one, zpow_neg]
  norm_cast
  ring

/-- The period of `γ ∈ Γ₀(N)` may be computed at any base point. -/
theorem eichlerIntegral_smul_sub_self (f : CuspForm (Gamma0 N) 2) (γ : Gamma0 N) (z : ℍ) :
    f.eichlerIntegral ((γ : SL(2, ℤ)) • z) - f.eichlerIntegral z = f.eichlerPeriod γ := by
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    simp
  have h : f.eichlerIntegral ((γ : SL(2, ℤ)) • z) -
      f.eichlerIntegral ((γ : SL(2, ℤ)) • UpperHalfPlane.I) =
        f.eichlerIntegral z - f.eichlerIntegral UpperHalfPlane.I :=
    eichlerIntegral_smul_sub hdet
      (SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ γ.2)).symm z _
  rw [CuspForm.eichlerPeriod]
  linear_combination h

/-- The period is additive in `γ`. -/
theorem eichlerPeriod_mul (f : CuspForm (Gamma0 N) 2) (γ δ : Gamma0 N) :
    f.eichlerPeriod (γ * δ) = f.eichlerPeriod γ + f.eichlerPeriod δ := by
  rw [← eichlerIntegral_smul_sub_self f (γ * δ) UpperHalfPlane.I,
    ← eichlerIntegral_smul_sub_self f δ UpperHalfPlane.I,
    ← eichlerIntegral_smul_sub_self f γ ((δ : SL(2, ℤ)) • UpperHalfPlane.I), Subgroup.coe_mul,
    mul_smul]
  ring

/-- The period of an element that acts as a translation by an integer vanishes. -/
theorem eichlerPeriod_eq_zero (f : CuspForm (Gamma0 N) 2) {γ : Gamma0 N} (n : ℤ)
    (h : (((γ : SL(2, ℤ)) • UpperHalfPlane.I : ℍ) : ℂ) = UpperHalfPlane.I + n) :
    f.eichlerPeriod γ = 0 := by
  rw [CuspForm.eichlerPeriod, CuspForm.eichlerIntegral, CuspForm.eichlerIntegral, h]
  have hq : Function.Periodic.qParam 1 ((UpperHalfPlane.I : ℂ) + n) =
      Function.Periodic.qParam 1 UpperHalfPlane.I := by
    refine exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    push_cast
    ring
  rw [hq, sub_self]

/-- The functional `f ↦ C_f(γ)` on the cusp forms of weight two. -/
def periodFunctional (γ : Gamma0 N) : Module.Dual ℂ (CuspForm (Gamma0 N) 2) where
  toFun f := f.eichlerPeriod γ
  map_add' f g := by
    have h := sub_eq_eichlerIntegral_sub (f + g) (fun u => by
      have h := (hasDerivAt_eichlerIntegral f u).add (hasDerivAt_eichlerIntegral g u)
      exact h.congr_deriv (by rw [add_apply]; ring))
      ((γ : SL(2, ℤ)) • UpperHalfPlane.I) UpperHalfPlane.I
    simp only [Pi.add_apply, ofComplex_apply] at h
    simp only [CuspForm.eichlerPeriod]
    linear_combination -h
  map_smul' c f := by
    have h := sub_eq_eichlerIntegral_sub (c • f) (fun u => by
      have h := (hasDerivAt_eichlerIntegral f u).const_mul c
      exact h.congr_deriv (by rw [smul_apply, smul_eq_mul]; ring))
      ((γ : SL(2, ℤ)) • UpperHalfPlane.I) UpperHalfPlane.I
    simp only [ofComplex_apply] at h
    simp only [CuspForm.eichlerPeriod, RingHom.id_apply, smul_eq_mul]
    linear_combination -h

/-- The functional of a period at `f` is the period of `f`. -/
theorem periodFunctional_apply (γ : Gamma0 N) (f : CuspForm (Gamma0 N) 2) :
    periodFunctional γ f = f.eichlerPeriod γ :=
  rfl

/-- The functional of a period is additive in `γ`. -/
theorem periodFunctional_mul (γ δ : Gamma0 N) :
    periodFunctional (γ * δ) = periodFunctional γ + periodFunctional δ :=
  LinearMap.ext fun f => eichlerPeriod_mul f γ δ

/-- The periods as a homomorphism from `Γ₀(N)`. -/
def periodHom (N : ℕ) : Gamma0 N →* Multiplicative (Module.Dual ℂ (CuspForm (Gamma0 N) 2)) :=
  .mk' (fun γ => Multiplicative.ofAdd (periodFunctional γ)) fun γ δ => by
    rw [periodFunctional_mul, ofAdd_add]

/-- The lattice of periods consists of the periods themselves. -/
theorem mem_jacobianPeriodLattice_iff {φ : Module.Dual ℂ (CuspForm (Gamma0 N) 2)} :
    φ ∈ ModularCurve.jacobianPeriodLattice N ↔ ∃ γ, periodFunctional γ = φ := by
  refine ⟨fun hφ => ?_, ?_⟩
  · induction hφ using AddSubgroup.closure_induction with
    | mem φ h =>
      obtain ⟨γ, hγ⟩ := h
      exact ⟨γ, LinearMap.ext fun f => (hγ f).symm⟩
    | zero => exact ⟨1, congrArg Multiplicative.toAdd (map_one (periodHom N))⟩
    | add φ ψ _ _ h h' =>
      obtain ⟨γ, rfl⟩ := h
      obtain ⟨δ, rfl⟩ := h'
      exact ⟨γ * δ, periodFunctional_mul γ δ⟩
    | neg φ _ h =>
      obtain ⟨γ, rfl⟩ := h
      exact ⟨γ⁻¹, congrArg Multiplicative.toAdd (map_inv (periodHom N) γ)⟩
  · rintro ⟨γ, rfl⟩
    exact AddSubgroup.subset_closure ⟨γ, fun f => rfl⟩

/-- If `g = f ∣[2] α`, then the period of `g` at `γ` is that of `f` at `δ`, where `α γ = δ α`. -/
theorem eichlerPeriod_slash (hα : 0 < α.val.det) (h : ⇑g = ⇑f ∣[(2 : ℤ)] α) {γ : Gamma0 M}
    {δ : Gamma0 N} (hγ : α * Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) =
      Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)) * α) :
    g.eichlerPeriod γ = f.eichlerPeriod δ := by
  have he : α • (γ : SL(2, ℤ)) • UpperHalfPlane.I = (δ : SL(2, ℤ)) • α • UpperHalfPlane.I := by
    have h' := congrArg (· • UpperHalfPlane.I) hγ
    simp only [mul_smul] at h'
    exact h'
  rw [← eichlerIntegral_smul_sub_self f δ (α • UpperHalfPlane.I), ← he,
    eichlerIntegral_smul_sub hα h, CuspForm.eichlerPeriod]

/-- The transpose of `f ↦ f ∣[2] α` maps the lattice of periods of level `M` into that of level
`N`, if `α Γ₀(M) α⁻¹` lies in `Γ₀(N)`. -/
theorem comp_mem_jacobianPeriodLattice
    {L : CuspForm (Gamma0 N) 2 →ₗ[ℂ] CuspForm (Gamma0 M) 2} (hα : 0 < α.val.det)
    (hL : ∀ f, ⇑(L f) = ⇑f ∣[(2 : ℤ)] α)
    (hΓ : ∀ γ : Gamma0 M, ∃ δ : Gamma0 N, α * Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) =
      Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)) * α)
    {φ : Module.Dual ℂ (CuspForm (Gamma0 M) 2)} (hφ : φ ∈ ModularCurve.jacobianPeriodLattice M) :
    φ ∘ₗ L ∈ ModularCurve.jacobianPeriodLattice N := by
  obtain ⟨γ, rfl⟩ := mem_jacobianPeriodLattice_iff.1 hφ
  obtain ⟨δ, hδ⟩ := hΓ γ
  exact mem_jacobianPeriodLattice_iff.2
    ⟨δ, LinearMap.ext fun f => (eichlerPeriod_slash hα (hL f) hδ).symm⟩

/-- Conjugation by `w_N = (0 -1; N 0)` preserves `Γ₀(N)`. -/
theorem exists_fricke_mul_eq (hα : α.val = !![0, -1; (N : ℝ), 0]) (γ : Gamma0 N) :
    ∃ δ : Gamma0 N, α * Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) =
      Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)) * α := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 γ.2)
  have hdet := (γ : SL(2, ℤ)).det_coe
  rw [Matrix.det_fin_two] at hdet
  obtain ⟨δ, hδ⟩ : ∃ δ : SL(2, ℤ), (δ : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(γ : SL(2, ℤ)) 1 1, -c; -(N * (γ : SL(2, ℤ)) 0 1), (γ : SL(2, ℤ)) 0 0] :=
    ⟨⟨_, by
      rw [Matrix.det_fin_two_of]
      linear_combination hdet + (γ : SL(2, ℤ)) 0 1 * hc⟩, rfl⟩
  refine ⟨⟨δ, Gamma0_mem.2 (by simp [hδ])⟩, ?_⟩
  have hc' : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℝ) = N * c := by exact_mod_cast hc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hα, Matrix.mul_apply, Fin.sum_univ_two, hc', hδ, mul_comm]

/-- Conjugation by `(e 0; 0 1)` maps `Γ₀(M)` into `Γ₀(N)`, if `N e` divides `M`. -/
theorem exists_diagonal_mul_eq {e : ℕ} (hM : N * e ∣ M)
    (hα : α.val = !![(e : ℝ), 0; 0, 1]) (γ : Gamma0 M) :
    ∃ δ : Gamma0 N, α * Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) =
      Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)) * α := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 γ.2)
  obtain ⟨k, rfl⟩ := hM
  have hdet := (γ : SL(2, ℤ)).det_coe
  rw [Matrix.det_fin_two] at hdet
  push_cast at hc
  obtain ⟨δ, hδ⟩ : ∃ δ : SL(2, ℤ), (δ : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(γ : SL(2, ℤ)) 0 0, e * (γ : SL(2, ℤ)) 0 1; N * k * c, (γ : SL(2, ℤ)) 1 1] :=
    ⟨⟨_, by
      rw [Matrix.det_fin_two_of]
      linear_combination hdet + (γ : SL(2, ℤ)) 0 1 * hc⟩, rfl⟩
  refine ⟨⟨δ, Gamma0_mem.2 (by simp [hδ])⟩, ?_⟩
  have hc' : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℝ) = N * e * k * c := by exact_mod_cast hc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hα, Matrix.mul_apply, Fin.sum_univ_two, hc', hδ, mul_comm, mul_left_comm, mul_assoc]

end ComplementaryLemmas.WeightTwoPeriods

end
