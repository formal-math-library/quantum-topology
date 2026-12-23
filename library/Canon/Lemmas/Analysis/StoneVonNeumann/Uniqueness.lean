import Canon.Lemmas.Analysis.StoneVonNeumann.Gaussian
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Stone–von Neumann theorem

Two irreducible Weyl systems over one finite-dimensional symplectic space are unitarily
equivalent, the equivalence is unique up to a phase, and an operator that commutes with an
irreducible system is a scalar. Irreducibility is used in the form: every nonzero vector is
cyclic.

## Main results

* `WeylSystem.exists_groundVector`: the vector fixed by the Gaussian average.
* `WeylSystem.exists_linearIsometryEquiv`: the equivalence.
* `WeylSystem.exists_eq_smul_of_commute`: the commutant is trivial.
* `WeylSystem.exists_eq_smul_of_intertwines`: uniqueness of the equivalence.
-/

open MeasureTheory Complex
open scoped InnerProductSpace

noncomputable section

namespace WeylSystem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {J : V →ₗᵢ[ℝ] V}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {W : V → H →L[ℂ] H} {W' : V → H' →L[ℂ] H'}

/-- Every nonzero vector is cyclic for the family. -/
def IsIrreducible (W : V → H →L[ℂ] H) : Prop :=
  ∀ x : H, x ≠ 0 → Dense (Submodule.span ℂ (Set.range fun u => W u x) : Set H)

/-- A ground vector: a unit vector `Ω` fixed up to the positive scalar by the Gaussian average,
whose line is the image of that average and whose expectation values are the Gaussian weights. -/
theorem exists_groundVector [Nontrivial H] (hW : IsWeylSystem J W) (hJ : ∀ v, J (J v) = -v)
    (hirr : IsIrreducible W) :
    ∃ Ω : H, ⟪Ω, Ω⟫_ℂ = 1 ∧ gaussianAverage hW Ω = constant V • Ω ∧
      (∀ u, ⟪Ω, W u Ω⟫_ℂ = weight u) ∧
      ∀ y, ∃ r : ℂ, gaussianAverage hW y = r • Ω := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  obtain ⟨u₀, hu₀⟩ : ∃ u, gaussianAverage hW (W u x) ≠ 0 := by
    by_contra hne
    exact hx (eq_zero_of_forall_gaussianAverage hW hJ fun u => by simpa using not_exists.1 hne u)
  set y₀ := gaussianAverage hW (W u₀ x) with hy₀
  have hsq : ∀ z, gaussianAverage hW (gaussianAverage hW z) = constant V • gaussianAverage hW z :=
    fun z => by
      have h := gaussianAverage_mul_mul hW hJ 0 z
      rwa [hW.apply_zero, weight, norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero,
        Complex.exp_zero, mul_one] at h
  obtain ⟨Ω, hn, hΩfix⟩ : ∃ Ω : H, ⟪Ω, Ω⟫_ℂ = 1 ∧ gaussianAverage hW Ω = constant V • Ω := by
    refine ⟨((‖y₀‖ : ℂ)⁻¹) • y₀, ?_, by rw [map_smul, hy₀, hsq, smul_comm]⟩
    have h0 : (‖y₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu₀)
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, map_inv₀,
      Complex.conj_ofReal]
    field_simp
    rfl
  have hc : (starRingEnd ℂ) (constant V) = constant V := by
    have h := inner_gaussianAverage hW hJ Ω Ω
    rwa [hΩfix, inner_smul_left, inner_smul_right, hn, mul_one, mul_one] at h
  have hcc : constant V * constant V ≠ 0 := mul_ne_zero constant_ne_zero constant_ne_zero
  have key : ∀ u z, gaussianAverage hW z = constant V • z →
      ⟪Ω, W u z⟫_ℂ = weight u * ⟪Ω, z⟫_ℂ := by
    intro u z hz
    refine mul_left_cancel₀ hcc ?_
    calc constant V * constant V * ⟪Ω, W u z⟫_ℂ
        = ⟪gaussianAverage hW Ω, W u (gaussianAverage hW z)⟫_ℂ := by
          rw [hΩfix, hz, map_smul, inner_smul_left, inner_smul_right, hc, mul_assoc]
      _ = ⟪Ω, gaussianAverage hW (W u (gaussianAverage hW z))⟫_ℂ :=
          inner_gaussianAverage hW hJ _ _
      _ = _ := by
          rw [gaussianAverage_mul_mul hW hJ, hz, inner_smul_right, inner_smul_right]
          ring
  refine ⟨Ω, hn, hΩfix, fun u => by rw [key u Ω hΩfix, hn, mul_one],
    fun y => ⟨⟪Ω, gaussianAverage hW y⟫_ℂ, ?_⟩⟩
  set z := gaussianAverage hW y - ⟪Ω, gaussianAverage hW y⟫_ℂ • Ω with hz
  have hzfix : gaussianAverage hW z = constant V • z := by
    rw [hz, map_sub, map_smul, hsq, hΩfix, smul_sub, smul_comm]
  have hzorth : ⟪Ω, z⟫_ℂ = 0 := by rw [hz, inner_sub_right, inner_smul_right, hn, mul_one, sub_self]
  have hΩ0 : Ω ≠ 0 := fun h => by simp [h] at hn
  have hall : ∀ w ∈ Submodule.span ℂ (Set.range fun u => W u Ω), ⟪w, z⟫_ℂ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, rfl⟩ := hw
      rw [hW.inner_map hJ, key _ _ hzfix, hzorth, mul_zero]
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [inner_smul_left, ha, mul_zero]
  have hz0 : z = 0 := by
    have hcl : (fun w : H => ⟪w, z⟫_ℂ) = fun _ => 0 :=
      Continuous.ext_on (hirr Ω hΩ0) (continuous_id.inner continuous_const) continuous_const hall
    exact inner_self_eq_zero.1 (congrFun hcl z)
  exact sub_eq_zero.1 hz0

/-- **Stone–von Neumann.** Two irreducible Weyl systems over one symplectic space are unitarily
equivalent. -/
theorem exists_linearIsometryEquiv [Nontrivial H] [Nontrivial H'] (hW : IsWeylSystem J W)
    (hW' : IsWeylSystem J W') (hJ : ∀ v, J (J v) = -v) (hirr : IsIrreducible W)
    (hirr' : IsIrreducible W') :
    ∃ T : H ≃ₗᵢ[ℂ] H', ∀ u x, T (W u x) = W' u (T x) := by
  obtain ⟨Ω, hn, -, hexp, -⟩ := exists_groundVector hW hJ hirr
  obtain ⟨Ω', hn', -, hexp', -⟩ := exists_groundVector hW' hJ hirr'
  let L := Finsupp.linearCombination ℂ fun u => W u Ω
  let L' := Finsupp.linearCombination ℂ fun u => W' u Ω'
  have hd : DenseRange L := by
    have h := hirr Ω fun h => by simp [h] at hn
    rwa [← Finsupp.range_linearCombination, LinearMap.coe_range] at h
  have hd' : DenseRange L' := by
    have h := hirr' Ω' fun h => by simp [h] at hn'
    rwa [← Finsupp.range_linearCombination, LinearMap.coe_range] at h
  have hgram : ∀ u v, ⟪W' u Ω', W' v Ω'⟫_ℂ = ⟪W u Ω, W v Ω⟫_ℂ := fun u v => by
    rw [hW'.inner_map hJ, hW.inner_map hJ, hW'.mul, hW.mul, inner_smul_right, inner_smul_right,
      hexp, hexp']
  have hnorm : ∀ f : V →₀ ℂ, ‖L' ((LinearEquiv.refl ℂ (V →₀ ℂ)) f)‖ = ‖L f‖ := by
    intro f
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
    congr 2
    simp only [L, L', LinearEquiv.refl_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right, hgram]
  let T := (LinearEquiv.refl ℂ (V →₀ ℂ)).extendOfIsometry L L' hd hd' hnorm
  have hT : ∀ f, T (L f) = L' f := fun f => by
    simp only [T, LinearEquiv.extendOfIsometry_eq, LinearEquiv.refl_apply]
  have hT1 : ∀ u, T (W u Ω) = W' u Ω' := fun u => by
    simpa [L, L'] using hT (Finsupp.single u 1)
  refine ⟨T, fun u x => congrFun
    (DenseRange.equalizer hd (T.continuous.comp (W u).continuous)
      ((W' u).continuous.comp T.continuous) (funext fun f => ?_)) x⟩
  simp only [Function.comp_apply]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v r => simp [L, hT1, hW.mul, hW'.mul, smul_comm r]

/-- An operator that commutes with an irreducible Weyl system is a scalar. -/
theorem exists_eq_smul_of_commute (hW : IsWeylSystem J W) (hJ : ∀ v, J (J v) = -v)
    (hirr : IsIrreducible W) (T : H →L[ℂ] H) (hT : ∀ u x, T (W u x) = W u (T x)) :
    ∃ r : ℂ, ∀ x, T x = r • x := by
  rcases subsingleton_or_nontrivial H with hs | hs
  · exact ⟨0, fun x => Subsingleton.elim _ _⟩
  obtain ⟨Ω, hn, hfix, -, hline⟩ := exists_groundVector hW hJ hirr
  have hcomm : gaussianAverage hW (T Ω) = T (gaussianAverage hW Ω) := by
    rw [gaussianAverage_apply, gaussianAverage_apply,
      ← ContinuousLinearMap.integral_comp_comm _ (hW.integrable Ω)]
    simp only [map_smul, hT]
  obtain ⟨r, hr⟩ := hline (T Ω)
  rw [hcomm, hfix, map_smul] at hr
  set q := (constant V)⁻¹ * r
  have hTΩ : T Ω = q • Ω := by
    rw [mul_smul, ← hr, smul_smul, inv_mul_cancel₀ constant_ne_zero, one_smul]
  refine ⟨q, fun x => congrFun
    (Continuous.ext_on (hirr Ω fun h => by simp [h] at hn) T.continuous
      (continuous_const_smul q) fun w hw => ?_) x⟩
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨u, rfl⟩ := hw; rw [hT, hTΩ, map_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul c a _ ha => rw [map_smul, ha, smul_comm]

omit [CompleteSpace H'] in
/-- Two equivalences of an irreducible Weyl system with another system differ by a phase. -/
theorem exists_eq_smul_of_intertwines [Nontrivial H] (hW : IsWeylSystem J W)
    (hJ : ∀ v, J (J v) = -v) (hirr : IsIrreducible W) (T₁ T₂ : H ≃ₗᵢ[ℂ] H')
    (h₁ : ∀ u x, T₁ (W u x) = W' u (T₁ x)) (h₂ : ∀ u x, T₂ (W u x) = W' u (T₂ x)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, T₂ x = z • T₁ x := by
  obtain ⟨z, hz⟩ := exists_eq_smul_of_commute hW hJ hirr
    (T₁.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      T₂.toContinuousLinearEquiv.toContinuousLinearMap) fun u x => by
        change T₁.symm (T₂ (W u x)) = W u (T₁.symm (T₂ x))
        refine T₁.injective ?_
        rw [h₁, T₁.apply_symm_apply, T₁.apply_symm_apply, h₂]
  have hz' : ∀ x, T₂ x = z • T₁ x := fun x => by
    have h := congrArg T₁ (hz x)
    rw [map_smul] at h
    exact (T₁.apply_symm_apply _).symm.trans h
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  refine ⟨z, ?_, hz'⟩
  have h := congrArg norm (hz' x)
  rw [norm_smul, T₁.norm_map, T₂.norm_map] at h
  exact (mul_eq_right₀ (norm_ne_zero_iff.2 hx)).1 h.symm

end WeylSystem
