/-
The parity of the turns of a vector field at the punctures of a surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.IndexSum
import Canon.Lemmas.Manifold.AlmostComplexShear

/-!
# The parity of the turns of vector fields

The index of a complex linear operator is even.  On a punctured surface some complex linear operator
of Cauchy–Riemann type has limits of index one at all punctures.  So the turns of a vector field
without zeros at the punctures, taken with the signs of the ends, have as sum a number of the parity
of the number of punctures.

## Main results

* `FarFloer.Taubes.HasIndexOn.even`: the index of complex linear operators.
* `FarFloer.Taubes.IsSurfaceField.even_sum`: the turns of a vector field.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold3 Module Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace FarFloer.Taubes

section Linear

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

/-- A linear map that commutes with complex structures has an even index. -/
theorem HasLinearIndex.even {f : A →ₗ[ℝ] B} {k : ℤ} (h : HasLinearIndex f k) {i : A →ₗ[ℝ] A}
    {j : B →ₗ[ℝ] B} (hi : ∀ a, i (i a) = -a) (hj : ∀ b, j (j b) = -b)
    (hf : ∀ a, f (i a) = j (f a)) : Even k := by
  obtain ⟨_, _, rfl⟩ := h
  have h1 : ∀ a ∈ f.ker, i a ∈ f.ker := fun a ha => by
    rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.1 ha, map_zero]
  have h2 : f.range ≤ f.range.comap j := by
    rintro _ ⟨a, rfl⟩
    exact ⟨i a, hf a⟩
  have h3 := (i.restrict h1).even_finrank_of_comp_self_eq_neg_id
    (LinearMap.ext fun a => Subtype.ext (hi a))
  have h4 := (Submodule.mapQ _ _ j h2).even_finrank_of_comp_self_eq_neg_id
    (Submodule.linearMap_qext _ (LinearMap.ext fun b => by simp [hj]))
  exact ((Int.even_coe_nat _).2 h3).sub ((Int.even_coe_nat _).2 h4)

/-- An operator that commutes with a complex structure has an even index. -/
theorem HasIndexOn.even {W : Submodule ℝ A} {D : A → A} {k : ℤ} (h : HasIndexOn W D k)
    {j : A →ₗ[ℝ] A} (hj : ∀ a, j (j a) = -a) (hW : ∀ a ∈ W, j a ∈ W)
    (hD : ∀ a ∈ W, D (j a) = j (D a)) : Even k := by
  obtain ⟨hl, h⟩ := h
  let i := j.restrict hW
  have hi : ∀ a ∈ W.comap (hl.mk' _), i a ∈ W.comap (hl.mk' _) := fun a ha => by
    change D (j a) ∈ W
    rw [hD a a.2]
    exact hW _ ha
  exact h.even (i := i.restrict hi) (j := i) (fun a => Subtype.ext (Subtype.ext (hj a.1.1)))
    (fun a => Subtype.ext (hj a.1)) fun a => Subtype.ext (hD _ a.1.2)

end Linear

/-- The constant loop of half a turn has the index one. -/
theorem hasLoopIndex_pi : HasLoopIndex (fun _ => Real.pi • ContinuousLinearMap.id ℝ ℂ) 1 := by
  have hA : IsSymmetricLoop fun _ : ℝ => Real.pi • ContinuousLinearMap.id ℝ ℂ :=
    ⟨contDiff_const, fun _ => rfl, fun _ v w => by
      change ⟪Real.pi • v, w⟫ = ⟪v, Real.pi • w⟫
      rw [real_inner_smul_left, real_inner_smul_right]⟩
  let Φ (t : ℝ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (exp (Real.pi * t * I))
  have h0 : Φ 0 = .id ℝ ℂ := by ext1; simp [Φ]
  have hΦ (t : ℝ) : HasDerivAt Φ
      (I • (Real.pi • ContinuousLinearMap.id ℝ ℂ).comp (Φ t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => exp (Real.pi * t * I))
        (exp (Real.pi * t * I) * (Real.pi * I)) t := by
      have h2 : HasDerivAt (fun t : ℝ => (Real.pi * t * I : ℂ)) (Real.pi * I) t := by
        simpa using ((ofRealCLM.hasDerivAt (x := t)).const_mul (Real.pi : ℂ)).mul_const I
      exact h2.cexp
    refine ((ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp_hasDerivAt t h1).congr_deriv ?_
    ext1 w
    change exp (Real.pi * t * I) * (Real.pi * I) * w =
      I * (Real.pi • (exp (Real.pi * t * I) * w))
    rw [real_smul]
    ring
  have hturn (v : ℂ) (hv : v ≠ 0) : turns Φ 1 v = 1 / 2 := by
    rw [turns_eq zero_le_one (φ := fun t => arg v + Real.pi * t) (by fun_prop) fun t _ =>
      ⟨‖v‖, norm_pos_iff.2 hv, ?_⟩]
    · field_simp
      ring
    · change exp (Real.pi * t * I) * v = _
      nth_rw 1 [← norm_mul_exp_arg_mul_I v]
      rw [mul_left_comm, ← exp_add]
      congr 2
      push_cast
      ring
  obtain ⟨v, hv, h1⟩ := exists_turns_eq_minTurns hA h0 hΦ
  obtain ⟨w, hw, h2⟩ := exists_turns_eq_maxTurns hA h0 hΦ
  refine (hasLoopIndex_odd_iff hA h0 hΦ (k := 0)).2 ?_
  rw [← h1, ← h2, hturn v hv, hturn w hw]
  norm_num

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ}

/-- **The parity of the turns**: those of a vector field without zeros on a punctured surface have,
with the signs of the ends, a sum of the parity of the number of punctures. -/
theorem IsSurfaceField.even_sum [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) :
    Even (∑ p ∈ v.punctures, (σ p : ℤ) * (1 - l p)) := by
  let A (_ : v.Domain) (_ : ℝ) : ℂ →L[ℝ] ℂ := Real.pi • ContinuousLinearMap.id ℝ ℂ
  obtain ⟨T, hT, -⟩ := exists_isSurfacePotential σ l (A := A) fun _ _ => hasLoopIndex_pi.1
  -- the complex linear part of the potential
  let L : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ →L[ℝ] ℂ := (1 / 2 : ℝ) • (.id ℝ _ -
    (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (ContinuousLinearMap.mul ℝ ℂ I)).comp
      ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (ContinuousLinearMap.mul ℝ ℂ I)))
  have hL (B : ℂ →L[ℝ] ℂ) (w : ℂ) : L B w = (B w - I * B (I * w)) / 2 := by
    change (1 / 2 : ℝ) • (B w - I * B (I * w)) = _
    rw [real_smul]
    push_cast
    ring
  have hLI (B : ℂ →L[ℝ] ℂ) (w : ℂ) : L B (I * w) = I * L B w := by
    have h1 : I * (I * w) = -w := by rw [← mul_assoc, I_mul_I, neg_one_mul]
    rw [hL, hL, h1, map_neg]
    linear_combination B (I * w) / 2 * I_mul_I
  have hT' : IsSurfacePotential v σ l (fun z => L (T z)) A := by
    refine ⟨L.contMDiff.comp_contMDiffOn hT.contMDiffOn, hT.isSymmetricLoop, fun p hp => ?_⟩
    have h1 := (L.continuous.tendsto 0).comp (hT.tendsto p hp)
    rw [map_zero] at h1
    refine h1.congr fun z => ?_
    ext1 w
    change L (endTurn v p (σ p) (l p) z • T z - Real.pi • .id ℝ ℂ) w =
      endTurn v p (σ p) (l p) z * L (T z) w - Real.pi • w
    rw [hL, hL]
    change (endTurn v p (σ p) (l p) z * T z w - Real.pi • w -
      I * (endTurn v p (σ p) (l p) z * T z (I * w) - Real.pi • (I * w))) / 2 = _
    rw [real_smul, real_smul]
    linear_combination Real.pi * w / 2 * I_mul_I
  have h1 := hasSurfaceIndex_iff.1 (hasSurfaceIndex_sum hX hT' fun _ _ => hasLoopIndex_pi)
  refine h1.even (j := DistribSMul.toLinearMap ℝ (v.Domain → ℂ) I) (fun f => ?_)
    (fun f hf => ⟨fun p hp => ?_, ?_, fun p hp => ?_⟩) fun f hf => funext fun z => ?_
  · ext1 z
    change I * (I * f z) = -f z
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  · change I * f p = 0
    rw [hf.1 p hp, mul_zero]
  · exact (ContinuousLinearMap.mul ℝ ℂ I).contMDiff.comp_contMDiffOn hf.2.1
  · exact ⟨fun hσ => ((hf.2.2 p hp).1 hσ).imp fun δ h => ⟨h.1, h.2.const_mul_left I⟩,
      fun hσ ε hε => ((hf.2.2 p hp).2 hσ ε hε).const_mul_left I⟩
  · by_cases hz : z ∈ v.punctures
    · change surfaceOperator v X _ _ z = I * surfaceOperator v X _ _ z
      rw [surfaceOperator_of_mem_punctures hz, surfaceOperator_of_mem_punctures hz, mul_zero]
    let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z D :=
      (mdifferentiableAt_of_contMDiffOn hf.2.1 hz).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => I * f z) z
        ((ContinuousLinearMap.mul ℝ ℂ I).comp D) :=
      (ContinuousLinearMap.mul ℝ ℂ I).hasMFDerivAt.comp z h2
    change surfaceOperator v X _ (fun z => I * f z) z = I * surfaceOperator v X _ f z
    rw [surfaceOperator_eq hz h2, surfaceOperator_eq hz h3, hLI]
    change I * D (X z) + I * (I * D (I * X z)) + I * L (T z) (f z) = _
    ring

end FarFloer.Taubes

end
