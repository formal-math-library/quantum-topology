/-
The restricted perturbations of the Seiberg-Witten equations are given by a de Rham class.
-/
import Canon.Lemmas.Manifold.FrameHodge.Lattice
import Canon.Lemmas.SeibergWitten.Chambers.Wall
import Canon.Lemmas.SeibergWitten.ChernFormCurvature

/-!
# The wall of the Seiberg-Witten equations is a de Rham class

On a closed oriented three-manifold, of any first Betti number, a closed two-form `η` of class
`L²_k` is a restricted perturbation for the spin-c structure `σ` of a smooth field without zeros
exactly when its de Rham class is not `2π c₁(σ)`.  Classes are compared by their products with
closed one-forms.

## Main statements

* `Checks.SeibergWittenValues.mem_restrictedPerturbations_iff_class`
-/

universe u

open Set MeasureTheory Manifold Manifold.FrameHodge Module SeibergWitten
open scoped Manifold ContDiff Real

namespace Checks.SeibergWittenValues

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {v : (x : M) → TangentSpace I x} {k : ℕ}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Restricted perturbations are those whose class is not `2π c₁(σ)`.** -/
theorem mem_restrictedPerturbations_iff_class (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0)
    (hη : η ∈ closedTwoForms he k) :
    η ∈ restrictedPerturbations he v k ↔
      ∃ θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ,
        IsSmoothForm I θ ∧ Manifold.extDeriv I θ = 0 ∧
          integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) θ η) ≠
            2 * π * integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) θ
              (detChernForm he v)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hd := contMDiff_direction he v hv hv0
  obtain ⟨hw, hwc⟩ := memLp_wallForm_and_closed he hv hv0 hη
  -- the difference of the two products is the pairing with the wall form
  have key : ∀ θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I θ →
      2 * π * integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) θ (detChernForm he v)) -
          integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) θ η) =
        ∫ x, ∑ i, wallForm he v η x i * θ x ![e i x] ∂frameVolume e := fun θ hθ => by
    have hθc : ∀ i, Continuous fun x => θ x ![e i x] := fun i =>
      (hθ.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i))).continuous
    have hfun : ∀ i x, (fun _ : Fin 1 => e i x) = ![e i x] := fun i x => funext fun j => by
      fin_cases j
      rfl
    have hval : ∀ x i, 2 * π * detChernForm he v x ![e (i + 1) x, e (i + 2) x] =
        areaComponent e (direction he v) (i + 1) (i + 2) x := fun x i => by
      rw [detChernForm_apply_frame he v x (hd.mdifferentiableAt (by simp))]
      simp only [curvature, areaComponent, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      field_simp
      ring
    have hc : Continuous fun x => ∑ i, θ x ![e i x] *
        detChernForm he v x ![e (i + 1) x, e (i + 2) x] := by
      refine continuous_finsetSum _ fun i _ => (hθc i).mul ?_
      refine (((contMDiff_areaComponent he hd (i + 1) (i + 2)).continuous).const_mul
        (2 * π)⁻¹).congr fun x => ?_
      rw [← hval x i, inv_mul_cancel_left₀ (by positivity)]
    have hi : Integrable (fun x => ∑ i, θ x ![e i x] * η x ![e (i + 1) x, e (i + 2) x])
        (frameVolume e) := integrable_finsetSum _ fun i _ =>
      ((hθc i).memLp_of_hasCompactSupport (p := 2)
        (HasCompactSupport.of_compactSpace _)).integrable_mul ((hη.1 _ _).memLp)
    have hci := hc.integrable_of_hasCompactSupport (μ := frameVolume e)
      (HasCompactSupport.of_compactSpace _)
    rw [integral_wedgeOne_eq_integral_frameVolume I o he ho θ η (by simpa only [hfun] using hi),
      integral_wedgeOne_eq_integral_frameVolume I o he ho θ _ (by simpa only [hfun] using hci)]
    simp only [hfun]
    rw [← integral_const_mul, ← integral_sub (hci.const_mul _) hi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, wallForm, ← hval]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hP : η ∈ restrictedPerturbations he v k ↔ ∃ b ∈ harmonicForms he,
      wallCoord he v η b ≠ 0 := by
    refine (and_iff_right hη).trans ?_
    rw [exists_reducible_iff_wallCoord he hv hv0 hη]
    simp only [not_forall, exists_prop]
  rw [hP]
  constructor
  · rintro ⟨b, hb, hne⟩
    have hbs : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => b x i :=
      contMDiff_pi_space.1 (contMDiff_and_signature_eq_zero hb).1
    refine ⟨ofFrame he fun i x => b x i, isSmoothForm_ofFrame he hbs,
      extDeriv_ofFrame_eq_zero he hbs ((mem_harmonicForms he).1 hb).2.1, fun h => hne ?_⟩
    have h1 := key _ (isSmoothForm_ofFrame he hbs)
    rw [h, sub_self] at h1
    simpa only [wallCoord, ofFrame_apply_frame] using h1.symm
  · rintro ⟨θ, hθ, hcl, hne⟩
    by_contra! h0
    refine hne (sub_eq_zero.1 ?_).symm
    rw [key θ hθ]
    obtain ⟨n, h, hh, horth, hexp⟩ := exists_harmonic_basis he
    obtain ⟨Φ, -, -, -, hsurj, hval⟩ := exists_harmonicClassMap he hh horth hexp
    obtain ⟨w, f, hf, hθf⟩ := hsurj θ hθ hcl
    have hb : (fun x i => ∑ j, w j * h j x i) ∈ harmonicForms he := by
      have heq : (fun x i => ∑ j, w j * h j x i) = ∑ j, w j • h j := by
        funext x i
        simp [Finset.sum_apply]
      rw [heq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hh j)
    have hθi : ∀ x i, θ x ![e i x] = ∑ j, w j * h j x i + frameDeriv e i f x := fun x i => by
      rw [hθf x (e i x), ← hval w x i]
      congr 2
      funext j
      fin_cases j
      rfl
    have i1 := Chambers.integrable_sum_mul_harmonic hw hb
    have i2 : Integrable (fun x => ∑ i, wallForm he v η x i * frameDeriv e i f x)
        (frameVolume e) := integrable_finsetSum _ fun i _ =>
      (memLp_pi_iff.1 hw i).integrable_mul
        ((contMDiff_pi_space.1 (contMDiff_frameDeriv_pi he hf) i).continuous
          |>.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _))
    simp only [hθi, mul_add, Finset.sum_add_distrib]
    rw [integral_add i1 i2]
    simp only [mul_comm (wallForm _ _ _ _ _) (frameDeriv _ _ _ _)]
    rw [hwc f hf, add_zero]
    exact h0 _ hb

end Checks.SeibergWittenValues
