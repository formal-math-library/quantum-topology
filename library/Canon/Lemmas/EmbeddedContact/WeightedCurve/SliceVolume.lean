/-
The products of one-forms and two-forms on the slices of a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxMeasure
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RaisedForm
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SlabEnergy

/-!
# Products on the slices

The energy of a two-form in a slab is the integral of its products with the contact form on the
slices. In coordinates that take a coordinate vector to the direction of the line, the density of
the volume is the determinant of three vectors of the slice. Times the product of a one-form and a
two-form on the slice, it is the value of this product on the three vectors.

## Main definitions

* `EmbeddedContact.sliceProduct e σ τ`: the product on the slices.

## Main results

* `EmbeddedContact.slabEnergy_eq_setIntegral`: the energy in a slab.
* `EmbeddedContact.det_boxMatrix_eq`: the density of the volume.
* `EmbeddedContact.det_boxMatrix_mul_sum`: the product of a one-form and a two-form.
-/

open Complex Manifold MeasureTheory Module Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The coordinate vectors. -/
theorem coe_boxBasis : (boxBasis : Fin 4 → ℂ × ℂ) = ![(1, 0), (I, 0), (0, 1), (0, I)] := by
  funext i
  rw [boxBasis, Basis.coe_reindex, Function.comp_apply]
  simp only [Basis.prod_apply, OrthonormalBasis.coe_toBasis, coe_orthonormalBasisOneI]
  fin_cases i <;> rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The product of the one-form `σ` and the two-form `τ` on the slices. -/
def sliceProduct (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ) (q : ℝ × M) : ℝ :=
  ∑ k, σ q.2 (fun _ => e k q.2) * τ q ![(0, e (k + 1) q.2), (0, e (k + 2) q.2)]

variable [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {Φ : ℂ × ℂ → ℝ × M} {p : ℂ × ℂ}

/-- **The density of the volume** is a determinant of three vectors. -/
theorem det_boxMatrix_eq (h : boxDeriv Φ p (1, 0) = (1, 0)) : (boxMatrix he Φ p).det =
    (he.toBasisAt (mem_univ (Φ p).2)).det ![(boxDeriv Φ p (I, 0)).2, (boxDeriv Φ p (0, 1)).2,
      (boxDeriv Φ p (0, I)).2] := by
  have h0 (i : Fin 4) : boxMatrix he Φ p i 0 = if i = 0 then 1 else 0 := by
    have h1 : boxDeriv Φ p (boxBasis 0) = (1, 0) := by rw [coe_boxBasis]; exact h
    refine Fin.cases ?_ (fun k => ?_) i
    · exact congrArg Prod.fst h1
    · refine (congrArg (fun v : ℝ × Space => (he.toBasisAt (mem_univ (Φ p).2)).equivFun v.2 k)
        h1).trans ?_
      exact congrFun (map_zero (he.toBasisAt (mem_univ (Φ p).2)).equivFun) k
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0 (fun i _ hi => by simp [h0, hi])
    (by simp), h0, Basis.det_apply]
  simp only [Fin.val_zero, pow_zero, if_true, mul_one, Fin.succAbove_zero, one_mul]
  congr 1
  ext i j
  have h2 : (boxDeriv Φ p (boxBasis j.succ)).2 = ![(boxDeriv Φ p (I, 0)).2,
      (boxDeriv Φ p (0, 1)).2, (boxDeriv Φ p (0, I)).2] j := by
    rw [coe_boxBasis]
    fin_cases j <;> rfl
  exact congrArg (fun v => (he.toBasisAt (mem_univ (Φ p).2)).repr v i) h2

/-- **The product of a one-form and a two-form** on the slices, in coordinates. -/
theorem det_boxMatrix_mul_sum (h : boxDeriv Φ p (1, 0) = (1, 0)) (a : Space [⋀^Fin 1]→L[ℝ] ℝ)
    (η : Space [⋀^Fin 2]→L[ℝ] ℝ) {u v w : Space} (hu : (boxDeriv Φ p (I, 0)).2 = u)
    (hv : (boxDeriv Φ p (0, 1)).2 = v) (hw : (boxDeriv Φ p (0, I)).2 = w) :
    (boxMatrix he Φ p).det * ∑ k, a (fun _ => e k (Φ p).2) *
        η ![e (k + 1) (Φ p).2, e (k + 2) (Φ p).2] =
      a ![u] * η ![v, w] - a ![v] * η ![u, w] + a ![w] * η ![u, v] := by
  let b := he.toBasisAt (mem_univ (Φ p).2)
  let Ω : Space [⋀^Fin 3]→L[ℝ] ℝ := wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a η
  have hΩ (u v w : Space) : Ω ![u, v, w] =
      a ![u] * η ![v, w] - a ![v] * η ![u, w] + a ![w] * η ![u, v] :=
    ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_two _ a η u v w
  have h1 : Ω ![u, v, w] = Ω b * b.det ![u, v, w] :=
    congrArg (fun f : Space [⋀^Fin 3]→ₗ[ℝ] ℝ => f ![u, v, w])
      (Ω.toAlternatingMap.eq_smul_basis_det b)
  have h2 : (b : Fin 3 → Space) = ![e 0 (Φ p).2, e 1 (Φ p).2, e 2 (Φ p).2] := by
    funext i
    simp only [b, IsLocalFrameOn.toBasisAt_coe]
    fin_cases i <;> rfl
  rw [← hΩ, h1, det_boxMatrix_eq he h, hu, hv, hw, mul_comm]
  exact congrArg (· * _) ((sum_mul_apply a η fun k => e k (Φ p).2).trans
    ((hΩ _ _ _).symm.trans (congrArg Ω h2.symm)))

variable {σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hσ : IsSmoothForm (𝓡 3) σ)
  {Z : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ} {τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ}
  (hτ : IsCountingForm Z c τ)
include he hσ hτ

/-- The product with a smooth one-form is continuous. -/
theorem continuous_sliceProduct : Continuous (sliceProduct e σ τ) := by
  have hE (l : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he l
  have h1 (l : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => σ y fun _ => e l y := by
    simpa only [Matrix.vec_single_eq_const] using hσ.contMDiff_apply_vectorField (hE l)
  exact continuous_finsetSum _ fun k _ => ((h1 k).continuous.comp continuous_snd).mul
    (hτ.contMDiff_apply 0 0 (hE (k + 1)) (hE (k + 2))).continuous

/-- **The energy in a slab** as an integral over the product. -/
theorem slabEnergy_eq_setIntegral [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (s : ℝ) : slabEnergy e σ τ s =
      ∫ q in Ioc 0 1 ×ˢ univ, sliceProduct e σ (fun q => τ (raise s q)) q
        ∂(MeasureTheory.volume.prod (frameVolume e)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have h1 : IntegrableOn (sliceProduct e σ fun q => τ (raise s q)) (Ioc 0 1 ×ˢ univ)
      (MeasureTheory.volume.prod (frameVolume e)) :=
    ((continuous_sliceProduct he hσ (hτ.comp_raise s)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono_left Ioc_subset_Icc_self)
  have h2 := setIntegral_prod _ h1
  simp only [Measure.restrict_univ] at h2
  rw [h2, ← intervalIntegral.integral_of_le zero_le_one, slabEnergy]
  let F : ℝ → ℝ := fun t => ∫ x, sliceProduct e σ τ (t, x) ∂(frameVolume e)
  have h3 : (∫ t in (0 : ℝ)..1, F (s + t)) = ∫ t in s..(s + 1), F t :=
    (intervalIntegral.integral_comp_add_left F s).trans (by rw [add_zero])
  have h4 : (∫ t in (0 : ℝ)..1, F (t + s)) = ∫ t in s..(s + 1), F t :=
    (intervalIntegral.integral_comp_add_right F s).trans (by rw [zero_add, add_comm 1 s])
  first
  | exact h3.symm
  | exact h4.symm

end EmbeddedContact
