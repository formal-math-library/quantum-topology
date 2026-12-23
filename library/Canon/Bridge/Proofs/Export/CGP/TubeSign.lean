/-
The sign of a tube in space read from a tube of the sphere.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Export.CGP.SphereGluing.Change
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# The sign of a tube in space from a tube of the sphere

A tube in space which stereographic projection carries to a thinned tube of period one of a tube
of the sphere respecting the orientation has sign one.

## Main results

* `Export.tubeSign_eq_one_of_stereoInv_eq`
-/

open Set
open scoped Manifold ContDiff Real

noncomputable section

namespace Export

open Metric

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L}

/-- A tube in space whose stereographic image is a thinned tube of period one of a tube of the
sphere respecting the orientation has sign one. -/
theorem tubeSign_eq_one_of_stereoInv_eq (hT : Tb.PreservesOrientation (Manifold.sphereOrientation 3))
    {F : Canon.Link} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτ : F.IsOpenTubeFamily τ) {i : Fin F.numComponents} {j : Fin n} {k : ℝ} (hk : 0 ≤ k)
    (he : ∀ t z, Knot.stereoInv (τ i (t, z)) = Tb j (2 * π * t, Knot.radialShrink k z)) :
    Canon.tubeSign (τ i) = 1 := by
  let A : ℝ × ℂ → ℝ × ℂ := fun p => (2 * π * p.1, Knot.radialShrink k p.2)
  let D : ℝ × ℂ →L[ℝ] ℝ × ℂ := ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hA : HasFDerivAt A D (0 : ℝ × ℂ) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => 2 * π * p.1)
        ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ) 0 :=
      hasFDerivAt_fst.const_mul (2 * π)
    exact h1.prodMk (SphereGluing.hasFDerivAt_radialShrink_snd k)
  let w := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  have hAo : w.PreservesAt w A 0 := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
      Manifold3.finrank_real_prod_complex Manifold3.finrank_real_prod_complex
      Manifold3.realComplexBasis Manifold3.realComplexBasis Manifold3.stdOrientationRealComplex_eq
      Manifold3.stdOrientationRealComplex_eq ?_
    have hcol : (fun l => mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) A 0 (Manifold3.realComplexBasis l)) =
        fun l => (![2 * π, 1, 1] l) • Manifold3.realComplexBasis l := by
      funext l
      rw [mfderiv_eq_fderiv, hA.fderiv]
      show ((2 * π) * (Manifold3.realComplexBasis l).1, (Manifold3.realComplexBasis l).2) = _
      fin_cases l <;> simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
        Manifold3.realComplexBasis_two]
    refine (congrArg Manifold3.realComplexBasis.det hcol).trans_gt ?_
    rw [AlternatingMap.map_smul_univ, Module.Basis.det_self, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, smul_eq_mul, mul_one]
    positivity
  have h2 : w.PreservesAt (Manifold.sphereOrientation 3) (Knot.stereoInv ∘ τ i) 0 := by
    rw [show Knot.stereoInv ∘ τ i = Tb j ∘ A from funext fun p => he p.1 p.2]
    exact (hT j _).comp hAo ((Tb.contMDiff_self j).mdifferentiableAt (by simp))
      hA.differentiableAt.mdifferentiableAt
  have hτd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i) 0 :=
    ((hτ.smooth i).differentiable (by simp) _).mdifferentiableAt
  have h3 : w.PreservesAt (Manifold.Orientation.euclidean 3) (τ i) 0 := by
    rcases Manifold.Orientation.preservesAt_or_neg w (Manifold.Orientation.euclidean 3)
      (f := τ i) (x := 0) (by
        rw [mfderiv_eq_fderiv]; exact hτ.deriv_bijective _ _) with h | h
    · exact h
    · exact absurd ((Manifold.Orientation.PreservesAt.neg_neg (Knot.preserves_stereoInv _)).comp h
        (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)) hτd) h2.not_neg
  have hstd : Canon.SolidTorus.coverOrientation = Manifold3.stdOrientationRealComplex := by
    rw [Manifold3.stdOrientationRealComplex_eq, Canon.SolidTorus.coverOrientation]
    congr 2
    apply Module.Basis.eq_of_apply_eq
    intro l
    fin_cases l
    · simp [Canon.SolidTorus.coverBasis, Manifold3.realComplexBasis_zero, Complex.ext_iff]
    · simp [Canon.SolidTorus.coverBasis, Manifold3.realComplexBasis_one, Complex.ext_iff]
    · simp [Canon.SolidTorus.coverBasis, Manifold3.realComplexBasis_two, Complex.ext_iff]
  have h4 : Canon.PreservesOrientationAt Canon.SolidTorus.coverManifoldOrientation
      (Canon.standardOrientation 3) (τ i) 0 := by
    rw [← Manifold.Orientation.toOther_euclidean, Canon.SolidTorus.coverManifoldOrientation, hstd]
    exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 h3
  rcases hτ.preservesOrientationAt_of_tubeSign i with h | h
  · exact h.1
  · exact absurd (h.2 0) h4.not_neg

end Export

end
