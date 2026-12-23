/-
Straight tubes of a framed link respect the orientation of space.
-/
import Canon.Bridge.Proofs.CGP.Torsion.GluingMap
import Canon.Bridge.Proofs.CGP.Torsion.ValueTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes

/-!
# Straight tubes are positive

## Main results

* `Canon.SpatialFramedLink.preservesOrientationAt_straightTube`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.SpatialFramedLink

open SolidTorus (coverManifoldOrientation coverBasis coverOrientation)

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ε : ℝ}

/-- A tube whose differential along the core is the velocity, the framing and their normal
vector, the latter two scaled by a positive number, respects the orientation of space. -/
theorem preservesOrientationAt_straightTube (hτ : F.toLink.IsOpenTubeFamily τ) (hε : 0 < ε)
    (hder : ∀ i t (q : ℝ × ℂ), fderiv ℝ (τ i) (t, 0) q = q.1 • deriv (F.curve i) t +
      (q.2.re * ε) • F.framing i t +
        (q.2.im * ε) • normalVector (deriv (F.curve i) t) (F.framing i t))
    (i : Fin F.numComponents) (p : ℝ × ℂ) :
    PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) p := by
  have h0 : (_root_.Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.euclidean 3)
        (τ i) (0, 0) := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
      Manifold3.finrank_real_prod_complex finrank_euclideanSpace_fin Manifold3.realComplexBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Manifold3.stdOrientationRealComplex_eq
      (Module.Basis.orientation_reindex _ _).symm ?_
    have hn := Link.frameDet_normalVector_pos (F.deriv_ne_zero i 0) ((F.isFraming i).ne_smul_deriv 0)
    set N := normalVector (deriv (F.curve i) 0) (F.framing i 0)
    have hcol : (fun k => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i) (0, 0) (Manifold3.realComplexBasis k)) =
        ![deriv (F.curve i) 0, ε • F.framing i 0, ε • N] := by
      funext k
      rw [mfderiv_eq_fderiv]
      erw [hder]
      fin_cases k <;> simp [N, Manifold3.realComplexBasis_zero,
        Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two] <;> rfl
    refine (congrArg (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det hcol).trans_gt ?_
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp only [Link.frameDet, Matrix.det_fin_three] at hn
    simp [Module.Basis.toMatrix_apply] at hn ⊢
    nlinarith [mul_pos (mul_pos hε hε) (sub_pos.2 hn), mul_pos hε hε]
  have h1 := (preservesAt_cover_iff _ _ _).1 h0
  rw [_root_.Manifold.Orientation.toOther_euclidean] at h1
  have hsys : IsTubeSystem τ :=
    { isLocalDiffeomorph := fun i p =>
        isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ (hτ.smooth i).contMDiff.contMDiffOn
          (mem_univ p) (by rw [mfderiv_eq_fderiv]; exact hτ.deriv_bijective i p)
      periodic := hτ.periodic
      eq_imp := hτ.eq_imp }
  rcases hsys.positive_or_negative (standardOrientation 3) i with h | h
  · exact h p
  · exact absurd (h (0, 0)) h1.not_neg

end Canon.SpatialFramedLink

