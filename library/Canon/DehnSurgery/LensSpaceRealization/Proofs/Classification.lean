/-
Greene's classification of the lens spaces obtained by integer surgery: the proof.
-/
import Canon.DehnSurgery.LensSpaceRealization.Proofs.PositiveSlopes
import Canon.DehnSurgery.LensSpaceRealization.Statements
import Canon.Knot.DoublyPrimitive.Proofs.Reductions
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Surgery.UnknotCharacterisation.Proofs.Diffeomorph

/-!
# Lens spaces up to diffeomorphism

A lens space `L(p, q)` is an oriented surgery on the great circle, so an orientation-preserving
homeomorphism of a surgery onto it gives such a diffeomorphism.  So the classification of the
lens spaces that are integral surgeries up to diffeomorphism follows from Greene's theorem for
positive slopes, stated with homeomorphisms.

## Main results

* `FarFloer.LensSpace.exists_lensSpace_surgery_iff_berge_diffeomorph_of_pos_slope`
* `Knot.exists_lensSpace_surgery_iff_berge_diffeomorph_proved`: Greene's classification.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

open Knot
open Knot.SphereTunnel (S3)

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- **Greene's classification up to diffeomorphism from the positive slopes.**

Route: `Knot.exists_lensSpace_surgery_iff_exists_isDoublyPrimitive_of_pos_slope`, and a
homeomorphism of oriented surgeries gives a diffeomorphism. -/
theorem exists_lensSpace_surgery_iff_berge_diffeomorph_of_pos_slope
    (hpos : ∀ (K : Link (𝓡 3) S3 1) (T : Tube K), T.IsZeroFramed → ∀ (n : ℕ) (q : ℤ), 2 ≤ n →
      ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM →
      ∀ {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
        [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L),
      Manifold3.IsOrientedLensSpace n q oL → ∀ h : M ≃ₜ L, oM.HomeomorphPreserves oL h →
      ∃ (B : Link (𝓡 3) S3 1) (T' : Tube B) (M' : Type) (_ : TopologicalSpace M')
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M') (_ : IsManifold (𝓡 3) ∞ M')
        (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
        IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![(n : ℤ)] ![1] oM' ∧
          oM'.HomeomorphPreserves oL h')
    (p : ℕ) (q : ℤ) (hp : 2 ≤ p)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : Manifold3.IsOrientedLensSpace p q oL) :
    (∃ (K : Link (𝓡 3) S3 1) (T : Tube K) (n : ℤ) (M : Type) (_ : TopologicalSpace M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
        (oM : Manifold.Orientation (𝓡 3) M) (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ L),
        T.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM ∧
          oM.Preserves oL h) ↔
      ∃ (B : Link (𝓡 3) S3 1) (T : Tube B) (m : ℤ) (M : Type) (_ : TopologicalSpace M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
        (oM : Manifold.Orientation (𝓡 3) M) (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ L),
        IsDoublyPrimitive B ∧ T.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![m] ![1] oM ∧
          oM.Preserves oL h := by
  constructor
  · rintro ⟨K, T, n, M, _, _, _, oM, h, hT, hM, hh⟩
    have hh' : oM.HomeomorphPreserves oL h.toHomeomorph :=
      Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
        (fun x _ => h.contMDiff.mdifferentiableAt (by simp)) fun x _ => hh x
    obtain ⟨B, T', m, M', i₁, i₂, i₃, oM', h', hB, hT', hM', hm⟩ :=
      (exists_lensSpace_surgery_iff_exists_isDoublyPrimitive_of_pos_slope hpos p q hp oL hL).1
        ⟨K, T, n, M, inferInstance, inferInstance, inferInstance, oM, h.toHomeomorph, hT, hM, hh'⟩
    obtain ⟨g, hg⟩ := diffeomorphic_of_surgery_homeomorphPreserves hM'
      (isOrientedDehnSurgery_tube_zero hL) hm
    exact ⟨B, T', m, M', i₁, i₂, i₃, oM', g, hB, hT', hM', hg⟩
  · rintro ⟨B, T, m, M, i₁, i₂, i₃, oM, h, -, hT, hM, hh⟩
    exact ⟨B, T, m, M, i₁, i₂, i₃, oM, h, hT, hM, hh⟩

end FarFloer.LensSpace

namespace Knot

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- The proof of `Knot.exists_lensSpace_surgery_iff_berge_diffeomorph`.

Route: `Knot.exists_isDoublyPrimitive_surgery_of_berge_list` gives Greene's theorem for the positive
slopes, and `FarFloer.LensSpace.exists_lensSpace_surgery_iff_berge_diffeomorph_of_pos_slope` passes
from homeomorphisms to diffeomorphisms by the surgery on the great circle; the slope is `± n` and a
negative one is that of the mirror image (`Knot.exists_mirror_surgery`). Ozsváth and Szabó's shape
of the Alexander polynomial is `FloerLinks.Greene.exists_shape_of_surgery`. Departure: for their
formula for correction terms stand the torsion of the lens space
(`FloerLinks.Greene.exists_torsion_identity`) and Walker's formula
(`FloerLinks.Greene.gamma_eq_of_lensSpace_surgery`). Departure: for Donaldson's theorem stands
Elkies' `QuadraticForm.Elkies.exists_orthonormal_basis` on the glued lattice; the changemaker is
`Greene.exists_isChangemaker_of_correctionTerms`, its structure theorems are
`Greene.LinearModel.hasBergeBasis`, Gerstein's theorem on linear lattices is
`Greene.LinearLatticeData.num_eq_and_den_of_isometry`, and the class of the dual knot is put on the
list by `FloerLinks.Greene.homologyClass_congr_of_chains`. Rasmussen's theorems on knots in lens
spaces, which the source uses for knot Floer homology, are not needed. Berge's knots are
`FloerLinks.Greene.exists_isLensRealised_of_isBergeParameter`, on a surface of genus two, and the
orientation of the lens space follows from the class
(`FloerLinks.Greene.exists_homeomorphPreserves_of_exponent`). -/
theorem exists_lensSpace_surgery_iff_berge_diffeomorph_proved
    (p : ℕ) (q : ℤ) (hp : 2 ≤ p) (_hpq : IsCoprime (p : ℤ) q)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : Manifold3.IsOrientedLensSpace p q oL) :
    (∃ (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K) (n : ℤ)
        (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M)
        (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ L),
        T.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM ∧
          oM.Preserves oL h) ↔
      ∃ (B : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube B) (m : ℤ)
        (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M)
        (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ L),
        IsDoublyPrimitive B ∧ T.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![m] ![1] oM ∧
          oM.Preserves oL h :=
  FarFloer.LensSpace.exists_lensSpace_surgery_iff_berge_diffeomorph_of_pos_slope
    (fun K T hT m r hm {M} _ _ _ oM hM {L} _ _ _ oL hL h hh =>
      exists_isDoublyPrimitive_surgery_of_berge_list K T hT m r hm oM hM oL hL h hh)
    p q hp oL hL

end Knot

end
