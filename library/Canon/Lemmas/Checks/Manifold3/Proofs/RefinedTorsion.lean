/-
The refined torsion exists for every homomorphism and every complex spin structure; on the 3-torus
it is 1.
-/
import Canon.Bridge.Proofs.EulerStructure.TorsionIndependence.ExistsUnique
import Canon.Lemmas.EulerStructure.TorusKuhnTwisted
import Canon.Manifold3.RefinedTorsion

/-!
# Existence of the refined torsion

All `C¹` triangulations of a closed oriented 3-manifold compute the same torsion, and there is one
with an Euler structure that corresponds to a given complex spin structure.  So there is exactly
one refined torsion.  On the 3-torus one triangulation computes it.

## Main results

* `Checks.RefinedTorsion.existsUnique`: exactly one number is the refined torsion.
* `Checks.RefinedTorsion.torus_iff`: for the parallel field and a non-trivial homomorphism it
  is `1`.
* `Checks.RefinedTorsion.isEulerTorsion_torus`: every triangulation of the torus computes this `1`.
* `Checks.RefinedTorsion.exists_torus_iff_apply`: for a second complex spin structure it is the
  value of the homomorphism at a class of `H₁`.
-/

universe u

open scoped Manifold ContDiff
open Topology Topology.CWComplex AlgebraicTopology

namespace Checks.RefinedTorsion

section General

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  (o : Manifold.Orientation (𝓡 3) M)
  (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →* ℂˣ)
  (σ : SmoothEulerStructure (𝓡 3) M)

/-- A number that one triangulation computes, with the canonical homology orientation and an Euler
structure that corresponds to `σ`, is the refined torsion, and no other number is. -/
theorem iff_eq_of_isCanonical {ωM : HomologyOrientation M}
    (hω : Manifold.IsCanonicalHomologyOrientation o ωM) (T : TriangulationB M)
    [cw : CWComplex (Set.univ : Set M)] [fin : CWComplex.Finite (Set.univ : Set M)]
    {e : EulerStructure M} (he : SmoothEulerStructure.IsCanonical (𝓡 3) T e σ) {s : ℂ}
    (hs : Topology.CWComplex.IsEulerTorsion
      (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM s) (t : ℂ) :
    Manifold3.IsRefinedTorsion o φ σ t ↔ t = s := by
  constructor
  · rintro ⟨ωM', hω', -, hall⟩
    obtain rfl : ωM' = ωM := by
      obtain ⟨k, h, hh⟩ := hω.2.2.2.1
      exact (hω'.2.2.2.2 k h hh).unique (hω.2.2.2.2 k h hh)
    exact Topology.CWComplex.IsEulerTorsion.unique (hall T cw fin e he) hs
  · rintro rfl
    obtain ⟨τ, hτ⟩ := SmoothEulerStructure.exists_forall_isEulerTorsion_iff o σ ωM
      (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom
    exact ⟨ωM, hω, ⟨T, cw, fin, e, he, hs⟩, fun T' cw' fin' e' he' =>
      (hτ T' cw' fin' e' he' _).2 ((hτ T cw fin e he _).1 hs)⟩

/-- **The refined torsion exists.**  On a closed connected oriented smooth 3-manifold exactly one
complex number is the refined torsion, for every homomorphism `φ` and every complex spin
structure `σ`. -/
theorem existsUnique : ∃! t : ℂ, Manifold3.IsRefinedTorsion o φ σ t := by
  obtain ⟨ωM, hω, T, cw, fin, e, he⟩ := CGP.exists_canonicalData o σ
  obtain ⟨s, hs, -⟩ := Topology.CWComplex.IsEulerTorsion.existsUnique
    (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM
  have key := iff_eq_of_isCanonical o φ σ hω T he hs
  exact ⟨s, (key s).2 rfl, fun t ht => (key t).1 ht⟩

end General

section Torus

open Manifold

attribute [local instance] TorusKuhn.torusKuhnCW TorusKuhn.finite_torusKuhnCW

local instance : ConnectedSpace (FlatTorus 3) :=
  inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))

variable {φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →* ℂˣ}

/-- **The refined torsion of the 3-torus is `1`**, for the complex spin structure of a parallel
field and every non-trivial homomorphism: `1` is the refined torsion, and no other number is. -/
theorem torus_iff {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3)))} (hg : φ g ≠ 1) (t : ℂ) :
    Manifold3.IsRefinedTorsion (FlatTorus.orientation 3) φ
      (SmoothEulerStructure.mk _
        (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0)) t ↔ t = 1 := by
  obtain ⟨ωM, hω⟩ := exists_isCanonicalHomologyOrientation (FlatTorus.orientation 3)
  obtain ⟨e, hcan, ht⟩ := TorusKuhn.exists_isCanonical_isEulerTorsion_one φ hg hω
  exact iff_eq_of_isCanonical _ φ _ hω _ hcan ht t

/-- **All triangulations of the 3-torus compute `1`.**  For every `C¹` triangulation of the torus,
every Euler structure that corresponds to the parallel field and every non-trivial homomorphism,
the torsion with the canonical homology orientation is `1`. -/
theorem isEulerTorsion_torus {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3)))} (hg : φ g ≠ 1)
    {ωM : HomologyOrientation (FlatTorus 3)}
    (hω : IsCanonicalHomologyOrientation (FlatTorus.orientation 3) ωM)
    (T : TriangulationB (FlatTorus 3)) (cw : CWComplex (Set.univ : Set (FlatTorus 3)))
    (fin : CWComplex.Finite (Set.univ : Set (FlatTorus 3))) (e : EulerStructure (FlatTorus 3))
    (he : SmoothEulerStructure.IsCanonical (𝓡 3) T e
      (SmoothEulerStructure.mk _
        (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0))) :
    Topology.CWComplex.IsEulerTorsion
      (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM 1 := by
  obtain ⟨s, hs, -⟩ := Topology.CWComplex.IsEulerTorsion.existsUnique
    (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM
  obtain rfl := (torus_iff hg s).1 ((iff_eq_of_isCanonical _ φ _ hω T he hs s).2 rfl)
  exact hs

/-- **The refined torsion depends on the complex spin structure.**  For a class `h` of `H₁(T³)`,
which homomorphisms send to every number, there is a complex spin structure of the torus whose
refined torsion is `φ(h)`, for every non-trivial homomorphism `φ`. -/
theorem exists_torus_iff_apply :
    ∃ (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3)))
      (σ : SmoothEulerStructure (𝓡 3) (FlatTorus 3)),
      (∀ a : ℂˣ, ∃ φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →* ℂˣ,
          φ (Multiplicative.ofAdd h) = a) ∧
      ∀ (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →* ℂˣ) (g) (t : ℂ),
        φ g ≠ 1 → (Manifold3.IsRefinedTorsion (FlatTorus.orientation 3) φ σ t ↔
          t = (φ (Multiplicative.ofAdd h) : ℂ)) := by
  obtain ⟨h, σ, e, hex, hcan, htor⟩ := TorusKuhn.exists_isCanonical_isEulerTorsion_apply
  refine ⟨h, σ, hex, fun φ g t hg => ?_⟩
  obtain ⟨ωM, hω⟩ := exists_isCanonicalHomologyOrientation (FlatTorus.orientation 3)
  exact iff_eq_of_isCanonical _ φ σ hω _ hcan (htor φ g hg ωM hω) t

end Torus

end Checks.RefinedTorsion
