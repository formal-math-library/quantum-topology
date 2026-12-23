/-
Proof of the effect of extra pairs of basepoints on the hat complex.
-/
import Canon.FloerAnalysis.ExtraBasepoints.Statements
import Canon.FloerAnalysis.HandleslideInvariance.Proofs
import Canon.FloerAnalysis.TrianglesAndAssociativity.Proofs
import Canon.Lemmas.FloerAnalysis.BP.Proofs.StatementOfMoves
import Canon.Lemmas.FloerAnalysis.HS.TriangleTheorem
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.Reduction

/-!
# Extra pairs of basepoints, proved

A diagram of a knot with several pairs of basepoints computes the complex of a doubly pointed one
tensored with powers of the two dimensional complex `V`.
-/

open Set HeegaardFloer GridConcordance
open scoped Manifold ContDiff
open Metric (sphere)

namespace FloerAnalysis

-- The statement's imports find the norm of `ℂ` through `NormedField`; elaborate to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2500] Real.semiring Real.normedCommRing

/-- A diagram with several pairs of basepoints computes the doubly pointed complex tensored with
a power of `V`.

Route: the theorem on triangles gives invariance under isotopies
(`Isotopy.areEquivalent_of_triangles`) and under handleslides
(`handleslide_areHatEquivalentForGenericPaths`).  Diagrams are then carried by moves to one in
which the pairs split off, after Manolescu, Ozsváth and Sarkar, and counted as nice diagrams
(`BP.exists_equivalent_tensor_vPower_of_moves`). -/
theorem hatComplex_equivalent_tensor_vPower_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : PointedDiagram) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (hD : D.IsAdmissible)
    (data : AnalyticData D) (D' : PointedDiagram) (hk' : D'.k = 1) (z' : Fin D'.k → D'.Surface)
    (hK' : D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K) (hD' : D'.IsAdmissible)
    (data' : AnalyticData D') :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    letI := SymmetricProductSpace.holomorphicStructure D'.Surface D'.d
    ∃ (P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop)
      (P' : (ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
        TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x) → Prop),
      data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' →
        (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
        (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
          ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
        ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
          IsHatComplex D' J' (Set.finite_range z').toFinset C' →
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
          ∃ m a : ℤ,
            C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) m a) ∧
            (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + m) (s + a) ≃ₗ[ZMod 2]
              GradedModule.GradedTensor (ZMod 2)
                (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                  fun _ => (p.2 : ℚ)) (e, s))) ∧
            ∀ e : ℤ, Nonempty (degreeHomology C (e + m) ≃ₗ[ZMod 2]
              degreeHomology (vPower (D.k - 1)) e) :=
  BP.exists_equivalent_tensor_vPower_of_moves
    (Isotopy.areEquivalent_of_triangles fun M Δ s hM hs hsum =>
      HS.holdsForGenericPaths_triangleFacts
        (triangles_and_associativity_proved M Δ s hs hM hsum).2.2)
    handleslide_areHatEquivalentForGenericPaths K D z hK data D' hk' z' hK' hD' data'

end FloerAnalysis
