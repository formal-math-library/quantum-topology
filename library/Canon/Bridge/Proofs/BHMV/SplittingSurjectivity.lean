/-
The skeins of the Heegaard surface give all endomorphisms of the space of a splitting.
-/
import Canon.Bridge.Proofs.BHMV.SplittingSpace
import Canon.Bridge.Proofs.Skein.SkeinAlgebraSurjection
import Canon.Bridge.Proofs.Skein.Triple

/-!
# Surjectivity of the operators of a Heegaard splitting

At a primitive root of unity of order `2p`, `p ≥ 3`, the skein algebra of the Heegaard surface
acts on the space of the splitting by all endomorphisms.  The comparisons of skein modules that
the result of `Canon.Bridge.Proofs.BHMV.SplittingSpace` asks for exist, as thickenings of
Kauffman triples form skein triples.

## Main results

* `WRT.HeegaardSplitting.exists_surjective_algHom_skeinOperator`: the operators form a surjective
  homomorphism of algebras.
-/

noncomputable section

open scoped Manifold ContDiff
open Skein Skein.OtherBridge

namespace WRT.HeegaardSplitting

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F]
  {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : HeegaardSplitting oF g)

/-- **The operators of a splitting form a surjective homomorphism of algebras** from the skein
algebra of the Heegaard surface onto the endomorphisms of the space of the splitting. -/
theorem exists_surjective_algHom_skeinOperator {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ ρ : Skein.SkeinAlgebra oF ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A),
      (∀ x, ρ x = skeinOperator s ℂ A x) ∧ Function.Surjective ρ := by
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨ΦL, -, hΦL⟩ := exists_hom_of_triple s.lowerOrientation ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨ΦS, -, hΦS⟩ := exists_hom_of_triple s.orientation ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨π, -, hπ⟩ := exists_algHom_surjective_of_triple oF ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  exact s.exists_surjective_algHom_of_homs ΦL hΦL ΦS hΦS π hπ hp hA

end WRT.HeegaardSplitting

end
