/-
The skein algebra of the other part of the library maps onto ours.
-/
import Canon.Bridge.Proofs.Skein.ModuleHom
import Canon.Bridge.Proofs.Skein.SkeinAlgebra

/-!
# The surjection of skein algebras

For a surface without boundary the skein algebra of links in `F × (0, 1)`, given by curves with
vector fields, maps onto the skein algebra of bands in `F × ℝ`, sending a link to its thickening.

## Main results

* `Skein.OtherBridge.exists_algHom_surjective_of_triple`
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace Skein.OtherBridge

/-- **The surjection of skein algebras**, given that thickenings of Kauffman triples in `F × ℝ`
form skein triples. -/
theorem exists_algHom_surjective_of_triple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    [BoundarylessManifold I F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (htriple : ∀ L LA LB : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ), IsInterior L →
      Canon.Skein.IsKauffmanTriple (thickenedOrientation o).toOther L LA LB →
      ∃ K K₀ K₁ : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ),
        linkClass L = Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ)) (F × ℝ)) K ∧
        linkClass LA = Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ)) (F × ℝ)) K₀ ∧
        linkClass LB = Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ)) (F × ℝ)) K₁ ∧
        IsSkeinTriple (thickenedOrientation o) K K₀ K₁) :
    ∃ π : Canon.SkeinAlgebra o.toOther R A →ₐ[R] SkeinAlgebra o R A, Surjective π ∧
      ∀ K U, thickeningClass K = Quotient.mk _ U →
        π (Canon.SkeinAlgebra.mk o.toOther R A K) =
          SkeinModule.mk (thickenedOrientation o) R A U := by
  obtain ⟨e, hs, he⟩ := exists_hom_of_triple (thickenedOrientation o) R A htriple
  exact ⟨algHomOfThickens o e he, algHomOfThickens_surjective o e he hs,
    algHomOfThickens_mk o e he⟩

end Skein.OtherBridge
