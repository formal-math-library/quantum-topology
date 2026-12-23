import Canon.Export.Skein.StatedExistsUniqueAlgHom.Statements
import Canon.Lemmas.Export.Skein.StatedInvariantLift

/-!
# Proof of the universal property of the stated skein algebra
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- A function obeying the rules of the stated skein algebra gives exactly one homomorphism out
of it with the prescribed values on tangle classes.

Route: `IsStatedSkeinInvariant.exists_algHom`, by which the function extends linearly to the free
module on isotopy classes
(`statedFreeLift_single`); each of the five kinds of generators of the relations is killed by
one of the rules, so the extension descends, and it is multiplicative since stacking is
(`exists_algHom_statedSkein`); tangle classes span, whence uniqueness
(`statedSkein_algHom_ext`). -/
theorem existsUnique_algHom_proved {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) {R : Type*} [CommRing R] (u : Rˣ) {B : Type*} [Ring B]
    [Algebra R B] (v : Skein.StatedSurfaceTangle (𝓡∂ 2) F → B)
    (hv : IsStatedSkeinInvariant o u v) :
    ∃! f : Skein.StatedSkein o R u →ₐ[R] B, ∀ α, f (Skein.StatedSkein.mk o R u α) = v α := by
  obtain ⟨f, hf⟩ := hv.exists_algHom
  exact ⟨f, hf, fun g hg => statedSkein_algHom_ext fun T => (hg T).trans (hf T).symm⟩

end Export
