import Canon.AlgebraicGeometry.Spectral.CartierDuality
import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.Adjoints
import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.AlgebraLimits
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces

/-!
# Chains and cochains with coefficients in an `E∞`-ring exist

* `ComplementaryLemmas.CochainAlgebras.exists_cochains`: the algebras `C*(X; E)`, with maps
  `X → Map(C*(X; E), E)`.
* `ComplementaryLemmas.CochainAlgebras.exists_chains`: the modules `C_*(X; E)`.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  AlgebraicGeometry.Spectral

namespace ComplementaryLemmas.CochainAlgebras

variable (C : AlgebrasOver.{w})

/-- The functor `A ↦ Map(A, E)` has an adjoint. -/
theorem exists_cochains : ∃ (c : C.spaces.op ⟶ C.algebras) (η : C.spaces ⊗ Δ[1] ⟶ C.spaces),
    IsUnitTransformation (opFunctorCompOpFunctorIso.inv.app C.spaces ≫ opFunctor.map c)
      (lift (𝟙 _) (SSet.const C.base) ≫ C.mapping) η :=
  exists_isUnitTransformation_mapsInto (D := C.algebras)
    (hasSmallLimits_commutativeAlgebras C.modules.isSymmetricMonoidal
      C.isModuleCategory.1.1.1.2.hasSmallLimits) C.isClassified_mapping C.base

/-- A functor from spaces to modules preserves colimits and takes the point to `E`. -/
theorem exists_chains : ∃ F : C.spaces ⟶ underlying C.modules.proj,
    IsColimitExtensionOfPoint F ((commutativeAlgebraForget C.modules.proj).app _ C.base) := by
  obtain ⟨⟨hU, hV⟩, -⟩ := C.isModuleCategory.1.1
  obtain ⟨F, -, hF, -⟩ := exists_isColimitExtensionOfPoint hV.1
    (hasSmallFillers_of_locallySmall hV.2.1)
    ((commutativeAlgebraForget C.modules.proj).app _ C.base)
  exact ⟨F, hF⟩

end ComplementaryLemmas.CochainAlgebras
