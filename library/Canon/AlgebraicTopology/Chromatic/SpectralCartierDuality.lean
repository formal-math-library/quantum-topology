import Canon.AlgebraicGeometry.Spectral.CartierDuality
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SuspensionOfSpaces
import Canon.Lemmas.InfinityCat.MapEdges
import Mathlib.AlgebraicTopology.SimplicialSet.Op

universe w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace ComplementaryLemmas.CartierDuality

open AlgebraicGeometry.Spectral

/-- The functor `B ↦ Map_{CAlg_A}(B, A)`, `CAlg_A^op → S`. -/
noncomputable def mapsToBase (C : AlgebrasOver.{w}) : SSet.op C.algebras ⟶ C.spaces :=
  lift (𝟙 _) (SSet.const C.base) ≫ C.mapping

end ComplementaryLemmas.CartierDuality

namespace AlgebraicGeometry.Spectral

open ComplementaryLemmas.CartierDuality

namespace AlgebrasOver

/-- The mapping space `Map_{CAlg_A}(B, A) ∈ S`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.3.16.
Catalogue: ht-con-cochain-and-chain-e-infinity-algebras-c-x-e-and-c-x-e-of-a-s. -/
noncomputable def mappingSpaceToBase (C : AlgebrasOver.{w}) (B : C.algebras _⦋0⦌) :
    C.spaces _⦋0⦌ :=
  (mapsToBase C).app _ (SSet.opObjEquiv.symm B)

end AlgebrasOver

/-- Cochain and chain objects over an `E∞`-ring `E`: the functors `C*(-;E) : S^op → CAlg_E` and
`C_*(-;E) : S → Mod_E`.

The cochains are given by their universal property: there are maps `η : X → Map(C*(X;E), E)`,
natural in `X`, such that `f ↦ Map(f, E) ∘ η` is a homotopy equivalence
`Map_{CAlg_E}(A, C*(X;E)) → Map_S(X, Map_{CAlg_E}(A, E))` for every `E∞`-algebra `A` over `E`. The
chains `C_*(X;E)` are the colimit of the constant diagram on `X` at `E`: the functor preserves
colimits and sends the point to `E`. Both functors are thereby determined up to equivalence.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.3.16.
Catalogue: ht-con-cochain-and-chain-e-infinity-algebras-c-x-e-and-c-x-e-of-a-s. -/
structure CochainAlgebras (C : AlgebrasOver.{w}) where
  /-- `C*(-;E) : S^op → CAlg_E`. -/
  cochains : C.spaces.op ⟶ C.algebras
  /-- The maps `η : X → Map(C*(X;E), E)`. -/
  unitTransformation : C.spaces ⊗ Δ[1] ⟶ C.spaces
  /-- `f ↦ Map(f, E) ∘ η` is a homotopy equivalence `Map(A, C*(X;E)) → Map(X, Map(A, E))`. -/
  isUnitTransformation : InfinityCat.IsUnitTransformation
    (SSet.opFunctorCompOpFunctorIso.inv.app C.spaces ≫ SSet.opFunctor.map cochains)
    (mapsToBase C) unitTransformation
  /-- `C_*(-;E) : S → Mod_E`. -/
  chains : C.spaces ⟶ InfinityCat.underlying C.modules.proj
  /-- `C_*(-;E)` preserves colimits and sends the point to `E`. -/
  isColimitExtension_chains : SSet.IsColimitExtensionOfPoint chains
    ((InfinityCat.commutativeAlgebraForget C.modules.proj).app _ C.base)

namespace CochainAlgebras

variable {C : AlgebrasOver.{w}} (Ch : CochainAlgebras C)

/-- The cochain algebra `C*(X;E) ∈ CAlg_E` of a space `X`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.3.16.
Catalogue: ht-con-cochain-and-chain-e-infinity-algebras-c-x-e-and-c-x-e-of-a-s. -/
noncomputable def cochainsObj (X : C.spaces _⦋0⦌) : C.algebras _⦋0⦌ :=
  Ch.cochains.app _ (SSet.opObjEquiv.symm X)

/-- The map `η : X → Map(C*(X;E), E)`, as a morphism of the homotopy category.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.3.16.
Catalogue: ht-con-cochain-and-chain-e-infinity-algebras-c-x-e-and-c-x-e-of-a-s. -/
noncomputable def unit (X : C.spaces _⦋0⦌) :
    SSet.hoObj X ⟶ SSet.hoObj (C.mappingSpaceToBase (Ch.cochainsObj X)) :=
  SSet.Truncated.HomotopyCategory.homMk (InfinityCat.MapEdge.component Ch.unitTransformation
    Ch.isUnitTransformation.1 Ch.isUnitTransformation.2.1 X).toTruncated

/-- `ESpec⁺(X) : CAlg_E → S`, `A ↦ Map_{CAlg_E}(C*(X;E), A)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.17.
Catalogue: ht-def-the-affine-spectral-scheme-espec-x-of-a-k-n-perfect-space. -/
noncomputable def espec (X : C.spaces _⦋0⦌) : ((ihom C.algebras).obj C.spaces) _⦋0⦌ :=
  C.corepresented (Ch.cochainsObj X)

end CochainAlgebras

end AlgebraicGeometry.Spectral
