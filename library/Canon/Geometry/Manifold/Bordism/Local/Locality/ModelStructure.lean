import Canon.Geometry.Manifold.Bordism.Local.Locality

open CategoryTheory HomotopicalAlgebra SimplicialPresheaf

namespace StructuredManifoldSite

variable (S : StructuredManifoldSite) (d : ℕ)

/-- Fibrations of `PSh_Δ(FEmb_d)_Čech`: the maps with the right lifting property against every
injective cofibration (objectwise monomorphism) that is a Čech weak equivalence. These are the
fibrations of the left Bousfield localization, which the source leaves implicit in the words
"left Bousfield localization".
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
def GeometricStructure.cechFibrations : MorphismProperty (S.GeometricStructure d) :=
  (injectiveCofibrations (S.FEmb d)ᵒᵖ ⊓ GeometricStructure.weakEquivalences S d).rlp

/-- Fibrations of `PSh_Δ(FEmb_d)_{Čech,flc}`: the maps with the right lifting property against
every injective cofibration that is an flc weak equivalence (the fibrations of the left Bousfield
localization of `PSh_Δ(FEmb_d)_Čech` at the flc localizers).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
def GeometricStructure.flcFibrations : MorphismProperty (S.GeometricStructure d) :=
  (injectiveCofibrations (S.FEmb d)ᵒᵖ ⊓ GeometricStructure.flcWeakEquivalences S d).rlp

variable {S d}

/-- The model structure `M` on `PSh_Δ(FEmb_d)` is `PSh_Δ(FEmb_d)_Čech`, the left Bousfield
localization described in the source: its cofibrations are the injective
cofibrations (objectwise monomorphisms) and its weak equivalences the Čech weak equivalences, the
maps `f` with `Map(f, Z)` a weak equivalence for every injectively fibrant ∞-sheaf `Z`. The
fibrations are then `GeometricStructure.cechFibrations` (a model structure is determined by its
cofibrations and weak equivalences). That such an `M` exists is not claimed here.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
def GeometricStructure.IsCechModelStructure (M : ModelCategory (S.GeometricStructure d)) :
    Prop :=
  @cofibrations _ _ M.categoryWithCofibrations = injectiveCofibrations (S.FEmb d)ᵒᵖ ∧
    @HomotopicalAlgebra.weakEquivalences _ _ M.categoryWithWeakEquivalences =
      GeometricStructure.weakEquivalences S d

/-- The model structure `M` on `PSh_Δ(FEmb_d)` is the fiberwise locally constant model structure
`PSh_Δ(FEmb_d)_{Čech,flc}`, the left Bousfield localization of `PSh_Δ(FEmb_d)_Čech` at the
representable morphisms `(ℝ^d × U → ℝ^d × U, id_U)`, `U` Cartesian: its cofibrations are the
injective cofibrations and its weak equivalences the flc weak equivalences, the maps `f` with
`Map(f, Z)` a weak equivalence for every Čech-local `Z` that is local for the flc localizers
`FEmb.flcGenerators`. Those localizers are taken up to isomorphism of arrows, which changes
neither the local objects nor the local equivalences (not proved here). That such an `M`
exists is not claimed.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1, pdf p. 19.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
def GeometricStructure.IsFlcModelStructure (M : ModelCategory (S.GeometricStructure d)) :
    Prop :=
  @cofibrations _ _ M.categoryWithCofibrations = injectiveCofibrations (S.FEmb d)ᵒᵖ ∧
    @HomotopicalAlgebra.weakEquivalences _ _ M.categoryWithWeakEquivalences =
      GeometricStructure.flcWeakEquivalences S d

end StructuredManifoldSite
