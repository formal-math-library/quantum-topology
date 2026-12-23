import Canon.CategoryTheory.Presentable.DGCategory.AlgebraObject
import Canon.AlgebraicTopology.Quasicategory.Monoidal.ModuleCategory

universe u

open CategoryTheory Limits Simplicial Opposite

/-- A morphism `f` of `Δ+` is *inert* when `φ f` is a
convex map of `Δ`: `f` is an interval inclusion, one that ends at `+` when it starts from a
marked object.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12, prose), citing [L4, 2.1].
Catalogue: rt-def-module-object. -/
def CategoryTheory.DeltaPlus.IsInert {a b : DeltaPlus} (f : a ⟶ b) : Prop :=
  SimplexCategory.IsConvex (DeltaPlus.toSimplex.map f)

namespace SSet

open nerveSimplexCategoryOp

/-- The nerve of `φᵒᵖ : Δ+ᵒᵖ ⥤ Δᵒᵖ`, `[n] ↦ [n]`,
`[n]+ ↦ [n + 1]`, into the base `N(Δᵒᵖ)` of a monoidal ∞-category: it places the marked vertex
`+` on the last vertex.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12, prose), citing [L4, 2.1].
Catalogue: rt-def-module-object. -/
def markedToBase : deltaPlusOpNerve.{u} ⟶ nerveSimplexCategoryOp.{u} where
  app _ := TypeCat.ofHom fun x => x.down ⋙ (DeltaPlus.toSimplex.op ⋙ AsSmall.up)
  naturality _ _ _ := rfl

/-- The nerve of the inclusion `Δᵒᵖ ⥤ Δ+ᵒᵖ` of the
unmarked part, from the base `N(Δᵒᵖ)` of a monoidal ∞-category.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12, prose), citing [L4, 2.1].
Catalogue: rt-def-module-object. -/
def unmarkedIncl : nerveSimplexCategoryOp.{u} ⟶ deltaPlusOpNerve.{u} where
  app _ := TypeCat.ofHom fun x => ULift.up (x ⋙ (AsSmall.down ⋙ DeltaPlus.incl.op))
  naturality _ _ _ := rfl

namespace MonoidalInfinityCategory

variable {M : MonoidalInfinityCategory.{u}}

/-- A *left module object* over an algebra object `A` of a monoidal ∞-category
`p : C^⊗ ⟶ N(Δᵒᵖ)`: the algebra's simplicial diagram with an additional marked vertex `+`, at
which the module is placed. It is a map `N(Δ+ᵒᵖ) ⟶ C^⊗` over `N(φᵒᵖ)` (`[n]+ ↦ [n + 1]`, `+` the
last factor of `C^{×(n+1)}`), equal to `A` on the unmarked part, carrying every inert map of `Δ+`
to a `p`-coCartesian edge. The module is its value at `[0]+`; all coherences are data.
Parallel carriers over other presentations: `SSet.algebraSelfModules` (Gaitsgory–Rozenblyum) and
`SSet.leftModuleObjectsOver` (Lurie, `LM^⊗`).
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing [L4, 2.1].
Catalogue: rt-def-module-object. -/
structure LeftModuleObject (A : M.AlgebraObject) where
  /-- The marked-vertex diagram `N(Δ+ᵒᵖ) ⟶ C^⊗`. -/
  sec : deltaPlusOpNerve.{u} ⟶ M.total
  /-- It lies over `N(φᵒᵖ)`. -/
  sec_proj : sec ≫ M.proj = markedToBase
  /-- On the unmarked part it is the algebra. -/
  sec_restrict : unmarkedIncl ≫ sec = A.sec
  /-- Inert maps go to `p`-coCartesian edges. -/
  map_inert {a b : DeltaPlus} (f : a ⟶ b) (hf : DeltaPlus.IsInert f) :
    IsCocartesianEdge M.proj (sec.app _ (deltaPlusEdge f))

/-- The underlying object of a left module object: its value at the marked vertex `[0]+`, a
vertex of `C^⊗` over `[1]`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing [L4, 2.1].
Catalogue: rt-def-module-object. -/
def LeftModuleObject.obj {A : M.AlgebraObject} (N : LeftModuleObject A) : M.total _⦋0⦌ :=
  N.sec.app _ (deltaPlusVertex (.plusPt 0))

end MonoidalInfinityCategory

end SSet
