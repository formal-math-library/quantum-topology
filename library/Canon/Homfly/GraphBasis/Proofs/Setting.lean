/-
A field theory on cobordisms with coloured graphs that allows substitution in a cube.
-/
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.ReshetikhinTuraev.GraphTQFT

/-!
# Graph theories with substitution in a cube

The geometric steps of the proof of the graph bases use of a field theory only that it is a
functor given by the universal construction and that a vanishing combination of the values of
expressions is one of the vectors of fillings that show these expressions in a cube.

## Main definitions

* `SkeinStructure.GraphBasis.fillingVector map u M`: the vector of a filling.
* `SkeinStructure.GraphBasis.IsLocalTheory θ obj map μ u`: the properties that the steps use.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{w} k}

/-- The vector of a filling of a decorated surface: the image of `1`. -/
def fillingVector (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty) {S : DecoratedSurface C}
    (M : DecoratedCobordism DecoratedSurface.empty S) : obj S :=
  (u.hom ≫ map M).hom (1 : k)

variable [Preadditive C] [Linear k C]

/-- The data form a symmetric monoidal functor of the universal construction in which a vanishing
combination of the values of expressions gives the vanishing of that combination of the vectors
of every family of fillings that show the expressions in one cube and agree outside. -/
structure IsLocalTheory (θ : 𝟭 C ≅ 𝟭 C) (obj : DecoratedSurface C → ModuleCat.{w} k)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
    (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty) : Prop where
  /-- The data form a symmetric monoidal functor. -/
  functor : IsGraphFunctor obj map μ u
  /-- The spaces are those of the universal construction. -/
  universal : ReshetikhinTuraev.IsUniversalConstruction k (fun X => u.inv.hom ((u.hom ≫ map X).hom (1 : k))) obj map u
  /-- Substitution in a cube. -/
  substitution : ∀ {ι : Type} [Fintype ι] {X Y : FreeMonoidalCategory (C × Bool)}
    {E : ι → RibbonDiagramB C X Y} (c : ι → k),
    ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0 →
    ∀ {S : DecoratedSurface C} (W : ι → DecoratedCobordism DecoratedSurface.empty S),
      IsCubeFamily W E → ∑ a, c a • fillingVector map u (W a) = 0

end SkeinStructure.GraphBasis

end
