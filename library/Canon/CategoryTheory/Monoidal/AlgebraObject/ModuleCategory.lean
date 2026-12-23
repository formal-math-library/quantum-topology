import Canon.CategoryTheory.Monoidal.AlgebraObject
import Canon.CategoryTheory.Presentable.DGCategory.Linearity
import Canon.CategoryTheory.Presentable.DGCategory.Objects

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

namespace MonoidalData

variable {C : SSet.{u}} (μ : MonoidalData C)

/-- The category of modules over the algebra object `A`, described to first order: a DG category
`cat` over `C` with a functor `forget` to `C` that commutes with the actions of `C`. The comparison
`forgetAct` of `forget (v x)` with `v ⊗ forget x` respects the associativity and the units of the two
actions. Every object has an `A`-module structure on its image in `C`, edges go to maps of modules,
`forget` reflects equivalences, and `point` is the free module of rank one.

Nothing is asked beyond first homotopies, so this says less than that `cat` is the ∞-category of
`A`-modules. -/
structure ModuleCategory (A : μ.AlgebraObject) where
  cat : DGCat.{w} C μ
  forget : cat.carrier ⟶ C
  forgetAct : Homotopy (cat.action.act ≫ forget) ((C ◁ forget) ≫ μ.tensor)
  forgetAct_invertible : forgetAct.ComponentwiseInvertible
  forgetAct_isLinear : AdditionalLemmas.IsLinear cat.action.associator cat.action.unitor μ.associator
    μ.leftUnitor forgetAct
  module : cat.carrier _⦋0⦌ → μ.LeftModule A
  module_X (x : cat.carrier _⦋0⦌) : (module x).X = forget.app _ x
  point : cat.carrier _⦋0⦌
  module_point : module point = A.regularBimodule.toLeftModule
  map_isHom {x y : cat.carrier _⦋0⦌} (e : Edge x y) :
    ∃ f : Edge (module x).X (module y).X, f.edge = forget.app _ e.edge ∧
      (module x).IsHom (module y) f
  conservative {x y : cat.carrier _⦋0⦌} (e : Edge x y) :
    Nonempty (e.map forget).InvStruct → Nonempty e.InvStruct
  lift_point {x : cat.carrier _⦋0⦌} (f : Edge μ.unit (forget.app _ x)) :
    ∃ e : Edge point x, IsComposite A.one.edge (forget.app _ e.edge) f.edge
  lift_point_unique {x : cat.carrier _⦋0⦌} (h : C _⦋1⦌) (e e' : Edge point x) :
    IsComposite A.one.edge (forget.app _ e.edge) h →
      IsComposite A.one.edge (forget.app _ e'.edge) h →
        IsComposite e.edge (Edge.id x).edge e'.edge

variable {μ}

def E1Algebra.toPointed {σ : μ.SymmetricData} (A : μ.E1Algebra σ)
    (D : ModuleCategory.{w} μ A.op.toAlgebraObject) : Σ D' : DGCat.{w} C μ, D'.carrier _⦋0⦌ :=
  ⟨D.cat, D.point⟩

structure EndomorphismAlgebra (σ : μ.SymmetricData) (D : DGCat.{w} C μ) (c : D.carrier _⦋0⦌) where
  alg : μ.E1Algebra σ
  act : Edge (D.action.act.app _ (alg.X, c)) c
  mul_act : ∃ h k : D.carrier _⦋1⦌, IsComposite ((D.action.actOn c).app _ alg.mul.edge) act.edge h ∧
    IsComposite ((lift (const alg.X) (𝟙 _) ≫ D.action.act).app _ act.edge) act.edge k ∧
    IsComposite (D.action.associator.component (alg.X, alg.X, c)).edge k h
  one_act : IsComposite ((D.action.actOn c).app _ alg.one.edge) act.edge
    (D.action.unitor.component c).edge
  factor (v : C _⦋0⦌) (f : Edge (D.action.act.app _ (v, c)) c) :
    ∃ g : Edge v alg.X, IsComposite ((D.action.actOn c).app _ g.edge) act.edge f.edge
  unique (v : C _⦋0⦌) (f : Edge (D.action.act.app _ (v, c)) c) (g g' : Edge v alg.X) :
    IsComposite ((D.action.actOn c).app _ g.edge) act.edge f.edge →
    IsComposite ((D.action.actOn c).app _ g'.edge) act.edge f.edge →
    IsComposite g.edge (Edge.id alg.X).edge g'.edge

end MonoidalData

end SSet
