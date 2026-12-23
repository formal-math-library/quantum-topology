import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Completion

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet CategoryTheory.SimplicialObject

namespace HT.Witnesses.AlgebraicTopology.SimplicialSpace.Rezk.Completion

/-- The space `E = discnerve I[1]`. -/
abbrev interval : SimplicialObject SSet.{0} := codiscreteSpace.{0}.obj ⦋1⦌

/-- The contracting function on vertices: `(a, 0) ↦ a`, `(a, 1) ↦ x = 0`. -/
def contractVertex (a b : ULift.{0} (Fin 2)) : ULift.{0} (Fin 2) :=
  if b.down = 0 then a else ULift.up 0

/-- `(σ, τ) ↦ (j ↦ c (σ j) (τ j))` on `n`-simplices of the nerve of `I[1]`. -/
def contractSimplex {n : ℕ} (σ τ : (codiscreteSimplex.{0}.obj ⦋1⦌) _⦋n⦌) :
    (codiscreteSimplex.{0}.obj ⦋1⦌) _⦋n⦌ :=
  Codiscrete.equivFun.symm fun j =>
    contractVertex (Codiscrete.equivFun σ j) (Codiscrete.equivFun τ j)

theorem contractVertex_δ_one (a : ULift.{0} (Fin 2)) (k : Fin 1) :
    contractVertex a (ULift.up ((SimplexCategory.δ 1).toOrderHom k)) = a := by
  fin_cases k; rfl

theorem contractVertex_δ_zero (a : ULift.{0} (Fin 2)) (k : Fin 1) :
    contractVertex a (ULift.up ((SimplexCategory.δ 0).toOrderHom k)) = ULift.up 0 := by
  fin_cases k; rfl

/-- The contraction `H : E × E ⟶ E` as a map of simplicial spaces. -/
def contractHom : interval ⊗ interval ⟶ interval where
  app n :=
    { app := fun _ => TypeCat.ofHom fun p =>
        contractSimplex (n := n.unop.len) p.1 p.2
      naturality := fun _ _ _ => rfl }
  naturality := fun _ _ α => by
    ext m p
    apply Codiscrete.equivFun.injective
    rfl

/-- The constant map `E ⟶ E` at the object `x = 0`, induced by `[1] ⟶ [1]`, `i ↦ 0`. -/
def constX : interval ⟶ interval :=
  codiscreteSpace.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)

/-- The contraction of `E`: a categorical homotopy from `1_E` to the constant map at `x`,
`H(a, b) = a` for `b = x` and `H(a, b) = x` for `b = y`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §13.1, unnumbered. -/
def contraction : CategoricalHomotopy (𝟙 interval) constX where
  hom := contractHom
  hom_zero := by
    ext n m p
    apply Codiscrete.equivFun.injective
    funext j
    exact contractVertex_δ_one _ _
  hom_one := by
    ext n m p
    apply Codiscrete.equivFun.injective
    funext j
    exact contractVertex_δ_zero (Codiscrete.equivFun p.1 j) (Codiscrete.equivFun p.2 j).down

end HT.Witnesses.AlgebraicTopology.SimplicialSpace.Rezk.Completion
