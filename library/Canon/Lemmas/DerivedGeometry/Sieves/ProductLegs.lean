import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams

/-!
# Diagrams of the shape of a product from their legs

The shape of a finite product has no composable pair of arrows other than identities, so edges
out of a vertex are the legs of a diagram of that shape.

## Main result

* `DerivedGeometry.exists_productLeg_edge_eq`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable {B : SSet.{u + 1}} {n : ℕ} {a : B _⦋0⦌} {x : ULift.{u + 1} (Fin n) → B _⦋0⦌}
  (e : ∀ i, SSet.Edge a (x i))

/-- The vertices of a chain of the shape of a product that come before the cone point's last
occurrence, as a map to the interval. -/
def legIndicator {m : SimplexCategory} (σ : ComposableArrows (ProductShape.{u} n)ᵒᵖ m.len) :
    m ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun j => match (σ.obj j).unop with
      | WithTerminal.star => 0
      | WithTerminal.of _ => 1,
    fun i j hij => by
      have f : (σ.obj j).unop ⟶ (σ.obj i).unop := (σ.map (homOfLE hij)).unop
      dsimp only
      revert f
      generalize (σ.obj i).unop = p
      generalize (σ.obj j).unop = q
      intro f
      cases q with
      | star => cases p with
        | star => exact le_refl _
        | of d => exact f.elim
      | of d => exact Fin.le_last _⟩

/-- The value on a simplex with given last object and indicator of the diagram with legs `e`. -/
def legValue {m : SimplexCategory} (o : ProductShape.{u} n) (f : m ⟶ ⦋1⦌) : B.obj (op m) :=
  match o with
  | WithTerminal.star => B.map (SimplexCategory.const m ⦋0⦌ 0).op a
  | WithTerminal.of d => B.map f.op (e d.as).edge

/-- Edges out of a vertex are the legs of a diagram of the shape of a product. -/
theorem exists_productLeg_edge_eq :
    ∃ F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ B,
      F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))) = a ∧
        ∀ i, (productLeg F i).edge = (e i).edge := by
  let val : ∀ (m : SimplexCategoryᵒᵖ), (nerve (ProductShape.{u} n)ᵒᵖ).obj m → B.obj m := fun m σ =>
    legValue e (σ.obj (Fin.last _)).unop (legIndicator (m := m.unop) σ)
  have nat : ∀ (l m : SimplexCategory) (θ : l ⟶ m)
      (σ : ComposableArrows (ProductShape.{u} n)ᵒᵖ m.len),
      legValue e (σ.obj (θ.toOrderHom (Fin.last _))).unop (θ ≫ legIndicator σ) =
        B.map θ.op (legValue e (σ.obj (Fin.last _)).unop (legIndicator σ)) := by
    intro l m θ σ
    have f : (σ.obj (Fin.last _)).unop ⟶ (σ.obj (θ.toOrderHom (Fin.last _))).unop :=
      (σ.map (homOfLE (Fin.le_last _))).unop
    have hc : ∀ z : B _⦋0⦌, B.map (SimplexCategory.const l ⦋0⦌ 0).op z =
        B.map θ.op (B.map (SimplexCategory.const m ⦋0⦌ 0).op z) := fun z => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      rfl
    generalize hp : (σ.obj (θ.toOrderHom (Fin.last _))).unop = p at f ⊢
    generalize hq : (σ.obj (Fin.last _)).unop = q at f ⊢
    cases q with
    | star => cases p with
      | star => exact hc a
      | of d => exact f.elim
    | of d => cases p with
      | star =>
        have h₀ : θ ≫ legIndicator σ = SimplexCategory.const l ⦋0⦌ 0 ≫ SimplexCategory.δ 1 := by
          refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
          refine le_antisymm ?_ (Fin.zero_le _)
          refine le_trans (((legIndicator σ).toOrderHom).monotone
            (θ.toOrderHom.monotone (Fin.le_last j))) (le_of_eq ?_)
          show (legIndicator σ).toOrderHom (θ.toOrderHom (Fin.last _)) = _
          show (match (σ.obj (θ.toOrderHom (Fin.last _))).unop with
            | WithTerminal.star => (0 : Fin 2)
            | WithTerminal.of _ => 1) = 0
          rw [hp]
        show B.map _ a = B.map θ.op (B.map (legIndicator σ).op (e d.as).edge)
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, h₀, op_comp,
          Functor.map_comp, ConcreteCategory.comp_apply]
        exact congrArg _ (e d.as).src_eq.symm
      | of d' =>
        obtain rfl : d = d' := Discrete.ext (Discrete.eq_of_hom (WithTerminal.down f))
        show B.map _ _ = B.map θ.op (B.map (legIndicator σ).op (e d.as).edge)
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  let F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ B :=
    { app := fun m => ↾(val m)
      naturality := fun m l θ => ConcreteCategory.hom_ext _ _ fun σ => nat _ _ θ.unop σ }
  refine ⟨F, ?_, fun i => ?_⟩
  · show B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Subsingleton.elim (α := Fin 1) _ _)),
      op_id, B.map_id]
    rfl
  · show B.map (legIndicator (m := ⦋1⦌) (ComposableArrows.mk₁
      (Quiver.Hom.op ((productShapeCofan.{u} n).inj i)))).op (e i).edge = (e i).edge
    rw [show legIndicator (m := ⦋1⦌) (ComposableArrows.mk₁
      (Quiver.Hom.op ((productShapeCofan.{u} n).inj i))) = 𝟙 _ from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by fin_cases j <;> rfl)),
      op_id, B.map_id]
    rfl

end DerivedGeometry

end
