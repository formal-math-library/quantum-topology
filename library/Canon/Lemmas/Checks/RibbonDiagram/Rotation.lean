import Canon.Lemmas.RibbonDiagram.RowRibbon
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.RibbonDiagram.Figure

/-!
# The Reshetikhin–Turaev functor on a rotated graph

A coloured ribbon graph `T` from the row `X` to the row `Y` is turned upside down by a rotation
of the plane through the angle `π`.  The result is a graph from the dual row of `Y` to the dual
row of `X`, where the dual of a row is the reversed row with all signs changed, and it is the
dual morphism of `T` in the category of ribbon graphs.  Geer, Patureau-Mirand and Virelizier
compare its image under the functor `F` with the dual morphism of `F(T)` (their formula (8)): the
two agree up to the isomorphisms `ψ` that are the identity of `V^*` for an end `(V, +)` and the
pivotal isomorphism `V → V^{**}` for an end `(V, -)`.  This file proves the formula for
`RibbonDiagramB.eval`.

## Main results

* `Checks.RibbonDiagram.ends_dualRow`: the dual of a row, entry by entry.
* `Checks.RibbonDiagram.rotate`: the rotated graph; `Checks.RibbonDiagram.mk_rotate`: it is the
  dual morphism in the category of ribbon graphs.
* `Checks.RibbonDiagram.psi`: the morphism `ψ` from the object of the dual row to the dual of the
  object of the row; `Checks.RibbonDiagram.isIso_psi`: it is an isomorphism.
* `Checks.RibbonDiagram.eval_rotate`: `F(T^*)` is `ψ_Y`, the dual of `F(T)` and the inverse of
  `ψ_X`, in this order.
* `Checks.RibbonDiagram.eval_rotate_coupon`: the example of a coupon with one leg below and two
  legs of opposite directions above.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB

namespace Checks.RibbonDiagram

/-- The dual of a row has the entries of the row in the opposite order, with the opposite
signs. -/
theorem ends_dualRow {C : Type u} : ∀ X : FreeMonoidalCategory (C × Bool),
    ends (dualRow X) = ((ends X).map fun a => (a.1, !a.2)).reverse
  | .of (V, true) => rfl
  | .of (V, false) => rfl
  | .unit => rfl
  | .tensor X Y => by
    simp only [dualRow, ends, ends_dualRow X, ends_dualRow Y, List.map_append, List.reverse_append]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph `T` turned upside down by a half turn of the plane: its lower ends are bent up on
the right of `T` by the nested cups, and its upper ends are bent down on the left of `T` by the
nested caps. -/
def rotate {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    RibbonDiagramB C (dualRow Y) (dualRow X) :=
  (RibbonDiagramB.struct (ρ_ (dualRow Y)).inv).comp
    (((RibbonDiagramB.id (dualRow Y)).tensor (nestedCup X)).comp
      (((RibbonDiagramB.id (dualRow Y)).tensor (T.tensor (RibbonDiagramB.id (dualRow X)))).comp
        ((RibbonDiagramB.struct (α_ (dualRow Y) Y (dualRow X)).inv).comp
          (((nestedCap Y).tensor (RibbonDiagramB.id (dualRow X))).comp
            (RibbonDiagramB.struct (λ_ (dualRow X)).hom)))))

section

attribute [local instance] Row.rightRigid

/-- The rotated graph is the dual morphism of `T` in the category of coloured ribbon graphs. -/
theorem mk_rotate {X Y : Row C} (T : RibbonDiagramB C X Y) :
    Row.mk (X := dualRow Y) (Y := dualRow X) (rotate T) =
      rightAdjointMate (Row.mk (X := X) (Y := Y) T) := rfl

/-- Rotation respects isotopy. -/
theorem isotopic_rotate {X Y : Row C} {T T' : RibbonDiagramB C X Y} (h : IsotopicB T T') :
    IsotopicB (rotate T) (rotate T') :=
  Row.isotopic (congrArg (fun f : X ⟶ Y => rightAdjointMate f) (Row.sound h))

/-- A rotated stack of two graphs is the stack of the rotated graphs in the opposite order. -/
theorem isotopic_rotate_comp {X Y Z : Row C} (S : RibbonDiagramB C X Y)
    (T : RibbonDiagramB C Y Z) : IsotopicB (rotate (S.comp T)) ((rotate T).comp (rotate S)) :=
  Row.isotopic (comp_rightAdjointMate (X := X) (Y := Y) (Z := Z) (f := Row.mk S)
    (g := Row.mk T))

end

/-- The identification of the unit object with its dual turns the evaluation of the unit object
into a unitor. -/
theorem unit_comp_evaluation {D : Type u} [Category.{v} D] [MonoidalCategory D] (U : D)
    [ExactPairing (𝟙_ D) U] :
    (η_ (𝟙_ D) U ≫ (λ_ U).hom) ▷ 𝟙_ D ≫ ε_ (𝟙_ D) U = (λ_ (𝟙_ D)).hom := by
  have h := ExactPairing.evaluation_coevaluation (𝟙_ D) U
  have h2 : (λ_ U).hom ▷ 𝟙_ D ≫ ε_ (𝟙_ D) U =
      (α_ (𝟙_ D) U (𝟙_ D)).hom ≫ 𝟙_ D ◁ ε_ (𝟙_ D) U ≫ (λ_ (𝟙_ D)).hom := by
    rw [leftUnitor_naturality]
    monoidal
  rw [comp_whiskerRight, Category.assoc, h2, reassoc_of% h, unitors_equal]
  simp

/-- Let `p` and `q` be morphisms into the duals of `B` and `A`.  Their tensor product, read as a
morphism into the dual of `A ⊗ B`, is paired with `A ⊗ B` by pairing `q` with `A` and then `p`
with `B`. -/
theorem tensor_comp_evaluation {P Q A B : C} (p : P ⟶ (Bᘁ : C)) (q : Q ⟶ (Aᘁ : C))
    {a : Q ⊗ A ⟶ 𝟙_ C} {b : P ⊗ B ⟶ 𝟙_ C} (ha : q ▷ A ≫ ε_ A (Aᘁ : C) = a)
    (hb : p ▷ B ≫ ε_ B (Bᘁ : C) = b) :
    ((p ⊗ₘ q) ≫ (rightDualTensorIso A B).inv) ▷ (A ⊗ B) ≫ ε_ (A ⊗ B) ((A ⊗ B)ᘁ : C) =
      ((α_ P Q (A ⊗ B)).hom ≫ (𝟙 P ⊗ₘ ((α_ Q A B).inv ≫ (a ⊗ₘ 𝟙 B) ≫ (λ_ B).hom))) ≫ b := by
  have h := Pivotal.rightMate_evaluation (A ⊗ B) ((A ⊗ B)ᘁ : C) (A ⊗ B)
    ((Bᘁ : C) ⊗ (Aᘁ : C)) (𝟙 _)
  rw [whiskerLeft_id, Category.id_comp, ExactPairing.tensor_evaluation] at h
  rw [comp_whiskerRight, Category.assoc]
  refine (congrArg ((p ⊗ₘ q) ▷ (A ⊗ B) ≫ ·) h).trans ?_
  rw [← ha, ← hb, id_tensorHom, tensorHom_id]
  calc
    _ = 𝟙 _ ⊗≫ (p ▷ (Q ⊗ A) ≫ (Bᘁ : C) ◁ (q ▷ A ≫ ε_ A (Aᘁ : C))) ▷ B ⊗≫ ε_ B (Bᘁ : C) := by
      rw [tensorHom_def]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

variable [BraidedCategory C]

/-- The morphism `ψ` from the object attached to the dual row of `X` to the dual of the object
attached to `X`: the identity of `V^*` for the end `(V, +)`, the pivotal morphism `V ⟶ V^{**}` of
the twist for the end `(V, -)`, and for several ends the tensor product of the morphisms of the
ends, read through the identification of `Y^* ⊗ X^*` with `(X ⊗ Y)^*`. -/
def psi (θ : 𝟭 C ≅ 𝟭 C) : (X : FreeMonoidalCategory (C × Bool)) →
    (obj (dualRow X) ⟶ ((obj X)ᘁ : C))
  | .of (V, true) => 𝟙 (Vᘁ : C)
  | .of (V, false) => θ.hom.app V ≫ TensorCat.drinfeldMorphism V
  | .unit => η_ (obj .unit) ((obj .unit)ᘁ : C) ≫ (λ_ ((obj .unit)ᘁ : C)).hom
  | .tensor X Y => (psi θ Y ⊗ₘ psi θ X) ≫ (rightDualTensorIso (obj X) (obj Y)).inv

/-- Through `ψ` the evaluation of the object of a row is the value of the nested caps. -/
theorem psi_comp_evaluation (θ : 𝟭 C ≅ 𝟭 C) : ∀ X : FreeMonoidalCategory (C × Bool),
    psi θ X ▷ obj X ≫ ε_ (obj X) ((obj X)ᘁ : C) = eval θ (nestedCap X)
  | .of (V, true) => by
    change 𝟙 (Vᘁ : C) ▷ V ≫ ε_ V (Vᘁ : C) = ε_ V (Vᘁ : C)
    rw [id_whiskerRight, Category.id_comp]
  | .of (V, false) => by
    change (θ.hom.app V ≫ TensorCat.drinfeldMorphism V) ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) _ =
      (θ.hom.app V ⊗ₘ 𝟙 (Vᘁ : C)) ≫ (β_ V (Vᘁ : C)).hom ≫ ε_ V (Vᘁ : C)
    rw [comp_whiskerRight, Category.assoc, tensorHom_id]
    exact congrArg (θ.hom.app V ▷ (Vᘁ : C) ≫ ·)
      (TensorCat.drinfeldMorphism_whiskerRight_comp_evaluation V)
  | .unit => @unit_comp_evaluation C _ _ _ (RightRigidCategory.rightDual (obj .unit)).exact
  | .tensor X Y =>
    tensor_comp_evaluation (psi θ Y) (psi θ X) (psi_comp_evaluation θ X) (psi_comp_evaluation θ Y)

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- For a ribbon structure the morphism `ψ` is an isomorphism: the objects attached to a row and
to its dual row are dual to each other. -/
theorem isIso_psi (hθ : TensorCat.IsRibbon θ) (X : FreeMonoidalCategory (C × Bool)) :
    IsIso (psi θ X) := by
  have h : psi θ X = (rightDualIso (objDualRowPairing hθ X) HasRightDual.exact).hom := by
    apply Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := obj X)
    have h' := @Pivotal.rightMate_evaluation C _ _ (obj X) ((obj X)ᘁ : C) (obj X)
      (obj (dualRow X)) _ (objDualRowPairing hθ X) (𝟙 _)
    rw [whiskerLeft_id, Category.id_comp] at h'
    exact (psi_comp_evaluation θ X).trans h'.symm
  rw [h]
  infer_instance

/-- For a ribbon structure, the value of the rotated graph is the mate of the value of the graph,
for the dualities of the nested cups and caps. -/
theorem eval_rotate_eq_rightMate (hθ : TensorCat.IsRibbon θ)
    {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    eval θ (rotate T) = @Pivotal.rightMate C _ _ (obj X) (obj (dualRow X)) (obj Y)
      (obj (dualRow Y)) (objDualRowPairing hθ X) (objDualRowPairing hθ Y) (eval θ T) := by
  have h : (𝟙 (obj (dualRow Y)) ⊗ₘ (eval θ T ⊗ₘ 𝟙 (obj (dualRow X))) :
      obj (dualRow Y) ⊗ (obj X ⊗ obj (dualRow X)) ⟶ _) =
      obj (dualRow Y) ◁ eval θ T ▷ obj (dualRow X) := by
    rw [id_tensorHom, tensorHom_id]
  simp only [rotate, eval_comp, eval_tensor, eval_id, eval_struct,
    project_map_associator_inv, project_map_leftUnitor_hom, project_map_rightUnitor_inv]
  erw [h, id_tensorHom, tensorHom_id]
  rfl

/-- The value of the rotated graph followed by `ψ` is `ψ` followed by the dual of the value of the
graph. -/
theorem eval_rotate_comp_psi (hθ : TensorCat.IsRibbon θ)
    {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    eval θ (rotate T) ≫ psi θ X = psi θ Y ≫ (eval θ T)ᘁ := by
  apply Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := obj X)
  rw [comp_whiskerRight, Category.assoc, psi_comp_evaluation, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, psi_comp_evaluation,
    eval_rotate_eq_rightMate hθ]
  exact @Pivotal.rightMate_evaluation C _ _ (obj X) (obj (dualRow X)) (obj Y)
      (obj (dualRow Y)) (objDualRowPairing hθ X) (objDualRowPairing hθ Y) (eval θ T)

/-- **Formula (8) of Geer, Patureau-Mirand and Virelizier**: the Reshetikhin–Turaev functor sends
the graph `T` rotated by `π` to the dual morphism of the value of `T`, up to the isomorphisms `ψ`
of its source and target rows. -/
theorem eval_rotate (hθ : TensorCat.IsRibbon θ) {X Y : FreeMonoidalCategory (C × Bool)}
    (T : RibbonDiagramB C X Y) :
    eval θ (rotate T) =
      psi θ Y ≫ (eval θ T)ᘁ ≫ @inv C _ _ _ (psi θ X) (isIso_psi hθ X) := by
  have := isIso_psi hθ X
  rw [← Category.assoc, ← eval_rotate_comp_psi hθ, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

/-- The example of the source: the coupon of `h : U ⟶ V ⊗ W^*`, with the leg `(U, +)` below and
the legs `(V, +)` and `(W, -)` above, becomes under the rotation a graph from the row
`(W, +), (V, -)` to the row `(U, -)`, whose value is the pivotal morphism of `W` beside the identity
of `V^*`, read as a morphism into the dual of `V ⊗ W^*`, followed by the dual of `h`. -/
theorem eval_rotate_coupon (hθ : TensorCat.IsRibbon θ) (U V W : C) (h : U ⟶ V ⊗ (Wᘁ : C)) :
    eval θ (rotate (RibbonDiagramB.coupon (FreeMonoidalCategory.of (U, true))
        ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, false))) h)) =
      (((θ.hom.app W ≫ TensorCat.drinfeldMorphism W) ⊗ₘ 𝟙 (Vᘁ : C)) ≫
        (rightDualTensorIso V (Wᘁ : C)).inv) ≫ hᘁ :=
  (Category.comp_id _).symm.trans (eval_rotate_comp_psi hθ _)

end Checks.RibbonDiagram
