/-
Tests for the string diagrams of a bicategory with chosen right adjoints.
-/
import Canon.CategoryTheory.Bicategory.Pivotal.StringDiagram
import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.Lemmas.CategoryTheory.Bicategory.GradedLinesPivotal
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjAdjoint

/-!
# Tests for string diagrams

The 2-morphism that a string diagram stands for is computed on the generating diagrams, the
moves of the calculus are proved (a bare string on a stack, the two ways of reading a grid of
four diagrams, the two zig-zags), and the conventions for the order of a stack, of a row, of the
strands of a cup and a cap and for the label of a downward string are fixed by the bottom and
top of the diagrams.  The source's case is recovered: in a planar pivotal 2-category the circle
with a node is the left or right planar trace, with its value in the two-object example
`Vec_{ℤ/4}` over `𝔽₅`, and in a rigid monoidal category cups and caps are coevaluations and
evaluations.
-/

namespace CategoryTheory.Bicategory.StringDiagram

universe w v u

open Bicategory

section General

variable {B : Type u} [Bicategory.{w, v} B] {R : ∀ ⦃a b : B⦄ (f : a ⟶ b), RightAdjoint f}
  {a b c : B}

/-- The 2-morphism that a string diagram stands for. -/
def value {f g : a ⟶ b} {α : f ⟶ g} (_ : StringDiagram R α) : f ⟶ g :=
  α

/-- Value. A bare string pointing upwards stands for the identity of its label. -/
theorem value_up (f : a ⟶ b) : (up f : StringDiagram R _).value = 𝟙 f :=
  rfl

/-- Value. The string of `f` pointing downwards stands for the identity of the right adjoint
of `f`, as does an upward string with that label. -/
theorem value_down (f : a ⟶ b) :
    (down f : StringDiagram R _).value = 𝟙 (R f).right ∧
      (down f : StringDiagram R _).value = (up (R f).right : StringDiagram R _).value :=
  ⟨rfl, rfl⟩

/-- Property. Every 2-morphism is drawn by some diagram, and a diagram that is drawn for `α`
stands for `α`. -/
theorem nonempty_and_value {f g : a ⟶ b} (α : f ⟶ g) :
    Nonempty (StringDiagram R α) ∧ ∀ D : StringDiagram R α, D.value = α :=
  ⟨⟨node α⟩, fun _ => rfl⟩

/-- Value. Two nodes on one string stand for the composite, the lower one first. -/
theorem value_stack_node_node {f g h : a ⟶ b} (α : f ⟶ g) (β : g ⟶ h) :
    (stack (node α) (node β) : StringDiagram R _).value = α ≫ β :=
  rfl

/-- Property. Putting a bare string below or above a diagram does not change the 2-morphism
that it stands for. -/
theorem value_stack_up {f g : a ⟶ b} {α : f ⟶ g} (D : StringDiagram R α) :
    (stack (up f) D).value = D.value ∧ (stack D (up g)).value = D.value :=
  ⟨Category.id_comp _, Category.comp_id _⟩

/-- Property. A stack of three diagrams stands for one 2-morphism, however it is read. -/
theorem value_stack_stack {f g h k : a ⟶ b} {α : f ⟶ g} {β : g ⟶ h} {γ : h ⟶ k}
    (D₁ : StringDiagram R α) (D₂ : StringDiagram R β) (D₃ : StringDiagram R γ) :
    (stack (stack D₁ D₂) D₃).value = (stack D₁ (stack D₂ D₃)).value :=
  Category.assoc _ _ _

/-- Value. Two bare strings side by side stand for the identity of the composite of their
labels, the left label being applied last. -/
theorem value_beside_up_up (f : a ⟶ b) (g : b ⟶ c) :
    (beside (up g) (up f) : StringDiagram R _).value = 𝟙 (f ≫ g) := by
  simp [value]

/-- Value. Two nodes side by side stand for the horizontal composite of their marks, which
does not depend on which node is drawn higher. -/
theorem value_beside_node_node {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') :
    (beside (node β) (node α) : StringDiagram R _).value = α ▷ g ≫ f' ◁ β ∧
      (beside (node β) (node α) : StringDiagram R _).value = f ◁ β ≫ α ▷ g' :=
  ⟨rfl, (whisker_exchange α β).symm⟩

/-- Property. The two heights at which nodes on neighbouring strings can be drawn give the
same 2-morphism. -/
theorem value_stack_beside_exchange {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') :
    (stack (beside (up g) (node α)) (beside (node β) (up f')) : StringDiagram R _).value =
      (stack (beside (node β) (up f)) (beside (up g') (node α)) : StringDiagram R _).value := by
  simp [value, whisker_exchange]

/-- Property. A grid of four diagrams stands for one 2-morphism, whether it is read as two
stacks side by side or as two rows stacked. -/
theorem value_beside_stack {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} {β₁ : g ⟶ g'} {β₂ : g' ⟶ g''}
    {α₁ : f ⟶ f'} {α₂ : f' ⟶ f''} (L₁ : StringDiagram R β₁) (L₂ : StringDiagram R β₂)
    (D₁ : StringDiagram R α₁) (D₂ : StringDiagram R α₂) :
    (beside (stack L₁ L₂) (stack D₁ D₂)).value = (stack (beside L₁ D₁) (beside L₂ D₂)).value := by
  simp only [value, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc]

/-- Value. The cup of `f` stands for the unit and the cap of `f` for the counit of the chosen
adjunction. -/
theorem value_cup_cap (f : a ⟶ b) :
    (cup f : StringDiagram R _).value = (R f).adj.unit ∧
      (cap f : StringDiagram R _).value = (R f).adj.counit :=
  ⟨rfl, rfl⟩

/-- Property. The first zig-zag: the string of `f` with a cup on its right, followed by a cap
on its left, can be pulled straight.  The three nodes are the unitors and the associator, which
a drawing does not show. -/
theorem value_zigzag (f : a ⟶ b) :
    (stack (node (λ_ f).inv) (stack (beside (up f) (cup f))
      (stack (node (α_ f (R f).right f).hom) (stack (beside (cap f) (up f))
        (node (ρ_ f).hom)))) : StringDiagram R _).value = 𝟙 f := by
  have h := (R f).adj.left_triangle
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerRightIso_hom, Category.comp_id, id_whiskerRight] at h
  simp only [value, whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp]
  calc (λ_ f).inv ≫ (R f).adj.unit ▷ f ≫ (α_ f (R f).right f).hom ≫
        f ◁ (R f).adj.counit ≫ (ρ_ f).hom
      = (λ_ f).inv ≫ ((R f).adj.unit ▷ f ≫ (α_ f (R f).right f).hom ≫
          f ◁ (R f).adj.counit) ≫ (ρ_ f).hom := by simp only [Category.assoc]
    _ = 𝟙 f := by rw [h]; simp

/-- Property. The second zig-zag: the downward string of `f` with a cup on its left, followed
by a cap on its right, can be pulled straight. -/
theorem value_zigzag_down (f : a ⟶ b) :
    (stack (node (ρ_ (R f).right).inv) (stack (beside (cup f) (down f))
      (stack (node (α_ (R f).right f (R f).right).inv) (stack (beside (down f) (cap f))
        (node (λ_ (R f).right).hom)))) : StringDiagram R _).value = 𝟙 (R f).right := by
  have h := (R f).adj.right_triangle
  simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, Iso.symm_hom, whiskerRightIso_hom, Category.id_comp, id_whiskerRight] at h
  simp only [value, whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp]
  calc (ρ_ (R f).right).inv ≫ (R f).right ◁ (R f).adj.unit ≫
        (α_ (R f).right f (R f).right).inv ≫ (R f).adj.counit ▷ (R f).right ≫
          (λ_ (R f).right).hom
      = (ρ_ (R f).right).inv ≫ ((R f).right ◁ (R f).adj.unit ≫
          (α_ (R f).right f (R f).right).inv ≫ (R f).adj.counit ▷ (R f).right) ≫
            (λ_ (R f).right).hom := by simp only [Category.assoc]
    _ = 𝟙 (R f).right := by rw [h]; simp

/-- Convention. The bottom and the top of two bare strings `g` and `f` side by side, `g` on
the left, are the composite `f ≫ g`, in which the left string is applied last. -/
theorem sigma_value_beside_up_up (f g : a ⟶ a) :
    (⟨_, (beside (up g) (up f) : StringDiagram R _).value⟩ : Σ h : a ⟶ a, h ⟶ h) =
      ⟨f ≫ g, 𝟙 (f ≫ g)⟩ := by
  rw [value_beside_up_up]

/-- Convention. A diagram is read from bottom to top: a stack of a node `α : f ⟶ g` below a
node `β : g ⟶ f` has the label `f` at its bottom and its top, and stands for `α ≫ β`. -/
theorem sigma_value_stack_node_node {f g : a ⟶ b} (α : f ⟶ g) (β : g ⟶ f) :
    (⟨_, (stack (node α) (node β) : StringDiagram R _).value⟩ : Σ h : a ⟶ b, h ⟶ h) =
      ⟨f, α ≫ β⟩ :=
  rfl

/-- Convention. The strands at the top of the cup of `f` are the right adjoint of `f` on the
left and `f` on the right: the top is `f ≫ (R f).right`, the target of the unit. -/
theorem sigma_value_cup (f : a ⟶ a) :
    (⟨_, (cup f : StringDiagram R _).value⟩ : Σ h : a ⟶ a, 𝟙 a ⟶ h) =
      ⟨f ≫ (R f).right, (R f).adj.unit⟩ :=
  rfl

/-- Convention. The strands at the bottom of the cap of `f` are `f` on the left and its right
adjoint on the right: the bottom is `(R f).right ≫ f`, the source of the counit. -/
theorem sigma_value_cap (f : a ⟶ a) :
    (⟨_, (cap f : StringDiagram R _).value⟩ : Σ h : a ⟶ a, h ⟶ 𝟙 a) =
      ⟨(R f).right ≫ f, (R f).adj.counit⟩ :=
  rfl

/-- Convention. The string of `f` pointing downwards has the right adjoint of `f` as its
label, not `f`. -/
theorem sigma_value_down (f : a ⟶ a) :
    (⟨_, (down f : StringDiagram R _).value⟩ : Σ h : a ⟶ a, h ⟶ h) =
      ⟨(R f).right, 𝟙 (R f).right⟩ :=
  rfl

end General

section PlanarPivotal

variable {B : Type u} [Bicategory.{w, v} B] (P : PlanarPivotal B) {a b : B}

/-- The right adjoints that a planar pivotal structure chooses. -/
def ofPlanarPivotal : ∀ ⦃a b : B⦄ (f : a ⟶ b), RightAdjoint f :=
  fun _ _ f => ⟨P.dual f, P.adj f⟩

/-- The source's case. In a planar pivotal 2-category the downward string of `f` has the label
`f*`, the cup of `f` is the unit `η_f` and the cap of `f` is the counit `ε_f` of the
structure. -/
theorem value_ofPlanarPivotal (f : a ⟶ b) :
    (down f : StringDiagram (ofPlanarPivotal P) _).value = 𝟙 (P.dual f) ∧
      (cup f : StringDiagram (ofPlanarPivotal P) _).value = (P.adj f).unit ∧
      (cap f : StringDiagram (ofPlanarPivotal P) _).value = (P.adj f).counit :=
  ⟨rfl, rfl, rfl⟩

/-- The source's case. In a planar pivotal 2-category the circle made of the cup of `f`, a node
`α` on its upward strand and the cap of `f*` stands for the left planar trace of `α`.  The
middle node is the equality `f = f**` of labels, which a drawing does not show. -/
theorem value_circle_eq_leftTrace {f : a ⟶ b} (α : f ⟶ f) :
    (stack (cup f) (stack (beside (down f) (node α))
      (stack (node (eqToHom (congrArg (· ≫ P.dual f) (P.dual_dual f).symm)))
        (cap (P.dual f)))) : StringDiagram (ofPlanarPivotal P) _).value = P.leftTrace α := by
  simp [value, ofPlanarPivotal, PlanarPivotal.leftTrace]

/-- The source's case. In a planar pivotal 2-category the circle made of the cup of `f*`, a
node `α` on its downward strand and the cap of `f` stands for the right planar trace of `α`. -/
theorem value_circle_eq_rightTrace {f : a ⟶ b} (α : f ⟶ f) :
    (stack (cup (P.dual f)) (stack (node (eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual f))))
      (stack (beside (node α) (down f)) (cap f))) :
        StringDiagram (ofPlanarPivotal P) _).value = P.rightTrace α := by
  simp [value, ofPlanarPivotal, PlanarPivotal.rightTrace]

end PlanarPivotal

section VecZ4

open DRCopairingExample

/-- The 1-morphism `1 ∈ ℤ/4` of `Vec_{ℤ/4}`. -/
def gOne : Pt.star ⟶ Pt.star :=
  (1 : ZMod 4)

/-- The 2-morphism of the circle of the 1-morphism `1` of `Vec_{ℤ/4}`: the unit of `1`, the
equality `1 = -(-1)` of labels and the counit of the adjoint `-1`. -/
def circleOneValue : 𝟙 Pt.star ⟶ 𝟙 Pt.star :=
  (pivZ4.adj gOne).unit ≫
    eqToHom (congrArg (· ≫ pivZ4.dual gOne) (pivZ4.dual_dual gOne).symm) ≫
      (pivZ4.adj (pivZ4.dual gOne)).counit

/-- The circle of the 1-morphism `1` of `Vec_{ℤ/4}`: its cup below the cap of its adjoint `-1`,
with the node of the equality `1 = -(-1)` of labels between them. -/
def circleOne : StringDiagram (ofPlanarPivotal pivZ4) circleOneValue :=
  stack (cup gOne) (stack
    (node (eqToHom (congrArg (· ≫ pivZ4.dual gOne) (pivZ4.dual_dual gOne).symm)))
    (cap (pivZ4.dual gOne)))

/-- Example of the source's kind. In the planar pivotal 2-category `Vec_{ℤ/4}` over `𝔽₅`, where
`g* = -g` and the unit of `g` is the scalar `χ(g) = 2 ^ g`, the circle of the 1-morphism `1`
stands for the scalar `4 = χ(1)²`. -/
theorem val_value_circleOne : Cell2.val circleOne.value = 4 := by
  simp only [value, circleOneValue, val_comp, val_eqToHom]
  decide

/-- Non-example. In `Vec_{ℤ/4}` over `𝔽₅` the circle of the 1-morphism `1` does not stand for
the identity, for which the bare string of the identity 1-morphism stands: a closed string
cannot be erased. -/
theorem value_circleOne_ne :
    circleOne.value ≠ (up (𝟙 Pt.star) : StringDiagram (ofPlanarPivotal pivZ4) _).value := by
  intro h
  have h' := congrArg Cell2.val h
  rw [val_value_circleOne] at h'
  exact absurd h' (by decide)

end VecZ4

section Rigid

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The right adjoints in the one-object bicategory of a right rigid monoidal category: the
right duals, with the coevaluations as units and the evaluations as counits. -/
def ofRightRigid : ∀ ⦃a b : MonoidalSingleObj C⦄ (f : a ⟶ b), RightAdjoint f :=
  fun _ _ X => ⟨(show C from X)ᘁ, MonoidalSingleObj.adjunctionOfExactPairing (show C from X) _⟩

/-- Instance. In the one-object bicategory of a right rigid monoidal category the cup of an
object `X` is the coevaluation `𝟙 ⟶ X ⊗ Xᘁ` and its cap is the evaluation `Xᘁ ⊗ X ⟶ 𝟙`. -/
theorem value_cup_cap_ofRightRigid (X : C) :
    (cup (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C) X :
        StringDiagram (ofRightRigid (C := C)) _).value = η_ X Xᘁ ∧
      (cap (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C) X :
        StringDiagram (ofRightRigid (C := C)) _).value = ε_ X Xᘁ :=
  ⟨rfl, rfl⟩

/-- Instance. In the one-object bicategory of a monoidal category two nodes side by side stand
for the tensor product of their marks; the mark of the right node is the first factor, since
composition of 1-morphisms there is the tensor product in this order. -/
theorem value_beside_ofRightRigid {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    (beside (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C)
      (c := MonoidalSingleObj.star C) (f := X) (f' := Y) (g := Z) (g' := W) (node g) (node f) :
        StringDiagram (ofRightRigid (C := C)) _).value = f ⊗ₘ g :=
  (MonoidalCategory.tensorHom_def f g).symm

end Rigid

end CategoryTheory.Bicategory.StringDiagram
