/-
Tests for the mirror image of a diagram in a dagger category: single boxes, rows of two boxes,
the empty diagram, the first properties (order reversed, involution, number of boxes), the
morphisms drawn, and integer matrices with the transpose.
-/
import Canon.CategoryTheory.Dagger.Mirror
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Int.Basic

namespace CategoryTheory.DaggerCat.MirrorSanity

open Quiver

section Laws

universe v u

variable (D : DaggerCat.{v, u})

/-! ### Single boxes -/

/-- The box of `f` draws `f`. -/
theorem value_box {A B : D.Obj} (f : A ⟶ B) :
    mirror.value (D := D) f.toPos.toPath = f :=
  Category.id_comp f

/-- The reflected box of `f : A ⟶ B`, read from `B` to `A`, draws the adjoint of `f`. -/
theorem value_reflectedBox {A B : D.Obj} (f : A ⟶ B) :
    mirror.value (D := D) f.toNeg.toPath = D.adj f :=
  Category.id_comp (D.adj f)

/-- The mirror image of the box of `f` is the reflected box of `f`: the same label, the marked
corner on the other side. -/
theorem mirror_box {A B : D.Obj} (f : A ⟶ B) :
    (D.mirror f.toPos.toPath).1 = f.toNeg.toPath :=
  rfl

/-- The mirror image of the reflected box of `f` is the box of `f`. -/
theorem mirror_reflectedBox {A B : D.Obj} (f : A ⟶ B) :
    (D.mirror f.toNeg.toPath).1 = f.toPos.toPath :=
  rfl

/-- The marked corner tells a box from its reflection, also for an endomorphism. -/
theorem box_ne_reflectedBox {A : D.Obj} (f g : A ⟶ A) :
    (f.toPos.toPath : mirror.Diagram D A A) ≠ g.toNeg.toPath := by
  intro h
  exact Sum.inl_ne_inr (eq_of_heq (Quiver.Path.cons.inj h).2.2)

/-- The mirror image of a box is not that box, whatever its label. -/
theorem mirror_box_ne {A : D.Obj} (f : A ⟶ A) :
    (D.mirror f.toPos.toPath).1 ≠ f.toPos.toPath :=
  fun h => box_ne_reflectedBox D f f h.symm

/-- The mirror image of the box of `f` is not the box of the adjoint of `f`, although the two
draw the same morphism: reflecting a box does not change its label. -/
theorem mirror_box_ne_box_adj {A B : D.Obj} (f : A ⟶ B) :
    (D.mirror f.toPos.toPath).1 ≠ (D.adj f).toPos.toPath ∧
      mirror.value (D.mirror f.toPos.toPath).1 =
        mirror.value (D := D) (D.adj f).toPos.toPath := by
  refine ⟨fun h => ?_, ?_⟩
  · exact Sum.inr_ne_inl (eq_of_heq (Quiver.Path.cons.inj h).2.2)
  · rw [mirror_box, value_reflectedBox, value_box]

/-! ### Whole diagrams -/

/-- The empty diagram is its own mirror image, and draws the identity. -/
theorem mirror_nil (A : D.Obj) :
    (D.mirror (Quiver.Path.nil : mirror.Diagram D A A)).1 = Quiver.Path.nil ∧
      mirror.value (Quiver.Path.nil : mirror.Diagram D A A) = 𝟙 A :=
  ⟨rfl, rfl⟩

/-- Reflecting a whole diagram reverses the order of its parts. -/
theorem mirror_comp {A B C : D.Obj} (d : mirror.Diagram D A B) (d' : mirror.Diagram D B C) :
    (D.mirror (d.comp d')).1 = (D.mirror d').1.comp (D.mirror d).1 :=
  Quiver.Path.reverse_comp d d'

/-- Reflecting twice gives the diagram back. -/
theorem mirror_mirror {A B : D.Obj} (d : mirror.Diagram D A B) :
    (D.mirror (D.mirror d).1).1 = d :=
  Quiver.Path.reverse_reverse d

/-- So reflection is a bijection between the diagrams from `A` to `B` and those from `B` to
`A`. -/
theorem mirror_bijective (A B : D.Obj) :
    Function.Bijective fun d : mirror.Diagram D A B => (D.mirror d).1 :=
  Function.bijective_iff_has_inverse.2
    ⟨fun d => (D.mirror d).1, fun d => mirror_mirror D d, fun d => mirror_mirror D d⟩

/-- Reversing a path keeps its length. -/
theorem length_reverse {V : Type*} [Quiver V] [Quiver.HasReverse V] {a b : V}
    (p : Quiver.Path a b) : p.reverse.length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [Quiver.Path.reverse, Quiver.Path.length_comp, ih, Quiver.Path.length_toPath,
      Quiver.Path.length_cons, Nat.add_comm]

/-- A diagram and its mirror image have the same number of boxes. -/
theorem length_mirror {A B : D.Obj} (d : mirror.Diagram D A B) :
    (D.mirror d).1.length = d.length :=
  length_reverse d

/-- The rule of the calculus: the mirror image of a diagram draws the adjoint of the morphism
that the diagram draws. -/
theorem value_mirror {A B : D.Obj} (d : mirror.Diagram D A B) :
    mirror.value (D.mirror d).1 = D.adj (mirror.value d) :=
  (D.mirror d).2

/-- A diagram made of two parts draws the composite of what the parts draw. -/
theorem value_comp {A B C : D.Obj} (d : mirror.Diagram D A B) (d' : mirror.Diagram D B C) :
    mirror.value (d.comp d') = mirror.value d ≫ mirror.value d' :=
  mirror.value_comp d d'

/-- Two boxes in a row: the mirror image of `f` followed by `g` is the reflected box of `g`
followed by the reflected box of `f`, and it draws `g† ≫ f†`. -/
theorem mirror_box_box {A B C : D.Obj} (f : A ⟶ B) (g : B ⟶ C) :
    (D.mirror (f.toPos.toPath.comp g.toPos.toPath)).1 = g.toNeg.toPath.comp f.toNeg.toPath ∧
      mirror.value (D := D) (g.toNeg.toPath.comp f.toNeg.toPath) = D.adj g ≫ D.adj f := by
  refine ⟨rfl, ?_⟩
  rw [mirror.value_comp, value_reflectedBox, value_reflectedBox]

/-- A box followed by a reflected box: the diagram of `f ≫ h†` has as mirror image the box of
`h` followed by the reflected box of `f`, which draws `h ≫ f†`. -/
theorem mirror_box_reflectedBox {A B C : D.Obj} (f : A ⟶ B) (h : C ⟶ B) :
    mirror.value (D := D) (f.toPos.toPath.comp h.toNeg.toPath) = f ≫ D.adj h ∧
      (D.mirror (f.toPos.toPath.comp h.toNeg.toPath)).1 = h.toPos.toPath.comp f.toNeg.toPath ∧
      mirror.value (D := D) (h.toPos.toPath.comp f.toNeg.toPath) = h ≫ D.adj f := by
  refine ⟨?_, rfl, ?_⟩
  · rw [mirror.value_comp, value_box, value_reflectedBox]
  · rw [mirror.value_comp, value_box, value_reflectedBox]

end Laws

/-! ### Integer matrices with the transpose -/

/-- Integer `2 × 2` matrices with the transpose: a dagger category with one object, the
composite `f ≫ g` being the product `g * f`. -/
def matTwo : DaggerCat.{0, 0} where
  Obj := SingleObj (Matrix (Fin 2) (Fin 2) ℤ)
  adj := fun (f : Matrix (Fin 2) (Fin 2) ℤ) => f.transpose
  adj_id := fun _ => Matrix.transpose_one
  adj_comp := fun (f g : Matrix (Fin 2) (Fin 2) ℤ) => Matrix.transpose_mul g f
  adj_adj := fun (f : Matrix (Fin 2) (Fin 2) ℤ) => Matrix.transpose_transpose f

/-- The object of `matTwo`. -/
def matPt : matTwo.Obj :=
  SingleObj.star (Matrix (Fin 2) (Fin 2) ℤ)

/-- A matrix as a morphism of `matTwo`. -/
def matHom (m : Matrix (Fin 2) (Fin 2) ℤ) : matPt ⟶ matPt :=
  m

/-- Example: for `a = (1 2; 0 1)` and `b = (1 0; 3 1)`, the box of `a` followed by the reflected
box of `b` draws `bᵀ * a = (1 5; 0 1)`. -/
theorem value_matTwo :
    mirror.value (D := matTwo)
      ((matHom !![1, 2; 0, 1]).toPos.toPath.comp (matHom !![1, 0; 3, 1]).toNeg.toPath) =
        matHom !![1, 5; 0, 1] := by
  rw [mirror.value_comp, value_box, value_reflectedBox]
  show (!![1, 0; 3, 1] : Matrix (Fin 2) (Fin 2) ℤ).transpose * !![1, 2; 0, 1] = !![1, 5; 0, 1]
  decide

/-- Its mirror image, the box of `b` followed by the reflected box of `a`, draws the transpose
`(1 0; 5 1)`, which is another matrix. -/
theorem value_mirror_matTwo :
    (matTwo.mirror
      ((matHom !![1, 2; 0, 1]).toPos.toPath.comp (matHom !![1, 0; 3, 1]).toNeg.toPath)).1 =
        (matHom !![1, 0; 3, 1]).toPos.toPath.comp (matHom !![1, 2; 0, 1]).toNeg.toPath ∧
      mirror.value (D := matTwo)
        ((matHom !![1, 0; 3, 1]).toPos.toPath.comp (matHom !![1, 2; 0, 1]).toNeg.toPath) =
          matHom !![1, 0; 5, 1] ∧
      matHom !![1, 0; 5, 1] ≠ matHom !![1, 5; 0, 1] := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [mirror.value_comp, value_box, value_reflectedBox]
    show (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).transpose * !![1, 0; 3, 1] = !![1, 0; 5, 1]
    decide
  · show (!![1, 0; 5, 1] : Matrix (Fin 2) (Fin 2) ℤ) ≠ !![1, 5; 0, 1]
    decide

end CategoryTheory.DaggerCat.MirrorSanity
