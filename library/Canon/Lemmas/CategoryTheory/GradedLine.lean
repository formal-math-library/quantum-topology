/-
The category of graded lines `ℤ{n}`: a small preadditive category with three endofunctors, used
as a model for graded additive functors.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Graded lines

`GradedLine` has the objects `ℤ{n}`, `n : ℤ`, every hom group is `ℤ` and composition is
multiplication: it is the category of the free graded abelian groups of rank one, a morphism
`ℤ{a} ⟶ ℤ{b}` being homogeneous of degree `b - a`.

The module declares the category, its preadditive structure, three endofunctors (a translation,
a doubling of the indices, and the square on morphisms) and the fact that a family of subgroups
that is everything in one degree and zero in the others is an internal direct sum.
-/

universe u v

open CategoryTheory

namespace CategoryTheory

/-- The object `ℤ{n}` of the category of graded lines. -/
structure GradedLine where
  /-- The index `n` of `ℤ{n}`. -/
  n : ℤ

namespace GradedLine

/-- Every hom group of the category of graded lines is `ℤ`; composition is multiplication. -/
instance : Category.{0} GradedLine where
  Hom _ _ := ℤ
  id _ := (1 : ℤ)
  comp f g := Int.mul f g
  id_comp f := Int.one_mul f
  comp_id f := Int.mul_one f
  assoc f g h := Int.mul_assoc f g h

/-- The category of graded lines is preadditive. -/
instance : Preadditive GradedLine where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℤ)
  add_comp _ _ _ f f' g := Int.add_mul f f' g
  comp_add _ _ _ f g g' := Int.mul_add f g g'

/-- The generator `1 : ℤ{a} ⟶ ℤ{b}` of a hom group. -/
def gen (a b : GradedLine) : a ⟶ b := (1 : ℤ)

theorem gen_ne_zero (a b : GradedLine) : gen a b ≠ 0 :=
  one_ne_zero (α := ℤ)

/-- The translation `ℤ{a} ↦ ℤ{a + 1}`, the identity on hom groups. -/
def translate : GradedLine ⥤ GradedLine where
  obj a := ⟨a.n + 1⟩
  map f := (f : ℤ)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The doubling `ℤ{a} ↦ ℤ{2a}`, the identity on hom groups. -/
def double : GradedLine ⥤ GradedLine where
  obj a := ⟨2 * a.n⟩
  map f := (f : ℤ)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The square `f ↦ f * f` on hom groups, the identity on objects: a functor that is not
additive. -/
def square : GradedLine ⥤ GradedLine where
  obj a := a
  map f := Int.mul f f
  map_id _ := rfl
  map_comp f g := by
    show Int.mul (Int.mul f g) (Int.mul f g) = Int.mul (Int.mul f f) (Int.mul g g)
    exact mul_mul_mul_comm (G := ℤ) _ _ _ _

theorem translate_map_add {a b : GradedLine} (f g : a ⟶ b) :
    translate.map (f + g) = translate.map f + translate.map g :=
  rfl

theorem double_map_add {a b : GradedLine} (f g : a ⟶ b) :
    double.map (f + g) = double.map f + double.map g :=
  rfl

theorem square_map_gen_add_gen (a b : GradedLine) :
    square.map (gen a b + gen a b) ≠ square.map (gen a b) + square.map (gen a b) := by
  show Int.mul (1 + 1) (1 + 1) ≠ Int.mul 1 1 + Int.mul 1 1
  decide

end GradedLine

/-- The family of subgroups of an abelian group `M` that is `M` in degree `i₀` and zero in the
other degrees is an internal direct sum. -/
theorem isInternal_ite_top_bot (M : Type u) [AddCommGroup M] (i₀ : ℤ) :
    DirectSum.IsInternal (fun i : ℤ => if i = i₀ then (⊤ : AddSubgroup M) else ⊥) := by
  set A := fun i : ℤ => if i = i₀ then (⊤ : AddSubgroup M) else ⊥
  have key : ∀ x : DirectSum ℤ (fun i => A i), x = DirectSum.of (fun i => A i) i₀ (x i₀) := by
    intro x
    refine DFinsupp.ext fun i => ?_
    by_cases h : i = i₀
    · subst h; rw [DirectSum.of_eq_same]
    · have hx : ((x i : A i) : M) ∈ A i := (x i).2
      simp only [A, h, if_false, AddSubgroup.mem_bot] at hx
      rw [DirectSum.of_eq_of_ne i₀ i _ h]
      exact Subtype.ext hx
  refine ⟨fun x y hxy => ?_, fun m => ⟨DirectSum.of (fun i => A i) i₀ ⟨m, by simp [A]⟩, ?_⟩⟩
  · rw [key x, key y] at hxy ⊢
    simp only [DirectSum.coeAddMonoidHom_of] at hxy
    rw [Subtype.ext hxy]
  · rw [DirectSum.coeAddMonoidHom_of]

end CategoryTheory
