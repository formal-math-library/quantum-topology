/-
The grading shift of graded finite sets.
-/
import Canon.Lemmas.CategoryTheory.GradedMat.Basic
import Mathlib.CategoryTheory.Shift.Basic

/-!
# The grading shift of graded finite sets

The category `GradedMat` of graded finite sets and rational matrices of degree zero has grading
shifts: `X{s}` is the set `X` with all degrees raised by `s`, and the shift of a morphism has
the same matrix.  This is the grading shift of finite-dimensional graded vector spaces, written
on homogeneous bases.

## Main definitions and results

* `CategoryTheory.GradedMat.shiftObj`: the set `X` with all degrees raised by `s`.
* the instance `HasShift GradedMat ℤ`.
* `CategoryTheory.GradedMat.shiftIsoShiftObj`: the shift `X⟦s⟧` is `shiftObj X s`.
-/

namespace CategoryTheory

namespace GradedMat

/-- The graded finite set `X` with all degrees raised by `s`. -/
abbrev shiftObj (X : GradedMat) (s : ℤ) : GradedMat where
  carrier := X.carrier
  deg x := X.deg x + s

/-- The functor raising all degrees by `s`; it does not change the matrix of a morphism. -/
def shiftObjFunctor (s : ℤ) : GradedMat ⥤ GradedMat where
  obj X := shiftObj X s
  map {X Y} f := ofMat (X := shiftObj X s) (Y := shiftObj Y s)
    (show Matrix X.carrier Y.carrier ℚ from mat f) fun _ _ h =>
      mat_apply_of_ne f fun h' => h (congrArg (· + s) h')

/-- The functor raising all degrees by `s` does not change the matrix of a morphism. -/
@[simp]
theorem mat_shiftObjFunctor_map (s : ℤ) {X Y : GradedMat} (f : X ⟶ Y) :
    mat ((shiftObjFunctor s).map f) = mat f :=
  rfl

/-- The matrix of the morphism given by an equality of two objects is the matrix of the
identification of their underlying sets. -/
theorem mat_eqToHom {X Y : GradedMat} (h : X = Y) :
    mat (eqToHom h) = permMat (cast (congrArg carrier h)) := by
  subst h
  exact permMat_id.symm

/-- Raising the degrees by zero changes nothing, up to isomorphism. -/
def shiftObjFunctorZero : shiftObjFunctor 0 ≅ 𝟭 GradedMat :=
  NatIso.ofComponents
    (fun X => ofEquiv (X := shiftObj X 0) (Y := X) (Equiv.refl X.carrier) fun x =>
      (add_zero (X.deg x)).symm)
    fun {X Y} f => hom_ext (by
      change mat f * permMat (Equiv.refl Y.carrier) = permMat (Equiv.refl X.carrier) * mat f
      simp only [Equiv.coe_refl, permMat_id, Matrix.mul_one, Matrix.one_mul])

/-- Raising the degrees by `n + m` is raising them by `n` and then by `m`, up to
isomorphism. -/
def shiftObjFunctorAdd (n m : ℤ) :
    shiftObjFunctor (n + m) ≅ shiftObjFunctor n ⋙ shiftObjFunctor m :=
  NatIso.ofComponents
    (fun X => ofEquiv (X := shiftObj X (n + m)) (Y := shiftObj (shiftObj X n) m)
      (Equiv.refl X.carrier) fun x => add_assoc (X.deg x) n m)
    fun {X Y} f => hom_ext (by
      change mat f * permMat (Equiv.refl Y.carrier) = permMat (Equiv.refl X.carrier) * mat f
      simp only [Equiv.coe_refl, permMat_id, Matrix.mul_one, Matrix.one_mul])

/-- The grading shifts of the category of graded finite sets by the integers: the shift by `s`
raises all degrees by `s`. -/
noncomputable instance : HasShift GradedMat ℤ :=
  hasShiftMk GradedMat ℤ
    { F := shiftObjFunctor
      zero := shiftObjFunctorZero
      add := shiftObjFunctorAdd
      assoc_hom_app := fun m₁ m₂ m₃ X => hom_ext (by
        rw [mat_comp, mat_comp, mat_comp, mat_eqToHom]
        change permMat (id : X.carrier → X.carrier) * permMat (id : X.carrier → X.carrier) =
          permMat (id : X.carrier → X.carrier) *
            (permMat (id : X.carrier → X.carrier) * permMat (id : X.carrier → X.carrier))
        simp only [permMat_id, Matrix.mul_one])
      zero_add_hom_app := fun n X => hom_ext (by
        rw [mat_comp, mat_eqToHom]
        change permMat (id : X.carrier → X.carrier) =
          permMat (id : X.carrier → X.carrier) * permMat (id : X.carrier → X.carrier)
        simp only [permMat_id, Matrix.mul_one])
      add_zero_hom_app := fun n X => hom_ext (by
        rw [mat_comp, mat_eqToHom]
        change permMat (id : X.carrier → X.carrier) =
          permMat (id : X.carrier → X.carrier) * permMat (id : X.carrier → X.carrier)
        simp only [permMat_id, Matrix.mul_one]) }

/-- The shift `X⟦s⟧` is the set `X` with all degrees raised by `s`. -/
theorem shift_eq_shiftObj (X : GradedMat) (s : ℤ) : X⟦s⟧ = shiftObj X s :=
  rfl

/-- The shift `X⟦s⟧` is isomorphic to the set `X` with all degrees raised by `s`. -/
noncomputable def shiftIsoShiftObj (X : GradedMat) (s : ℤ) : X⟦s⟧ ≅ shiftObj X s :=
  eqToIso (shift_eq_shiftObj X s)

end GradedMat

end CategoryTheory
