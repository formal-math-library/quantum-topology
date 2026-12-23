import Canon.Lemmas.TensorCat.SingleObjAction
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Shift.Basic

/-!
# Monoidal functors between one-object categories

For a commutative ring `R` the one-object category `SingleObj R` is monoidal, the tensor product of
morphisms being their product, and `⊗` is linear in each variable. A homomorphism of the
multiplicative monoids is a monoidal functor. It need not respect sums: over `𝔽₂`, the functor
`x ↦ x³` on `SingleObj 𝔽₂[t]` is monoidal and respects scalars, but `(1 + t)³ ≠ 1 + t³`.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Polynomial

attribute [local instance] SingleObj.commMonoidalCategory SingleObj.linearOfAlgebra

namespace ComplementaryLemmas

/-- The shift that is the identity in all degrees. -/
def identityShift (C : Type u) [Category.{v} C] : ShiftMkCore C ℤ where
  F _ := 𝟭 C
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm

section Monoid

variable {M : Type u} {N : Type v} [CommMonoid M] [CommMonoid N]

/-- The functor of a homomorphism of commutative monoids between the one-object categories is
monoidal, with identities as structure isomorphisms. -/
@[instance_reducible]
def toFunctorMonoidal (f : M →* N) : f.toFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f _ => by
        simp only [Iso.refl_hom, SingleObj.id_as_one, SingleObj.comp_as_mul, one_mul, mul_one]
        rfl
      μIso_hom_natural_right := fun _ f => by
        simp only [Iso.refl_hom, SingleObj.id_as_one, SingleObj.comp_as_mul, one_mul, mul_one]
        rfl
      associativity := fun _ _ _ => by
        simp only [Iso.refl_hom, SingleObj.id_as_one, SingleObj.comp_as_mul, one_mul, mul_one]
        change f (1 : M) * (1 : N) = (1 : N) * (1 : N)
        rw [map_one]
      left_unitality := fun _ => by
        simp only [Iso.refl_hom, SingleObj.id_as_one, SingleObj.comp_as_mul, mul_one]
        change (1 : N) = f (1 : M) * (1 : N)
        rw [map_one, mul_one]
      right_unitality := fun _ => by
        simp only [Iso.refl_hom, SingleObj.id_as_one, SingleObj.comp_as_mul, mul_one]
        change (1 : N) = f (1 : M) * (1 : N)
        rw [map_one, mul_one] }

end Monoid

section Ring

variable (k : Type v) (R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- The tensor product of the one-object category of a commutative ring is biadditive. -/
theorem singleObj_monoidalPreadditive : MonoidalPreadditive (SingleObj R) where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

attribute [local instance] singleObj_monoidalPreadditive

/-- The tensor product of the one-object category of a commutative `k`-algebra is `k`-bilinear. -/
theorem singleObj_monoidalLinear : MonoidalLinear k (SingleObj R) where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

end Ring

/-- The functor `x ↦ x³` on the one-object category of `𝔽₂[t]`. -/
def cube : SingleObj (ZMod 2)[X] ⥤ SingleObj (ZMod 2)[X] :=
  (powMonoidHom 3 : (ZMod 2)[X] →* (ZMod 2)[X]).toFunctor

/-- The functor `x ↦ x³` is monoidal. -/
@[instance_reducible]
def cubeMonoidal : cube.Monoidal :=
  toFunctorMonoidal (powMonoidHom 3 : (ZMod 2)[X] →* (ZMod 2)[X])

/-- The functor `x ↦ x³` respects multiplication by `𝔽₂`. -/
theorem cube_linear : cube.Linear (ZMod 2) where
  map_smul f a := by
    have h : a ^ 3 = a := by revert a; decide
    exact (smul_pow a (show (ZMod 2)[X] from f) 3).trans (congrArg (· • _) h)

/-- The functor `x ↦ x³` for `false ≤ true`, the identity for the other inequalities. -/
def cubeAlong : Bool → Bool → SingleObj (ZMod 2)[X] ⥤ SingleObj (ZMod 2)[X]
  | false, true => cube
  | _, _ => 𝟭 _

/-- The functors `cubeAlong` are monoidal. -/
@[instance_reducible]
def cubeAlongMonoidal : (i j : Bool) → (cubeAlong i j).Monoidal
  | false, true => cubeMonoidal
  | false, false | true, false | true, true => inferInstanceAs (𝟭 _).Monoidal

/-- The functors `cubeAlong` respect multiplication by `𝔽₂`. -/
theorem cubeAlong_linear : (i j : Bool) → (cubeAlong i j).Linear (ZMod 2)
  | false, true => cube_linear
  | false, false | true, false | true, true => inferInstanceAs ((𝟭 _).Linear (ZMod 2))

/-- The functors `cubeAlong` respect the composition of inequalities. -/
theorem cubeAlong_comp {i j l : Bool} (h : i ≤ j) (h' : j ≤ l) :
    cubeAlong i l = cubeAlong j l ⋙ cubeAlong i j ∧
      cubeAlong i l = cubeAlong i j ⋙ cubeAlong j l := by
  revert h h'
  cases i <;> cases j <;> cases l <;> intro h h' <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide) | exact absurd h' (by decide)

/-- The functor `x ↦ x³` does not respect sums: `(1 + t)³ ≠ 1 + t³` in `𝔽₂[t]`. -/
theorem cube_map_add_ne : cube.map (X := SingleObj.star _) (Y := SingleObj.star _)
    ((1 : (ZMod 2)[X]) + (X : (ZMod 2)[X]) : (ZMod 2)[X]) ≠
      (cube.map (X := SingleObj.star _) (Y := SingleObj.star _) (1 : (ZMod 2)[X]) +
        cube.map (X := SingleObj.star _) (Y := SingleObj.star _) (X : (ZMod 2)[X]) :) := by
  intro h
  have h1 : ((1 : (ZMod 2)[X]) + X) ^ 3 = 1 ^ 3 + X ^ 3 := h
  have h2 : ((1 : (ZMod 2)[X]) + X) ^ 3 = 1 ^ 3 + X ^ 3 + 3 * (X + X ^ 2) := by ring
  have h3 : (3 : (ZMod 2)[X]) * (X + X ^ 2) = 0 := by
    rw [h1] at h2
    simpa using h2.symm
  have h4 := congrArg (fun p => p.coeff 1) h3
  simp [show (3 : (ZMod 2)[X]) = C 1 from rfl] at h4

end ComplementaryLemmas
