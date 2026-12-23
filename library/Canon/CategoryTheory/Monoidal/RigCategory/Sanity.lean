import Canon.CategoryTheory.Linear.TwoVectorSpace.KapranovVoevodsky.Sanity
import Canon.CategoryTheory.Monoidal.RigCategory
import Canon.Lemmas.CategoryTheory.RigCategory.DiscreteSum
import Canon.Lemmas.CategoryTheory.RigCategory.Distributive
import Canon.Lemmas.CategoryTheory.RigCategory.FinFreeSemimodule
import Canon.Lemmas.CategoryTheory.RigCategory.SignLine
import Canon.Lemmas.CategoryTheory.RigCategory.SumMonoidal
import Canon.Lemmas.CategoryTheory.RigCategory.ThinMonoidal
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Tests for rig categories

* In a symmetric rig category the right distributor and the right annihilator are determined
  by the left ones.
* Types, with the disjoint union and the cartesian product, form a symmetric rig category.
* Sign lines (residues modulo four with signs as automorphisms) form a strict symmetric rig
  category; with the Koszul symmetry on the sum, or with a twisted symmetry on the product, the
  strict distributors are not coherent.
* On the discrete category of a monoid, rig category structures with a given sum of objects
  exist exactly when the sum makes the monoid a rig; so every rig gives one, without additive
  inverses, and a nontrivial group carries none.
* Distributivity up to a mere morphism is not enough: the three levels `0 < 1 < 2` with the
  minimum and the truncated sum carry no rig category structure.
* A symmetric product preserves finite coproducts in each variable exactly when there is a
  symmetric rig category structure whose sum is the coproduct; the cartesian product of types
  does.
* `Vect` over a commutative rig (the modules isomorphic to some `Rᵏ`), with the direct sum and
  the tensor product, is a symmetric rig category; no additive inverses are needed, the rig of
  natural numbers is allowed.  The sum of `Rᵃ` and `Rᵇ` is `Rᵃ⁺ᵇ` (and no other `Rⁿ` when `R` is
  nontrivial), the zero is `R⁰`, and the left distributor gives `Rᵃ ⊗ (Rᵇ ⊕ Rᶜ) ≅ R^(ab + ac)`;
  for rational vector spaces, `ℚ² ⊗ (ℚ ⊕ ℚ³) ≅ ℚ⁸`.
* Modules over a commutative ring form a symmetric rig category.
-/

namespace CategoryTheory

namespace RigCategorySanity

universe v u

open MonoidalCategory

section Derived

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric rig category the right distributor is determined by the left one: it is the
left distributor conjugated by the symmetry of the product. -/
theorem distribRight_eq (R : SymmetricRigCategory C) (a b c : C) :
    (R.distribRight a b c).hom =
      (β_ (R.add.tensorObj a b) c).hom ≫ (R.distribLeft c a b).hom ≫
        R.add.tensorHom (β_ c a).hom (β_ c b).hom := by
  have h := R.distribRight_braiding a b c
  have e : R.add.tensorHom (β_ a c).hom (β_ b c).hom ≫ R.add.tensorHom (β_ c a).hom (β_ c b).hom =
      𝟙 _ := by
    rw [R.add.tensorHom_comp_tensorHom, SymmetricCategory.symmetry, SymmetricCategory.symmetry,
      R.add.id_tensorHom_id]
  calc (R.distribRight a b c).hom
      = (R.distribRight a b c).hom ≫ R.add.tensorHom (β_ a c).hom (β_ b c).hom ≫
          R.add.tensorHom (β_ c a).hom (β_ c b).hom := by rw [e, Category.comp_id]
    _ = _ := by rw [← Category.assoc, h, Category.assoc]

/-- In a symmetric rig category the right annihilator is determined by the left one. -/
theorem annihRight_eq (R : SymmetricRigCategory C) (a : C) :
    (R.annihRight a).hom = (β_ a R.add.tensorUnit).hom ≫ (R.annihLeft a).hom :=
  R.annihRight_braiding a

end Derived

section Types

/-- Types form a rig category: the sum is the disjoint union, the product is the cartesian
product, and the distributors and annihilators are the evident bijections. -/
def typeRig : RigCategory (Type u) where
  add := TypeSum.addMonoidal
  addSymm := TypeSum.addSymm
  distribLeft a b c := (Equiv.prodSumDistrib a b c).toIso
  distribRight a b c := (Equiv.sumProdDistrib a b c).toIso
  annihLeft a := (Equiv.pemptyProd a).toIso
  annihRight a := (Equiv.prodPEmpty a).toIso
  distribLeft_naturality := by
    intro a a' b b' c c' f g h
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, (y | y)⟩ <;> rfl
  distribRight_naturality := by
    intro a a' b b' c c' f g h
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨(x | x), y⟩ <;> rfl
  annihLeft_naturality := by
    intro a a' f
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, y⟩
    exact x.elim
  annihRight_naturality := by
    intro a a' f
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, y⟩
    exact y.elim
  distribLeft_addBraiding := by
    intro a b c
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, (y | y)⟩ <;> rfl
  distribRight_addBraiding := by
    intro a b c
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨(x | x), y⟩ <;> rfl
  distribRight_addAssociator := by
    intro a b c d
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨((x | x) | x), y⟩ <;> rfl
  distribLeft_addAssociator := by
    intro a b c d
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, ((y | y) | y)⟩ <;> rfl
  distribLeft_associator := by
    intro a b c d
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨⟨x, y⟩, (z | z)⟩ <;> rfl
  distribRight_associator := by
    intro a b c d
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨⟨(x | x), y⟩, z⟩ <;> rfl
  distribLeft_distribRight_associator := by
    intro a b c d
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨⟨x, (y | y)⟩, z⟩ <;> rfl
  distribLeft_distribRight := by
    intro a b c d
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨(x | x), (y | y)⟩ <;> rfl
  annihLeft_zero := by
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, y⟩
    exact x.elim
  annihLeft_one := by
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, y⟩
    exact x.elim
  annihRight_one := by
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, y⟩
    exact y.elim
  annihLeft_add := by
    intro a b
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, y⟩
    exact x.elim
  annihRight_add := by
    intro a b
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, y⟩
    exact y.elim
  annihLeft_tensor := by
    intro a b
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, y⟩
    exact x.elim
  annihLeft_annihRight := by
    intro a b
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨⟨x, y⟩, z⟩
    exact y.elim
  annihRight_tensor := by
    intro a b
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, y⟩
    exact y.elim
  distribLeft_zero_add := by
    intro a b
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, (y | y)⟩
    · exact y.elim
    · rfl
  distribRight_zero_add := by
    intro a b
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨(x | x), y⟩
    · exact x.elim
    · rfl
  distribLeft_add_zero := by
    intro a b
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, (y | y)⟩
    · rfl
    · exact y.elim
  distribRight_add_zero := by
    intro a b
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨(x | x), y⟩
    · rfl
    · exact x.elim
  distribLeft_one := by
    intro a b
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, (y | y)⟩ <;> rfl
  distribRight_one := by
    intro a b
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨(x | x), y⟩ <;> rfl

/-- Types form a symmetric rig category for the symmetry of the cartesian product. -/
def typeSymmetricRig : SymmetricRigCategory (Type u) where
  toRigCategory := typeRig
  distribRight_braiding := by
    intro a b c
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨(x | x), y⟩ <;> rfl
  annihRight_braiding := by
    intro a
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, y⟩
    exact y.elim

/-- The sum of two types in the rig category of types is their disjoint union, and the zero
object is the empty type. -/
theorem typeRig_add (a b : Type u) :
    typeRig.add.tensorObj a b = (a ⊕ b) ∧ typeRig.add.tensorUnit = (PEmpty : Type u) :=
  ⟨rfl, rfl⟩

/-- The left distributor of types sends `(x, y)` with `y` in the first summand to `(x, y)` in
the first summand, and likewise for the second summand. -/
theorem typeRig_distribLeft_apply (a b c : Type u) (x : a) (y : b) (z : c) :
    (typeRig.distribLeft a b c).hom (x, Sum.inl y) = Sum.inl (x, y) ∧
      (typeRig.distribLeft a b c).hom (x, Sum.inr z) = Sum.inr (x, z) :=
  ⟨rfl, rfl⟩

/-- The right distributor of types sends `(x, z)` with `x` in the first summand to `(x, z)` in
the first summand, and likewise for the second summand. -/
theorem typeRig_distribRight_apply (a b c : Type u) (x : a) (y : b) (z : c) :
    (typeRig.distribRight a b c).hom (Sum.inl x, z) = Sum.inl (x, z) ∧
      (typeRig.distribRight a b c).hom (Sum.inr y, z) = Sum.inr (y, z) :=
  ⟨rfl, rfl⟩

end Types

section SignLines

/-- Sign lines form a rig category with strict distributors and annihilators, for the trivial
symmetry of the sum. -/
def signLineRig : RigCategory SignLine where
  add := SignLine.addMonoidal
  addSymm := SignLine.addSymm
  distribLeft a b c := SignLine.isoOfEq (mul_add a b c) 0
  distribRight a b c := SignLine.isoOfEq (add_mul a b c) 0
  annihLeft a := SignLine.isoOfEq (zero_mul a) 0
  annihRight a := SignLine.isoOfEq (mul_zero a) 0
  distribLeft_naturality := by
    rintro a a' b b' c c' ⟨rfl, f⟩ ⟨rfl, g⟩ ⟨rfl, h⟩
    exact SignLine.Hom.ext' (by decide +revert)
  distribRight_naturality := by
    rintro a a' b b' c c' ⟨rfl, f⟩ ⟨rfl, g⟩ ⟨rfl, h⟩
    exact SignLine.Hom.ext' (by decide +revert)
  annihLeft_naturality := by
    rintro a a' ⟨rfl, f⟩
    exact SignLine.Hom.ext' (by decide +revert)
  annihRight_naturality := by
    rintro a a' ⟨rfl, f⟩
    exact SignLine.Hom.ext' (by decide +revert)
  distribLeft_addBraiding := by
    intro a b c
    exact SignLine.Hom.ext' (by decide +revert)
  distribRight_addBraiding := by
    intro a b c
    exact SignLine.Hom.ext' (by decide +revert)
  distribRight_addAssociator := by
    intro a b c d
    exact SignLine.Hom.ext' (by decide +revert)
  distribLeft_addAssociator := by
    intro a b c d
    exact SignLine.Hom.ext' (by decide +revert)
  distribLeft_associator := by
    intro a b c d
    exact SignLine.Hom.ext' (by decide +revert)
  distribRight_associator := by
    intro a b c d
    exact SignLine.Hom.ext' (by decide +revert)
  distribLeft_distribRight_associator := by
    intro a b c d
    exact SignLine.Hom.ext' (by decide +revert)
  distribLeft_distribRight := by
    intro a b c d
    exact SignLine.Hom.ext' (by decide +revert)
  annihLeft_zero := SignLine.Hom.ext' (by decide)
  annihLeft_one := SignLine.Hom.ext' (by decide)
  annihRight_one := SignLine.Hom.ext' (by decide)
  annihLeft_add := by
    intro a b
    exact SignLine.Hom.ext' (by decide +revert)
  annihRight_add := by
    intro a b
    exact SignLine.Hom.ext' (by decide +revert)
  annihLeft_tensor := by
    intro a b
    exact SignLine.Hom.ext' (by decide +revert)
  annihLeft_annihRight := by
    intro a b
    exact SignLine.Hom.ext' (by decide +revert)
  annihRight_tensor := by
    intro a b
    exact SignLine.Hom.ext' (by decide +revert)
  distribLeft_zero_add := by
    intro a b
    exact SignLine.Hom.ext' (by decide +revert)
  distribRight_zero_add := by
    intro a b
    exact SignLine.Hom.ext' (by decide +revert)
  distribLeft_add_zero := by
    intro a b
    exact SignLine.Hom.ext' (by decide +revert)
  distribRight_add_zero := by
    intro a b
    exact SignLine.Hom.ext' (by decide +revert)
  distribLeft_one := by
    intro a b
    exact SignLine.Hom.ext' (by decide +revert)
  distribRight_one := by
    intro a b
    exact SignLine.Hom.ext' (by decide +revert)

/-- With the trivial symmetry of the product, the strict rig category of sign lines is
symmetric. -/
def signLineSymmetricRig : @SymmetricRigCategory SignLine _ _ SignLine.symm :=
  @SymmetricRigCategory.mk SignLine _ _ SignLine.symm signLineRig
    (by
      intro a b c
      exact SignLine.Hom.ext' (by decide +revert))
    (by
      intro a
      exact SignLine.Hom.ext' (by decide +revert))

/-- The Koszul symmetry of the sum of sign lines does not fit strict distributors: no rig
category structure on sign lines has the sum as additive structure, the Koszul signs
`a · b` on its symmetry and distributors of sign `0`, because condition (IX) fails for
`(1 ⊕ 1) ⊗ (1 ⊕ 1)`. -/
theorem not_rig_koszul :
    ¬ ∃ R : RigCategory SignLine, R.add = SignLine.addMonoidal ∧
      (∀ a b, SignLine.sign (R.addSymm.braiding a b).hom = SignLine.bar a * SignLine.bar b) ∧
      (∀ a b c, SignLine.sign (R.distribLeft a b c).hom = 0) ∧
      ∀ a b c, SignLine.sign (R.distribRight a b c).hom = 0 := by
  rintro ⟨R, hadd, hβ, hl, hr⟩
  have h := congrArg SignLine.sign (R.distribLeft_distribRight 1 1 1 1)
  obtain ⟨add, addSymm, dl, dr⟩ := R
  obtain rfl : add = SignLine.addMonoidal := hadd
  simp [MonoidalCategory.tensorμ] at h hβ hl hr
  simp only [hl, hr, hβ] at h
  exact absurd h (by decide)

/-- The twisted symmetry of the product of sign lines does not fit strict distributors: no
symmetric rig category structure for that symmetry has the sum as additive structure and
distributors of sign `0`, because condition (II) fails for `(1 ⊕ 2) ⊗ 3`. -/
theorem not_symmetricRig_deriv :
    ¬ ∃ R : @SymmetricRigCategory SignLine _ _ SignLine.symmDeriv,
      R.add = SignLine.addMonoidal ∧ (∀ a b c, SignLine.sign (R.distribLeft a b c).hom = 0) ∧
      ∀ a b c, SignLine.sign (R.distribRight a b c).hom = 0 := by
  rintro ⟨R, hadd, hl, hr⟩
  have h := congrArg SignLine.sign
    (@SymmetricRigCategory.distribRight_braiding SignLine _ _ SignLine.symmDeriv R 1 2 3)
  obtain ⟨⟨add, addSymm, dl, dr⟩⟩ := R
  obtain rfl : add = SignLine.addMonoidal := hadd
  simp at h hl hr
  simp only [hl, hr] at h
  exact absurd h (by decide)

end SignLines

section Discrete

/-- The counterpart of a rig: on the discrete category of a monoid `M`, a rig category structure
whose sum of objects is `add` and whose zero object is `zero` exists exactly when `add` and
`zero` make the monoid `M` a rig. -/
theorem discrete_rig_iff (M : Type) [Monoid M] (add : M → M → M) (zero : M) :
    (∃ R : RigCategory (Discrete M),
        (∀ a b : M, R.add.tensorObj ⟨a⟩ ⟨b⟩ = ⟨add a b⟩) ∧ R.add.tensorUnit = ⟨zero⟩) ↔
      (∀ a b c, add (add a b) c = add a (add b c)) ∧ (∀ a b, add a b = add b a) ∧
        (∀ a, add zero a = a) ∧ (∀ a b c, a * add b c = add (a * b) (a * c)) ∧
        (∀ a b c, add a b * c = add (a * c) (b * c)) ∧ (∀ a, zero * a = zero) ∧
        ∀ a, a * zero = zero := by
  constructor
  · rintro ⟨R, hadd, hzero⟩
    have e : ∀ a b : M, (R.add.tensorObj ⟨a⟩ ⟨b⟩).as = add a b := fun a b =>
      congrArg Discrete.as (hadd a b)
    have z : R.add.tensorUnit.as = zero := congrArg Discrete.as hzero
    refine ⟨fun a b c => ?_, fun a b => ?_, fun a => ?_, fun a b c => ?_, fun a b c => ?_,
      fun a => ?_, fun a => ?_⟩
    · have h := Discrete.eq_of_hom (R.add.associator ⟨a⟩ ⟨b⟩ ⟨c⟩).hom
      rw [hadd, hadd, e, e] at h
      exact h
    · have h := Discrete.eq_of_hom (R.addSymm.braiding ⟨a⟩ ⟨b⟩).hom
      rw [e, e] at h
      exact h
    · have h := Discrete.eq_of_hom (R.add.leftUnitor ⟨a⟩).hom
      rw [hzero, e] at h
      exact h
    · have h := Discrete.eq_of_hom (R.distribLeft ⟨a⟩ ⟨b⟩ ⟨c⟩).hom
      exact (congrArg (a * ·) (e b c)).symm.trans (h.trans (e (a * b) (a * c)))
    · have h := Discrete.eq_of_hom (R.distribRight ⟨a⟩ ⟨b⟩ ⟨c⟩).hom
      exact (congrArg (· * c) (e a b)).symm.trans (h.trans (e (a * c) (b * c)))
    · have h := Discrete.eq_of_hom (R.annihLeft ⟨a⟩).hom
      exact (congrArg (· * a) z).symm.trans (h.trans z)
    · have h := Discrete.eq_of_hom (R.annihRight ⟨a⟩).hom
      exact (congrArg (a * ·) z).symm.trans (h.trans z)
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    have h₃' : ∀ a, add a zero = a := fun a => (h₂ a zero).trans (h₃ a)
    exact ⟨{ add := DiscreteSum.addMonoidal add zero h₁ h₃ h₃'
             addSymm := DiscreteSum.addSymm add zero h₁ h₃ h₃' h₂
             distribLeft := fun a b c => Discrete.eqToIso (h₄ a.as b.as c.as)
             distribRight := fun a b c => Discrete.eqToIso (h₅ a.as b.as c.as)
             annihLeft := fun a => Discrete.eqToIso (h₆ a.as)
             annihRight := fun a => Discrete.eqToIso (h₇ a.as)
             distribLeft_naturality := by intros; exact Subsingleton.elim _ _
             distribRight_naturality := by intros; exact Subsingleton.elim _ _
             annihLeft_naturality := by intros; exact Subsingleton.elim _ _
             annihRight_naturality := by intros; exact Subsingleton.elim _ _
             distribLeft_addBraiding := by intros; exact Subsingleton.elim _ _
             distribRight_addBraiding := by intros; exact Subsingleton.elim _ _
             distribRight_addAssociator := by intros; exact Subsingleton.elim _ _
             distribLeft_addAssociator := by intros; exact Subsingleton.elim _ _
             distribLeft_associator := by intros; exact Subsingleton.elim _ _
             distribRight_associator := by intros; exact Subsingleton.elim _ _
             distribLeft_distribRight_associator := by intros; exact Subsingleton.elim _ _
             distribLeft_distribRight := by intros; exact Subsingleton.elim _ _
             annihLeft_zero := Subsingleton.elim _ _
             annihLeft_one := Subsingleton.elim _ _
             annihRight_one := Subsingleton.elim _ _
             annihLeft_add := by intros; exact Subsingleton.elim _ _
             annihRight_add := by intros; exact Subsingleton.elim _ _
             annihLeft_tensor := by intros; exact Subsingleton.elim _ _
             annihLeft_annihRight := by intros; exact Subsingleton.elim _ _
             annihRight_tensor := by intros; exact Subsingleton.elim _ _
             distribLeft_zero_add := by intros; exact Subsingleton.elim _ _
             distribRight_zero_add := by intros; exact Subsingleton.elim _ _
             distribLeft_add_zero := by intros; exact Subsingleton.elim _ _
             distribRight_add_zero := by intros; exact Subsingleton.elim _ _
             distribLeft_one := by intros; exact Subsingleton.elim _ _
             distribRight_one := by intros; exact Subsingleton.elim _ _ },
      fun _ _ => rfl, rfl⟩

/-- Every rig gives a rig category, its discrete category with the sum and the product of the
rig.  For the natural numbers no object other than `0` has an additive inverse. -/
theorem semiring_rig (S : Type) [Semiring S] :
    ∃ R : @RigCategory (Discrete S) _ (Discrete.monoidal S),
      (∀ a b : S, (@RigCategory.add _ _ (Discrete.monoidal S) R).tensorObj ⟨a⟩ ⟨b⟩ = ⟨a + b⟩) ∧
        (@RigCategory.add _ _ (Discrete.monoidal S) R).tensorUnit = ⟨0⟩ :=
  (discrete_rig_iff S (· + ·) 0).2
    ⟨add_assoc, add_comm, zero_add, mul_add, add_mul, zero_mul, mul_zero⟩

/-- The discrete category of a nontrivial group carries no rig category structure at all: a
zero object would be an absorbing element of the group. -/
theorem isEmpty_rig_of_group (G : Type) [Group G] [Nontrivial G] :
    IsEmpty (RigCategory (Discrete G)) := by
  refine ⟨fun R => ?_⟩
  have h : ∀ a : G, a = 1 := fun a =>
    mul_left_cancel ((Discrete.eq_of_hom (R.annihLeft ⟨a⟩).hom).trans (mul_one _).symm)
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact hab ((h a).trans (h b).symm)

end Discrete

section Levels

/-- Distributivity has to hold up to isomorphism.  On the three levels `0 < 1 < 2`, with the
minimum as product and the truncated sum as sum, there are morphisms
`a ⊗ (b ⊕ c) ⟶ (a ⊗ b) ⊕ (a ⊗ c)` for all levels, but `1 ⊗ (1 ⊕ 1) = 1` and
`(1 ⊗ 1) ⊕ (1 ⊗ 1) = 2` are not isomorphic: no rig category structure on the levels has the
truncated sum as sum of objects. -/
theorem not_rig_level :
    ¬ ∃ R : RigCategory Level, ∀ a b : Level, R.add.tensorObj a b = Level.sum a b := by
  rintro ⟨R, h⟩
  have i := R.distribLeft (Level.of 1) (Level.of 1) (Level.of 1)
  rw [h, h] at i
  exact Level.not_sum_inf_le (leOfHom i.inv)

end Levels

section Link

open Limits

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasFiniteCoproducts C]

/-- A symmetric monoidal category with finite coproducts in which the product with a fixed
object preserves finite coproducts carries a symmetric rig category structure: the sum is the
coproduct and the distributors and annihilators are the inverses of the canonical maps. -/
noncomputable def symmetricRigOfPreservesFiniteCoproducts
    [∀ a : C, PreservesFiniteCoproducts (tensorLeft a)] : SymmetricRigCategory C :=
  haveI : IsMonoidalLeftDistrib C := ⟨fun _ => inferInstance⟩
  haveI : IsMonoidalDistrib C := SymmetricCategory.isMonoidalDistrib_of_isMonoidalLeftDistrib
  haveI (a : C) : PreservesColimit (Functor.empty.{0} C) (tensorRight a) :=
    preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight a)
  SymmetricRigCategory.ofIsMonoidalDistrib C

/-- The left distributor of `symmetricRigOfPreservesFiniteCoproducts`, restricted to the first
summand of `a ⊗ (b ⨿ c)`, is the inclusion of the first summand of `(a ⊗ b) ⨿ (a ⊗ c)`. -/
theorem whiskerLeft_inl_distribLeft [∀ a : C, PreservesFiniteCoproducts (tensorLeft a)]
    (a b c : C) :
    a ◁ coprod.inl ≫ ((symmetricRigOfPreservesFiniteCoproducts C).distribLeft a b c).hom =
      coprod.inl := by
  have : IsMonoidalLeftDistrib C := ⟨fun _ => inferInstance⟩
  exact whiskerLeft_coprod_inl_leftDistrib_inv

/-- Distribution over coproducts and the structure here say the same: the product with every
fixed object preserves finite coproducts if and only if there is a symmetric rig category
structure whose sum is the coproduct. -/
theorem preservesFiniteCoproducts_tensorLeft_iff :
    (∀ a : C, PreservesFiniteCoproducts (tensorLeft a)) ↔
      ∃ R : SymmetricRigCategory C, R.add = monoidalOfHasFiniteCoproducts C :=
  ⟨fun _ => ⟨symmetricRigOfPreservesFiniteCoproducts C, rfl⟩, fun ⟨R, h⟩ =>
    RigCategory.preservesFiniteCoproducts_tensorLeft_of_add_eq R.toRigCategory h⟩

/-- The cartesian product of types with a fixed type preserves finite coproducts. -/
theorem preservesFiniteCoproducts_tensorLeft_type (X : Type u) :
    PreservesFiniteCoproducts (tensorLeft X) := by
  have := (ihom.adjunction X).leftAdjoint_preservesColimits
  exact ⟨fun n => inferInstance⟩

end Link

section Vect

open Limits FinFreeSemimoduleCatSanity

variable (R : Type u) [CommSemiring R]

/-- `Vect` over a commutative rig `R`: the modules isomorphic to some `Rᵏ`, with the direct sum
and the tensor product, form a symmetric rig category.  For the rational numbers these are the
rational vector spaces of finite dimension. -/
noncomputable def vectSymmetricRig : SymmetricRigCategory (FinFreeSemimoduleCat R) :=
  symmetricRigOfPreservesFiniteCoproducts _

/-- The sum of `Rᵃ` and `Rᵇ` in `Vect` is `Rᵃ⁺ᵇ`. -/
theorem vect_add_pow (a b : ℕ) :
    Nonempty ((vectSymmetricRig R).add.tensorObj (pow R a) (pow R b) ≅ pow R (a + b)) :=
  coprod_pow_iso a b

/-- The zero of `Vect` is `R⁰`. -/
theorem vect_zero : Nonempty ((vectSymmetricRig R).add.tensorUnit ≅ pow R 0) :=
  ⟨initialIsInitial.uniqueUpToIso FinFreeSemimoduleCat.isInitialZero⟩

/-- The left distributor of `Vect` on the standard objects: `Rᵃ ⊗ (Rᵇ ⊕ Rᶜ) ≅ R^(ab + ac)`. -/
theorem vect_distrib_pow (a b c : ℕ) :
    Nonempty (pow R a ⊗ (vectSymmetricRig R).add.tensorObj (pow R b) (pow R c) ≅
      pow R (a * b + a * c)) := by
  obtain ⟨e₁⟩ := tensor_pow_iso (R := R) a b
  obtain ⟨e₂⟩ := tensor_pow_iso (R := R) a c
  obtain ⟨e₃⟩ := coprod_pow_iso (R := R) (a * b) (a * c)
  exact ⟨(vectSymmetricRig R).distribLeft (pow R a) (pow R b) (pow R c) ≪≫
    coprod.mapIso e₁ e₂ ≪≫ e₃⟩

/-- Over a nontrivial rig the rank of a sum is the sum of the ranks and nothing else: the sum of
`Rᵃ` and `Rᵇ` in `Vect` is isomorphic to `Rⁿ` only for `n = a + b`. -/
theorem vect_add_pow_iff [Nontrivial R] (a b n : ℕ) :
    Nonempty ((vectSymmetricRig R).add.tensorObj (pow R a) (pow R b) ≅ pow R n) ↔ n = a + b := by
  obtain ⟨e⟩ := coprod_pow_iso (R := R) a b
  exact ⟨fun ⟨f⟩ => (pow_iso_iff.1 ⟨e.symm ≪≫ f⟩).symm, fun h => h ▸ ⟨e⟩⟩

/-- Rational vector spaces of finite dimension: in `Vect` over `ℚ` the left distributor gives
`ℚ² ⊗ (ℚ ⊕ ℚ³) ≅ ℚ⁸`. -/
theorem vect_rat_distrib :
    Nonempty (pow ℚ 2 ⊗ (vectSymmetricRig ℚ).add.tensorObj (pow ℚ 1) (pow ℚ 3) ≅ pow ℚ 8) :=
  vect_distrib_pow ℚ 2 1 3

/-- Modules over a commutative ring, with the direct sum and the tensor product, form a
symmetric rig category. -/
noncomputable def moduleCatSymmetricRig (S : Type u) [CommRing S] :
    SymmetricRigCategory (ModuleCat.{u} S) :=
  haveI (a : ModuleCat.{u} S) : PreservesColimit (Functor.empty.{0} _) (tensorRight a) :=
    preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight a)
  SymmetricRigCategory.ofIsMonoidalDistrib _

end Vect

end RigCategorySanity

end CategoryTheory
