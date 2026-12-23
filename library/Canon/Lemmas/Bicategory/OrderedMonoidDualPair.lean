import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.Bicategory.OrderedMonoidGray

/-!
# Dual pairs in the monoidal bicategory of an ordered monoid

A monoid `M` with a preorder for which multiplication is monotone in both arguments is a
monoidal category with one morphism `a ⟶ b` when `a ≤ b`, and so a monoidal bicategory
`LocallyDiscrete M` with identity 2-cells only.

* A 1-cell `a ⟶ b` sits in a chain of adjoints, infinite in both directions, exactly when
  `b ≤ a` (`OrderedMonoidDualPair.mem_adjointChainClass_iff`).
* There is a dual pair with left object `a` and right object `b` exactly when `a * b ≤ 1` and
  `1 ≤ b * a` (`OrderedMonoidDualPair.exists_dualPair_iff`).
* For a commutative ordered monoid the monoidal bicategory is symmetric
  (`OrderedMonoidDualPair.symmetric`).
* For the monotone maps of the natural numbers under composition, `n ↦ 2 * n` and `n ↦ n / 2`
  are a dual pair whose coevaluation is invertible and whose evaluation is not, and `n ↦ n / 2`
  and `n ↦ 2 * n + 1` are a dual pair whose evaluation is invertible and whose coevaluation is
  not; neither `n ↦ 2 * n` nor `n ↦ n / 2` has an inverse.
-/

namespace OrderedMonoidDualPair

open CategoryTheory Bicategory MonoidalCategory OrderedMonoidGray

universe u

section Preorder

variable {M : Type u} [Preorder M]

/-- Two 1-cells in opposite directions are adjoint. -/
def adjunction {a b : LocallyDiscrete M} (f : a ⟶ b) (g : b ⟶ a) : f ⊣ g where
  unit := eqToHom (cell_eq _ _)
  counit := eqToHom (cell_eq _ _)
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

/-- A 1-cell `a ⟶ b` sits in a chain of adjoints, infinite in both directions, exactly when
`b ≤ a`. -/
theorem mem_adjointChainClass_iff {a b : LocallyDiscrete M} (f : a ⟶ b) :
    (adjointChainClass (LocallyDiscrete M)).mem f ↔ b.as ≤ a.as := by
  constructor
  · rintro ⟨s, t, -, h⟩
    exact le_of_cell (t 0)
  · intro h
    exact ⟨fun _ => f, fun _ => cell h, rfl, fun _ => ⟨⟨adjunction _ _⟩, ⟨adjunction _ _⟩⟩⟩

end Preorder

section Monoidal

variable (M : Type u) [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- The monoidal category of an ordered monoid: there is one morphism `a ⟶ b` when `a ≤ b`, the
tensor product is the multiplication, and the unit object is `1`. A definition, to be made a
local instance where it is used. -/
abbrev monoidalCategory : MonoidalCategory M where
  tensorObj a b := a * b
  whiskerLeft a _ _ f := homOfLE (mul_le_mul_right (leOfHom f) a)
  whiskerRight f b := homOfLE (mul_le_mul_left (leOfHom f) b)
  tensorUnit := 1
  associator a b c := eqToIso (mul_assoc a b c)
  leftUnitor a := eqToIso (one_mul a)
  rightUnitor a := eqToIso (mul_one a)

attribute [local instance] monoidalCategory

/-- The monoidal bicategory of an ordered monoid `M`: the objects are the elements of `M`, there
is one 1-cell `a ⟶ b` when `a ≤ b`, the only 2-cells are identities, the tensor product is the
multiplication of `M` and the unit object is `1`. -/
abbrev bicat : MonoidalBicategory (LocallyDiscrete M) :=
  LocallyDiscrete.monoidalBicategory M

variable {M}

/-- The dual pair of two elements `a`, `b` with `a * b ≤ 1` and `1 ≤ b * a`. -/
def dualPair {a b : M} (h₁ : a * b ≤ 1) (h₂ : 1 ≤ b * a) : (bicat M).DualPair where
  left := ⟨a⟩
  right := ⟨b⟩
  ev := cell h₁
  coev := cell h₂
  cuspLeft := eqToIso (cell_eq _ _)
  cuspRight := eqToIso (cell_eq _ _)

/-- The evaluation and the coevaluation of a dual pair give `left * right ≤ 1` and
`1 ≤ right * left`. -/
theorem le_of_dualPair (P : (bicat M).DualPair) :
    P.left.as * P.right.as ≤ 1 ∧ 1 ≤ P.right.as * P.left.as :=
  ⟨le_of_cell P.ev, le_of_cell P.coev⟩

/-- There is a dual pair with left object `a` and right object `b` exactly when `a * b ≤ 1` and
`1 ≤ b * a`. -/
theorem exists_dualPair_iff (a b : M) :
    (∃ P : (bicat M).DualPair, P.left = ⟨a⟩ ∧ P.right = ⟨b⟩) ↔ a * b ≤ 1 ∧ 1 ≤ b * a := by
  constructor
  · rintro ⟨P, hl, hr⟩
    have h := le_of_dualPair P
    rw [hl, hr] at h
    exact h
  · rintro ⟨h₁, h₂⟩
    exact ⟨dualPair h₁ h₂, rfl, rfl⟩

end Monoidal

section Symmetric

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

attribute [local instance] monoidalCategory

/-- The symmetric monoidal category of a commutative ordered monoid: the braiding is the
equality `a * b = b * a`. A definition, to be made a local instance where it is used. -/
abbrev symmetricCategory : SymmetricCategory M where
  braiding a b := eqToIso (mul_comm a b)

attribute [local instance] symmetricCategory

/-- The symmetric monoidal structure of the monoidal bicategory of a commutative ordered
monoid. -/
abbrev symmetric : SymmetricMonoidalBicategory (bicat M).toTensorAssociator (bicat M).pentagonator
    (bicat M).associahedron (bicat M).tensorUnit (bicat M).twoUnitors :=
  LocallyDiscrete.symmetricMonoidalBicategory M

end Symmetric

/-- The monotone map `n ↦ 2 * n + 1` of the natural numbers. -/
def doubleSucc : ℕ →o ℕ :=
  ⟨fun n => 2 * n + 1, fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1⟩

/-- Halving and then doubling a natural number gives at most that number: `double * half ≤ 1`. -/
theorem double_mul_half_le : double * half ≤ 1 := fun n => by
  change 2 * (n / 2) ≤ n
  omega

/-- Doubling and then halving a natural number gives that number: `half * double = 1`. -/
theorem half_mul_double : half * double = 1 :=
  OrderHom.ext _ _ (funext fun n => by
    change 2 * n / 2 = n
    omega)

/-- Sending `n` to `2 * n + 1` and then halving gives `n`: `half * doubleSucc = 1`. -/
theorem half_mul_doubleSucc : half * doubleSucc = 1 :=
  OrderHom.ext _ _ (funext fun n => by
    change (2 * n + 1) / 2 = n
    omega)

/-- Every natural number `n` is at most `2 * (n / 2) + 1`: `1 ≤ doubleSucc * half`. -/
theorem le_doubleSucc_mul_half : 1 ≤ doubleSucc * half := fun n => by
  change n ≤ 2 * (n / 2) + 1
  omega

/-- No monotone map composed after `n ↦ 2 * n` is the identity... -/
theorem double_mul_ne_one (g : ℕ →o ℕ) : double * g ≠ 1 := fun h => by
  have h1 := congrArg (fun f : ℕ →o ℕ => f 1) h
  change 2 * g 1 = 1 at h1
  omega

/-- No monotone map composed before `n ↦ n / 2` is the identity. -/
theorem mul_half_ne_one (g : ℕ →o ℕ) : g * half ≠ 1 := fun h => by
  have h0 := congrArg (fun f : ℕ →o ℕ => f 0) h
  have h1 := congrArg (fun f : ℕ →o ℕ => f 1) h
  change g (0 / 2) = 0 at h0
  change g (1 / 2) = 1 at h1
  have : (1 : ℕ) / 2 = 0 / 2 := by decide
  rw [this, h0] at h1
  exact absurd h1 (by decide)

end OrderedMonoidDualPair
