/-
Right A-infinity modules over a differential algebra, their morphisms and homotopies.
-/
import Canon.BorderedFloer.GroundedAlgebra
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A∞ modules over a differential algebra

A right A∞ module has a basis of generators, finitely or infinitely many, each in one idempotent of
the ground ring.  It is given by the value `m_{n+1}(x, a₁, …, aₙ)`, a finite sum of generators, for
each list `a₁, …, aₙ` of algebra elements and each generator `x`.  Such a family is linear in each
input and balanced over the ground ring.

## Main definitions

* `BorderedFloer.AInfinityModule D`: strictly unital right A∞ modules over `D`.
* `BorderedFloer.AInfinityModule.IsBounded`: bounded modules.
* `BorderedFloer.AInfinityModule.IsMorphism`, `BorderedFloer.AInfinityModule.composite`: strictly
  unital morphisms and their composites.
* `BorderedFloer.AInfinityModule.IsHomotopic`, `BorderedFloer.AInfinityModule.IsHomotopyEquivalent`:
  homotopy and homotopy equivalence.
-/

namespace BorderedFloer

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]

/-- A family of maps indexed by lists of algebra elements, given on generators, is linear in each
input and balanced over the ground ring, the generators standing in the idempotents `p` and `q`. -/
structure IsBalanced (D : GroundedDGA A I) {G G' : Type*} (p : G → I) (q : G' → I)
    (f : List A → G → G' →₀ ZMod 2) : Prop where
  /-- Additivity in each input, which over `F₂` is linearity. -/
  add : ∀ pre a b post, f (pre ++ (a + b) :: post) = f (pre ++ a :: post) + f (pre ++ b :: post)
  /-- An idempotent moves between neighbouring inputs. -/
  middle : ∀ pre a i b post,
    f (pre ++ a * D.ι i :: b :: post) = f (pre ++ a :: D.ι i * b :: post)
  /-- An idempotent before the first input acts on the generator. -/
  head : ∀ i a post x y, f (D.ι i * a :: post) x y = if p x = i then f (a :: post) x y else 0
  /-- An idempotent after the last input acts on the value. -/
  tail : ∀ pre a i x y, f (pre ++ [a * D.ι i]) x y = if q y = i then f (pre ++ [a]) x y else 0
  /-- Without inputs the idempotent does not change. -/
  nil : ∀ x y, f [] x y ≠ 0 → p x = q y

/-- The family vanishes on every non-empty list that contains one. -/
def VanishesOnOne {G G' : Type*} (f : List A → G → G' →₀ ZMod 2) : Prop :=
  ∀ as : List A, 1 ∈ as → f as = 0

/-- The terms with a differentiated input and with two neighbouring inputs multiplied. -/
noncomputable def algebraTerms (D : GroundedDGA A I) {G G' : Type*} (f : List A → G → G' →₀ ZMod 2)
    (as : List A) : G → G' →₀ ZMod 2 :=
  (∑ l : Fin as.length, f (as.set (l : ℕ) (D.d as[(l : ℕ)]))) +
    ∑ l : Fin (as.length - 1), f (as.take (l : ℕ) ++
      (as[(l : ℕ)]'(by omega) * as[(l : ℕ) + 1]'(by omega)) :: as.drop ((l : ℕ) + 2))

/-- The sum over the splittings of the inputs: first `f` on an initial part, then `g`, extended
linearly, on the rest. -/
noncomputable def splitSum {G G' G'' : Type*} (f : List A → G → G' →₀ ZMod 2)
    (g : List A → G' → G'' →₀ ZMod 2) (as : List A) (x : G) : G'' →₀ ZMod 2 :=
  ∑ j ∈ Finset.range (as.length + 1),
    Finsupp.linearCombination (ZMod 2) (g (as.drop j)) (f (as.take j) x)

/-- A strictly unital right A∞ module over the differential algebra `D`: a basis of generators, each
in one idempotent of the ground ring, with operations that are multilinear over the ground ring,
strictly unital, and satisfy the A∞ relations.

See more: lot-bordered-heegaard-floer p.13 ; lot-bordered-heegaard-floer p.11
Convention: over a dg algebra over `F₂^I`, ungraded, which p.11 allows in characteristic two, presented by a basis adapted to the idempotents; strictly unital. -/
structure AInfinityModule (D : GroundedDGA A I) where
  /-- The generators, finitely or infinitely many. -/
  Gen : Type
  /-- The idempotent of a generator. -/
  idem : Gen → I
  /-- The operation on a generator and the inputs, a finite sum of generators. -/
  op : List A → Gen → Gen →₀ ZMod 2
  /-- The operations are multilinear over the ground ring. -/
  balanced : IsBalanced D idem idem op
  /-- The unit acts as the identity. -/
  op_one : ∀ x, op [1] x = Finsupp.single x 1
  /-- The higher operations vanish on the unit. -/
  op_one_mem : ∀ as : List A, 2 ≤ as.length → 1 ∈ as → op as = 0
  /-- The A∞ relations. -/
  relation : ∀ as, splitSum op op as + algebraTerms D op as = 0

namespace AInfinityModule

variable {D : GroundedDGA A I}

/-- The operations with sufficiently many inputs vanish.

See more: lot-bordered-heegaard-floer p.13 -/
def IsBounded (M : AInfinityModule D) : Prop :=
  ∃ n, ∀ as : List A, n ≤ as.length → M.op as = 0

/-- The boundary of a family of maps between two modules: composed with the operations on either
side, and precomposed with the operations of the algebra. -/
noncomputable def boundary (M M' : AInfinityModule D) (f : List A → M.Gen → M'.Gen →₀ ZMod 2)
    (as : List A) : M.Gen → M'.Gen →₀ ZMod 2 :=
  splitSum f M'.op as + splitSum M.op f as + algebraTerms D f as

/-- The family `f` is a strictly unital morphism of A∞ modules from `M` to `M'`.

See more: lot-bordered-heegaard-floer p.14
Convention: ungraded, as the modules are. -/
structure IsMorphism (M M' : AInfinityModule D)
    (f : List A → M.Gen → M'.Gen →₀ ZMod 2) : Prop where
  /-- Multilinearity over the ground ring. -/
  balanced : IsBalanced D M.idem M'.idem f
  /-- The unital condition. -/
  vanishesOnOne : VanishesOnOne f
  /-- The compatibility conditions. -/
  boundary_eq_zero : ∀ as, boundary M M' f as = 0

/-- The identity morphism: the identity without inputs and zero otherwise.

See more: lot-bordered-heegaard-floer p.14 -/
noncomputable def identity (M : AInfinityModule D) : List A → M.Gen → M.Gen →₀ ZMod 2
  | [] => fun x => Finsupp.single x 1
  | _ :: _ => 0

/-- The composite, first `f` and then `g`.

See more: lot-bordered-heegaard-floer p.14
Convention: ungraded, and formed of any two families, not only of morphisms. -/
noncomputable def composite {M M' M'' : AInfinityModule D} (f : List A → M.Gen → M'.Gen →₀ ZMod 2)
    (g : List A → M'.Gen → M''.Gen →₀ ZMod 2) : List A → M.Gen → M''.Gen →₀ ZMod 2 :=
  splitSum f g

/-- Two families are homotopic: their difference comes from a homotopy, a family that is
multilinear over the ground ring and vanishes on the unit.

See more: lot-bordered-heegaard-floer p.14
Convention: ungraded, and asked of any two families, not only of morphisms; a family homotopic to a morphism is itself a morphism. -/
def IsHomotopic (M M' : AInfinityModule D) (f g : List A → M.Gen → M'.Gen →₀ ZMod 2) : Prop :=
  ∃ h, IsBalanced D M.idem M'.idem h ∧ VanishesOnOne h ∧
    ∀ as, f as - g as = boundary M M' h as

/-- Two A∞ modules are homotopy equivalent: morphisms in both directions have composites
homotopic to the identities.

See more: lot-bordered-heegaard-floer p.15 -/
def IsHomotopyEquivalent (M M' : AInfinityModule D) : Prop :=
  ∃ f g, IsMorphism M M' f ∧ IsMorphism M' M g ∧
    IsHomotopic M M (composite f g) (identity M) ∧
    IsHomotopic M' M' (composite g f) (identity M')

end AInfinityModule

end BorderedFloer
