/-
Tests of `IsAbelianGroup`: examples, operations that fail it, first properties, and the link with
Mathlib's `CommGroup`.
-/
import Canon.Algebra.Group.IsAbelianGroup
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace IsAbelianGroupSanity

universe u

/-! ### Examples -/

/-- The addition of an additive commutative group is an abelian group law. -/
theorem isAbelianGroup_add (A : Type u) [AddCommGroup A] : IsAbelianGroup A (· + ·) where
  assoc := add_assoc
  exists_identity := ⟨0, fun a => ⟨zero_add a, add_zero a⟩,
    fun a => ⟨-a, neg_add_cancel a, add_neg_cancel a⟩⟩
  comm a b := add_comm b a

/-- The multiplication of a commutative group is an abelian group law. -/
theorem isAbelianGroup_mul (G : Type u) [CommGroup G] : IsAbelianGroup G (· * ·) where
  assoc := mul_assoc
  exists_identity := ⟨1, fun a => ⟨one_mul a, mul_one a⟩,
    fun a => ⟨a⁻¹, inv_mul_cancel a, mul_inv_cancel a⟩⟩
  comm a b := mul_comm b a

/-- The integers under addition. -/
theorem isAbelianGroup_int_add : IsAbelianGroup ℤ (· + ·) :=
  isAbelianGroup_add ℤ

/-- The integers modulo `n` under addition. -/
theorem isAbelianGroup_zmod_add (n : ℕ) : IsAbelianGroup (ZMod n) (· + ·) :=
  isAbelianGroup_add (ZMod n)

/-- The units of the integers, `{1, -1}`, under multiplication. -/
theorem isAbelianGroup_intUnits_mul : IsAbelianGroup ℤˣ (· * ·) :=
  isAbelianGroup_mul ℤˣ

/-- The two truth values under exclusive or, written out by hand: the identity is `false` and
every element is its own inverse. -/
theorem isAbelianGroup_bool_xor : IsAbelianGroup Bool xor where
  assoc := by decide
  exists_identity := ⟨false, by decide, fun a => ⟨a, by cases a <;> decide⟩⟩
  comm := by decide

/-- The one-point type with its only operation. -/
theorem isAbelianGroup_unit : IsAbelianGroup Unit fun _ _ => () where
  assoc _ _ _ := rfl
  exists_identity := ⟨(), fun _ => ⟨rfl, rfl⟩, fun _ => ⟨(), rfl, rfl⟩⟩
  comm _ _ := rfl

/-! ### Operations that are not abelian group laws -/

/-- The natural numbers under addition have an identity, but `1` has no inverse. -/
theorem not_isAbelianGroup_nat_add : ¬ IsAbelianGroup ℕ (· + ·) := by
  rintro ⟨-, ⟨e, he, hinv⟩, -⟩
  have h0 : e = 0 := by simpa using (he 0).2
  obtain ⟨a', ha', -⟩ := hinv 1
  omega

/-- The integers under multiplication have an identity, but `0` has no inverse. -/
theorem not_isAbelianGroup_int_mul : ¬ IsAbelianGroup ℤ (· * ·) := by
  rintro ⟨-, ⟨e, he, hinv⟩, -⟩
  have h1 : e = 1 := by simpa using (he 1).2
  obtain ⟨a', ha', -⟩ := hinv 0
  simp [h1] at ha'

/-- Subtraction on the integers is neither associative nor commutative. -/
theorem not_isAbelianGroup_int_sub : ¬ IsAbelianGroup ℤ (· - ·) := by
  rintro ⟨-, -, hcomm⟩
  have := hcomm 0 1
  omega

/-- The permutations of three points form a group under composition that is not commutative. -/
theorem not_isAbelianGroup_perm_mul : ¬ IsAbelianGroup (Equiv.Perm (Fin 3)) (· * ·) := by
  rintro ⟨-, -, hcomm⟩
  have h := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) (hcomm (Equiv.swap 0 1) (Equiv.swap 1 2))
  revert h
  decide

/-- A commutative operation on three points with identity `0`, in which every element is its own
inverse, but which is not associative: `1 ⋆ 2 = 2 ⋆ 1 = 1`. -/
def loopOp (a b : Fin 3) : Fin 3 :=
  ![![0, 1, 2], ![1, 0, 1], ![2, 1, 0]] a b

/-- `loopOp` is commutative, has the identity `0` and every element is its own inverse. -/
theorem loopOp_comm_identity_inverse :
    (∀ a b, loopOp b a = loopOp a b) ∧ (∀ a, loopOp 0 a = a ∧ loopOp a 0 = a) ∧
      ∀ a, loopOp a a = 0 := by
  decide

/-- `loopOp` is not associative, so it is not an abelian group law. -/
theorem not_isAbelianGroup_loopOp : ¬ IsAbelianGroup (Fin 3) loopOp := by
  rintro ⟨hassoc, -, -⟩
  exact absurd (hassoc 1 1 2) (by decide)

/-- The empty type has no abelian group law: there is no identity element. -/
theorem not_isAbelianGroup_empty (op : Empty → Empty → Empty) : ¬ IsAbelianGroup Empty op := by
  rintro ⟨-, ⟨e, -⟩, -⟩
  exact e.elim

/-- The projection `a ⋆ b = b` is associative and `false` is a left identity for it, but it has no
two-sided identity. -/
theorem not_isAbelianGroup_bool_snd : ¬ IsAbelianGroup Bool fun _ b => b := by
  rintro ⟨-, -, hcomm⟩
  exact absurd (hcomm true false) (by decide)

/-- Conjunction on the truth values is associative and commutative with identity `true`, and
every element is idempotent, but `false` has no inverse. -/
theorem not_isAbelianGroup_bool_and : ¬ IsAbelianGroup Bool and := by
  rintro ⟨-, ⟨e, he, hinv⟩, -⟩
  have h1 : e = true := by simpa using (he true).2
  obtain ⟨a', ha', -⟩ := hinv false
  rw [h1] at ha'
  simp at ha'

/-! ### First properties -/

section Properties

variable {G : Type u} {op : G → G → G}

/-- Two identity elements of an abelian group are equal. -/
theorem identity_unique (_h : IsAbelianGroup G op) {e e' : G} (he : ∀ a, op e a = a ∧ op a e = a)
    (he' : ∀ a, op e' a = a ∧ op a e' = a) : e = e' := by
  rw [← (he' e).2, (he e').1]

/-- An abelian group has exactly one identity element. -/
theorem existsUnique_identity (h : IsAbelianGroup G op) :
    ∃! e : G, ∀ a, op e a = a ∧ op a e = a := by
  obtain ⟨e, he, -⟩ := h.exists_identity
  exact ⟨e, he, fun e' he' => identity_unique h he' he⟩

/-- Every element of an abelian group has an inverse with respect to any identity element. -/
theorem exists_inverse (h : IsAbelianGroup G op) {e : G} (he : ∀ a, op e a = a ∧ op a e = a)
    (a : G) : ∃ a' : G, op a' a = e ∧ op a a' = e := by
  obtain ⟨e₀, he₀, hinv⟩ := h.exists_identity
  obtain rfl : e = e₀ := identity_unique h he he₀
  exact hinv a

/-- Left cancellation. -/
theorem cancel_left (h : IsAbelianGroup G op) {a b c : G} (hbc : op a b = op a c) : b = c := by
  obtain ⟨e, he, hinv⟩ := h.exists_identity
  obtain ⟨a', ha', -⟩ := hinv a
  calc b = op e b := (he b).1.symm
    _ = op (op a' a) b := by rw [ha']
    _ = op a' (op a b) := h.assoc a' a b
    _ = op a' (op a c) := by rw [hbc]
    _ = op (op a' a) c := (h.assoc a' a c).symm
    _ = op e c := by rw [ha']
    _ = c := (he c).1

/-- The inverse of an element is unique. -/
theorem inverse_unique (h : IsAbelianGroup G op) {e a b c : G}
    (he : ∀ a, op e a = a ∧ op a e = a) (hb : op a b = e) (hc : op a c = e) : b = c := by
  have _ := he
  exact cancel_left h (hb.trans hc.symm)

/-- In an abelian group every equation `a ⋆ x = b` has exactly one solution. -/
theorem existsUnique_solution (h : IsAbelianGroup G op) (a b : G) : ∃! x : G, op a x = b := by
  obtain ⟨e, he, hinv⟩ := h.exists_identity
  obtain ⟨a', -, ha'⟩ := hinv a
  have hsol : op a (op a' b) = b := by rw [← h.assoc, ha', (he b).1]
  exact ⟨op a' b, hsol, fun y hy => cancel_left h (hy.trans hsol.symm)⟩

/-- An abelian group is not empty. -/
theorem nonempty (h : IsAbelianGroup G op) : Nonempty G :=
  let ⟨e, _⟩ := h.exists_identity
  ⟨e⟩

/-- A two-sided identity and two-sided inverses follow from one-sided ones: an associative and
commutative operation with a left identity and left inverses is an abelian group law. -/
theorem of_left (hassoc : ∀ a b c : G, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b : G, op b a = op a b) (e : G) (he : ∀ a, op e a = a)
    (hinv : ∀ a, ∃ a', op a' a = e) : IsAbelianGroup G op where
  assoc := hassoc
  exists_identity := by
    refine ⟨e, fun a => ⟨he a, (hcomm e a).trans (he a)⟩, fun a => ?_⟩
    obtain ⟨a', ha'⟩ := hinv a
    exact ⟨a', ha', (hcomm a' a).trans ha'⟩
  comm := hcomm

end Properties

/-! ### The link with Mathlib's commutative groups -/

section CommGroup

variable {G : Type u} {op : G → G → G}

/-- The commutative group of Mathlib whose multiplication is a given abelian group law.  The
identity element and the inverses are chosen; they are unique. -/
@[instance_reducible]
noncomputable def toCommGroup (h : IsAbelianGroup G op) : CommGroup G :=
  let e := h.exists_identity.choose
  have he : ∀ a, op e a = a ∧ op a e = a := h.exists_identity.choose_spec.1
  have hinv : ∀ a, ∃ a', op a' a = e ∧ op a a' = e := h.exists_identity.choose_spec.2
  { mul := op
    mul_assoc := h.assoc
    one := e
    one_mul := fun a => (he a).1
    mul_one := fun a => (he a).2
    inv := fun a => (hinv a).choose
    inv_mul_cancel := fun a => (hinv a).choose_spec.1
    mul_comm := fun a b => h.comm b a }

/-- The multiplication of `toCommGroup h` is the given operation. -/
theorem toCommGroup_mul (h : IsAbelianGroup G op) (a b : G) :
    (toCommGroup h).mul a b = op a b :=
  rfl

/-- An operation is an abelian group law exactly when it is the multiplication of a commutative
group structure of Mathlib. -/
theorem isAbelianGroup_iff_exists_commGroup :
    IsAbelianGroup G op ↔ ∃ inst : CommGroup G, ∀ a b : G, inst.mul a b = op a b := by
  constructor
  · intro h
    exact ⟨toCommGroup h, toCommGroup_mul h⟩
  · rintro ⟨inst, hop⟩
    have hmul : op = fun a b : G => a * b := by
      funext a b
      exact (hop a b).symm
    rw [hmul]
    exact isAbelianGroup_mul G

/-- The commutative group structure with a given multiplication is unique. -/
theorem commGroup_unique (inst₁ inst₂ : CommGroup G)
    (h : ∀ a b : G, inst₁.mul a b = inst₂.mul a b) : inst₁ = inst₂ :=
  CommGroup.ext (funext fun a => funext fun b => h a b)

end CommGroup

end IsAbelianGroupSanity
