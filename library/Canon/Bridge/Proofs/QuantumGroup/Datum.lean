/-
Cartan data, root data and signed letters in the two parts of the library.
-/
import Canon.QuantumGroup.CartanDatum
import Canon.QuantumGroup.SignedSequence
import Canon.Other.Proofs.QuantumGroup.SignedSequence
import Canon.Other.Proofs.QuantumGroup.GeneralizedCartanMatrix
import Mathlib.Algebra.Group.Int.Units

/-!
# Cartan data, root data and signed letters in the two parts of the library

A Cartan datum of this library is a Cartan datum of the other one, simple roots and coroots
pairing to its matrix are a root datum, and a letter `(ε, i)` with a sign is a signed index.

## Main definitions

* `QuantumGroup.CartanDatum.toOther`: the Cartan datum.
* `QuantumGroup.CartanDatum.rootDatum`: the root datum of simple roots and coroots.
* `QuantumGroup.signedLetter`: the equivalence of letters with a sign and signed indices.
* `QuantumGroup.signedPowers`: a signed sequence with divided powers, with signed indices.

## Main statements

* `QuantumGroup.CartanDatum.seqWeight_map_signedLetter`,
  `QuantumGroup.CartanDatum.seqWeight_signedPowers`: the weights of sequences agree.
-/

noncomputable section

namespace QuantumGroup

variable {I : Type*} {X : Type*} [AddCommGroup X]

/-- A Cartan datum as a Cartan datum of the other part of the library. -/
@[simps]
def CartanDatum.toOther (C : CartanDatum I) : Canon.CartanDatum I where
  a := C.cartan
  d := C.d
  d_pos := C.d_pos
  a_self := C.cartan_diag
  a_nonpos _ _ hij := C.cartan_nonpos _ _ hij
  symmetrizable := C.symm

/-- Simple roots `α` and simple coroots `h` that pair to the Cartan matrix of `C`, as a root
datum of the other part of the library. -/
@[simps]
def CartanDatum.rootDatum (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ)
    (hα : ∀ i j, h i (α j) = C.cartan i j) : Canon.RootDatum C.toOther X where
  root := α
  coroot i := (h i).toIntLinearMap
  coroot_root := hα

/-- A letter with a sign as a signed index: `(1, i)` is `pos i` and `(-1, i)` is `neg i`. -/
def signedLetter : ℤˣ × I ≃ Canon.SignedIndex I where
  toFun s := if s.1 = 1 then .pos s.2 else .neg s.2
  invFun
    | .pos i => (1, i)
    | .neg i => (-1, i)
  left_inv := by
    rintro ⟨e, i⟩
    rcases Int.units_eq_one_or e with rfl | rfl <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- The letter of `E_i` is `pos i`. -/
@[simp]
theorem signedLetter_one (i : I) : signedLetter ((1 : ℤˣ), i) = .pos i := rfl

/-- The letter of `F_i` is `neg i`. -/
@[simp]
theorem signedLetter_neg_one (i : I) : signedLetter ((-1 : ℤˣ), i) = .neg i := rfl

/-- `pos i` is the letter of `E_i`. -/
@[simp]
theorem signedLetter_symm_pos (i : I) :
    signedLetter.symm (Canon.SignedIndex.pos i) = ((1 : ℤˣ), i) :=
  rfl

/-- `neg i` is the letter of `F_i`. -/
@[simp]
theorem signedLetter_symm_neg (i : I) :
    signedLetter.symm (Canon.SignedIndex.neg i) = ((-1 : ℤˣ), i) :=
  rfl

/-- The index of a signed letter is the index of the letter. -/
@[simp]
theorem index_signedLetter (s : ℤˣ × I) : (signedLetter s).index = s.2 := by
  obtain ⟨e, i⟩ := s
  rcases Int.units_eq_one_or e with rfl | rfl <;> rfl

/-- A signed sequence with divided powers, with signed indices as letters. -/
def signedPowers (w : List (ℤˣ × I × ℕ)) : List (Canon.SignedIndex I × ℕ) :=
  w.map fun s => (signedLetter (s.1, s.2.1), s.2.2)

/-- The sequence of powers of a concatenation. -/
@[simp]
theorem signedPowers_append (u v : List (ℤˣ × I × ℕ)) :
    signedPowers (u ++ v) = signedPowers u ++ signedPowers v :=
  List.map_append ..

/-- The empty sequence. -/
@[simp]
theorem signedPowers_nil : signedPowers ([] : List (ℤˣ × I × ℕ)) = [] := rfl

/-- The sequence of powers of a sequence with a first letter. -/
@[simp]
theorem signedPowers_cons (s : ℤˣ × I × ℕ) (w : List (ℤˣ × I × ℕ)) :
    signedPowers (s :: w) = (signedLetter (s.1, s.2.1), s.2.2) :: signedPowers w :=
  rfl

/-- Every sequence of powers of signed indices comes from a signed sequence with divided
powers. -/
theorem signedPowers_surjective : Function.Surjective (signedPowers (I := I)) := fun w =>
  ⟨w.map fun p => ((signedLetter.symm p.1).1, (signedLetter.symm p.1).2, p.2), by
    simp [signedPowers, Function.comp_def]⟩

namespace CartanDatum

variable (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- The signed root of a letter with a sign is the simple root with that sign. -/
theorem signedRoot_signedLetter (s : ℤˣ × I) :
    (C.rootDatum α h hα).signedRoot (signedLetter s) = ((s.1 : ℤˣ) : ℤ) • α s.2 := by
  obtain ⟨e, i⟩ := s
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

/-- The weight of a word of signed letters. -/
theorem seqWeight_map_signedLetter (w : List (ℤˣ × I)) :
    (C.rootDatum α h hα).seqWeight (w.map signedLetter) =
      (w.map fun s => ((s.1 : ℤˣ) : ℤ) • α s.2).sum := by
  simp [Canon.RootDatum.seqWeight, Function.comp_def, signedRoot_signedLetter C α h hα]

/-- The weight of a signed sequence with divided powers. -/
theorem seqWeight_signedPowers (w : List (ℤˣ × I × ℕ)) :
    (C.rootDatum α h hα).seqWeight (Canon.expandDivided (signedPowers w)) = Udot.wtDiv α w := by
  induction w with
  | nil => simp [Udot.wtDiv]
  | cons s w ih =>
    simp [ih, Udot.wtDiv, signedRoot_signedLetter C α h hα, mul_smul, ← natCast_zsmul]

end CartanDatum

end QuantumGroup
