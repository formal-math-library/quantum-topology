import Canon.Lemmas.Complexity.CircuitAcceptance.Defs

/-!
# Circuits written as words of records

The machine of the reduction to the circuit acceptance problem works on circuits written as
words over `Option (Fin N)`: the step `(i, p)` is the letter `some i` followed by `p` letters
`none` (`Complexity.CircuitAcceptance.recCode`). The records of a concatenation of circuits are
concatenated, and the program of a concatenation is the program of the second circuit followed
by the program of the first.
-/

namespace Complexity.CircuitAcceptance

variable {N : ℕ}

/-- The records of a circuit: for each step `(i, p)` the letter `some i` followed by `p`
letters `none`. -/
def recCode (c : List (Fin N × ℕ)) : List (Option (Fin N)) :=
  c.flatMap fun s => some s.1 :: List.replicate s.2 none

/-- The empty circuit has no records. -/
@[simp]
theorem recCode_nil : recCode ([] : List (Fin N × ℕ)) = [] := rfl

/-- The records of a circuit that begins with the step `s`: the letter `some s.1`, then `s.2`
letters `none`, then the records of the other steps. -/
@[simp]
theorem recCode_cons (s : Fin N × ℕ) (c : List (Fin N × ℕ)) :
    recCode (s :: c) = some s.1 :: (List.replicate s.2 none ++ recCode c) := rfl

/-- The records of a concatenation of circuits. -/
theorem recCode_append (c₁ c₂ : List (Fin N × ℕ)) :
    recCode (c₁ ++ c₂) = recCode c₁ ++ recCode c₂ :=
  List.flatMap_append

/-- The symbols of a concatenation of circuits. -/
theorem stream_append (c₁ c₂ : List (Fin N × ℕ)) : stream (c₁ ++ c₂) = stream c₁ ++ stream c₂ :=
  List.flatMap_append

/-- The program of the empty circuit is empty. -/
@[simp]
theorem progCode_nil : progCode ([] : List (Fin N × ℕ)) = [] := rfl

/-- The program of a concatenation of circuits: the flags are written from right to left. -/
theorem progCode_append (c₁ c₂ : List (Fin N × ℕ)) :
    progCode (c₁ ++ c₂) = progCode c₂ ++ progCode c₁ := by
  simp [progCode, stream_append]

/-- The program of a circuit with one more step in front. -/
theorem progCode_cons (s : Fin N × ℕ) (c : List (Fin N × ℕ)) :
    progCode (s :: c) = progCode c ++ progCode [s] :=
  progCode_append [s] c

/-- The program of a circuit with one step `(i, p)`: the mirror images of the flags of `p`
rotations to the right, of the gate `i`, and of `p` rotations to the left. -/
theorem progCode_singleton (i : Fin N) (p : ℕ) :
    progCode [(i, p)] =
      (List.replicate p (onehot (Sym.unrot : Sym N)).reverse).flatten ++
        ((onehot (Sym.gate i)).reverse ++
          (List.replicate p (onehot (Sym.rot : Sym N)).reverse).flatten) := by
  have h : ∀ (s : Sym N) (k : ℕ), ((List.replicate k s).flatMap onehot).reverse =
      (List.replicate k (onehot s).reverse).flatten := by
    intro s k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatMap_cons, List.reverse_append, ih,
        List.replicate_succ', List.flatten_append]
      simp
  simp [progCode, stream, h]

end Complexity.CircuitAcceptance
