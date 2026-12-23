import Mathlib.Data.Fin.Basic

/-!
# Letters among one more strand

A letter of a word on `N` strands gives the letter with the same index and sign on `N + 1`
strands.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace Braid

variable {N : ℕ}

/-- The letter with the same index and sign as a letter, among one more strand. -/
def liftLetter (l : Fin (N - 1) × Bool) : Fin (N + 1 - 1) × Bool :=
  (⟨l.1.val, by omega⟩, l.2)

end Braid
