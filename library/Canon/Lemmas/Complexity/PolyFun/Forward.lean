import Canon.Lemmas.Complexity.PolyFun.Basic
import Canon.Lemmas.TM2.Transducer

/-!
# Letter-by-letter translations in reading order

`Complexity.fwdRun step out q w` is the word that a transducer with transitions `step` and last
words `out` writes on the word `w` from the state `q`, the words written being concatenated in
the order in which they are written. It is computed in polynomial time
(`Complexity.polyFun_fwdRun`): the stack machine of `Canon.Lemmas.TM2.Transducer` writes the
mirror image, which a second machine turns around.

The first examples are the image of a word under a map of letters, the replacement of each
letter by a word, and a fixed word put behind the image.
-/

namespace Complexity

open Turing

variable {A B Q : Type}

/-- The word written by a transducer that reads the word `w` from the state `q`: on each letter
`a` it writes `(step q a).2` and goes to the state `(step q a).1`; at the end of the word it
writes `out q`. -/
def fwdRun (step : Q → A → Q × List B) (out : Q → List B) : Q → List A → List B
  | q, [] => out q
  | q, a :: w => (step q a).2 ++ fwdRun step out (step q a).1 w

variable (step : Q → A → Q × List B) (out : Q → List B)

/-- On the empty word, the transducer started in the state `q` writes its last word `out q`. -/
@[simp]
theorem fwdRun_nil (q : Q) : fwdRun step out q [] = out q := rfl

/-- On a word `a :: w`, the transducer started in the state `q` writes `(step q a).2` and then what
it writes on `w` from the state `(step q a).1`. -/
@[simp]
theorem fwdRun_cons (q : Q) (a : A) (w : List A) :
    fwdRun step out q (a :: w) = (step q a).2 ++ fwdRun step out (step q a).1 w := rfl

/-- The stack machine of a transducer that writes the mirror images of the words of `step` and
`out` leaves the mirror image of the run on its output stack. -/
theorem transRun_reverse (q : Q) (w : List A) (acc : List B) :
    FinTM2.transRun (fun q a => ((step q a).1, (step q a).2.reverse))
        (fun q => (out q).reverse) q w acc = (fwdRun step out q w).reverse ++ acc := by
  induction w generalizing q acc with
  | nil => rfl
  | cons a w ih => simp [FinTM2.transRun, ih]

/-- The word written by a transducer with finitely many states is computed in linear time. -/
theorem polyFun_fwdRun [Fintype A] [DecidableEq A] [Fintype Q] [DecidableEq Q] [Fintype B]
    (init : Q) : PolyFun (fwdRun step out init) := by
  rcases isEmpty_or_nonempty B with hB | hB
  · exact (polyFun_const (Γ₀ := A) ([] : List B)).congr fun w =>
      (List.eq_nil_of_length_eq_zero (by
        rcases h : fwdRun step out init w with _ | ⟨b, _⟩
        · rfl
        · exact (hB.false b).elim)).symm
  · have : Inhabited B := ⟨Classical.choice hB⟩
    have h₁ := polyFun_transRun init (fun q a => ((step q a).1, (step q a).2.reverse))
      (fun q => (out q).reverse)
    exact (polyFun_reverse.comp h₁).congr fun w => by
      rw [transRun_reverse, List.append_nil, List.reverse_reverse]

section Examples

variable [Fintype A] [DecidableEq A] [Fintype B]

/-- Each letter is replaced by a word. -/
theorem polyFun_flatMap (f : A → List B) : PolyFun fun w : List A => w.flatMap f :=
  (polyFun_fwdRun (fun (_ : Unit) a => ((), f a)) (fun _ => []) ()).congr fun w => by
    induction w with
    | nil => rfl
    | cons a w ih => simp [ih]

/-- The image of a word under a map of letters. -/
theorem polyFun_map (f : A → B) : PolyFun (List.map f) :=
  (polyFun_flatMap fun a => [f a]).congr fun w => by
    induction w with
    | nil => rfl
    | cons a w ih => simpa using ih

/-- A fixed word put behind the image of a word under a map of letters. -/
theorem polyFun_map_append (f : A → B) (v : List B) : PolyFun fun w : List A => w.map f ++ v :=
  (polyFun_fwdRun (fun (_ : Unit) a => ((), [f a])) (fun _ => v) ()).congr fun w => by
    induction w with
    | nil => rfl
    | cons a w ih => simp [ih]

end Examples

end Complexity
