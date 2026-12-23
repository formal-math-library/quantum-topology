import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.ENat.Lattice

open Asymptotics StateTransition

namespace Turing

/-- The running time of the bundled multi-stack (multitape) Turing machine `tm` on the input word
`w`: the least number `n` of applications of `tm.step` after which the configuration started from
`initList tm w` has halted (its label is `none`), and `⊤` if the machine never halts on `w`. The
step into the halting configuration is counted.
Original citation: Schönhage, Grotefeld, Vetter, Fast Algorithms.
See more: Harvey, van der Hoeven, Faster integer and polynomial multiplication using cyclotomic
coefficient rings, arXiv:1712.03693, §1.
Catalogue: nt-def-bit-complexity. -/
noncomputable def FinTM2.haltingTime (tm : FinTM2) (w : List (tm.Γ tm.k₀)) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ c : tm.Cfg,
      (flip bind tm.step)^[n] (some (initList tm w)) = some c ∧ TM2.Cfg.l c = none), (n : ℕ∞)

/-- The bit complexity of the multitape Turing machine `M` with binary input and output alphabets,
on inputs encoded in binary by `ea`, as a function of the input length `n`: the largest number of
steps `M` takes on the encoding `ea a` of an input `a` of length `n`. It is `⊤` if `M` fails to
halt on some such input, and `0` if no input has an encoding of length `n`.
Original citation: Schönhage, Grotefeld, Vetter, Fast Algorithms.
See more: Harvey, van der Hoeven, Faster integer and polynomial multiplication using cyclotomic
coefficient rings, arXiv:1712.03693, §1.
Catalogue: nt-def-bit-complexity. -/
noncomputable def TM2ComputableAux.bitComplexity {α : Type} (M : TM2ComputableAux Bool Bool)
    (ea : α → List Bool) (n : ℕ) : ℕ∞ :=
  ⨆ (a : α) (_ : (ea a).length = n), M.tm.haltingTime ((ea a).map M.inputAlphabet.invFun)

/-- The map `f : α → β` has bit complexity `O(T)` for the binary encodings `ea` and `eb`: some
multitape Turing machine with binary alphabets computes `f` (it turns `ea a` into `eb (f a)`, in
Mathlib's sense `TM2Computable`) and its bit complexity on inputs of length `n` is `O(T n)` as
`n → ∞`.
Original citation: Schönhage, Grotefeld, Vetter, Fast Algorithms.
See more: Harvey, van der Hoeven, Faster integer and polynomial multiplication using cyclotomic
coefficient rings, arXiv:1712.03693, §1.
Catalogue: nt-def-bit-complexity. -/
def TM2ComputableInTimeO {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (T : ℕ → ℝ) : Prop :=
  ∃ M : TM2Computable ea eb f,
    (fun n => ((M.toTM2ComputableAux.bitComplexity ea n).toNat : ℝ)) =O[Filter.atTop] T

end Turing
