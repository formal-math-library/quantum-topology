/-
Powers of the complex of a cabled curl.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlComplex

/-!
# Powers of the cabled curl

The boxes of a coloured diagram are compared with stacks of cabled curls: `curlPow R n m` is the
stack of `m` copies of `curlComplex R n`, and the identity tangle for `m = 0`.

## Main definitions

* `BarNatan.curlPow`: the stack of `m` cabled curls.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- The stack of `m` cabled curls, with the fact that it is bounded above; a new curl is put
below. -/
noncomputable def curlPowData (n : ℕ) :
    ℕ → {K : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ // boundedAbove K}
  | 0 => ⟨diagramComplex R _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)),
      boundedAbove_diagramComplex R _ _⟩
  | m + 1 => ⟨stackComplex (Or.inl rfl) (curlPowData n m).1 (curlComplex R n)
        (curlPowData n m).2 (boundedAbove_curlComplex R n),
      boundedAbove_stackComplex _ _ _⟩

/-- The **stack of `m` cabled curls** on `n` strands. -/
noncomputable def curlPow (n m : ℕ) : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ :=
  (curlPowData R n m).1

/-- The stack of cabled curls is bounded above. -/
theorem boundedAbove_curlPow (n m : ℕ) : boundedAbove (curlPow R n m) :=
  (curlPowData R n m).2

/-- The empty stack is the identity tangle. -/
theorem curlPow_zero (n : ℕ) :
    curlPow R n 0 = diagramComplex R _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) :=
  rfl

end BarNatan
