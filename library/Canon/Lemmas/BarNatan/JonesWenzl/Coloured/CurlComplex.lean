/-
The complex of the cable of a negative curl, as the partial trace of a grid of crossings.
-/
import Canon.Khovanov.JonesWenzlProjector.TwistComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Trace
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand

/-!
# The complex of a cabled curl

The word `gridWord n m` moves the last `m` of `n + m` strands across the first `n`.  Closing the
last `n` strands of the grid on `2 n` strands around the right side gives the cable of a negative
curl with `n` strands.

## Main definitions

* `BarNatan.gridWord`: the word of the grid, first letter on top.
* `BarNatan.finWord`: a word of natural numbers as a word of letters in range.
* `BarNatan.traceWord`: the partial trace of the complex of a word of crossings.
* `BarNatan.curlComplex R n`: the complex of the cabled curl, shifted by `-n` in the quantum
  degree.
-/

open CategoryTheory

namespace BarNatan

/-- The word of the crossings that move the last `m` of `n + m` strands across the first `n`, the
first letter on top: the chains `[j, …, j + n - 1]` for `j = m - 1, …, 0`. -/
def gridWord (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => List.range' m n ++ gridWord n m

/-- The letters of the word of a grid are crossings of its strands. -/
theorem lt_of_mem_gridWord {n : ℕ} : ∀ {m : ℕ}, ∀ x ∈ gridWord n m, x + 1 < n + m
  | 0, _, h => nomatch h
  | m + 1, x, h => by
    rcases List.mem_append.1 h with h | h
    · have := List.mem_range'_1.1 h
      omega
    · have := lt_of_mem_gridWord x h
      omega

/-- A word of natural numbers as a word of letters below `N`, the others left out. -/
def finWord (N : ℕ) (w : List ℕ) : List (Fin N) :=
  w.filterMap fun x => if h : x < N then some ⟨x, h⟩ else none

/-- The values of the letters of `finWord N w`, when all letters are in range. -/
theorem map_val_finWord {N : ℕ} : ∀ {w : List ℕ}, (∀ x ∈ w, x < N) →
    (finWord N w).map Fin.val = w
  | [], _ => rfl
  | x :: w, h => by
    have hx : x < N := h x (List.mem_cons_self ..)
    have := map_val_finWord (N := N) (w := w) fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [finWord, List.filterMap_cons_some (dif_pos hx), List.map_cons, ← finWord, this]

variable (R : Type) [CommRing R]

/-- The partial trace over the last `l` strands of the complex of a word of crossings on `a + l`
strands. -/
noncomputable def traceWord (a l : ℕ) (w : List ℕ) :
    CochainComplex (Mat_ (ShiftedDotted R (a + a))) ℤ :=
  traceComplex (a := a) (b := a) (l := l) (braidWordComplex R (finWord (a + l - 1) w))

/-- The partial trace of a complex bounded above is bounded above. -/
theorem boundedAbove_traceComplex {a b l : ℕ} {sh : ComplexShape ℤ}
    {K : HomologicalComplex (Mat_ (ShiftedDotted R ((a + l) + (b + l)))) sh} (h : boundedAbove K) :
    boundedAbove (traceComplex K) := by
  obtain ⟨N, hN⟩ := h
  haveI : (traceFunctor a b l R).mapMat_.Additive := additive_mapMat _
  exact ⟨N, fun p hp => Functor.map_isZero (traceFunctor a b l R).mapMat_ (hN p hp)⟩

/-- The partial trace of the complex of a word is bounded above. -/
theorem boundedAbove_traceWord (a l : ℕ) (w : List ℕ) : boundedAbove (traceWord R a l w) :=
  boundedAbove_traceComplex R (boundedAbove_braidWordComplex R _)

/-- The **complex of the cable of a negative curl** with `n` strands, shifted by `-n` in the
quantum degree, so that it is the identity up to complexes of turnbacks. -/
noncomputable def curlComplex (n : ℕ) : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ :=
  stackComplex (Or.inl rfl)
    (oneSummand (ComplexShape.up ℤ) 0
      (ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) (-(n : ℤ))))
    (traceWord R n n (gridWord n n)) (boundedAbove_oneSummand 0 _) (boundedAbove_traceWord R n n _)

/-- The complex of a cabled curl is bounded above. -/
theorem boundedAbove_curlComplex (n : ℕ) : boundedAbove (curlComplex R n) :=
  boundedAbove_stackComplex _ _ _

end BarNatan
