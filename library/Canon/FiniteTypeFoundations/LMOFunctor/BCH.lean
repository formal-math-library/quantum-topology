/-
The series `λ(x, y; r)` of Jacobi diagrams that merges two colours into one.
-/
import Canon.Jacobi.GaussianIntegral
import Canon.Jacobi.Symmetrization
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Forest.PBWFiltration

/-!
# The series `λ(x, y; r)`

Two exponentials of chords that end on one oriented interval `r`, the first carrying the colour
`x` and the second the colour `y`, multiply to a series of diagrams on `r`; the inverse of the
symmetrisation map turns it into a series of diagrams with three colours. It is the exponential
of the Baker–Campbell–Hausdorff series of `x` and `y`, written as trees with root `r`.

## Main definitions

* `FiniteTypeFoundations.lineExponential n`: the term of degree `n` of the product of the two
  exponentials on the interval.
* `FiniteTypeFoundations.bchSeries`: the series `λ(x, y; r)`, with `0`, `1`, `2` for `x`, `y`, `r`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

/-- The three sites of the series `λ(x, y; r)` before symmetrisation: the free colours `0` and `1`
stand for `x` and `y`, and the site `2` is the oriented interval `r`. -/
def lineKinds : Colour 3 → SiteKind :=
  Function.update (colourKinds 3) 2 SiteKind.interval

/-- Every site of `lineKinds` is an interval or a free colour without link relations. -/
theorem lineKinds_free : ∀ s, lineKinds s = SiteKind.interval ∨ lineKinds s = SiteKind.asterisk := by
  unfold lineKinds colourKinds
  decide

/-- The product of `n` copies of the chord from the colour `c` to the interval `r`, their ends on
`r` following one another. -/
def chordPower (c : Colour 3) (n : ℕ) : TangleSpace ℚ lineKinds :=
  (TangleSpace.stack ℚ lineKinds lineKinds_free (TangleSpace.of ℚ lineKinds (SmallDiagram.strandChord c 2)))^[n]
    (TangleSpace.of ℚ lineKinds (TangleDiagram.empty _))

/-- The term of degree `n` of `exp(x–r) · exp(y–r)` on the interval `r`: the chords of colour `x`
come first along the orientation. -/
def lineExponential (n : ℕ) : TangleSpace ℚ lineKinds :=
  ∑ i ∈ Finset.range (n + 1), ((i.factorial * (n - i).factorial : ℕ) : ℚ)⁻¹ •
    TangleSpace.stack ℚ lineKinds lineKinds_free (chordPower 0 i) (chordPower 1 (n - i))

/-- A product of `n` chords has degree `n`. -/
theorem chordPower_mem_degreePart (c : Colour 3) (n : ℕ) :
    chordPower c n ∈ TangleSpace.degreePart ℚ lineKinds n := by
  induction n with
  | zero => exact TangleSpace.of_empty_mem_degreePart ℚ _
  | succ n ih =>
    have h : (SmallDiagram.strandChord c (2 : Colour 3)).degree = 1 := by
      change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
      simp
    have hc := TangleSpace.of_mem_degreePart ℚ lineKinds (SmallDiagram.strandChord c (2 : Colour 3))
    rw [h] at hc
    rw [chordPower, Function.iterate_succ_apply', Nat.add_comm n 1]
    exact TangleSpace.stack_mem_degreePart ℚ _ _ hc ih

/-- The term of degree `n` has degree `n`. -/
theorem lineExponential_mem_degreePart (n : ℕ) :
    lineExponential n ∈ TangleSpace.degreePart ℚ lineKinds n := by
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  have h := TangleSpace.stack_mem_degreePart ℚ lineKinds lineKinds_free
    (chordPower_mem_degreePart 0 i) (chordPower_mem_degreePart 1 (n - i))
  rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at h

/-- The Poincaré–Birkhoff–Witt isomorphism at the colour `r`. -/
def lineEquiv : TangleSpace ℚ (colourKinds 3) ≃ₗ[ℚ] TangleSpace ℚ lineKinds :=
  symmetrizationEquiv ℚ [2] (colourKinds 3) lineKinds (List.nodup_singleton _)
    (fun s hs => by
      obtain rfl := List.mem_singleton.1 hs
      exact ⟨rfl, Function.update_self _ _ _⟩)
    (fun t ht => Function.update_of_ne (fun h => ht (by simp [h])) _ _)
    (fun _ h => nomatch h)

/-- The inverse isomorphism keeps the degree. -/
theorem lineEquiv_symm_mem_degreePart {d : ℕ} {y : TangleSpace ℚ lineKinds}
    (hy : y ∈ TangleSpace.degreePart ℚ lineKinds d) :
    lineEquiv.symm y ∈ TangleSpace.degreePart ℚ (colourKinds 3) d := by
  refine TangleSpace.mem_degreePart_of_map_mem lineEquiv.toLinearMap (fun e x hx => ?_)
    lineEquiv.injective (by simpa using hy)
  exact symmetrization_mem_span (l := [2]) (κ := colourKinds 3) (κ' := lineKinds)
    (List.nodup_singleton _)
    (fun s hs => by
      obtain rfl := List.mem_singleton.1 hs
      exact ⟨rfl, Function.update_self _ _ _⟩)
    (fun t ht => Function.update_of_ne (fun h => ht (by simp [h])) _ _)
    (P := fun D => D.degree = e) (fun _ _ _ h _ => h) hx

/-- The series `λ(x, y; r) = χ_r⁻¹ ([x–r] · [y–r])`: the product on the oriented interval `r` of
the exponentials of a chord to the colour `x` and of a chord to the colour `y`, carried back by
the inverse of the symmetrisation at `r`.

See more: chm-functorial-lmo-invariant p.24
Convention: `x`, `y`, `r` are the colours `0`, `1`, `2`; `[x–r]` comes first along the orientation of `r`, as `exp(x) exp(y)` of the Baker–Campbell–Hausdorff series there; the degree is half the number of vertices; all components have legs. -/
def bchSeries : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds 3)) :=
  GradedCompletion.mk _ fun n =>
    ⟨lineEquiv.symm (lineExponential n),
      lineEquiv_symm_mem_degreePart (lineExponential_mem_degreePart n)⟩

end FiniteTypeFoundations

end
