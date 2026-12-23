import Mathlib.Algebra.RingQuot
import Mathlib.Data.Sym.Sym2
import Canon.RingTheory.GradedCompletion

/-!
# The algebra of horizontal chord diagrams

A horizontal chord diagram on `n` vertical strands is a stack of horizontal chords, each joining
two distinct strands. The algebra `A_h(n)` of such diagrams over a commutative ring `k` is
presented by one generator `u_ij = u_ji` for every pair of distinct strands, subject to the
infinitesimal pure braid relations

* `[u_ij, u_il + u_jl] = 0` for distinct `i`, `j`, `l` (the horizontal four-term relation);
* `[u_ij, u_lm] = 0` for distinct `i`, `j`, `l`, `m`.

It is also known as the universal enveloping algebra of the Drinfeld–Kohno Lie algebra.

## Main definitions

* `ChordDiagram.HorizontalAlgebra k n`: the algebra `A_h(n)`.
* `ChordDiagram.HorizontalAlgebra.chord k i j h`: the generator `u_ij`.
* `ChordDiagram.HorizontalAlgebra.ofWord k w`: the diagram with the list `w` of chords.
* `ChordDiagram.HorizontalAlgebra.lift`: algebra maps out of `A_h(n)`.
* `ChordDiagram.HorizontalAlgebra.gradedPart k n d`: the span of the diagrams with `d` chords.
* `ChordDiagram.HorizontalAlgebra.strandFree k j`: the map from the free algebra on the strands
  to the left of the strand `j`, sending the `i`-th variable to `u_ij`.

The completion of `A_h(n)` is `GradedCompletion (ChordDiagram.HorizontalAlgebra.gradedPart k n)`.
The basic lemmas are in `Canon.Lemmas.ChordDiagram.Horizontal`.
-/

namespace ChordDiagram

/-- A chord on `n` vertical strands, recorded as the unordered pair of the two distinct strands
that it joins. -/
abbrev Chord (n : ℕ) : Type :=
  {s : Sym2 (Fin n) // ¬ s.IsDiag}

/-- The chord joining the distinct strands `i` and `j`. -/
def Chord.mk {n : ℕ} (i j : Fin n) (h : i ≠ j) : Chord n :=
  ⟨s(i, j), fun hd => h (Sym2.mk_isDiag_iff.mp hd)⟩

/-- The relations imposed on words in the chords: a chord `ij` commutes with the sum of the
chords `il` and `jl` whenever `i`, `j`, `l` are distinct, and with the chord `lm` whenever
`i`, `j`, `l`, `m` are distinct. -/
def HorizontalAlgebra.Rel (k : Type*) [CommRing k] (n : ℕ) (a b : FreeAlgebra k (Chord n)) :
    Prop :=
  (∃ (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l),
    a = FreeAlgebra.ι k (Chord.mk i j hij) *
        (FreeAlgebra.ι k (Chord.mk i l hil) + FreeAlgebra.ι k (Chord.mk j l hjl)) ∧
    b = (FreeAlgebra.ι k (Chord.mk i l hil) + FreeAlgebra.ι k (Chord.mk j l hjl)) *
        FreeAlgebra.ι k (Chord.mk i j hij)) ∨
  (∃ (i j l m : Fin n) (hij : i ≠ j) (hlm : l ≠ m), i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧
    a = FreeAlgebra.ι k (Chord.mk i j hij) * FreeAlgebra.ι k (Chord.mk l m hlm) ∧
    b = FreeAlgebra.ι k (Chord.mk l m hlm) * FreeAlgebra.ι k (Chord.mk i j hij))

/-- The algebra `A_h(n)` of horizontal chord diagrams on `n` strands over the commutative ring
`k`: the quotient of the free algebra on the chords by the relations
`u_ij * (u_il + u_jl) = (u_il + u_jl) * u_ij` for distinct `i`, `j`, `l` and
`u_ij * u_lm = u_lm * u_ij` for distinct `i`, `j`, `l`, `m`.

See more: cdm-vassiliev-book p.161, cdm-vassiliev-book p.162 -/
def HorizontalAlgebra (k : Type*) [CommRing k] (n : ℕ) : Type _ :=
  RingQuot (HorizontalAlgebra.Rel k n)
deriving Ring, Algebra k

namespace HorizontalAlgebra

variable (k : Type*) [CommRing k] {n : ℕ}

/-- The class in `A_h(n)` of the diagram with the single chord `c`. -/
noncomputable def ι (c : Chord n) : HorizontalAlgebra k n :=
  RingQuot.mkAlgHom k (Rel k n) (FreeAlgebra.ι k c)

/-- The generator `u_ij` of `A_h(n)`: the diagram with one chord, joining the distinct strands
`i` and `j`.

See more: cdm-vassiliev-book p.161 -/
noncomputable def chord (i j : Fin n) (h : i ≠ j) : HorizontalAlgebra k n :=
  ι k (Chord.mk i j h)

/-- The class in `A_h(n)` of the horizontal chord diagram whose chords are the entries of the
list `w`, one chord on each level, the first entry on the top level: the product of the
corresponding generators, in the order of the list.

See more: cdm-vassiliev-book p.161
Convention: in a product of diagrams the first factor is on top, as for the product of tangles in the source. -/
noncomputable def ofWord (w : List (Chord n)) : HorizontalAlgebra k n :=
  (w.map (ι k)).prod

variable {k} in
/-- The algebra map out of `A_h(n)` that sends each chord `c` to `f c`, for a family `f` in a
`k`-algebra that satisfies the two defining relations. -/
noncomputable def lift {B : Type*} [Semiring B] [Algebra k B] (f : Chord n → B)
    (h4T : ∀ (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l),
      f (Chord.mk i j hij) * (f (Chord.mk i l hil) + f (Chord.mk j l hjl)) =
        (f (Chord.mk i l hil) + f (Chord.mk j l hjl)) * f (Chord.mk i j hij))
    (hcomm : ∀ (i j l m : Fin n) (hij : i ≠ j) (hlm : l ≠ m), i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      f (Chord.mk i j hij) * f (Chord.mk l m hlm) =
        f (Chord.mk l m hlm) * f (Chord.mk i j hij)) :
    HorizontalAlgebra k n →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, by
    rintro a b (⟨i, j, l, hij, hil, hjl, rfl, rfl⟩ | ⟨i, j, l, m, hij, hlm, h1, h2, h3, h4, rfl, rfl⟩)
    · simpa using h4T i j l hij hil hjl
    · simpa using hcomm i j l m hij hlm h1 h2 h3 h4⟩

/-- The span of the horizontal chord diagrams with exactly `d` chords: the part of `A_h(n)` of
degree `d` for the grading by the number of chords.

See more: cdm-vassiliev-book p.161, cdm-vassiliev-book p.363 -/
noncomputable def gradedPart (n : ℕ) (d : ℕ) : Submodule k (HorizontalAlgebra k n) :=
  Submodule.span k (ofWord k '' {w : List (Chord n) | w.length = d})

instance gradedPart.gradedMonoid (n : ℕ) : SetLike.GradedMonoid (gradedPart k n) where
  one_mem := Submodule.subset_span ⟨[], by simp, rfl⟩
  mul_mem i j x y hx hy := by
    have h : gradedPart k n i * gradedPart k n j ≤ gradedPart k n (i + j) := by
      rw [gradedPart, gradedPart, Submodule.span_mul_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨v ++ w, ?_, by simp [ofWord]⟩
      simp only [Set.mem_ofPred_eq, List.length_append] at hv hw ⊢
      omega
    exact h (Submodule.mul_mem_mul hx hy)

/-- The map `i_j` from the free algebra on the strands to the left of the strand `j` into
`A_h(n)`: the variable of a strand `i < j` goes to the chord `u_ij`. Its image is spanned by
the diagrams all of whose chords join the strand `j` to a strand on its left.

See more: cdm-vassiliev-book p.364, cdm-vassiliev-book p.359 -/
noncomputable def strandFree (j : Fin n) : FreeAlgebra k (Fin j) →ₐ[k] HorizontalAlgebra k n :=
  FreeAlgebra.lift k fun i =>
    chord k (Fin.castLE j.isLt.le i) j (Fin.ne_of_lt (Fin.lt_def.mpr i.isLt))

variable {k} in
/-- The map `strandFree k j` sends polynomials of degree `d` to diagrams with `d` chords. -/
theorem strandFree_mem_gradedPart (j : Fin n) {d : ℕ} {a : FreeAlgebra k (Fin j)}
    (ha : a ∈ FreeAlgebra.gradedPart k (Fin j) d) : strandFree k j a ∈ gradedPart k n d := by
  have h1 : Submodule.map (strandFree k j).toLinearMap
      (Submodule.span k (Set.range (FreeAlgebra.ι k))) ≤ gradedPart k n 1 := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨[Chord.mk (Fin.castLE j.isLt.le i) j (Fin.ne_of_lt (Fin.lt_def.mpr i.isLt))],
      by simp, by simp [strandFree, chord, ofWord]⟩
  have h : ∀ e : ℕ, Submodule.map (strandFree k j).toLinearMap
      (Submodule.span k (Set.range (FreeAlgebra.ι k))) ^ e ≤ gradedPart k n e := by
    intro e
    induction e with
    | zero =>
      rw [pow_zero, Submodule.one_le]
      exact SetLike.GradedOne.one_mem
    | succ e ih =>
      rw [pow_succ]
      exact Submodule.mul_le.mpr fun x hx y hy => SetLike.mul_mem_graded (ih hx) (h1 hy)
  have h' := h d
  rw [← Submodule.map_pow] at h'
  exact h' (Submodule.mem_map_of_mem ha)

/-- The extension of `strandFree k j` to the graded completions, acting term by term. -/
noncomputable def strandFreeCompletion (j : Fin n) :
    GradedCompletion (FreeAlgebra.gradedPart k (Fin j)) →ₐ[k]
      GradedCompletion (gradedPart k n) :=
  GradedCompletion.map (strandFree k j) fun _ _ ha => strandFree_mem_gradedPart j ha

end HorizontalAlgebra

end ChordDiagram
