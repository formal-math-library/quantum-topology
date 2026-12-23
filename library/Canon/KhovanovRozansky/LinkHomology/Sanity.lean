import Canon.KhovanovRozansky.LinkHomology
import Canon.Lemmas.KhovanovRozansky.ClosedDiagram
import Canon.Lemmas.KhovanovRozansky.ComplexFinite
import Canon.Lemmas.KhovanovRozansky.LinkHomologyMoves
import Canon.Lemmas.KhovanovRozansky.MarkedCircle
import Canon.Lemmas.KhovanovRozansky.Rasmussen.EulerCharacteristic
import Canon.Lemmas.KhovanovRozansky.Rasmussen.EulerHomfly
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Parity
import Canon.Lemmas.KhovanovRozansky.SlOneHomology
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.KhovanovRozansky.SlTwoComparison
import Canon.Lemmas.KhovanovRozansky.SlTwoKhovanov
import Canon.Lemmas.KhovanovRozansky.SlTwoEuler
import Canon.Lemmas.Tangle.CodeChain
import Canon.Khovanov.Homology.Sanity

/-!
# Tests for the link homology of Khovanov and Rozansky

The homology of the empty diagram is the ground field `ℚ`, in cohomological degree `0` and in
degree `0` of the internal grading.  The homology of the diagram of the unknot without crossings
is the algebra `A = ℚ[X]/(Xⁿ)` with its grading shifted, in cohomological degree `0`: one
dimension in each of the degrees `1 - n, 3 - n, …, n - 1`, and nothing else.  It lives in the odd
parity of the 2-periodic grading, so both parities are needed.

The marks are tested on the same diagram: with one mark placed on the circle the complex is the
factorization of an arc from the mark to itself, and its homology is isomorphic to that of the
circle without marks, for every `n` and in every bidegree.  They are then tested on all diagrams:
for every oriented link diagram, with or without crossings, every marking and every `n`, the
homology of the marked diagram is that of the diagram with one mark on every arc between two
crossings, in each parity and in every bidegree.  So the choice of the marks does not matter.
An example is the Hopf link diagram with two marks on each of its four arcs.

The homology is an invariant of oriented links: two oriented diagrams of links in the slab that
are isotopic have isomorphic homology in every bidegree, for every `n`.  One parity at a time
this holds up to an exchange of the two parities when the numbers of crossings differ by an odd
number, which is why the two parities are summed.  For every `n` every diagram of the unknot has
the homology of the round circle, in the parity of its number of crossings plus one; the
diagrams with one crossing are computed from their codes, and have it in the even parity, the
circle having it in the odd parity.

For every `n` the homology of the closure diagram of a braid word lives in the parity of the
number of strands, so that the sum over both parities is the source's single group, and every
diagram of a link that is the closure of a braid has its homology in one parity.

For every `n` and every oriented link diagram the homology is finite-dimensional: every space
`Hₙ^{i,j}(D)` is, and all but finitely many of them vanish.

A diagram with a crossing is tested for `n = 1`: the diagram of the unknot with one crossing, of
either sign, has the homology of the diagram without crossings, the ground field in cohomological
degree `0` and degree `0`.  Here the factorization of the wide edge is contractible, and the
homology comes from the oriented resolution, which lives in the even parity.  The same value
holds for every oriented link diagram, which is the source's statement that the homology of
every link for `n = 1` is `ℚ` in the bidegree `(0, 0)`; the complex has it in one parity.

For `n = 2` the homology of a planar diagram lives in one parity, the source's single parity, and
it is the homology of the Khovanov bracket of the mirror image with the second degree reversed.
The mirror image of the Hopf link diagram, with two crossings positive in the convention of
Khovanov and Rozansky, has classes in the cohomological degrees `0` and `2`.

Again for `n = 2`, the homology of a planar diagram in the bidegree `(i, j)` is the rational
Khovanov homology of the mirror image in the bidegree `(i, -j)`.  It is computed in every
bidegree for the diagram of the unknot with one crossing, where it is that of the round circle,
and for the Hopf link diagram with both orientations: the classes outside the cohomological
degree `0` are in the degree `-2` when both crossings are positive in the usual convention, and
in the degree `2` when one component is reversed.

The Euler characteristic, the alternating sum over the cohomological degrees of the graded
dimensions, is the source's polynomial in three cases: for `n = 2` it is the unnormalised Jones
polynomial of every oriented link diagram, for `n = 1` it is `1` for every diagram, and for every
`n` it is `q^{1-n} + q^{3-n} + ⋯ + q^{n-1}` for every diagram of the unknot.

The Euler characteristic is also tested on closed braids for every `n`.  For the closure
diagram of a braid word, in each degree `j` the alternating sum over the cohomological degrees
of the dimensions of `Hₙ^{i,j}` is that of the triply graded homology of the word with its
gradings collapsed, a finite sum, and each dimension is at most that of the collapsed homology.
For the closure of the cube of the generator on two strands, a diagram of the trefoil, the
alternating sum is the coefficient of `q^j` in `[n] (q^(2n-2) + q^(2n+2) - q^(4n))`, the
polynomial `Pₙ` of the trefoil; for `n = 3` this is `q² + q⁴ + 2 q⁶ + q⁸ - q¹² - q¹⁴`.  The
homology of this diagram itself is computed for every `n` in the degrees `j ≤ 3 n - 3`: lines in
cohomological degree `0` for `j = n - 1, n + 1, …, 3 n - 3` and in cohomological degree `-2` for
`j = n + 3, …, 3 n - 3`, and nothing else.
-/

namespace KhovanovRozansky

open CategoryTheory MatrixFactorization

/-- Value. The complex of graded vector spaces of a diagram without crossings and without
components has finite-dimensional homology: the ground field in cohomological degree `0`, even
parity and degree `0`, and zero otherwise. -/
theorem finite_and_finrank_homology_linkComplex_of_loops_eq_zero (D : Diagram.PD)
    (o : D.Orientation) (hc : D.numCrossings = 0) (hl : D.loops = 0) (n : ℕ) (ε : ZMod 2)
    (i j : ℤ) :
    Module.Finite ℚ ((linkComplex n D o ε j).homology i) ∧
    Module.finrank ℚ ((linkComplex n D o ε j).homology i)
      = if i = 0 ∧ ε = 0 ∧ j = 0 then 1 else 0 :=
  finite_and_finrank_homology_complex_of_loops_eq_zero D (linkOrientation D o) hc hl n
    (fun _ => false) _ ε j (linkComplex n D o ε j) rfl i

/-- Property. The homology of a diagram without crossings and without components is
finite-dimensional in every bidegree. -/
theorem finite_linkHomology_of_loops_eq_zero (D : Diagram.PD) (o : D.Orientation)
    (hc : D.numCrossings = 0) (hl : D.loops = 0) (n : ℕ) (i j : ℤ) :
    Module.Finite ℚ (linkHomology n D o i j) := by
  have hF0 := (finite_and_finrank_homology_linkComplex_of_loops_eq_zero D o hc hl n 0 i j).1
  have hF1 := (finite_and_finrank_homology_linkComplex_of_loops_eq_zero D o hc hl n 1 i j).1
  exact inferInstanceAs (Module.Finite ℚ (((linkComplex n D o 0 j).homology i) ×
    ((linkComplex n D o 1 j).homology i)))

/-- Value. The homology of a diagram without crossings and without components is the ground field
in cohomological degree `0` and degree `0`, and zero in the other degrees. -/
theorem finrank_linkHomology_of_loops_eq_zero (D : Diagram.PD) (o : D.Orientation)
    (hc : D.numCrossings = 0) (hl : D.loops = 0) (n : ℕ) (i j : ℤ) :
    Module.finrank ℚ (linkHomology n D o i j) = if i = 0 ∧ j = 0 then 1 else 0 := by
  have h0 := finite_and_finrank_homology_linkComplex_of_loops_eq_zero D o hc hl n 0 i j
  have h1 := finite_and_finrank_homology_linkComplex_of_loops_eq_zero D o hc hl n 1 i j
  have hF0 := h0.1
  have hF1 := h1.1
  show Module.finrank ℚ (((linkComplex n D o 0 j).homology i) ×
    ((linkComplex n D o 1 j).homology i)) = _
  rw [Module.finrank_prod, h0.2, h1.2]
  have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
  simp [h10]

/-- Value. The complex of graded vector spaces of the diagram of the unknot without crossings
has finite-dimensional homology: of dimension one in cohomological degree `0`, odd parity and a
degree among `1 - n, 3 - n, …, n - 1`, and zero otherwise. -/
theorem finite_and_finrank_homology_linkComplex_of_loops_eq_one (D : Diagram.PD)
    (o : D.Orientation) (hc : D.numCrossings = 0) (hl : D.loops = 1) (n : ℕ) (ε : ZMod 2)
    (i j : ℤ) :
    Module.Finite ℚ ((linkComplex n D o ε j).homology i) ∧
    Module.finrank ℚ ((linkComplex n D o ε j).homology i)
      = if i = 0 ∧ ε = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 :=
  finite_and_finrank_homology_complex_of_loops_eq_one D (linkOrientation D o) hc hl n
    (fun _ => false) _ ε j (linkComplex n D o ε j) rfl i

/-- Property. The homology of the diagram of the unknot without crossings is finite-dimensional
in every bidegree. -/
theorem finite_linkHomology_of_loops_eq_one (D : Diagram.PD) (o : D.Orientation)
    (hc : D.numCrossings = 0) (hl : D.loops = 1) (n : ℕ) (i j : ℤ) :
    Module.Finite ℚ (linkHomology n D o i j) := by
  have hF0 := (finite_and_finrank_homology_linkComplex_of_loops_eq_one D o hc hl n 0 i j).1
  have hF1 := (finite_and_finrank_homology_linkComplex_of_loops_eq_one D o hc hl n 1 i j).1
  exact inferInstanceAs (Module.Finite ℚ (((linkComplex n D o 0 j).homology i) ×
    ((linkComplex n D o 1 j).homology i)))

/-- Value. The homology of the diagram of the unknot without crossings is `A⟨1⟩` in cohomological
degree `0`: it is one-dimensional for `i = 0` and `j` among `1 - n, 3 - n, …, n - 1`, and zero
otherwise. -/
theorem finrank_linkHomology_of_loops_eq_one (D : Diagram.PD) (o : D.Orientation)
    (hc : D.numCrossings = 0) (hl : D.loops = 1) (n : ℕ) (i j : ℤ) :
    Module.finrank ℚ (linkHomology n D o i j)
      = if i = 0 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
  have h0 := finite_and_finrank_homology_linkComplex_of_loops_eq_one D o hc hl n 0 i j
  have h1 := finite_and_finrank_homology_linkComplex_of_loops_eq_one D o hc hl n 1 i j
  have hF0 := h0.1
  have hF1 := h1.1
  show Module.finrank ℚ (((linkComplex n D o 0 j).homology i) ×
    ((linkComplex n D o 1 j).homology i)) = _
  rw [Module.finrank_prod, h0.2, h1.2]
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  simp [h01]

/-- The complex of graded rational vector spaces of an oriented link diagram with any marking:
the complex `linkComplex` with the marking `m` in place of the marking with one mark on every arc
between two crossings. -/
noncomputable def markedLinkComplex (n : ℕ) (D : Diagram.PD) (o : D.Orientation)
    (m : Marking (TangleB.PD.ofLinkCode D)) (ε : ZMod 2) (j : ℤ) :
    CochainComplex (ModuleCat ℚ) ℤ :=
  ((cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (complex n (TangleB.PD.ofLinkCode D) (linkOrientation D o) m (fun _ => false)
      (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))

/-- The homology `Hₙ^{i,j}` of an oriented link diagram with any marking `m`: the space
`linkHomology` with the marking `m` in place of the marking with one mark on every arc between
two crossings. -/
noncomputable def markedLinkHomology (n : ℕ) (D : Diagram.PD) (o : D.Orientation)
    (m : Marking (TangleB.PD.ofLinkCode D)) (i j : ℤ) : ModuleCat ℚ :=
  ModuleCat.of ℚ (((markedLinkComplex n D o m 0 j).homology i)
    × ((markedLinkComplex n D o m 1 j).homology i))

/-- Value. The homology `linkHomology` is the homology of the diagram marked once on every arc
between two crossings and nowhere else. -/
theorem linkHomology_eq_markedLinkHomology_minimal (n : ℕ) (D : Diagram.PD) (o : D.Orientation)
    (i j : ℤ) :
    linkHomology n D o i j
      = markedLinkHomology n D o (Marking.minimal (TangleB.PD.ofLinkCode D)) i j :=
  rfl

/-- Value. The diagram of the unknot without crossings, with one mark on the circle: the complex
of graded vector spaces has finite-dimensional homology, of dimension one in cohomological
degree `0`, odd parity and a degree among `1 - n, 3 - n, …, n - 1`, and zero otherwise. -/
theorem finite_and_finrank_homology_markedLinkComplex_of_loops_eq_one (D : Diagram.PD)
    (o : D.Orientation) (hc : D.numCrossings = 0) (hl : D.loops = 1)
    (m : Marking (TangleB.PD.ofLinkCode D)) (hm : ∀ l, m.loopMarks l = 1) (n : ℕ) (ε : ZMod 2)
    (i j : ℤ) :
    Module.Finite ℚ ((markedLinkComplex n D o m ε j).homology i) ∧
    Module.finrank ℚ ((markedLinkComplex n D o m ε j).homology i)
      = if i = 0 ∧ ε = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 :=
  finite_and_finrank_homology_complex_of_loopMarks_eq_one D (linkOrientation D o) hc hl m hm n
    (fun _ => false) _ ε j (markedLinkComplex n D o m ε j) rfl i

/-- Property. The mark on a circle can be removed: for the diagram of the unknot without
crossings and every `n`, the homology of the diagram with one mark on the circle is isomorphic,
in every bidegree, to the homology `linkHomology` of the diagram without marks. -/
theorem nonempty_markedLinkHomology_linearEquiv_linkHomology_of_loops_eq_one (D : Diagram.PD)
    (o : D.Orientation) (hc : D.numCrossings = 0) (hl : D.loops = 1)
    (m : Marking (TangleB.PD.ofLinkCode D)) (hm : ∀ l, m.loopMarks l = 1) (n : ℕ) (i j : ℤ) :
    Nonempty (markedLinkHomology n D o m i j ≃ₗ[ℚ] linkHomology n D o i j) := by
  have h0 := finite_and_finrank_homology_markedLinkComplex_of_loops_eq_one D o hc hl m hm n 0 i j
  have h1 := finite_and_finrank_homology_markedLinkComplex_of_loops_eq_one D o hc hl m hm n 1 i j
  have hF0 := h0.1
  have hF1 := h1.1
  have hF : Module.Finite ℚ (markedLinkHomology n D o m i j) :=
    inferInstanceAs (Module.Finite ℚ (((markedLinkComplex n D o m 0 j).homology i) ×
      ((markedLinkComplex n D o m 1 j).homology i)))
  have hF' := finite_linkHomology_of_loops_eq_one D o hc hl n i j
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  rw [finrank_linkHomology_of_loops_eq_one D o hc hl n i j]
  show Module.finrank ℚ (((markedLinkComplex n D o m 0 j).homology i) ×
    ((markedLinkComplex n D o m 1 j).homology i)) = _
  rw [Module.finrank_prod, h0.2, h1.2]
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  simp [h01]

/-- Property. The choice of the marks is harmless: for every oriented link diagram, with or
without crossings, every marking `m` and every `n`, the homology of the diagram with the marking
`m` is isomorphic, in every bidegree, to the homology `linkHomology` of the diagram with one mark
on every arc between two crossings; and the same holds one parity at a time for the homology of
the two complexes of rational vector spaces. -/
theorem nonempty_markedLinkHomology_linearEquiv_linkHomology (n : ℕ) (D : Diagram.PD)
    (o : D.Orientation) (m : Marking (TangleB.PD.ofLinkCode D)) (i j : ℤ) :
    (∀ ε : ZMod 2, Nonempty ((markedLinkComplex n D o m ε j).homology i ≃ₗ[ℚ]
      (linkComplex n D o ε j).homology i)) ∧
    Nonempty (markedLinkHomology n D o m i j ≃ₗ[ℚ] linkHomology n D o i j) := by
  obtain ⟨e₀⟩ := nonempty_homology_linearEquiv_linkComplex n D o m 0 i j
  obtain ⟨e₁⟩ := nonempty_homology_linearEquiv_linkComplex n D o m 1 i j
  exact ⟨fun ε => nonempty_homology_linearEquiv_linkComplex n D o m ε i j, ⟨e₀.prodCongr e₁⟩⟩

/-- Example. The homology of the empty diagram is `ℚ`, in cohomological degree `0` and degree
`0`. -/
theorem finrank_linkHomology_empty (o : Diagram.Example.empty.Orientation) (n : ℕ) :
    Module.finrank ℚ (linkHomology n Diagram.Example.empty o 0 0) = 1 :=
  (finrank_linkHomology_of_loops_eq_zero Diagram.Example.empty o rfl rfl n 0 0).trans
    (if_pos ⟨rfl, rfl⟩)

/-- Example. For `n = 2` the homology of the unknot, drawn as a round circle with either
direction, is one-dimensional in the degrees `-1` and `1`, as the cohomology of the projective
line with its grading shifted by `-1`; it vanishes in degree `0`, and in the cohomological degree
`1`. -/
theorem finrank_linkHomology_unknot_two (dir : Fin 1 → Bool) :
    Module.finrank ℚ
        (linkHomology 2 (Diagram.Example.unlink 1) (Diagram.Example.unlinkOrientation 1 dir) 0 (-1))
      = 1 ∧
    Module.finrank ℚ
        (linkHomology 2 (Diagram.Example.unlink 1) (Diagram.Example.unlinkOrientation 1 dir) 0 1)
      = 1 ∧
    Module.finrank ℚ
        (linkHomology 2 (Diagram.Example.unlink 1) (Diagram.Example.unlinkOrientation 1 dir) 0 0)
      = 0 ∧
    Module.finrank ℚ
        (linkHomology 2 (Diagram.Example.unlink 1) (Diagram.Example.unlinkOrientation 1 dir) 1 1)
      = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (finrank_linkHomology_of_loops_eq_one (Diagram.Example.unlink 1) _ rfl rfl 2 0
      (-1)).trans
      (if_pos ⟨rfl, 0, by norm_num, by norm_num⟩)
  · refine (finrank_linkHomology_of_loops_eq_one (Diagram.Example.unlink 1) _ rfl rfl 2 0 1).trans
      (if_pos ⟨rfl, 1, by norm_num, by norm_num⟩)
  · refine (finrank_linkHomology_of_loops_eq_one (Diagram.Example.unlink 1) _ rfl rfl 2 0 0).trans
      (if_neg ?_)
    rintro ⟨-, a, -, ha⟩
    omega
  · refine (finrank_linkHomology_of_loops_eq_one (Diagram.Example.unlink 1) _ rfl rfl 2 1 1).trans
      (if_neg ?_)
    rintro ⟨h, -⟩
    exact absurd h (by norm_num)

/-- Counterexample. For `n = 0` the homology of the unknot vanishes altogether, while that of the
empty diagram does not: the homology is not the same for all diagrams. -/
theorem finrank_linkHomology_unknot_zero (dir : Fin 1 → Bool) (i j : ℤ) :
    Module.finrank ℚ
        (linkHomology 0 (Diagram.Example.unlink 1) (Diagram.Example.unlinkOrientation 1 dir) i j)
      = 0 := by
  refine (finrank_linkHomology_of_loops_eq_one (Diagram.Example.unlink 1) _ rfl rfl 0 i j).trans
    (if_neg ?_)
  rintro ⟨-, a, ha, -⟩
  exact absurd ha (Nat.not_lt_zero a)

/-- Value. For `n = 1` the complex of graded vector spaces of a diagram of the unknot with one
crossing, of either sign, has finite-dimensional homology: the ground field in cohomological
degree `0`, even parity and degree `0`, and zero otherwise.  The diagram has its four ends joined
in the pairs `0, 1` and `2, 3`, and is directed away from the crossing at the ends `1` and `2`. -/
theorem finite_and_finrank_homology_linkComplex_one_of_numCrossings_eq_one (D : Diagram.PD)
    (o : D.Orientation) (hc : D.numCrossings = 1) (hl : D.loops = 0)
    (he : ∀ d, D.edge d = (d.1, 1 - d.2)) (ho : ∀ d, o.out d = decide (d.2 = 1 ∨ d.2 = 2))
    (ε : ZMod 2) (i j : ℤ) :
    Module.Finite ℚ ((linkComplex 1 D o ε j).homology i) ∧
    Module.finrank ℚ ((linkComplex 1 D o ε j).homology i)
      = if i = 0 ∧ ε = 0 ∧ j = 0 then 1 else 0 :=
  finite_and_finrank_homology_complex_one_of_numCrossings_eq_one D (linkOrientation D o) hc hl he
    (fun d => ho d) (fun _ => false) _ ε j (linkComplex 1 D o ε j) rfl i

/-- Property. For `n = 1` the homology of a diagram of the unknot with one crossing is
finite-dimensional in every bidegree. -/
theorem finite_linkHomology_one_of_numCrossings_eq_one (D : Diagram.PD) (o : D.Orientation)
    (hc : D.numCrossings = 1) (hl : D.loops = 0) (he : ∀ d, D.edge d = (d.1, 1 - d.2))
    (ho : ∀ d, o.out d = decide (d.2 = 1 ∨ d.2 = 2)) (i j : ℤ) :
    Module.Finite ℚ (linkHomology 1 D o i j) := by
  have hF0 :=
    (finite_and_finrank_homology_linkComplex_one_of_numCrossings_eq_one D o hc hl he ho 0 i j).1
  have hF1 :=
    (finite_and_finrank_homology_linkComplex_one_of_numCrossings_eq_one D o hc hl he ho 1 i j).1
  exact inferInstanceAs (Module.Finite ℚ (((linkComplex 1 D o 0 j).homology i) ×
    ((linkComplex 1 D o 1 j).homology i)))

/-- Value. For `n = 1` the homology of a diagram of the unknot with one crossing, of either sign,
is that of the diagram without crossings: the ground field in cohomological degree `0` and
degree `0`, and zero in the other degrees.  The diagram has its four ends joined in the pairs
`0, 1` and `2, 3`, and is directed away from the crossing at the ends `1` and `2`. -/
theorem finrank_linkHomology_one_of_numCrossings_eq_one (D : Diagram.PD) (o : D.Orientation)
    (hc : D.numCrossings = 1) (hl : D.loops = 0) (he : ∀ d, D.edge d = (d.1, 1 - d.2))
    (ho : ∀ d, o.out d = decide (d.2 = 1 ∨ d.2 = 2)) (i j : ℤ) :
    Module.finrank ℚ (linkHomology 1 D o i j) = if i = 0 ∧ j = 0 then 1 else 0 := by
  have h0 :=
    finite_and_finrank_homology_linkComplex_one_of_numCrossings_eq_one D o hc hl he ho 0 i j
  have h1 :=
    finite_and_finrank_homology_linkComplex_one_of_numCrossings_eq_one D o hc hl he ho 1 i j
  have hF0 := h0.1
  have hF1 := h1.1
  show Module.finrank ℚ (((linkComplex 1 D o 0 j).homology i) ×
    ((linkComplex 1 D o 1 j).homology i)) = _
  rw [Module.finrank_prod, h0.2, h1.2]
  have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
  simp [h10]

/-- Value. For `n = 1` the two standard diagrams of the unknot with one crossing, one of each
sign, have the ground field in cohomological degree `0` and degree `0` for homology, and nothing
else: the homology does not see the crossing. -/
theorem finrank_linkHomology_one_kink (i j : ℤ) :
    Module.finrank ℚ (linkHomology 1 Diagram.Example.kink
        ⟨fun d => decide (d.2 = 1 ∨ d.2 = 2), by decide, by decide, fun l => l.elim0⟩ i j)
      = (if i = 0 ∧ j = 0 then 1 else 0) ∧
    Module.finrank ℚ (linkHomology 1 Diagram.Example.kinkNeg
        ⟨fun d => decide (d.2 = 1 ∨ d.2 = 2), by decide, by decide, fun l => l.elim0⟩ i j)
      = (if i = 0 ∧ j = 0 then 1 else 0) :=
  ⟨finrank_linkHomology_one_of_numCrossings_eq_one _ _ rfl rfl (by decide) (fun _ => rfl) i j,
    finrank_linkHomology_one_of_numCrossings_eq_one _ _ rfl rfl (by decide) (fun _ => rfl) i j⟩

/-- Property. The homology is an invariant of oriented links, which is what the source builds
it for: two oriented link diagrams that are diagrams of links isotopic to one link `L`, a tangle
without arcs in the slab, have isomorphic homology `linkHomology` in every bidegree, for every
`n`.  One parity at a time the homology is an invariant only up to an exchange of the parities:
the homology of the first diagram in the parity `ε` is that of the second in the parity `ε` when
the numbers of crossings of the two diagrams differ by an even number, and in the other parity
when they differ by an odd number, a Reidemeister move of type I exchanging the two parities of
the cohomology of the factorizations.  This is why `linkHomology` is the sum over both. -/
theorem nonempty_linkHomology_linearEquiv_of_presents (n : ℕ) {l : ℕ} (L : TangleB 0 l)
    {D D' : Diagram.PD} (o : D.Orientation) (o' : D'.Orientation)
    (hD : ∃ T : TangleB 0 l, L.FixedEndIsotopic T ∧
      (TangleB.PD.ofLinkCode D).Presents (linkOrientation D o) T)
    (hD' : ∃ T : TangleB 0 l, L.FixedEndIsotopic T ∧
      (TangleB.PD.ofLinkCode D').Presents (linkOrientation D' o') T) (i j : ℤ) :
    (∀ ε : ZMod 2, Nonempty ((linkComplex n D o ε j).homology i ≃ₗ[ℚ]
      (linkComplex n D' o' (ε + ((D.numCrossings : ZMod 2) + (D'.numCrossings : ZMod 2)))
        j).homology i)) ∧
    Nonempty (linkHomology n D o i j ≃ₗ[ℚ] linkHomology n D' o' i j) :=
  have hchain := TangleB.PD.Presents.eqvGen_isCodeMove L _ _ _ _ hD hD'
  ⟨fun ε => nonempty_homology_linkComplex_linearEquiv_of_eqvGen n o o' hchain ε _ rfl i j,
    nonempty_linkHomology_linearEquiv_of_eqvGen n o o' hchain i j⟩

/-- Value. Every diagram of the unknot, for every `n`: an oriented link diagram `D` of a link
that also has a diagram `D₀` without crossings and with one component has the homology of the
round circle, `A⟨1⟩` in cohomological degree `0`, of dimension one for `i = 0` and `j` among
`1 - n, 3 - n, …, n - 1`, and zero otherwise; and the complex of `D` has this homology in the
parity of the number of crossings of `D` plus one, which is not the number of components. -/
theorem finrank_linkHomology_of_presents_unknot (n : ℕ) {l : ℕ} (L : TangleB 0 l)
    {D D₀ : Diagram.PD} (o : D.Orientation) (o₀ : D₀.Orientation) (hc : D₀.numCrossings = 0)
    (hl : D₀.loops = 1)
    (hD : ∃ T : TangleB 0 l, L.FixedEndIsotopic T ∧
      (TangleB.PD.ofLinkCode D).Presents (linkOrientation D o) T)
    (hD₀ : ∃ T : TangleB 0 l, L.FixedEndIsotopic T ∧
      (TangleB.PD.ofLinkCode D₀).Presents (linkOrientation D₀ o₀) T) (ε : ZMod 2) (i j : ℤ) :
    Module.finrank ℚ ((linkComplex n D o ε j).homology i)
      = (if i = 0 ∧ ε = (D.numCrossings : ZMod 2) + 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n
          then 1 else 0) ∧
    Module.finrank ℚ (linkHomology n D o i j)
      = (if i = 0 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0) := by
  obtain ⟨hpar, ⟨e⟩⟩ := nonempty_linkHomology_linearEquiv_of_presents n L o o₀ hD hD₀ i j
  obtain ⟨f⟩ := hpar ε
  have h2 : ∀ x c : ZMod 2, x + c = 1 ↔ x = c + 1 := by decide
  refine ⟨?_, e.finrank_eq.trans (finrank_linkHomology_of_loops_eq_one D₀ o₀ hc hl n i j)⟩
  rw [f.finrank_eq, (finite_and_finrank_homology_linkComplex_of_loops_eq_one D₀ o₀ hc hl n _ i
    j).2, hc, Nat.cast_zero, add_zero]
  simp only [h2]

/-- Each of the two standard diagrams of the unknot with one crossing is the round circle with a
curl added: its code and the code of the circle differ by a Reidemeister move of type I,
whatever the directions. -/
theorem isCodeMove_unlink_of_numCrossings_eq_one (D : Diagram.PD)
    (hD : D = Diagram.Example.kink ∨ D = Diagram.Example.kinkNeg)
    (o₀ : (Diagram.Example.unlink 1).Orientation) (o : D.Orientation) :
    TangleB.RawPD.IsCodeMove (a := 0) (b := 0)
      ⟨(TangleB.PD.ofLinkCode (Diagram.Example.unlink 1)).toRaw, (linkOrientation _ o₀).toRaw⟩
      ⟨(TangleB.PD.ofLinkCode D).toRaw, (linkOrientation D o).toRaw⟩ := by
  have key : ∀ D : Diagram.PD, ∀ h1 : D.numCrossings = 1,
      (TangleB.PD.ofLinkCode D).toRaw.edge
          (Sum.inl ((Fin.cast h1.symm 0 : Fin D.numCrossings), 0))
        = Sum.inl ((TangleB.PD.ofLinkCode D).toRaw.rot
          ((Fin.cast h1.symm 0 : Fin D.numCrossings), 0)) →
      (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1)).loops = (TangleB.PD.ofLinkCode D).loops +
        (TangleB.PD.ofLinkCode D).toRaw.closedStrands
          [(Fin.cast h1.symm 0 : Fin D.numCrossings)] →
      ∀ o : D.Orientation, TangleB.RawPD.IsCodeMove (a := 0) (b := 0)
        ⟨(TangleB.PD.ofLinkCode (Diagram.Example.unlink 1)).toRaw, (linkOrientation _ o₀).toRaw⟩
        ⟨(TangleB.PD.ofLinkCode D).toRaw, (linkOrientation D o).toRaw⟩ := by
    intro D h1 h₁ h₂ o
    refine Or.inr (Or.inl ⟨((Fin.cast h1.symm 0 : Fin D.numCrossings), (0 : ZMod 4)), h₁,
      Fin.elim0, Fin.elim0, ?_, ?_⟩)
    · refine ⟨h₂, fun x => x.elim0, fun c => ⟨fun _ x => x.elim0, fun _ => ?_⟩, ?_,
        fun x => x.1.elim0⟩
      · refine List.mem_singleton.2 (Fin.ext ?_)
        have hc : (c : ℕ) < D.numCrossings := c.2
        have h0 : ((Fin.cast h1.symm 0 : Fin D.numCrossings) : ℕ) = 0 := rfl
        rw [h0]
        omega
      · rintro (d | p)
        · exact d.1.elim0
        · exact p.elim (fun i => i.elim0) fun i => i.elim0
    · rintro (d | p)
      · exact d.1.elim0
      · exact p.elim (fun i => i.elim0) fun i => i.elim0
  rcases hD with rfl | rfl
  · exact key _ rfl (by decide) (by decide) o
  · exact key _ rfl (by decide) (by decide) o

/-- Value. For every `n` the two standard diagrams of the unknot with one crossing, one of each
sign and with any direction, have the homology of the round circle, as the first Reidemeister
move demands: `A⟨1⟩` in cohomological degree `0`, of dimension one for `i = 0` and `j` among
`1 - n, 3 - n, …, n - 1`, and zero otherwise. -/
theorem finrank_linkHomology_kink (n : ℕ) (o : Diagram.Example.kink.Orientation)
    (o' : Diagram.Example.kinkNeg.Orientation) (i j : ℤ) :
    Module.finrank ℚ (linkHomology n Diagram.Example.kink o i j)
      = (if i = 0 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0) ∧
    Module.finrank ℚ (linkHomology n Diagram.Example.kinkNeg o' i j)
      = (if i = 0 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0) := by
  obtain ⟨e⟩ := nonempty_linkHomology_linearEquiv_of_eqvGen n
    (Diagram.Example.unlinkOrientation 1 fun _ => true) o
    (Relation.EqvGen.rel _ _ (isCodeMove_unlink_of_numCrossings_eq_one _ (Or.inl rfl) _ o)) i j
  obtain ⟨e'⟩ := nonempty_linkHomology_linearEquiv_of_eqvGen n
    (Diagram.Example.unlinkOrientation 1 fun _ => true) o'
    (Relation.EqvGen.rel _ _ (isCodeMove_unlink_of_numCrossings_eq_one _ (Or.inr rfl) _ o')) i j
  exact ⟨e.finrank_eq.symm.trans
      (finrank_linkHomology_of_loops_eq_one (Diagram.Example.unlink 1) _ rfl rfl n i j),
    e'.finrank_eq.symm.trans
      (finrank_linkHomology_of_loops_eq_one (Diagram.Example.unlink 1) _ rfl rfl n i j)⟩

/-- Value. For every `n` the complex of the diagram of the unknot with one crossing has its
homology in the even parity, of dimension one for `i = 0` and `j` among `1 - n, 3 - n, …, n - 1`,
so that `linkHomology` is the homology in the even parity, while the complex of the round circle
has the same homology in the odd parity.  The homology of a diagram lives in one parity, as in
the source, but which parity it is depends on the diagram of the link; the sum over both
parities does not. -/
theorem finrank_homology_linkComplex_kink (n : ℕ) (o : Diagram.Example.kink.Orientation)
    (dir : Fin 1 → Bool) (ε : ZMod 2) (i j : ℤ) :
    Module.finrank ℚ ((linkComplex n Diagram.Example.kink o ε j).homology i)
      = (if i = 0 ∧ ε = 0 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0) ∧
    Module.finrank ℚ ((linkComplex n (Diagram.Example.unlink 1)
        (Diagram.Example.unlinkOrientation 1 dir) ε j).homology i)
      = (if i = 0 ∧ ε = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0) ∧
    Module.finrank ℚ (linkHomology n Diagram.Example.kink o i j)
      = Module.finrank ℚ ((linkComplex n Diagram.Example.kink o 0 j).homology i) := by
  have hε : ∀ ε : ZMod 2, ε + 1 = 1 ↔ ε = 0 := by decide
  have key : ∀ ε : ZMod 2, Module.finrank ℚ ((linkComplex n Diagram.Example.kink o ε j).homology i)
      = if i = 0 ∧ ε = 0 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
    intro ε
    obtain ⟨e⟩ := nonempty_homology_linkComplex_linearEquiv_of_eqvGen n
      (Diagram.Example.unlinkOrientation 1 dir) o
      (Relation.EqvGen.rel _ _ (isCodeMove_unlink_of_numCrossings_eq_one _ (Or.inl rfl) _ o))
      (ε + 1) ε (by revert ε; decide) i j
    rw [← e.finrank_eq, (finite_and_finrank_homology_linkComplex_of_loops_eq_one
      (Diagram.Example.unlink 1) _ rfl rfl n (ε + 1) i j).2]
    simp only [hε]
  refine ⟨key ε, (finite_and_finrank_homology_linkComplex_of_loops_eq_one
    (Diagram.Example.unlink 1) _ rfl rfl n ε i j).2, ?_⟩
  rw [key 0, (finrank_linkHomology_kink n o ⟨fun d => decide (d.2 = 1 ∨ d.2 = 2), by decide,
    by decide, fun l => l.elim0⟩ i j).1]
  simp

/-- Property. For every `n` the homology of every oriented link diagram is finite-dimensional:
every space `Hₙ^{i,j}(D)` is finite-dimensional, all but finitely many of them vanish, and so
their sum `Hₙ(D)` over all bidegrees is a finite-dimensional rational vector space.  The proof
uses that the `n`-th powers of the variables at the marks act on the terms of the complex `C(D)`
by maps homotopic to zero. -/
theorem finite_linkHomology (n : ℕ) (D : Diagram.PD) (o : D.Orientation) :
    (∀ i j : ℤ, Module.Finite ℚ (linkHomology n D o i j)) ∧
      (∃ S : Finset (ℤ × ℤ), ∀ i j : ℤ, (i, j) ∉ S → Subsingleton (linkHomology n D o i j)) ∧
      Module.Finite ℚ (DirectSum (ℤ × ℤ) fun p => linkHomology n D o p.1 p.2) := by
  classical
  have h1 : ∀ i j : ℤ, Module.Finite ℚ (linkHomology n D o i j) := by
    intro i j
    have := finite_homology_linkComplex n D o 0 i j
    have := finite_homology_linkComplex n D o 1 i j
    exact inferInstanceAs (Module.Finite ℚ
      (((linkComplex n D o 0 j).homology i) × ((linkComplex n D o 1 j).homology i)))
  obtain ⟨S, hS⟩ := exists_finset_subsingleton_homology_linkComplex n D o
  have h2 : ∀ i j : ℤ, (i, j) ∉ S → Subsingleton (linkHomology n D o i j) := by
    intro i j hij
    have := hS 0 i j hij
    have := hS 1 i j hij
    exact inferInstanceAs (Subsingleton
      (((linkComplex n D o 0 j).homology i) × ((linkComplex n D o 1 j).homology i)))
  exact ⟨h1, ⟨S, h2⟩, MatrixFactorization.finite_directSum_of_subsingleton
    (fun p : ℤ × ℤ => linkHomology n D o p.1 p.2) S (fun p => h1 p.1 p.2)
    (fun p hp => h2 p.1 p.2 hp)⟩

section nEqualsTwo

/-- The product of two parity components is one of them when the other is trivial. -/
theorem nonempty_prod_linearEquiv_of_subsingleton (A : ZMod 2 → Type) [∀ ε, AddCommGroup (A ε)]
    [∀ ε, Module ℚ (A ε)] (ε₀ : ZMod 2) (h : Subsingleton (A (ε₀ + 1))) :
    Nonempty ((A 0 × A 1) ≃ₗ[ℚ] A ε₀) := by
  have h2 : ∀ ε : ZMod 2, ε = 0 ∨ ε = 1 := by decide
  rcases h2 ε₀ with rfl | rfl
  · have : Subsingleton (A 1) := by simpa using h
    have : Unique (A 1) := uniqueOfSubsingleton 0
    exact ⟨LinearEquiv.prodUnique⟩
  · have e : (1 : ZMod 2) + 1 = 0 := by decide
    have : Subsingleton (A 0) := by rwa [e] at h
    have : Unique (A 0) := uniqueOfSubsingleton 0
    exact ⟨LinearEquiv.uniqueProd⟩

variable (D : Diagram.PD) (o : D.Orientation)

/-- Restriction. The single parity of the source: for `n = 2` the complex of a planar link
diagram has homology in one parity only, the same for all degrees, and the link homology, which
sums the two parities, is the homology in that parity. -/
theorem exists_parity_linkHomology_two (hD : D.IsPlanar) :
    ∃ ε₀ : ZMod 2, (∀ i j : ℤ, Subsingleton ((linkComplex 2 D o (ε₀ + 1) j).homology i)) ∧
      ∀ i j : ℤ, Nonempty (linkHomology 2 D o i j ≃ₗ[ℚ] (linkComplex 2 D o ε₀ j).homology i) := by
  obtain ⟨ε₀, -, h0⟩ := exists_parity_homology_linkComplex D o hD
  exact ⟨ε₀, h0, fun i j => nonempty_prod_linearEquiv_of_subsingleton
    (fun ε => (linkComplex 2 D o ε j).homology i) ε₀ (h0 i j)⟩

/-- Property. For `n = 2` the link homology of a planar diagram is the homology of the Khovanov
bracket of the mirror image with the second degree reversed: with `n₊` and `n₋` the numbers of
crossings that are positive and negative in the convention of Khovanov and Rozansky, the space
in cohomological degree `i` and degree `-j - n₊ + 2 n₋` is the homology of the bracket of the
mirror image in height `i + n₋` and degree `j`. -/
theorem nonempty_linkHomology_two_linearEquiv_bracketHomology (hD : D.IsPlanar) (i j : ℤ) :
    Nonempty (linkHomology 2 D o i
        (-j - ((Finset.univ.filter fun c : Fin D.numCrossings =>
            complex.isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card : ℤ)
          + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings =>
            complex.isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ))
        ≃ₗ[ℚ]
      KhovanovB.bracketHomology ℚ D.mirror
        (i + ((Finset.univ.filter fun c : Fin D.numCrossings =>
            complex.isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ))
        j) := by
  obtain ⟨ε₀, hF, h0⟩ := exists_parity_homology_linkComplex D o hD
  obtain ⟨e⟩ := nonempty_prod_linearEquiv_of_subsingleton
    (fun ε => (linkComplex 2 D o ε
      (-j - ((Finset.univ.filter fun c : Fin D.numCrossings =>
            complex.isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card : ℤ)
          + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings =>
            complex.isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ))
      ).homology i) ε₀ (h0 i _)
  obtain ⟨f⟩ := hF i j
  exact ⟨e.trans f⟩


/-- The orientation `hopfOrientation` of the Hopf link diagram, on the mirror image of the
diagram: the two crossings are then positive in the convention of Khovanov and Rozansky. -/
def hopfMirrorOrientation : Diagram.Example.hopf.mirror.Orientation :=
  ⟨Diagram.Example.hopfOrientation.out, Diagram.Example.hopfOrientation.out_edge,
    Diagram.Example.hopfOrientation.out_opp, Diagram.Example.hopfOrientation.loopDir⟩

/-- Value. The two crossings of the mirror image of the Hopf link diagram are positive in the
convention of Khovanov and Rozansky. -/
theorem card_isPositive_hopf_mirror :
    (Finset.univ.filter fun c : Fin Diagram.Example.hopf.mirror.numCrossings =>
        complex.isPositive (TangleB.PD.ofLinkCode Diagram.Example.hopf.mirror)
          (linkOrientation Diagram.Example.hopf.mirror hopfMirrorOrientation) c = true).card = 2 ∧
      (Finset.univ.filter fun c : Fin Diagram.Example.hopf.mirror.numCrossings =>
        complex.isPositive (TangleB.PD.ofLinkCode Diagram.Example.hopf.mirror)
          (linkOrientation Diagram.Example.hopf.mirror hopfMirrorOrientation) c = false).card
        = 0 := by
  decide

/-- For `n = 2` the homology of the mirror image of the Hopf link diagram in the bidegree
`(i, -j - 2)` is the homology of the Khovanov bracket of the Hopf link diagram in height `i` and
degree `j`. -/
theorem nonempty_linkHomology_two_hopf_mirror_linearEquiv (i j J : ℤ) (hJ : J = -j - 2) :
    Nonempty (linkHomology 2 Diagram.Example.hopf.mirror hopfMirrorOrientation i J ≃ₗ[ℚ]
      KhovanovB.bracketHomology ℚ Diagram.Example.hopf i j) := by
  have hD : Diagram.Example.hopf.mirror.IsPlanar := by decide
  obtain ⟨hp, hn⟩ := card_isPositive_hopf_mirror
  obtain ⟨e⟩ := nonempty_linkHomology_two_linearEquiv_bracketHomology
    Diagram.Example.hopf.mirror hopfMirrorOrientation hD i j
  rw [hp, hn, Diagram.PD.mirror_mirror] at e
  have h1 : -j - ((2 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ) = J := by rw [hJ]; norm_num
  have h2 : i + ((0 : ℕ) : ℤ) = i := by simp
  rw [h1, h2] at e
  exact ⟨e⟩

/-- Value. For `n = 2` the homology of the mirror image of the Hopf link diagram, with two
crossings positive in the convention of Khovanov and Rozansky, has dimension one in the
bidegrees `(0, 0)`, `(0, -2)`, `(2, -4)` and `(2, -6)`.  So there are classes outside the
cohomological degree `0`, and the values are those of the Khovanov homology
`1 + q² + t²q⁴ + t²q⁶` of the Hopf link diagram with positive crossings, with the second degree
reversed. -/
theorem linkHomology_two_hopf_mirror :
    Nonempty (linkHomology 2 Diagram.Example.hopf.mirror hopfMirrorOrientation 0 0 ≃ₗ[ℚ] ℚ) ∧
      Nonempty (linkHomology 2 Diagram.Example.hopf.mirror hopfMirrorOrientation 0 (-2)
        ≃ₗ[ℚ] ℚ) ∧
      Nonempty (linkHomology 2 Diagram.Example.hopf.mirror hopfMirrorOrientation 2 (-4)
        ≃ₗ[ℚ] ℚ) ∧
      Nonempty (linkHomology 2 Diagram.Example.hopf.mirror hopfMirrorOrientation 2 (-6)
        ≃ₗ[ℚ] ℚ) := by
  obtain ⟨e1⟩ := nonempty_linkHomology_two_hopf_mirror_linearEquiv 0 (-2) 0 (by norm_num)
  obtain ⟨e2⟩ := nonempty_linkHomology_two_hopf_mirror_linearEquiv 0 0 (-2) (by norm_num)
  obtain ⟨e3⟩ := nonempty_linkHomology_two_hopf_mirror_linearEquiv 2 2 (-4) (by norm_num)
  obtain ⟨e4⟩ := nonempty_linkHomology_two_hopf_mirror_linearEquiv 2 4 (-6) (by norm_num)
  obtain ⟨f1⟩ := KhovanovB.HomologySanity.bracketHomology_hopf_0_neg2 ℚ
  obtain ⟨f2⟩ := KhovanovB.HomologySanity.bracketHomology_hopf_0_0 ℚ
  obtain ⟨f3⟩ := KhovanovB.HomologySanity.bracketHomology_hopf_2_2 ℚ
  obtain ⟨f4⟩ := KhovanovB.HomologySanity.bracketHomology_hopf_2_4 ℚ
  exact ⟨⟨e1.trans f1⟩, ⟨e2.trans f2⟩, ⟨e3.trans f3⟩, ⟨e4.trans f4⟩⟩

/-- Value. For `n = 2` the homology of the mirror image of the Hopf link diagram vanishes in
the bidegrees `(0, -4)`, `(1, -2)`, `(1, -4)` and `(2, -2)`, where the Khovanov bracket of the
Hopf link diagram has chains and no homology. -/
theorem subsingleton_linkHomology_two_hopf_mirror :
    Subsingleton (linkHomology 2 Diagram.Example.hopf.mirror hopfMirrorOrientation 0 (-4)) ∧
      Subsingleton (linkHomology 2 Diagram.Example.hopf.mirror hopfMirrorOrientation 1 (-2)) ∧
      Subsingleton (linkHomology 2 Diagram.Example.hopf.mirror hopfMirrorOrientation 1 (-4)) ∧
      Subsingleton (linkHomology 2 Diagram.Example.hopf.mirror hopfMirrorOrientation 2 (-2)) := by
  obtain ⟨e5⟩ := nonempty_linkHomology_two_hopf_mirror_linearEquiv 0 2 (-4) (by norm_num)
  obtain ⟨e6⟩ := nonempty_linkHomology_two_hopf_mirror_linearEquiv 1 0 (-2) (by norm_num)
  obtain ⟨e7⟩ := nonempty_linkHomology_two_hopf_mirror_linearEquiv 1 2 (-4) (by norm_num)
  obtain ⟨e8⟩ := nonempty_linkHomology_two_hopf_mirror_linearEquiv 2 0 (-2) (by norm_num)
  exact ⟨(e5.toEquiv.subsingleton_congr).2 (KhovanovB.HomologySanity.bracketHomology_hopf_0_2 ℚ),
    (e6.toEquiv.subsingleton_congr).2 (KhovanovB.HomologySanity.bracketHomology_hopf_1_0 ℚ),
    (e7.toEquiv.subsingleton_congr).2 (KhovanovB.HomologySanity.bracketHomology_hopf_1_2 ℚ),
    (e8.toEquiv.subsingleton_congr).2 (KhovanovB.HomologySanity.bracketHomology_hopf_2_0 ℚ)⟩

end nEqualsTwo

/-- Restriction. The single parity of the source, for every `n`: the complex of the closure
diagram of a braid word on `m` strands has homology only in the parity of `m`, the number of
circles of the oriented resolution of the diagram, and the link homology, which sums the two
parities, is the homology in that parity. -/
theorem parity_linkHomology_closureDiagram (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    (∀ i j : ℤ, Subsingleton ((linkComplex n (Braid.closureDiagram w)
        (Braid.closureOrientation w) ((m : ZMod 2) + 1) j).homology i)) ∧
      ∀ i j : ℤ, Nonempty (linkHomology n (Braid.closureDiagram w) (Braid.closureOrientation w) i j
        ≃ₗ[ℚ] (linkComplex n (Braid.closureDiagram w) (Braid.closureOrientation w)
          (m : ZMod 2) j).homology i) := by
  have h0 : ∀ i j : ℤ, Subsingleton ((linkComplex n (Braid.closureDiagram w)
      (Braid.closureOrientation w) ((m : ZMod 2) + 1) j).homology i) := fun i j =>
    Rasmussen.subsingleton_homology_linkComplex_closureDiagram n w _ (by
      generalize (m : ZMod 2) = c
      revert c
      decide) i j
  exact ⟨h0, fun i j => nonempty_prod_linearEquiv_of_subsingleton
    (fun ε => (linkComplex n (Braid.closureDiagram w) (Braid.closureOrientation w) ε j).homology i)
    (m : ZMod 2) (h0 i j)⟩

/-- Restriction. The single parity of the source for every diagram of the closure of a braid
and every `n`: if the oriented link diagram `D` and the closure diagram of a braid word `w` on
`m` strands are diagrams of one link, the complex of `D` has homology in one parity only, that
of `m` plus the numbers of crossings of the two diagrams, and the link homology of `D` is the
homology in that parity. -/
theorem parity_linkHomology_of_presents_closureDiagram (n : ℕ) {l : ℕ} (L : TangleB 0 l)
    {D : Diagram.PD} (o : D.Orientation) {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (hD : ∃ T : TangleB 0 l, L.FixedEndIsotopic T ∧
      (TangleB.PD.ofLinkCode D).Presents (linkOrientation D o) T)
    (hw : ∃ T : TangleB 0 l, L.FixedEndIsotopic T ∧
      (TangleB.PD.ofLinkCode (Braid.closureDiagram w)).Presents
        (linkOrientation (Braid.closureDiagram w) (Braid.closureOrientation w)) T) :
    (∀ i j : ℤ, Subsingleton ((linkComplex n D o ((m : ZMod 2) + ((D.numCrossings : ZMod 2) +
        ((Braid.closureDiagram w).numCrossings : ZMod 2)) + 1) j).homology i)) ∧
      ∀ i j : ℤ, Nonempty (linkHomology n D o i j ≃ₗ[ℚ]
        (linkComplex n D o ((m : ZMod 2) + ((D.numCrossings : ZMod 2) +
          ((Braid.closureDiagram w).numCrossings : ZMod 2))) j).homology i) := by
  have h2 : ∀ a b : ZMod 2, a + b + 1 + b = a + 1 := by decide
  have h0 : ∀ i j : ℤ, Subsingleton ((linkComplex n D o ((m : ZMod 2) +
      ((D.numCrossings : ZMod 2) + ((Braid.closureDiagram w).numCrossings : ZMod 2)) + 1)
        j).homology i) := by
    intro i j
    obtain ⟨f⟩ := (nonempty_linkHomology_linearEquiv_of_presents n L o
      (Braid.closureOrientation w) hD hw i j).1 ((m : ZMod 2) + ((D.numCrossings : ZMod 2) +
        ((Braid.closureDiagram w).numCrossings : ZMod 2)) + 1)
    rw [h2] at f
    exact (f.toEquiv.subsingleton_congr).2 ((parity_linkHomology_closureDiagram n w).1 i j)
  exact ⟨h0, fun i j => nonempty_prod_linearEquiv_of_subsingleton
    (fun ε => (linkComplex n D o ε j).homology i) _ (h0 i j)⟩

section slTwoValues

open Diagram Diagram.Example KhovanovB.HomologySanity

/-- Property. For `n = 2` the homology of a planar oriented link diagram in the bidegree `(i, j)`
is the rational Khovanov homology, in the bidegree `(i, -j)`, of the mirror image of the diagram
with the same directions of the strands. -/
theorem nonempty_linkHomology_two_linearEquiv_homology_mirror (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) (i j : ℤ) :
    Nonempty (linkHomology 2 D o i j ≃ₗ[ℚ]
      KhovanovB.homology ℚ D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ i (-j)) :=
  nonempty_linkHomology_linearEquiv_homology_mirror D o hD i j

/-- The mirror image of the standard diagram of the Hopf link is the same diagram with the four
darts of the crossings counted from other darts. -/
theorem hopf_iso_mirror : hopf.Iso hopf.mirror :=
  ⟨rfl, Equiv.refl _, ![1, 3], by decide, by decide⟩

/-- The homology of the Khovanov bracket of the Hopf link diagram over the rational numbers is
one-dimensional in the bidegrees `(0, -2)`, `(0, 0)`, `(2, 2)` and `(2, 4)`, and zero in all
the others. -/
theorem finrank_bracketHomology_hopf (a b : ℤ) :
    Module.finrank ℚ (KhovanovB.bracketHomology ℚ hopf a b)
      = if (a = 0 ∧ (b = -2 ∨ b = 0)) ∨ (a = 2 ∧ (b = 2 ∨ b = 4)) then 1 else 0 := by
  have one : ∀ {a b : ℤ}, Nonempty (KhovanovB.bracketHomology ℚ hopf a b ≃ₗ[ℚ] ℚ) →
      Module.finrank ℚ (KhovanovB.bracketHomology ℚ hopf a b) = 1 := by
    rintro a b ⟨e⟩
    exact e.finrank_eq.trans (Module.finrank_self ℚ)
  have zero : ∀ {a b : ℤ}, Subsingleton (KhovanovB.bracketHomology ℚ hopf a b) →
      Module.finrank ℚ (KhovanovB.bracketHomology ℚ hopf a b) = 0 := by
    intro a b h
    exact Module.finrank_zero_of_subsingleton
  by_cases h : ∃ x : KhovanovB.EnhancedState hopf, x.height = a ∧ x.qDegree = b
  · obtain ⟨x, rfl, rfl⟩ := h
    have hmem := degree_mem degrees_hopf x
    simp only [Multiset.mem_add, Multiset.mem_replicate, Prod.mk.injEq] at hmem
    rcases hmem with ((((((⟨-, h1, h2⟩ | ⟨-, h1, h2⟩) | ⟨-, h1, h2⟩) | ⟨-, h1, h2⟩) |
      ⟨-, h1, h2⟩) | ⟨-, h1, h2⟩) | ⟨-, h1, h2⟩) | ⟨-, h1, h2⟩ <;> rw [h1, h2]
    · exact (one (bracketHomology_hopf_0_neg2 ℚ)).trans (by norm_num)
    · exact (one (bracketHomology_hopf_0_0 ℚ)).trans (by norm_num)
    · exact (zero (bracketHomology_hopf_0_2 ℚ)).trans (by norm_num)
    · exact (zero (bracketHomology_hopf_1_0 ℚ)).trans (by norm_num)
    · exact (zero (bracketHomology_hopf_1_2 ℚ)).trans (by norm_num)
    · exact (zero (bracketHomology_hopf_2_0 ℚ)).trans (by norm_num)
    · exact (one (bracketHomology_hopf_2_2 ℚ)).trans (by norm_num)
    · exact (one (bracketHomology_hopf_2_4 ℚ)).trans (by norm_num)
  · have hsub := subsingleton_bracketHomology ℚ hopf a b fun x hx => h ⟨x, hx⟩
    rw [zero hsub, if_neg]
    rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact h (by decide)
    · exact h (by decide)
    · exact h (by decide)
    · exact h (by decide)

/-- In the mirror image of the Hopf link diagram, with the directions of `hopfOrientation`, both
crossings are negative; with those of `hopfOrientationNeg` both are positive. -/
theorem card_sign_hopf_mirror :
    (Finset.univ.filter fun c : Fin hopf.mirror.numCrossings => hopf.mirror.sign
        ⟨hopfOrientation.out, hopfOrientation.out_edge, hopfOrientation.out_opp,
          hopfOrientation.loopDir⟩ c = 1).card = 0 ∧
      (Finset.univ.filter fun c : Fin hopf.mirror.numCrossings => hopf.mirror.sign
        ⟨hopfOrientation.out, hopfOrientation.out_edge, hopfOrientation.out_opp,
          hopfOrientation.loopDir⟩ c = -1).card = 2 ∧
      (Finset.univ.filter fun c : Fin hopf.mirror.numCrossings => hopf.mirror.sign
        ⟨hopfOrientationNeg.out, hopfOrientationNeg.out_edge, hopfOrientationNeg.out_opp,
          hopfOrientationNeg.loopDir⟩ c = 1).card = 2 ∧
      (Finset.univ.filter fun c : Fin hopf.mirror.numCrossings => hopf.mirror.sign
        ⟨hopfOrientationNeg.out, hopfOrientationNeg.out_edge, hopfOrientationNeg.out_opp,
          hopfOrientationNeg.loopDir⟩ c = -1).card = 0 := by
  decide

/-- Value. For `n = 2` the homology of the standard diagram of the Hopf link, directed so that
both crossings are positive in the usual convention, is one-dimensional in the bidegrees
`(0, 0)`, `(0, 2)`, `(-2, 4)` and `(-2, 6)`, and zero in all the others: there are classes
outside the cohomological degree `0`, in negative degrees. -/
theorem finrank_linkHomology_two_hopf (i j : ℤ) :
    Module.finrank ℚ (linkHomology 2 hopf hopfOrientation i j)
      = if (i = 0 ∧ (j = 0 ∨ j = 2)) ∨ (i = -2 ∧ (j = 4 ∨ j = 6)) then 1 else 0 := by
  obtain ⟨hp, hn, -, -⟩ := card_sign_hopf_mirror
  obtain ⟨e1⟩ := nonempty_linkHomology_linearEquiv_homology_mirror hopf hopfOrientation
    hopf_isPlanar i j
  have e2 := homologyEquiv ℚ hopf.mirror ⟨hopfOrientation.out, hopfOrientation.out_edge,
    hopfOrientation.out_opp, hopfOrientation.loopDir⟩ i (-j) (i + 2) (4 - j)
    (by rw [hn]; simp) (by rw [hn, hp]; simp; ring)
  obtain ⟨e3⟩ := bracketHomology_iso ℚ hopf hopf.mirror hopf_iso_mirror hopf_isPlanar (i + 2)
    (4 - j)
  rw [(e1.trans (e2.trans e3)).finrank_eq, finrank_bracketHomology_hopf]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩

/-- The marking of a diagram with two marks on every arc between two crossings, and no mark
elsewhere. -/
def doubleMarking {a b : ℕ} (D : TangleB.PD a b) : Marking D where
  marks d := 2 * (Marking.minimal D).marks d
  marks_edge d := congrArg (2 * ·) ((Marking.minimal D).marks_edge d)
  marks_pos x y h := Nat.mul_pos two_pos ((Marking.minimal D).marks_pos x y h)
  loopMarks _ := 0

/-- Example. The marks on a diagram with crossings: the Hopf link diagram with two marks on each
of its four arcs, a marking other than the one with one mark on every arc.  For `n = 2` its
homology has the dimension of `linkHomology` in every bidegree; it has a class in the bidegree
`(-2, 4)` and none in the bidegree `(-1, 4)`. -/
theorem finrank_markedLinkHomology_two_hopf_doubleMarking :
    doubleMarking (TangleB.PD.ofLinkCode hopf) ≠ Marking.minimal (TangleB.PD.ofLinkCode hopf) ∧
    (∀ i j : ℤ, Module.finrank ℚ (markedLinkHomology 2 hopf hopfOrientation
        (doubleMarking (TangleB.PD.ofLinkCode hopf)) i j)
      = Module.finrank ℚ (linkHomology 2 hopf hopfOrientation i j)) ∧
    Module.finrank ℚ (markedLinkHomology 2 hopf hopfOrientation
        (doubleMarking (TangleB.PD.ofLinkCode hopf)) (-2) 4) = 1 ∧
    Module.finrank ℚ (markedLinkHomology 2 hopf hopfOrientation
        (doubleMarking (TangleB.PD.ofLinkCode hopf)) (-1) 4) = 0 := by
  have h2 : (doubleMarking (TangleB.PD.ofLinkCode hopf)).marks
      (Sum.inl ((0 : Fin 2), (0 : ZMod 4))) = 2 := by decide
  have h1 : (Marking.minimal (TangleB.PD.ofLinkCode hopf)).marks
      (Sum.inl ((0 : Fin 2), (0 : ZMod 4))) = 1 := by decide
  have key : ∀ i j : ℤ, Module.finrank ℚ (markedLinkHomology 2 hopf hopfOrientation
        (doubleMarking (TangleB.PD.ofLinkCode hopf)) i j)
      = Module.finrank ℚ (linkHomology 2 hopf hopfOrientation i j) := fun i j =>
    (nonempty_markedLinkHomology_linearEquiv_linkHomology 2 hopf hopfOrientation _ i j).2.elim
      fun e => e.finrank_eq
  refine ⟨fun h => ?_, key, ?_, ?_⟩
  · rw [h, h1] at h2
    exact absurd h2 (by decide)
  · exact ((key _ _).trans (finrank_linkHomology_two_hopf (-2) 4)).trans
      (if_pos (Or.inr ⟨rfl, Or.inl rfl⟩))
  · refine ((key _ _).trans (finrank_linkHomology_two_hopf (-1) 4)).trans (if_neg ?_)
    rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by norm_num)

/-- Value. With one component reversed both crossings of the Hopf link diagram are negative in
the usual convention, and for `n = 2` the homology is one-dimensional in the bidegrees
`(0, 0)`, `(0, -2)`, `(2, -4)` and `(2, -6)`, and zero in all the others: the homology depends
on the orientation, and its classes outside the degree `0` are now in positive degrees. -/
theorem finrank_linkHomology_two_hopf_neg (i j : ℤ) :
    Module.finrank ℚ (linkHomology 2 hopf hopfOrientationNeg i j)
      = if (i = 0 ∧ (j = 0 ∨ j = -2)) ∨ (i = 2 ∧ (j = -4 ∨ j = -6)) then 1 else 0 := by
  obtain ⟨-, -, hp, hn⟩ := card_sign_hopf_mirror
  obtain ⟨e1⟩ := nonempty_linkHomology_linearEquiv_homology_mirror hopf hopfOrientationNeg
    hopf_isPlanar i j
  have e2 := homologyEquiv ℚ hopf.mirror ⟨hopfOrientationNeg.out, hopfOrientationNeg.out_edge,
    hopfOrientationNeg.out_opp, hopfOrientationNeg.loopDir⟩ i (-j) i (-j - 2)
    (by rw [hn]; simp) (by rw [hn, hp]; simp)
  obtain ⟨e3⟩ := bracketHomology_iso ℚ hopf hopf.mirror hopf_iso_mirror hopf_isPlanar i
    (-j - 2)
  rw [(e1.trans (e2.trans e3)).finrank_eq, finrank_bracketHomology_hopf]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- The mirror image of the diagram of the unknot with one positive crossing is the diagram with
one negative crossing. -/
theorem kinkNeg_iso_kink_mirror : kinkNeg.Iso kink.mirror :=
  ⟨rfl, Equiv.refl _, ![0], by decide, by decide⟩

/-- The homology of the Khovanov bracket of the diagram of the unknot with one negative crossing
over the rational numbers is one-dimensional in the bidegrees `(1, 1)` and `(1, 3)`, and zero in
all the others. -/
theorem finrank_bracketHomology_kinkNeg (a b : ℤ) :
    Module.finrank ℚ (KhovanovB.bracketHomology ℚ kinkNeg a b)
      = if a = 1 ∧ (b = 1 ∨ b = 3) then 1 else 0 := by
  have one : ∀ {a b : ℤ}, Nonempty (KhovanovB.bracketHomology ℚ kinkNeg a b ≃ₗ[ℚ] ℚ) →
      Module.finrank ℚ (KhovanovB.bracketHomology ℚ kinkNeg a b) = 1 := by
    rintro a b ⟨e⟩
    exact e.finrank_eq.trans (Module.finrank_self ℚ)
  have zero : ∀ {a b : ℤ}, Subsingleton (KhovanovB.bracketHomology ℚ kinkNeg a b) →
      Module.finrank ℚ (KhovanovB.bracketHomology ℚ kinkNeg a b) = 0 := by
    intro a b h
    exact Module.finrank_zero_of_subsingleton
  by_cases h : ∃ x : KhovanovB.EnhancedState kinkNeg, x.height = a ∧ x.qDegree = b
  · obtain ⟨x, rfl, rfl⟩ := h
    have hmem := degree_mem degrees_kinkNeg x
    simp only [Multiset.mem_add, Multiset.mem_replicate, Prod.mk.injEq] at hmem
    rcases hmem with (((⟨-, h1, h2⟩ | ⟨-, h1, h2⟩) | ⟨-, h1, h2⟩) | ⟨-, h1, h2⟩) |
      ⟨-, h1, h2⟩ <;> rw [h1, h2]
    · exact (zero (bracketHomology_kinkNeg_0_neg1 ℚ)).trans (by norm_num)
    · exact (zero (bracketHomology_kinkNeg_0_1 ℚ)).trans (by norm_num)
    · exact (zero (bracketHomology_kinkNeg_1_neg1 ℚ)).trans (by norm_num)
    · exact (one (bracketHomology_kinkNeg_1_1 ℚ)).trans (by norm_num)
    · exact (one (bracketHomology_kinkNeg_1_3 ℚ)).trans (by norm_num)
  · have hsub := subsingleton_bracketHomology ℚ kinkNeg a b fun x hx => h ⟨x, hx⟩
    rw [zero hsub, if_neg]
    rintro ⟨rfl, rfl | rfl⟩
    · exact h (by decide)
    · exact h (by decide)

/-- Value. For `n = 2` the diagram of the unknot with one crossing has the homology of the round
circle, as the first Reidemeister move demands: one-dimensional in the bidegrees `(0, -1)` and
`(0, 1)`, and zero in all the others.  Here the factorization of the wide edge is not
contractible, and the differential of the complex cancels a part of the homology of the oriented
resolution. -/
theorem finrank_linkHomology_two_kink (i j : ℤ) :
    Module.finrank ℚ (linkHomology 2 kink kinkOrientation i j)
      = if i = 0 ∧ (j = -1 ∨ j = 1) then 1 else 0 := by
  have hs : (Finset.univ.filter fun c : Fin kink.mirror.numCrossings => kink.mirror.sign
        ⟨kinkOrientation.out, kinkOrientation.out_edge, kinkOrientation.out_opp,
          kinkOrientation.loopDir⟩ c = 1).card = 0 ∧
      (Finset.univ.filter fun c : Fin kink.mirror.numCrossings => kink.mirror.sign
        ⟨kinkOrientation.out, kinkOrientation.out_edge, kinkOrientation.out_opp,
          kinkOrientation.loopDir⟩ c = -1).card = 1 := by
    decide
  obtain ⟨hp, hn⟩ := hs
  obtain ⟨e1⟩ := nonempty_linkHomology_linearEquiv_homology_mirror kink kinkOrientation
    kink_isPlanar i j
  have e2 := homologyEquiv ℚ kink.mirror ⟨kinkOrientation.out, kinkOrientation.out_edge,
    kinkOrientation.out_opp, kinkOrientation.loopDir⟩ i (-j) (i + 1) (2 - j)
    (by rw [hn]; simp) (by rw [hn, hp]; simp; ring)
  obtain ⟨e3⟩ := bracketHomology_iso ℚ kinkNeg kink.mirror kinkNeg_iso_kink_mirror
    kinkNeg_isPlanar (i + 1) (2 - j)
  rw [(e1.trans (e2.trans e3)).finrank_eq, finrank_bracketHomology_kinkNeg]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

end slTwoValues

section nEqualsOne

variable (D : Diagram.PD) (o : D.Orientation)

/-- Value. The source's value for `n = 1`: the homology of every link is `ℚ`, in the bidegree
`(0, 0)`.  For every oriented link diagram `D`, with any number of crossings and of components,
the space `H₁^{i,j}(D)` has dimension `1` when the cohomological degree `i` and the degree `j` of
the internal grading are both `0`, and dimension `0` in every other bidegree; it is
finite-dimensional by `finite_linkHomology`.  The factorization of every resolution with a wide
edge has no cohomology, since the polynomial `u₂` of a wide edge is a non-zero constant for
`n = 1`, and the oriented resolution, a union of circles, has the cohomology `ℚ` in degree `0`
and sits in cohomological degree `0`. -/
theorem finrank_linkHomology_one (i j : ℤ) :
    Module.finrank ℚ (linkHomology 1 D o i j) = if i = 0 ∧ j = 0 then 1 else 0 := by
  obtain ⟨ε₀, h⟩ := exists_finrank_homology_linkComplex_one D o
  have h0 := finite_homology_linkComplex 1 D o 0 i j
  have h1 := finite_homology_linkComplex 1 D o 1 i j
  show Module.finrank ℚ (((linkComplex 1 D o 0 j).homology i) ×
    ((linkComplex 1 D o 1 j).homology i)) = _
  rw [Module.finrank_prod, h, h]
  have hε : ε₀ = 0 ∨ ε₀ = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) ε₀
  rcases hε with rfl | rfl <;> by_cases hij : i = 0 ∧ j = 0 <;> simp [hij]

/-- Restriction. The single parity of the source, for `n = 1` and every oriented link diagram:
the complex has homology in one parity only, the same for all degrees, and the link homology,
which sums the two parities, is the homology in that parity. -/
theorem exists_parity_linkHomology_one :
    ∃ ε₀ : ZMod 2, (∀ i j : ℤ, Subsingleton ((linkComplex 1 D o (ε₀ + 1) j).homology i)) ∧
      ∀ i j : ℤ, Nonempty (linkHomology 1 D o i j ≃ₗ[ℚ] (linkComplex 1 D o ε₀ j).homology i) := by
  obtain ⟨ε₀, h⟩ := exists_finrank_homology_linkComplex_one D o
  have hsub : ∀ i j : ℤ, Subsingleton ((linkComplex 1 D o (ε₀ + 1) j).homology i) := by
    intro i j
    have := finite_homology_linkComplex 1 D o (ε₀ + 1) i j
    have h0 := h (ε₀ + 1) i j
    rw [if_neg fun hh => (by decide : ∀ x : ZMod 2, x + 1 ≠ x) ε₀ hh.1] at h0
    exact Module.finrank_zero_iff.1 h0
  exact ⟨ε₀, hsub, fun i j => nonempty_prod_linearEquiv_of_subsingleton
    (fun ε => (linkComplex 1 D o ε j).homology i) ε₀ (hsub i j)⟩

end nEqualsOne

section eulerCharacteristic

open LaurentPolynomial

/-- Value. The Euler characteristic of the source for `n = 2`.  The source says that the Euler
characteristic `∑ (-1)^i q^j dim Hₙ^{i,j}` of the homology is the polynomial `Pₙ` of the link,
and for `n = 2` this polynomial is the Jones polynomial.  For every oriented link diagram `D`
only finitely many of the spaces `H₂^{i,j}(D)` are not zero, and the alternating sum of their
dimensions, a Laurent polynomial in the variable `q` of the degree `j`, is the unnormalised Jones
polynomial of `D`: the Kauffman bracket in `q`, with the value `q + q⁻¹` on the unknot, scaled by
the numbers of positive and negative crossings, the right-handed crossings being the positive
ones.  So the cohomological degree `i` and the degree `j` of `linkHomology` are those of the
source's Euler characteristic. -/
theorem gradedEulerChar_linkHomology_two (D : Diagram.PD) (o : D.Orientation) :
    (Function.support fun p : ℤ × ℤ => Module.finrank ℚ (linkHomology 2 D o p.1 p.2)).Finite ∧
      Module.gradedEulerChar ℚ (fun i j : ℤ => linkHomology 2 D o i j) =
        LinkPoly.unnormalizedJones D o := by
  obtain ⟨-, ⟨S, hS⟩, -⟩ := finite_linkHomology 2 D o
  refine ⟨S.finite_toSet.subset fun p hp => ?_,
    gradedEulerChar_linkHomology_eq_unnormalizedJones D o⟩
  by_contra hne
  have := hS p.1 p.2 hne
  exact hp Module.finrank_zero_of_subsingleton

/-- Value. The Euler characteristic for `n = 1`: for every oriented link diagram it is `1`, the
value of the source's polynomial `P₁` on every link. -/
theorem gradedEulerChar_linkHomology_one (D : Diagram.PD) (o : D.Orientation) :
    Module.gradedEulerChar ℚ (fun i j : ℤ => linkHomology 1 D o i j) = 1 := by
  rw [Module.gradedEulerChar_eq_sum_T (fun i j : ℤ => linkHomology 1 D o i j) {0} fun i j => by
    rw [finrank_linkHomology_one D o i j]
    simp only [Finset.mem_singleton]]
  rw [Finset.sum_singleton]
  rfl

/-- Value. The Euler characteristic of every diagram of the unknot, for every `n`: an oriented
link diagram `D` of a link that also has a diagram `D₀` without crossings and with one component
has the Euler characteristic `q^{1-n} + q^{3-n} + ⋯ + q^{n-1}`, the value `[n]` of the source's
polynomial `Pₙ` on the unknot. -/
theorem gradedEulerChar_linkHomology_of_presents_unknot (n : ℕ) {l : ℕ} (L : TangleB 0 l)
    {D D₀ : Diagram.PD} (o : D.Orientation) (o₀ : D₀.Orientation) (hc : D₀.numCrossings = 0)
    (hl : D₀.loops = 1)
    (hD : ∃ T : TangleB 0 l, L.FixedEndIsotopic T ∧
      (TangleB.PD.ofLinkCode D).Presents (linkOrientation D o) T)
    (hD₀ : ∃ T : TangleB 0 l, L.FixedEndIsotopic T ∧
      (TangleB.PD.ofLinkCode D₀).Presents (linkOrientation D₀ o₀) T) :
    Module.gradedEulerChar ℚ (fun i j : ℤ => linkHomology n D o i j) =
      ∑ a ∈ Finset.range n, (T (2 * (a : ℤ) + 1 - n) : ℤ[T;T⁻¹]) := by
  have hinj : Function.Injective fun a : ℕ => 2 * (a : ℤ) + 1 - n := fun a b hab => by
    simp only at hab
    omega
  rw [Module.gradedEulerChar_eq_sum_T (fun i j : ℤ => linkHomology n D o i j)
    ((Finset.range n).map ⟨_, hinj⟩) fun i j => by
      rw [(finrank_linkHomology_of_presents_unknot n L o o₀ hc hl hD hD₀ 0 i j).2]
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      refine if_congr (and_congr Iff.rfl ⟨?_, ?_⟩) rfl rfl
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩]
  rw [Finset.sum_map]
  rfl

/-- Property. The Euler characteristic of the homology of a closed braid, for every `n`. For every
braid word `w` on `m` strands, with `c` letters, and every degree `j` of the internal grading,
the spaces `Hₙ^{i,j}` of the closure diagram of `w`, oriented along the braid, vanish outside the
cohomological degrees `-(c + m) ≤ i ≤ c (m + 1)`, and so do the groups of the triply graded
homology of `w` collapsed to the bigrading of `sl(n)` homology, which are finite-dimensional;
and the alternating sums over these `i` of the dimensions of the two agree.  The two are the
limit and the second page of Rasmussen's spectral sequence, whose pages are finite-dimensional in
each degree `j`, and a differential of a page does not change the alternating sum. -/
theorem eulerCharacteristic_linkHomology_closureDiagram (n : ℕ) {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (j : ℤ) :
    (∀ i : ℤ, i ∉ Finset.Icc (-((w.length + m : ℕ) : ℤ)) ((w.length * (m + 1) : ℕ) : ℤ) →
      Subsingleton (linkHomology n (Braid.closureDiagram w) (Braid.closureOrientation w) i j) ∧
        Subsingleton (Rasmussen.collapsedHHH n w i j)) ∧
      (∀ i : ℤ, Module.Finite ℚ (Rasmussen.collapsedHHH n w i j)) ∧
      ∑ i ∈ Finset.Icc (-((w.length + m : ℕ) : ℤ)) ((w.length * (m + 1) : ℕ) : ℤ),
          (i.negOnePow : ℤ) * (Module.finrank ℚ (linkHomology n (Braid.closureDiagram w)
            (Braid.closureOrientation w) i j) : ℤ) =
        ∑ i ∈ Finset.Icc (-((w.length + m : ℕ) : ℤ)) ((w.length * (m + 1) : ℕ) : ℤ),
          (i.negOnePow : ℤ) * (Module.finrank ℚ (Rasmussen.collapsedHHH n w i j) : ℤ) :=
  ⟨fun i hi => ⟨Rasmussen.subsingleton_linkHomology_closureDiagram n w i j hi,
      (Rasmussen.finite_collapsedHHH n w i j).2 hi⟩,
    fun i => (Rasmussen.finite_collapsedHHH n w i j).1,
    Rasmussen.sum_negOnePow_finrank_linkHomology_closureDiagram n w j⟩

/-- Value. The source's property `Pₙ(L) = ∑ (-1)^i q^j dim Hₙ^{i,j}(L)`, on a knot with three
crossings and for every `n`: the closure diagram of the cube `σ³` of the generator on two
strands, a diagram of the trefoil.  In every degree `j` the alternating sum over the
cohomological degrees `i` of the dimensions of `Hₙ^{i,j}` is the coefficient of `q^j` in
`[n] q^(2n-2) + [n] q^(2n+2) - [n] q^(4n)` with `[n] = q^(1-n) + q^(3-n) + ⋯ + q^(n-1)`: the
three terms have their monomials in the degrees `n - 1, …, 3 n - 3`, `n + 3, …, 3 n + 1` and
`3 n + 1, …, 5 n - 1`, in steps of two.  This is the polynomial `Pₙ` of this trefoil: the value
that the relation `qⁿ Pₙ(σ⁻¹) - q⁻ⁿ Pₙ(σ) = (q - q⁻¹) Pₙ(1)` of the source, whose positive
crossing is the inverse of the generator, and `Pₙ(unknot) = [n]` give for the closure of `σ³`.
The sum is finite by the previous test, and the spaces are finite-dimensional by
`finite_linkHomology`. -/
theorem eulerCharacteristic_linkHomology_trefoil (n : ℕ) (j : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank ℚ (linkHomology n
        (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
        (Braid.closureOrientation (n := 2) [(0, true), (0, true), (0, true)]) i j) : ℤ) =
      if Odd (j + n) then
        (if (n : ℤ) - 1 ≤ j ∧ j ≤ 3 * (n : ℤ) - 3 then 1 else 0) +
        (if (n : ℤ) + 3 ≤ j ∧ j ≤ 3 * (n : ℤ) + 1 then 1 else 0) -
        (if 3 * (n : ℤ) + 1 ≤ j ∧ j ≤ 5 * (n : ℤ) - 1 then 1 else 0)
      else 0 := by
  rw [Rasmussen.finsum_negOnePow_finrank_linkHomology_closureDiagram,
    Rasmussen.finsum_negOnePow_finrank_collapsedHHH_cube]
  by_cases hpar : Odd (j + n)
  · simp only [hpar, if_true]
    rw [Int.odd_iff] at hpar
    split_ifs <;> omega
  · simp only [hpar, if_false]

/-- Value. For `n = 3` the graded Euler characteristic of the homology of the same diagram of
the trefoil is `q² + q⁴ + 2 q⁶ + q⁸ - q¹² - q¹⁴ = (q⁻² + 1 + q²) (q⁴ + q⁸ - q¹²)`, the `sl(3)`
polynomial of the trefoil: the alternating sum of the dimensions is `1` in the degrees `2`, `4`
and `8`, `2` in the degree `6`, `-1` in the degrees `12` and `14`, and `0` in every other
degree. -/
theorem eulerCharacteristic_linkHomology_three_trefoil (j : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank ℚ (linkHomology 3
        (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
        (Braid.closureOrientation (n := 2) [(0, true), (0, true), (0, true)]) i j) : ℤ) =
      if j = 2 ∨ j = 4 ∨ j = 8 then 1 else if j = 6 then 2
        else if j = 12 ∨ j = 14 then -1 else 0 := by
  rw [eulerCharacteristic_linkHomology_trefoil]
  simp only [Int.odd_iff]
  push_cast
  split_ifs <;> omega

/-- Value. The homology itself, on the same diagram of the trefoil, for every `n`, in the degrees
`j ≤ 3 n - 3` of the internal grading: the space `Hₙ^{i,j}` is a line when `j + n` is odd and
either `i = 0` and `n - 1 ≤ j`, or `i = -2` and `n + 3 ≤ j`, and it is zero otherwise.  In the
cohomological degree `0` these are the `n` classes `q^(n-1), q^(n+1), …, q^(3n-3)`, that is
`[n] q^(2n-2)`. -/
theorem finrank_linkHomology_trefoil_of_le (n : ℕ) (i j : ℤ) (hj : j ≤ 3 * (n : ℤ) - 3) :
    Module.finrank ℚ (linkHomology n
        (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
        (Braid.closureOrientation (n := 2) [(0, true), (0, true), (0, true)]) i j) =
      if Odd (j + n) then
        (if i = 0 ∧ (n : ℤ) - 1 ≤ j then 1 else 0) + (if i = -2 ∧ (n : ℤ) + 3 ≤ j then 1 else 0)
      else 0 :=
  Rasmussen.finrank_linkHomology_cube_of_le n i j hj

/-- Value. For `n = 3` the homology of the same diagram of the trefoil in the degrees `j ≤ 6` of
the internal grading: a line in the bidegrees `(0, 2)`, `(0, 4)`, `(0, 6)` and `(-2, 6)`, and
zero in every other bidegree with `j ≤ 6`. -/
theorem finrank_linkHomology_three_trefoil_of_le (i j : ℤ) (hj : j ≤ 6) :
    Module.finrank ℚ (linkHomology 3
        (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
        (Braid.closureOrientation (n := 2) [(0, true), (0, true), (0, true)]) i j) =
      if (i = 0 ∧ (j = 2 ∨ j = 4 ∨ j = 6)) ∨ (i = -2 ∧ j = 6) then 1 else 0 := by
  rw [finrank_linkHomology_trefoil_of_le 3 i j (by push_cast; omega)]
  simp only [Int.odd_iff]
  push_cast
  split_ifs <;> omega

/-- Restriction. A bound for every closed braid and every `n`: in every bidegree the dimension of
`Hₙ^{i,j}` of the closure diagram of a braid word is at most that of the triply graded homology
of the word collapsed to that bidegree.  On the diagram of the trefoil this bounds `Hₙ^{i,j}` by
one or two in the cohomological degrees `-4, …, 0`, only for `j + n` odd and `j ≥ n - 1`, and by
zero elsewhere. -/
theorem finrank_linkHomology_closureDiagram_le (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (i j : ℤ) :
    Module.finrank ℚ (linkHomology n (Braid.closureDiagram w) (Braid.closureOrientation w) i j) ≤
        Module.finrank ℚ (Rasmussen.collapsedHHH n w i j) ∧
      Module.finrank ℚ (linkHomology n
          (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
          (Braid.closureOrientation (n := 2) [(0, true), (0, true), (0, true)]) i j) ≤
        if Odd (j + n) then
          (if i = 0 ∧ (n : ℤ) - 1 ≤ j then 1 else 0) +
          (if i = -1 ∧ 3 * (n : ℤ) - 1 ≤ j then 1 else 0) +
          (if i = -2 ∧ (n : ℤ) + 3 ≤ j then 1 else 0) +
          (if i = -3 ∧ 3 * (n : ℤ) + 1 ≤ j then 1 else 0) +
          (if i = -3 ∧ 3 * (n : ℤ) + 3 ≤ j then 1 else 0) +
          (if i = -4 ∧ 5 * (n : ℤ) + 1 ≤ j then 1 else 0)
        else 0 :=
  ⟨Rasmussen.finrank_linkHomology_closureDiagram_le n w i j,
    (Rasmussen.finrank_linkHomology_closureDiagram_le n (m := 2) _ i j).trans
      (Rasmussen.finrank_collapsedHHH_cube n i j).le⟩

/-- Value. The source's property `Pₙ(L) = ∑ (-1)^i q^j dim Hₙ^{i,j}(L)` on every closed braid and
for every `n`.  Let `w` be a braid word on `m ≥ 1` strands with `c` letters, and let `χ` be the
Laurent series in `q` whose coefficient of `q^j` is the alternating sum over the cohomological
degrees `i` of the dimensions of the spaces `Hₙ^{i,j}` of the closure diagram of `w`, oriented
along the braid.  Then `(q - q⁻¹) χ = (-1)^(c+m+1) (qⁿ - q⁻ⁿ) P(q⁻ⁿ, q - q⁻¹)`, where `P(a, z)` is
the HOMFLY-PT polynomial of the diagram, with the value `1` on the unknot and the relation
`a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`; the units `u` and `v` of the ring of Laurent series in `q` are
`q - q⁻¹` and `q⁻ⁿ`.  The sign changes when a crossing is smoothed and not when it is switched,
so the right-hand side divided by `q - q⁻¹` has the value `[n]` on the unknot and satisfies
`qⁿ Pₙ(L₋) - q⁻ⁿ Pₙ(L₊) = (q - q⁻¹) Pₙ(L₀)`: the relation of the source, whose positive crossing
is the inverse of the generator.  For the closure of `σ³` it is the polynomial of the trefoil of
the earlier test. -/
theorem eulerCharacteristic_linkHomology_closureDiagram_eq_homflyPT (n : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (w : List (Fin (m - 1) × Bool)) :
    ∃ (u v : (LaurentSeries ℤ)ˣ) (χ : LaurentSeries ℤ),
      (u : LaurentSeries ℤ) = HahnSeries.single 1 1 - HahnSeries.single (-1) 1 ∧
      (v : LaurentSeries ℤ) = HahnSeries.single (-(n : ℤ)) 1 ∧
      (∀ j : ℤ, χ.coeff j = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank ℚ (linkHomology n
        (Braid.closureDiagram w) (Braid.closureOrientation w) i j) : ℤ)) ∧
      (u : LaurentSeries ℤ) * χ = (-1) ^ (w.length + m + 1) *
        ((HahnSeries.single (n : ℤ) 1 - HahnSeries.single (-(n : ℤ)) 1) *
          LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ HahnSeries.C v) u
            (LinkPoly.homflyPT (Braid.closureDiagram w) (Braid.closureOrientation w))) :=
  Rasmussen.exists_eulerCharacteristic_linkHomology_closureDiagram n w hm

end eulerCharacteristic

end KhovanovRozansky
