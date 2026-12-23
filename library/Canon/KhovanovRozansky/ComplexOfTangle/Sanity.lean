/-
Tests for the complex of Khovanov and Rozansky of a tangle or link.
-/
import Canon.KhovanovRozansky.ComplexOfTangle
import Canon.Tangle.Presents.Sanity
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.CuspIsotopy
import Canon.Lemmas.Tangle.EmptyTangle
import Canon.Lemmas.KhovanovRozansky.ComplexCohomology
import Canon.Diagram.Witnesses.Standard

/-!
# Tests for the complex `C(L)` of a tangle or link

The complex of any marked oriented diagram of a tangle is a complex of the tangle, the complexes
of a tangle form a class of objects closed under isomorphism, and tangles isotopic with fixed
end points have the same complexes.  Examples: the elementary crossings, vertical strands, a Hopf
link, and the strand with a cusp, which has no diagram of its own and gets its complex from the
vertical strand into which it can be pulled.

The potential is fixed by the tangle: a complex of `L` exists only over the potential given by
the directions of `L` at its end points, read off its words of signs.  For links the cohomology of
the factorizations turns a complex into a complex of rational vector spaces up to homotopy, whose
homology is computed: the complexes of the empty link are exactly the objects isomorphic to the
complex of the empty diagram, with the ground field for cohomology; the round circle has a complex
whose cohomology is the algebra `ℚ[X]/(Xⁿ)` with its grading shifted, in odd parity, so that the
complex of the round diagram is not a complex of the empty link.
-/

namespace KhovanovRozansky.ComplexOfTangleSanity

open CategoryTheory MatrixFactorization Set TangleB TangleB.PD TangleB.PD.Example

variable {k l a b : ℕ}

/-! ### Diagrams give complexes -/

/-- Property. The complex of a marked oriented diagram of a tangle is a complex of the tangle,
whatever the marks. -/
theorem isComplexOfTangle_of_presents (n : ℕ) (L : TangleB k l) (D : TangleB.PD a b)
    (o : D.Orientation) (m : Marking D) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) (hD : D.Presents o L) :
    IsComplexOfTangle n L ε ((HomotopyCategory.quotient _ _).obj (complex n D o m ε hε)) :=
  ⟨D, o, m, hε, ⟨L, FixedEndIsotopic.refl L, hD⟩, ⟨Iso.refl _⟩⟩

/-- Property. The complexes of a tangle form a class of objects closed under isomorphism. -/
theorem isComplexOfTangle_of_iso (n : ℕ) (L : TangleB k l) (ε : Fin a ⊕ Fin b → Bool)
    {X Y : HomotopyCategory (hmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε))
      (ComplexShape.up ℤ)} (φ : X ≅ Y) (h : IsComplexOfTangle n L ε X) :
    IsComplexOfTangle n L ε Y := by
  obtain ⟨D, o, m, hε, hD, ⟨ψ⟩⟩ := h
  exact ⟨D, o, m, hε, hD, ⟨φ.symm ≪≫ ψ⟩⟩

/-- Property. Tangles that are isotopic with fixed end points have the same complexes. -/
theorem isComplexOfTangle_iff_of_fixedEndIsotopic (n : ℕ) {L L' : TangleB k l}
    (hL : L.FixedEndIsotopic L') (ε : Fin a ⊕ Fin b → Bool)
    (X : HomotopyCategory (hmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε))
      (ComplexShape.up ℤ)) :
    IsComplexOfTangle n L ε X ↔ IsComplexOfTangle n L' ε X := by
  constructor
  · rintro ⟨D, o, m, hε, ⟨T, hT, hD⟩, hX⟩
    exact ⟨D, o, m, hε, ⟨T, hL.symm.trans hT, hD⟩, hX⟩
  · rintro ⟨D, o, m, hε, ⟨T, hT, hD⟩, hX⟩
    exact ⟨D, o, m, hε, ⟨T, hL.trans hT, hD⟩, hX⟩

/-! ### Examples -/

/-- Example. The elementary crossings `X₊` and `X₋`, with the second strand directed either way:
the complex of the code of one crossing, with any marks, is a complex of the tangle. -/
theorem isComplexOfTangle_crossing (n : ℕ) (pos up : Bool) (m : Marking (crossing pos))
    (ε : Fin 2 ⊕ Fin 2 → Bool) (hε : ∀ p, (crossingOrient pos up).out (Sum.inr p) = ε p) :
    IsComplexOfTangle n (TangleB.crossing pos true up) ε
      ((HomotopyCategory.quotient _ _).obj
        (complex n (crossing pos) (crossingOrient pos up) m ε hε)) :=
  isComplexOfTangle_of_presents n _ _ _ m ε hε (presents_crossing pos up)

/-- Example. Parallel vertical strands with any directions: the complex of the code of vertical
strands with the same directions, with any marks, is a complex of the tangle. -/
theorem isComplexOfTangle_strands (n : ℕ) (w : List Bool) (m : Marking (strands w.length))
    (ε : Fin w.length ⊕ Fin w.length → Bool)
    (hε : ∀ p, (strandsOrient w).out (Sum.inr p) = ε p) :
    IsComplexOfTangle n (TangleB.strands w) ε
      ((HomotopyCategory.quotient _ _).obj (complex n (strands w.length) (strandsOrient w) m ε hε)) :=
  isComplexOfTangle_of_presents n _ _ _ m ε hε (presents_strands w)

/-- Example, a link. The complex of the code `TangleB.PD.Example.hopf` with two crossings, with
any marks, is a complex of the Hopf link `TangleB.tiltedHopf`. -/
theorem isComplexOfTangle_hopf (n : ℕ) (m : Marking hopf) (ε : Fin 0 ⊕ Fin 0 → Bool)
    (hε : ∀ p, hopfUp.out (Sum.inr p) = ε p) :
    IsComplexOfTangle n tiltedHopf ε
      ((HomotopyCategory.quotient _ _).obj (complex n hopf hopfUp m ε hε)) :=
  isComplexOfTangle_of_presents n _ _ _ m ε hε presents_hopf

/-- Example. A tangle need not be in generic position to have a complex.  The strand with a cusp
`TangleB.cuspTangle` has no code, since its projection has a cusp, but it can be pulled into the
vertical strand directed upwards, so the complex of the code of that strand is a complex of
it. -/
theorem isComplexOfTangle_cuspTangle (n : ℕ) (m : Marking (strands 1))
    (ε : Fin 1 ⊕ Fin 1 → Bool) (hε : ∀ p, (strandsOrient [false]).out (Sum.inr p) = ε p) :
    (∀ (D : TangleB.PD 1 1) (o : D.Orientation), ¬ D.Presents o cuspTangle) ∧
    IsComplexOfTangle n cuspTangle ε
      ((HomotopyCategory.quotient _ _).obj (complex n (strands 1) (strandsOrient [false]) m ε hε)) :=
  ⟨fun D o => not_presents_cuspTangle D o,
    (isComplexOfTangle_iff_of_fixedEndIsotopic n fixedEndIsotopic_cuspTangle_strands ε _).2
      (isComplexOfTangle_strands n [false] m ε hε)⟩

/-! ### The potential is fixed by the end points of the tangle -/

/-- Property. A tangle has complexes only over the potential of its own end points: the signs
`ε` are the directions of the tangle at its end points, read off its words of signs on the bottom
and on the top line. -/
theorem botWord_topWord_of_isComplexOfTangle (n : ℕ) (L : TangleB k l)
    (ε : Fin a ⊕ Fin b → Bool)
    (X : HomotopyCategory (hmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε))
      (ComplexShape.up ℤ)) (h : IsComplexOfTangle n L ε X) :
    L.botWord = List.ofFn (fun i : Fin a => !ε (Sum.inl i)) ∧
      L.topWord = List.ofFn fun i : Fin b => ε (Sum.inr i) := by
  obtain ⟨D, o, m, hε, ⟨T, hT, hD⟩, -⟩ := h
  rw [hT.botWord_eq, hT.topWord_eq, hD.botWord_eq, hD.topWord_eq]
  simp [hε]

/-- Non-example. The vertical strand directed upwards has no complex over the potential
`x₀ⁿ⁺¹ - x₁ⁿ⁺¹` of the strand directed downwards, `x₀` being the bottom end point: no object at
all is a complex of it there. -/
theorem not_isComplexOfTangle_strands_reversed (n : ℕ)
    (ε : Fin 1 ⊕ Fin 1 → Bool) (hε : ∀ p, (strandsOrient [true]).out (Sum.inr p) = ε p)
    (X : HomotopyCategory (hmfAll (Fin 1 ⊕ Fin 1) n (boundaryPotential n ε))
      (ComplexShape.up ℤ)) :
    ¬ IsComplexOfTangle n (TangleB.strands [false]) ε X := by
  intro h
  have h1 := (botWord_topWord_of_isComplexOfTangle n _ ε X h).2
  have h2 := (presents_strands [false]).topWord_eq
  rw [h2] at h1
  have h3 := congrFun (List.ofFn_injective h1) 0
  rw [← hε] at h3
  exact absurd h3 (by decide)

/-! ### Links -/

/-- Value. The complex of the empty link, for every `n`: every complex of a tangle without
components has the ground field for cohomology, of dimension one in cohomological degree `0`,
even parity and degree `0`, and zero elsewhere. -/
theorem finrank_complexCohomology_of_isComplexOfTangle_empty (n : ℕ) (L : TangleB 0 0)
    (ε : Fin 0 ⊕ Fin 0 → Bool)
    (X : HomotopyCategory (hmfAll (Fin 0 ⊕ Fin 0) n (boundaryPotential n ε)) (ComplexShape.up ℤ))
    (h : IsComplexOfTangle n L ε X) (e : ZMod 2) (i j : ℤ) :
    Module.finrank ℚ (complexCohomology X e i j) = if i = 0 ∧ e = 0 ∧ j = 0 then 1 else 0 := by
  obtain ⟨D, o, m, hε, ⟨T, -, hD⟩, ⟨φ⟩⟩ := h
  obtain ⟨hc, hl⟩ := hD.numCrossings_loops_of_isEmpty
  exact finrank_complexCohomology_of_loops_eq_zero n (Diagram.Example.unlink 0) rfl rfl D o m ε hε
    hc hl φ e i j

/-- Value. The round circle, for every `n`: it has a complex, that of the round diagram without
marks, whose cohomology is the algebra `ℚ[X]/(Xⁿ)` with its grading shifted, in cohomological
degree `0` and odd parity: one dimension in each of the degrees `1 - n, 3 - n, …, n - 1`, and
zero elsewhere. -/
theorem exists_isComplexOfTangle_roundCircle (n : ℕ) (w h x z r : ℝ) (hr : 0 < r) (hx : r < x)
    (hxw : x + r < w) (hz : r < z) (hzh : z + r < h) (o : (circles 1).Orientation)
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    IsComplexOfTangle n (roundCircle w h x z r hr hx hxw hz hzh) ε
        ((HomotopyCategory.quotient _ _).obj
          (complex n (circles 1) o (Marking.minimal (circles 1)) ε hε)) ∧
      ∀ (e : ZMod 2) (i j : ℤ),
        Module.finrank ℚ (complexCohomology ((HomotopyCategory.quotient _ _).obj
          (complex n (circles 1) o (Marking.minimal (circles 1)) ε hε)) e i j)
          = if i = 0 ∧ e = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 :=
  ⟨isComplexOfTangle_of_presents n _ _ o _ ε hε
      ((presents_circles_iff 1 o w h x z r hr hx hxw hz hzh).2 rfl),
    fun e i j => finrank_complexCohomology_of_loops_eq_one n (Diagram.Example.unlink 1) rfl rfl
      (circles 1) o ε hε rfl rfl (Iso.refl _) e i j⟩

/-- Non-example. The complex of the round diagram of the unknot is not a complex of the empty
link, for any `n`: in cohomological degree `0`, even parity and degree `0` its cohomology
vanishes, and that of a complex of the empty link does not. -/
theorem not_isComplexOfTangle_empty_circles (n : ℕ) (L : TangleB 0 0)
    (o : (circles 1).Orientation) (ε : Fin 0 ⊕ Fin 0 → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    ¬ IsComplexOfTangle n L ε ((HomotopyCategory.quotient _ _).obj
      (complex n (circles 1) o (Marking.minimal (circles 1)) ε hε)) := by
  intro h
  have h1 := finrank_complexCohomology_of_isComplexOfTangle_empty n L ε _ h 0 0 0
  rw [finrank_complexCohomology_of_loops_eq_one n (Diagram.Example.unlink 1) rfl rfl (circles 1) o
      ε hε rfl rfl (Iso.refl _) 0 0 0,
    if_neg (fun h => absurd h.2.1 (by decide)), if_pos ⟨rfl, rfl, rfl⟩] at h1
  exact absurd h1 (by norm_num)

/-- Value. The complexes of the empty link are exactly the objects isomorphic to the complex of
the empty diagram, the polynomial ring without variables in cohomological degree `0`. -/
theorem isComplexOfTangle_empty_iff (n : ℕ) (L : TangleB 0 0) (D : TangleB.PD 0 0)
    (o : D.Orientation) (m : Marking D) (hc : D.numCrossings = 0) (hl : D.loops = 0)
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p)
    (X : HomotopyCategory (hmfAll (Fin 0 ⊕ Fin 0) n (boundaryPotential n ε))
      (ComplexShape.up ℤ)) :
    IsComplexOfTangle n L ε X ↔
      Nonempty (X ≅ (HomotopyCategory.quotient _ _).obj (complex n D o m ε hε)) := by
  constructor
  · rintro ⟨D', o', m', hε', ⟨T, -, hD'⟩, ⟨φ⟩⟩
    obtain ⟨hc', hl'⟩ := hD'.numCrossings_loops_of_isEmpty
    obtain ⟨ψ⟩ := nonempty_iso_complex_of_loops_eq_zero n D D' o o' m m' ε hε hε' hc hl hc' hl'
    exact ⟨φ ≪≫ ψ⟩
  · rintro ⟨φ⟩
    obtain ⟨D', o', hD'⟩ := exists_presents_of_isEmpty L
    obtain ⟨hc', hl'⟩ := hD'.numCrossings_loops_of_isEmpty
    have hε' : ∀ p, o'.out (Sum.inr p) = ε p := fun p => isEmptyElim p
    obtain ⟨ψ⟩ := nonempty_iso_complex_of_loops_eq_zero n D' D o' o (Marking.minimal D') m ε hε'
      hε hc' hl' hc hl
    exact isComplexOfTangle_of_iso n L ε (ψ.symm ≪≫ φ.symm)
      (isComplexOfTangle_of_presents n L D' o' (Marking.minimal D') ε hε' hD')

end KhovanovRozansky.ComplexOfTangleSanity
