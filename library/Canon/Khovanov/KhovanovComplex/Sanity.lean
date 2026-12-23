/-
Tests for the Khovanov complex of an oriented link diagram.
-/
import Canon.Khovanov.KhovanovComplex
import Canon.Khovanov.BracketComplex.Sanity

/-!
# Tests for the Khovanov complex of an oriented link diagram

The groups of `KhovanovB.khovanovComplex` are the groups of the chains of the diagram, moved by
the numbers of its negative and positive crossings; the coboundary map is
the Khovanov differential; the complex is the complex `KhovanovB.bracketComplex` with its two
gradings shifted, and its homology is `KhovanovB.homology`.  The tests compute the groups of the
curl with one crossing for both signs of the crossing, of the Hopf link for both orientations and
of the right-handed trefoil, and the homology of these complexes, where the shifts make the two
curls agree with the round circle.
-/

namespace KhovanovB

namespace KhovanovComplexSanity

open Diagram Diagram.Example BasicSanity HomologySanity

/-! ### Groups, coboundary map and homology -/

/-- Link. For a diagram with `x` negative and `y` positive crossings, the group
`C^{i,j}(D)` of `khovanovComplex D o j` in cohomological degree `i` is identified with the group
`KhovanovB.bracketPiece ℤ D (i + x) (j + 2x - y)` of the chains of height `i + x` and degree
`j + 2x - y`; under these identifications the coboundary map is the Khovanov differential
`KhovanovB.differential`; and the homology in degree `i` is the Khovanov homology
`KhovanovB.homology ℤ D o i j` of the oriented diagram. -/
theorem exists_khovanovComplex_equiv (D : PD) (o : D.Orientation) (x y : ℕ)
    (hx : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = x)
    (hy : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = y) (j : ℤ) :
    ∃ e : ∀ i, (khovanovComplex D o j).X i ≃ₗ[ℤ] ↥(bracketPiece ℤ D (i + x) (j + 2 * x - y)),
      (∀ (i : ℤ) (c : (khovanovComplex D o j).X i),
        ((e (i + 1) (((khovanovComplex D o j).d i (i + 1)).hom c) :
            ↥(bracketPiece ℤ D (i + 1 + x) (j + 2 * x - y))) : EnhancedState D → ℤ) =
          differential ℤ D (e i c : ↥(bracketPiece ℤ D (i + x) (j + 2 * x - y)))) ∧
      ∀ i, Nonempty ((khovanovComplex D o j).homology i ≃ₗ[ℤ] homology ℤ D o i j) := by
  subst hx hy
  obtain ⟨e, he, hh⟩ := exists_ofPieces_bracketPiece_equiv ℤ
    ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ)
    (j + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) -
      ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℤ))
    (bracketPiece_condition ℤ D.isPlanar _ _).1 (bracketPiece_condition ℤ D.isPlanar _ _).2
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨E⟩ := hh i
  exact ⟨E.trans (homologyEquiv ℤ D o i j _ _ rfl (by ring)).symm⟩

/-- Link. The Khovanov complex of an oriented diagram with `x` negative and `y` positive
crossings is the complex `C̄(D)` of the diagram without its orientation, shifted:
`C^{i,j}(D)` is identified with the group of `KhovanovB.bracketComplex D (j + 2x - y)` in height
`i + x`, and the coboundary maps of the two complexes correspond, without a sign. -/
theorem exists_khovanovComplex_equiv_bracketComplex (D : PD) (o : D.Orientation) (x y : ℕ)
    (hx : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = x)
    (hy : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = y) (j : ℤ) :
    ∃ e : ∀ i, (khovanovComplex D o j).X i ≃ₗ[ℤ] (bracketComplex D (j + 2 * x - y)).X (i + x),
      ∀ (i : ℤ) (c : (khovanovComplex D o j).X i),
        e (i + 1) (((khovanovComplex D o j).d i (i + 1)).hom c) =
          ((bracketComplex D (j + 2 * x - y)).d (i + x) (i + 1 + x)).hom (e i c) := by
  obtain ⟨e₁, h₁, -⟩ := exists_khovanovComplex_equiv D o x y hx hy j
  obtain ⟨e₂, h₂, -⟩ := BracketComplexSanity.exists_bracketComplex_equiv D (j + 2 * x - y)
  have key (r s : ℤ) (h : r + 1 = s) (z : (bracketComplex D (j + 2 * x - y)).X r) :
      ((e₂ s (((bracketComplex D (j + 2 * x - y)).d r s).hom z) :
          ↥(bracketPiece ℤ D s (j + 2 * x - y))) : EnhancedState D → ℤ) =
        differential ℤ D (e₂ r z : ↥(bracketPiece ℤ D r (j + 2 * x - y))) := by
    subst h
    exact h₂ r z
  refine ⟨fun i => (e₁ i).trans (e₂ (i + x)).symm, fun i c => ?_⟩
  apply (e₂ (i + 1 + x)).injective
  apply Subtype.ext
  rw [key (i + x) (i + 1 + x) (by ring)]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact h₁ i c

/-- Property. The rank of the group `C^{i,j}(D)` of a diagram with `x` negative and `y`
positive crossings is the number of the enhanced states of height `i + x` and degree
`j + 2x - y`. -/
theorem finrank_khovanovComplex_X (D : PD) (o : D.Orientation) (x y : ℕ)
    (hx : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = x)
    (hy : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = y)
    (i j : ℤ) :
    Module.finrank ℤ ((khovanovComplex D o j).X i) =
      ((Finset.univ : Finset (EnhancedState D)).val.map
        fun s => (s.height, s.qDegree)).count (i + x, j + 2 * x - y) := by
  obtain ⟨e, -, -⟩ := exists_khovanovComplex_equiv D o x y hx hy j
  rw [(e i).finrank_eq, finrank_bracketPiece]

/-- Property. The homology of the Khovanov complex of an oriented diagram is its Khovanov
homology `KhovanovB.homology`. -/
theorem homology_khovanovComplex (D : PD) (o : D.Orientation) (i j : ℤ) :
    Nonempty ((khovanovComplex D o j).homology i ≃ₗ[ℤ] homology ℤ D o i j) := by
  obtain ⟨-, -, h⟩ := exists_khovanovComplex_equiv D o _ _ rfl rfl j
  exact h i

/-! ### The curl with one crossing -/

/-- The crossing of the diagram `kink` is positive and the crossing of `kinkNeg` is negative. -/
theorem card_sign_kink :
    (Finset.univ.filter fun c : Fin kink.numCrossings =>
        kink.sign kinkOrientation c = -1).card = 0 ∧
      (Finset.univ.filter fun c : Fin kink.numCrossings =>
        kink.sign kinkOrientation c = 1).card = 1 ∧
      (Finset.univ.filter fun c : Fin kinkNeg.numCrossings =>
        kinkNeg.sign kinkNegOrientation c = -1).card = 1 ∧
      (Finset.univ.filter fun c : Fin kinkNeg.numCrossings =>
        kinkNeg.sign kinkNegOrientation c = 1).card = 0 := by
  decide

/-- Value (the example of the source). The complex of the curl with one positive crossing is
`A ⊗ A → A` in the cohomological degrees `0` and `1`, with the quantum degrees raised by one:
the group in degree `0` has rank `4`, spread over the quantum degrees `-1`, `1`, `1`, `3`, and
the group in degree `1` has rank `2`, in the quantum degrees `1` and `3`. -/
theorem finrank_khovanovComplex_kink :
    Module.finrank ℤ ((khovanovComplex kink kinkOrientation (-1)).X 0) = 1 ∧
      Module.finrank ℤ ((khovanovComplex kink kinkOrientation 1).X 0) = 2 ∧
      Module.finrank ℤ ((khovanovComplex kink kinkOrientation 3).X 0) = 1 ∧
      Module.finrank ℤ ((khovanovComplex kink kinkOrientation 1).X 1) = 1 ∧
      Module.finrank ℤ ((khovanovComplex kink kinkOrientation 3).X 1) = 1 := by
  obtain ⟨hn, hp, -, -⟩ := card_sign_kink
  have h (i j : ℤ) := finrank_khovanovComplex_X kink kinkOrientation 0 1 hn hp i j
  simp only [degrees_kink] at h
  exact ⟨(h 0 (-1)).trans (by decide), (h 0 1).trans (by decide), (h 0 3).trans (by decide),
    (h 1 1).trans (by decide), (h 1 3).trans (by decide)⟩

/-- Value. The complex of the curl with one negative crossing is `A → A ⊗ A` in the
cohomological degrees `-1` and `0`, with the quantum degrees lowered by two: the group in degree
`-1` has rank `2`, in the quantum degrees `-3` and `-1`, and the group in degree `0` has rank
`4`, spread over the quantum degrees `-3`, `-1`, `-1`, `1`. -/
theorem finrank_khovanovComplex_kinkNeg :
    Module.finrank ℤ ((khovanovComplex kinkNeg kinkNegOrientation (-3)).X (-1)) = 1 ∧
      Module.finrank ℤ ((khovanovComplex kinkNeg kinkNegOrientation (-1)).X (-1)) = 1 ∧
      Module.finrank ℤ ((khovanovComplex kinkNeg kinkNegOrientation (-3)).X 0) = 1 ∧
      Module.finrank ℤ ((khovanovComplex kinkNeg kinkNegOrientation (-1)).X 0) = 2 ∧
      Module.finrank ℤ ((khovanovComplex kinkNeg kinkNegOrientation 1).X 0) = 1 := by
  obtain ⟨-, -, hn, hp⟩ := card_sign_kink
  have h (i j : ℤ) :=
    finrank_khovanovComplex_X kinkNeg kinkNegOrientation 1 0 hn hp i j
  simp only [degrees_kinkNeg] at h
  exact ⟨(h (-1) (-3)).trans (by decide), (h (-1) (-1)).trans (by decide),
    (h 0 (-3)).trans (by decide), (h 0 (-1)).trans (by decide), (h 0 1).trans (by decide)⟩

/-- Value. The group of the curl with one negative crossing in cohomological degree `-1` and
quantum degree `-3` is `ℤ`, spanned by the circle of the first smoothing with the label of
degree `-1`: it is the group `C̄^{0,-1}`. -/
theorem finrank_khovanovComplex_kinkNeg_neg_one_neg_three :
    Module.finrank ℤ ((khovanovComplex kinkNeg kinkNegOrientation (-3)).X (-1)) = 1 :=
  finrank_khovanovComplex_kinkNeg.1

/-- Value. The complex of the curl with one negative crossing vanishes outside the cohomological
degrees `-1` and `0`. -/
theorem subsingleton_khovanovComplex_kinkNeg (i j : ℤ) (hi : i ≠ -1 ∧ i ≠ 0) :
    Subsingleton ((khovanovComplex kinkNeg kinkNegOrientation j).X i) := by
  obtain ⟨-, -, hn, hp⟩ := card_sign_kink
  obtain ⟨e, -, -⟩ :=
    exists_khovanovComplex_equiv kinkNeg kinkNegOrientation 1 0 hn hp j
  have : IsEmpty {s : EnhancedState kinkNeg // s.height = i + (1 : ℕ) ∧
      s.qDegree = j + 2 * (1 : ℕ) - (0 : ℕ)} := by
    refine ⟨fun s => ?_⟩
    have hmem := degree_mem degrees_kinkNeg s.1
    rw [s.2.1, s.2.2] at hmem
    simp at hmem
    omega
  exact ((e i).trans (bracketPieceEquiv ℤ kinkNeg _ _)).toEquiv.subsingleton

/-- Value. The homology of the complexes of the two curls is that of the round circle, `ℤ` in
the bidegrees `(0, 1)` and `(0, -1)`: the shifts are the ones that make the homology invariant
under the first Reidemeister move.  In the bidegree `(1, 1)` the positive curl has no homology,
its coboundary map being the multiplication, which is onto. -/
theorem homology_khovanovComplex_kink :
    Nonempty ((khovanovComplex kink kinkOrientation 1).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex kink kinkOrientation (-1)).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Subsingleton ((khovanovComplex kink kinkOrientation 1).homology 1) ∧
      Nonempty ((khovanovComplex kinkNeg kinkNegOrientation 1).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex kinkNeg kinkNegOrientation (-1)).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Subsingleton ((khovanovComplex kinkNeg kinkNegOrientation (-1)).homology (-1)) := by
  obtain ⟨a1⟩ := homology_khovanovComplex kink kinkOrientation 0 1
  obtain ⟨a2⟩ := homology_khovanovComplex kink kinkOrientation 0 (-1)
  obtain ⟨a3⟩ := homology_khovanovComplex kink kinkOrientation 1 1
  obtain ⟨a4⟩ := homology_khovanovComplex kinkNeg kinkNegOrientation 0 1
  obtain ⟨a5⟩ := homology_khovanovComplex kinkNeg kinkNegOrientation 0 (-1)
  obtain ⟨a6⟩ := homology_khovanovComplex kinkNeg kinkNegOrientation (-1) (-1)
  obtain ⟨⟨e1⟩, ⟨e2⟩, -, h3, -⟩ := homology_kink ℤ
  obtain ⟨e4⟩ := homology_kinkNeg_zero_one ℤ
  obtain ⟨⟨e5⟩, -, h6, -⟩ := homology_kinkNeg ℤ
  exact ⟨⟨a1.trans e1⟩, ⟨a2.trans e2⟩, a3.toEquiv.subsingleton, ⟨a4.trans e4⟩, ⟨a5.trans e5⟩,
    a6.toEquiv.subsingleton⟩

/-- Value. The homology of the complex of the positive curl in cohomological degree `1` and
quantum degree `1` is zero. -/
theorem subsingleton_homology_khovanovComplex_kink :
    Subsingleton ((khovanovComplex kink kinkOrientation 1).homology 1) :=
  homology_khovanovComplex_kink.2.2.1

/-! ### The Hopf link and the trefoil -/

/-- Value. The complex of the Hopf link diagram depends on the orientation through the shifts.
With two positive crossings the group of the first smoothing `00` with both circles labelled
`v₊` sits in the bidegree `(0, 4)`; with two negative crossings it sits in the bidegree
`(-2, -2)`, and the groups in cohomological degree `0` are those of the smoothing `11`, of ranks
`1`, `2`, `1` in the quantum degrees `-4`, `-2`, `0`. -/
theorem finrank_khovanovComplex_hopf :
    Module.finrank ℤ ((khovanovComplex hopf hopfOrientation 4).X 0) = 1 ∧
      Module.finrank ℤ ((khovanovComplex hopf hopfOrientation 2).X 0) = 2 ∧
      Module.finrank ℤ ((khovanovComplex hopf hopfOrientation 0).X 0) = 1 ∧
      Module.finrank ℤ ((khovanovComplex hopf hopfOrientationNeg (-2)).X (-2)) = 1 ∧
      Module.finrank ℤ ((khovanovComplex hopf hopfOrientationNeg (-4)).X 0) = 1 ∧
      Module.finrank ℤ ((khovanovComplex hopf hopfOrientationNeg (-2)).X 0) = 2 ∧
      Module.finrank ℤ ((khovanovComplex hopf hopfOrientationNeg 0).X 0) = 1 := by
  obtain ⟨hp, hn, hp', hn'⟩ := card_sign_hopf
  have h (i j : ℤ) := finrank_khovanovComplex_X hopf hopfOrientation 0 2 hn hp i j
  have h' (i j : ℤ) :=
    finrank_khovanovComplex_X hopf hopfOrientationNeg 2 0 hn' hp' i j
  simp only [degrees_hopf] at h h'
  exact ⟨(h 0 4).trans (by decide), (h 0 2).trans (by decide), (h 0 0).trans (by decide),
    (h' (-2) (-2)).trans (by decide), (h' 0 (-4)).trans (by decide),
    (h' 0 (-2)).trans (by decide), (h' 0 0).trans (by decide)⟩

/-- Value. The homology of the complex of the Hopf link diagram with two positive crossings is
`ℤ` in the bidegrees `(0, 0)`, `(0, 2)`, `(2, 4)`, `(2, 6)`; with two negative crossings it is
`ℤ` in the bidegrees `(0, 0)`, `(0, -2)`, `(-2, -4)`, `(-2, -6)`. -/
theorem homology_khovanovComplex_hopf :
    Nonempty ((khovanovComplex hopf hopfOrientation 0).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex hopf hopfOrientation 2).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex hopf hopfOrientation 4).homology 2 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex hopf hopfOrientation 6).homology 2 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex hopf hopfOrientationNeg 0).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex hopf hopfOrientationNeg (-2)).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex hopf hopfOrientationNeg (-4)).homology (-2) ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex hopf hopfOrientationNeg (-6)).homology (-2) ≃ₗ[ℤ] ℤ) := by
  have key (o : hopf.Orientation) (i j : ℤ) := homology_khovanovComplex hopf o i j
  obtain ⟨a1⟩ := key hopfOrientation 0 0
  obtain ⟨a2⟩ := key hopfOrientation 0 2
  obtain ⟨a3⟩ := key hopfOrientation 2 4
  obtain ⟨a4⟩ := key hopfOrientation 2 6
  obtain ⟨b1⟩ := key hopfOrientationNeg 0 0
  obtain ⟨b2⟩ := key hopfOrientationNeg 0 (-2)
  obtain ⟨b3⟩ := key hopfOrientationNeg (-2) (-4)
  obtain ⟨b4⟩ := key hopfOrientationNeg (-2) (-6)
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩, -⟩ := homology_hopf ℤ
  obtain ⟨⟨f1⟩, ⟨f2⟩, ⟨f3⟩, ⟨f4⟩, -⟩ := homology_hopf_neg ℤ
  exact ⟨⟨a1.trans e1⟩, ⟨a2.trans e2⟩, ⟨a3.trans e3⟩, ⟨a4.trans e4⟩, ⟨b1.trans f1⟩,
    ⟨b2.trans f2⟩, ⟨b3.trans f3⟩, ⟨b4.trans f4⟩⟩

/-- Value. The homology of the complex of the right-handed trefoil, with three positive
crossings: `ℤ` in the bidegrees `(0, 1)`, `(0, 3)`, `(2, 5)`, `(3, 9)` and `ℤ/2` in the bidegree
`(3, 7)`. -/
theorem homology_khovanovComplex_trefoil :
    Nonempty ((khovanovComplex trefoil trefoilOrientation 1).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex trefoil trefoilOrientation 3).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex trefoil trefoilOrientation 5).homology 2 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex trefoil trefoilOrientation 9).homology 3 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((khovanovComplex trefoil trefoilOrientation 7).homology 3 ≃+ ZMod 2) := by
  have key (i j : ℤ) := homology_khovanovComplex trefoil trefoilOrientation i j
  obtain ⟨a1⟩ := key 0 1
  obtain ⟨a2⟩ := key 0 3
  obtain ⟨a3⟩ := key 2 5
  obtain ⟨a4⟩ := key 3 9
  obtain ⟨a5⟩ := key 3 7
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩⟩ := homology_trefoil ℤ
  obtain ⟨e5⟩ := homology_trefoil_three_seven ℤ
  exact ⟨⟨a1.trans e1⟩, ⟨a2.trans e2⟩, ⟨a3.trans e3⟩, ⟨a4.trans e4⟩,
    ⟨a5.toAddEquiv.trans (e5.toAddEquiv.trans (Int.quotientSpanNatEquivZMod 2).toAddEquiv)⟩⟩

end KhovanovComplexSanity

end KhovanovB
