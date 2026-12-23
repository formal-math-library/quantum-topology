/-
Tests for the Khovanov complex with rational coefficients.
-/
import Canon.Khovanov.RationalComplex
import Canon.Khovanov.NormalizedComplex
import Canon.Khovanov.KhovanovComplex.Sanity
import Canon.Lemmas.Khovanov.EdgeSigns

/-!
# Tests for the Khovanov complex with rational coefficients

The vector spaces of `KhovanovB.rationalComplex` have the labellings of the circles of the
resolutions as a basis, in the homological grading `|v| - n₋` and the quantum grading
`p + gr(v) + n₊ - n₋`; the differential is the Khovanov differential, built from the maps `m`
and `Δ`; the complex is `KhovanovB.normalizedComplex` over `ℚ`, its ranks are those of the
complex `KhovanovB.khovanovComplex` with integer coefficients, and its homology is
`KhovanovB.homology` over `ℚ`.  The tests compute the spaces
and the homology for the curl with one crossing of either sign, the Hopf link with both
orientations and the right-handed trefoil, whose homology has no class in the bidegree `(3, 7)`
where the integral homology has torsion.
-/

namespace KhovanovB

namespace RationalComplexSanity

open Diagram Diagram.Example BasicSanity HomologySanity

/-! ### Spaces, differential and homology -/

/-- Link. For a diagram with `x` negative and `y` positive crossings, the space of
`rationalComplex D o q` in homological grading `i` is identified with the space
`KhovanovB.bracketPiece ℚ D (i + x) (q + 2x - y)` of the rational chains of height `i + x` and
degree `q + 2x - y`; under these identifications the differential is the Khovanov differential
`KhovanovB.differential`; and the homology in grading `i` is the Khovanov homology
`KhovanovB.homology ℚ D o i q` of the oriented diagram over `ℚ`. -/
theorem exists_rationalComplex_equiv (D : PD) (o : D.Orientation) (x y : ℕ)
    (hx : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = x)
    (hy : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = y) (q : ℤ) :
    ∃ e : ∀ i, (rationalComplex D o q).X i ≃ₗ[ℚ] ↥(bracketPiece ℚ D (i + x) (q + 2 * x - y)),
      (∀ (i : ℤ) (c : (rationalComplex D o q).X i),
        ((e (i + 1) (((rationalComplex D o q).d i (i + 1)).hom c) :
            ↥(bracketPiece ℚ D (i + 1 + x) (q + 2 * x - y))) : EnhancedState D → ℚ) =
          differential ℚ D (e i c : ↥(bracketPiece ℚ D (i + x) (q + 2 * x - y)))) ∧
      ∀ i, Nonempty ((rationalComplex D o q).homology i ≃ₗ[ℚ] homology ℚ D o i q) := by
  subst hx hy
  obtain ⟨e, he, hh⟩ := exists_ofPieces_bracketPiece_equiv ℚ
    ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ)
    (q + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) -
      ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℤ))
    (bracketPiece_condition ℚ D.isPlanar _ _).1 (bracketPiece_condition ℚ D.isPlanar _ _).2
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨E⟩ := hh i
  exact ⟨E.trans (homologyEquiv ℚ D o i q _ _ rfl (by ring)).symm⟩

/-- Property (the gradings of the source). For a diagram with `n₋` negative and `n₊` positive
crossings, the dimension of the space in homological grading `i` and quantum grading `q` is the
number of the labellings of the circles of the resolutions, at a vertex `v` with
`gr(v) = |v| - n₋ = i`, for which `p + gr(v) + n₊ - n₋ = q`, where `p` is the number of circles
labelled `v₊` minus the number labelled `v₋`. -/
theorem finrank_rationalComplex_X_eq_card (D : PD) (o : D.Orientation) (nNeg nPos : ℕ)
    (hNeg : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = nNeg)
    (hPos : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = nPos)
    (i q : ℤ) :
    Module.finrank ℚ ((rationalComplex D o q).X i) =
      Fintype.card {s : EnhancedState D //
        s.height - nNeg = i ∧
          ((Finset.univ.filter fun C => s.label C = false).card : ℤ) -
            (Finset.univ.filter fun C => s.label C = true).card +
              (s.height - nNeg) + nPos - nNeg = q} := by
  obtain ⟨e, -, -⟩ := exists_rationalComplex_equiv D o nNeg nPos hNeg hPos q
  rw [(e i).finrank_eq, (bracketPieceEquiv ℚ D _ _).finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun s => ?_)
  unfold EnhancedState.qDegree
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

/-- Property. The dimension of the space in the bidegree `(i, q)` of a diagram with `x` negative
and `y` positive crossings is the number of the enhanced states of height `i + x` and degree
`q + 2x - y`. -/
theorem finrank_rationalComplex_X (D : PD) (o : D.Orientation) (x y : ℕ)
    (hx : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = x)
    (hy : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = y)
    (i q : ℤ) :
    Module.finrank ℚ ((rationalComplex D o q).X i) =
      ((Finset.univ : Finset (EnhancedState D)).val.map
        fun s => (s.height, s.qDegree)).count (i + x, q + 2 * x - y) := by
  obtain ⟨e, -, -⟩ := exists_rationalComplex_equiv D o x y hx hy q
  rw [(e i).finrank_eq, finrank_bracketPiece]

/-- Link. The Khovanov complex with rational coefficients is the normalized Khovanov complex
`KhovanovB.normalizedComplex` over the ring `ℚ`. -/
theorem rationalComplex_eq_normalizedComplex (D : PD) (o : D.Orientation) (q : ℤ) :
    rationalComplex D o q = normalizedComplex ℚ D o q :=
  rfl

/-- Link. The Khovanov complex with rational coefficients has the ranks of the Khovanov complex
`KhovanovB.khovanovComplex` with integer coefficients, in every bidegree. -/
theorem finrank_rationalComplex_X_eq_finrank_khovanovComplex_X (D : PD) (o : D.Orientation)
    (i q : ℤ) :
    Module.finrank ℚ ((rationalComplex D o q).X i) =
      Module.finrank ℤ ((khovanovComplex D o q).X i) := by
  rw [finrank_rationalComplex_X D o _ _ rfl rfl,
    KhovanovComplexSanity.finrank_khovanovComplex_X D o _ _ rfl rfl]

/-- Link. The differential of the rational complex has the matrix of the integral one: the
coefficient of the labelling `t` in the differential of the labelling `s` is the integer
`KhovanovB.differentialCoeff D t s`, over `ℚ` as over `ℤ`. -/
theorem differential_rat_single (D : PD) (s t : EnhancedState D) :
    differential ℚ D (Pi.single s 1) t = ((differential ℤ D (Pi.single s 1) t : ℤ) : ℚ) := by
  rw [differential_single, differential_single, Int.cast_id]

/-- Property. The homology of the rational complex of an oriented diagram is its Khovanov
homology `KhovanovB.homology` with coefficients in `ℚ`. -/
theorem homology_rationalComplex (D : PD) (o : D.Orientation) (i q : ℤ) :
    Nonempty ((rationalComplex D o q).homology i ≃ₗ[ℚ] homology ℚ D o i q) := by
  obtain ⟨-, -, h⟩ := exists_rationalComplex_equiv D o _ _ rfl rfl q
  exact h i

/-! ### The maps of the saddles -/

/-- Value (the map `m` of the source). On the curl with one positive crossing, where the two
circles of the 0-resolution merge, the differential over `ℚ` sends `v₊ ⊗ v₊` to `v₊`, both
`v₋ ⊗ v₊` and `v₊ ⊗ v₋` to `v₋`, and `v₋ ⊗ v₋` to `0`. -/
theorem differential_rat_kink :
    differential ℚ kink (Pi.single (mk kink (kst false) [] []) 1) =
        Pi.single (mk kink (kst true) [] []) 1 ∧
      differential ℚ kink (Pi.single (mk kink (kst false) [kd 0] []) 1) =
        Pi.single (mk kink (kst true) [kd 0] []) 1 ∧
      differential ℚ kink (Pi.single (mk kink (kst false) [kd 2] []) 1) =
        Pi.single (mk kink (kst true) [kd 0] []) 1 ∧
      differential ℚ kink (Pi.single (mk kink (kst false) [kd 0, kd 2] []) 1) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := boundary_kink
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [differential_single_eq_sum ℚ kink _ _ h1]
    simp
  · rw [differential_single_eq_sum ℚ kink _ _ h2]
    simp
  · rw [differential_single_eq_sum ℚ kink _ _ h3]
    simp
  · rw [differential_single_eq_sum ℚ kink _ _ h4]
    simp

/-- Value (the map `Δ` of the source). On the curl with one negative crossing, where the circle
of the 0-resolution splits in two, the differential over `ℚ` sends `v₊` to
`v₊ ⊗ v₋ + v₋ ⊗ v₊` and `v₋` to `v₋ ⊗ v₋`. -/
theorem differential_rat_kinkNeg :
    differential ℚ kinkNeg (Pi.single (mk kinkNeg (nst false) [] []) 1) =
        Pi.single (mk kinkNeg (nst true) [nd 2] []) 1 +
          Pi.single (mk kinkNeg (nst true) [nd 0] []) 1 ∧
      differential ℚ kinkNeg (Pi.single (mk kinkNeg (nst false) [nd 0] []) 1) =
        Pi.single (mk kinkNeg (nst true) [nd 0, nd 2] []) 1 := by
  obtain ⟨h1, h2⟩ := boundary_kinkNeg
  refine ⟨?_, ?_⟩
  · rw [differential_single_eq_sum ℚ kinkNeg _ _ h1]
    simp
  · rw [differential_single_eq_sum ℚ kinkNeg _ _ h2]
    simp

/-! ### The curl with one crossing -/

/-- Value. The complex of the curl with one positive crossing is `V ⊗ V → V` in the homological
gradings `0` and `1`: the space in grading `0` has dimension `4`, spread over the quantum
gradings `-1`, `1`, `1`, `3`, and the space in grading `1` has dimension `2`, in the quantum
gradings `1` and `3`. -/
theorem finrank_rationalComplex_kink :
    Module.finrank ℚ ((rationalComplex kink kinkOrientation (-1)).X 0) = 1 ∧
      Module.finrank ℚ ((rationalComplex kink kinkOrientation 1).X 0) = 2 ∧
      Module.finrank ℚ ((rationalComplex kink kinkOrientation 3).X 0) = 1 ∧
      Module.finrank ℚ ((rationalComplex kink kinkOrientation 1).X 1) = 1 ∧
      Module.finrank ℚ ((rationalComplex kink kinkOrientation 3).X 1) = 1 := by
  obtain ⟨hn, hp, -, -⟩ := KhovanovComplexSanity.card_sign_kink
  have h (i j : ℤ) := finrank_rationalComplex_X kink kinkOrientation 0 1 hn hp i j
  simp only [degrees_kink] at h
  exact ⟨(h 0 (-1)).trans (by decide), (h 0 1).trans (by decide), (h 0 3).trans (by decide),
    (h 1 1).trans (by decide), (h 1 3).trans (by decide)⟩

/-- Value. The complex of the curl with one negative crossing is `V → V ⊗ V` in the homological
gradings `-1` and `0`: the space in grading `-1` has dimension `2`, in the quantum gradings `-3`
and `-1`, and the space in grading `0` has dimension `4`, spread over the quantum gradings `-3`,
`-1`, `-1`, `1`. -/
theorem finrank_rationalComplex_kinkNeg :
    Module.finrank ℚ ((rationalComplex kinkNeg kinkNegOrientation (-3)).X (-1)) = 1 ∧
      Module.finrank ℚ ((rationalComplex kinkNeg kinkNegOrientation (-1)).X (-1)) = 1 ∧
      Module.finrank ℚ ((rationalComplex kinkNeg kinkNegOrientation (-3)).X 0) = 1 ∧
      Module.finrank ℚ ((rationalComplex kinkNeg kinkNegOrientation (-1)).X 0) = 2 ∧
      Module.finrank ℚ ((rationalComplex kinkNeg kinkNegOrientation 1).X 0) = 1 := by
  obtain ⟨-, -, hn, hp⟩ := KhovanovComplexSanity.card_sign_kink
  have h (i j : ℤ) :=
    finrank_rationalComplex_X kinkNeg kinkNegOrientation 1 0 hn hp i j
  simp only [degrees_kinkNeg] at h
  exact ⟨(h (-1) (-3)).trans (by decide), (h (-1) (-1)).trans (by decide),
    (h 0 (-3)).trans (by decide), (h 0 (-1)).trans (by decide), (h 0 1).trans (by decide)⟩

/-- Value. The space of the curl with one negative crossing in homological grading `-1` and
quantum grading `-3` is a line, spanned by the circle of the 0-resolution with the label `v₋`:
here `|v| = 0`, `p = -1`, `n₋ = 1` and `n₊ = 0`. -/
theorem finrank_rationalComplex_kinkNeg_neg_one_neg_three :
    Module.finrank ℚ ((rationalComplex kinkNeg kinkNegOrientation (-3)).X (-1)) = 1 :=
  finrank_rationalComplex_kinkNeg.1

/-- Value. The homology of the complexes of the two curls is that of the round circle, a line in
each of the bidegrees `(0, 1)` and `(0, -1)`.  In the bidegree `(1, 1)` the positive curl has no
homology, its differential being the map `m`, which is onto. -/
theorem homology_rationalComplex_kink :
    Nonempty ((rationalComplex kink kinkOrientation 1).homology 0 ≃ₗ[ℚ] ℚ) ∧
      Nonempty ((rationalComplex kink kinkOrientation (-1)).homology 0 ≃ₗ[ℚ] ℚ) ∧
      Subsingleton ((rationalComplex kink kinkOrientation 1).homology 1) ∧
      Nonempty ((rationalComplex kinkNeg kinkNegOrientation 1).homology 0 ≃ₗ[ℚ] ℚ) ∧
      Nonempty ((rationalComplex kinkNeg kinkNegOrientation (-1)).homology 0 ≃ₗ[ℚ] ℚ) ∧
      Subsingleton ((rationalComplex kinkNeg kinkNegOrientation (-1)).homology (-1)) := by
  obtain ⟨a1⟩ := homology_rationalComplex kink kinkOrientation 0 1
  obtain ⟨a2⟩ := homology_rationalComplex kink kinkOrientation 0 (-1)
  obtain ⟨a3⟩ := homology_rationalComplex kink kinkOrientation 1 1
  obtain ⟨a4⟩ := homology_rationalComplex kinkNeg kinkNegOrientation 0 1
  obtain ⟨a5⟩ := homology_rationalComplex kinkNeg kinkNegOrientation 0 (-1)
  obtain ⟨a6⟩ := homology_rationalComplex kinkNeg kinkNegOrientation (-1) (-1)
  obtain ⟨⟨e1⟩, ⟨e2⟩, -, h3, -⟩ := homology_kink ℚ
  obtain ⟨e4⟩ := homology_kinkNeg_zero_one ℚ
  obtain ⟨⟨e5⟩, -, h6, -⟩ := homology_kinkNeg ℚ
  exact ⟨⟨a1.trans e1⟩, ⟨a2.trans e2⟩, a3.toEquiv.subsingleton, ⟨a4.trans e4⟩, ⟨a5.trans e5⟩,
    a6.toEquiv.subsingleton⟩

/-- Value. The homology of the complex of the positive curl in homological grading `1` and
quantum grading `1` is zero. -/
theorem subsingleton_homology_rationalComplex_kink :
    Subsingleton ((rationalComplex kink kinkOrientation 1).homology 1) :=
  homology_rationalComplex_kink.2.2.1

/-! ### The Hopf link and the trefoil -/

/-- Value. The complex of the Hopf link diagram depends on the orientation through the numbers
`n₊` and `n₋`.  With two positive crossings the line of the resolution `00` with both circles
labelled `v₊` sits in the bidegree `(0, 4)`; with two negative crossings it sits in the bidegree
`(-2, -2)`. -/
theorem finrank_rationalComplex_hopf :
    Module.finrank ℚ ((rationalComplex hopf hopfOrientation 4).X 0) = 1 ∧
      Module.finrank ℚ ((rationalComplex hopf hopfOrientation 2).X 0) = 2 ∧
      Module.finrank ℚ ((rationalComplex hopf hopfOrientation 0).X 0) = 1 ∧
      Module.finrank ℚ ((rationalComplex hopf hopfOrientationNeg (-2)).X (-2)) = 1 ∧
      Module.finrank ℚ ((rationalComplex hopf hopfOrientationNeg (-2)).X 0) = 2 := by
  obtain ⟨hp, hn, hp', hn'⟩ := card_sign_hopf
  have h (i j : ℤ) := finrank_rationalComplex_X hopf hopfOrientation 0 2 hn hp i j
  have h' (i j : ℤ) :=
    finrank_rationalComplex_X hopf hopfOrientationNeg 2 0 hn' hp' i j
  simp only [degrees_hopf] at h h'
  exact ⟨(h 0 4).trans (by decide), (h 0 2).trans (by decide), (h 0 0).trans (by decide),
    (h' (-2) (-2)).trans (by decide), (h' 0 (-2)).trans (by decide)⟩

/-- Value. The homology of the complex of the Hopf link diagram with two positive crossings is
a line in each of the bidegrees `(0, 0)`, `(0, 2)`, `(2, 4)`, `(2, 6)`; with two negative
crossings it is a line in each of the bidegrees `(0, 0)`, `(0, -2)`, `(-2, -4)`, `(-2, -6)`. -/
theorem homology_rationalComplex_hopf :
    Nonempty ((rationalComplex hopf hopfOrientation 0).homology 0 ≃ₗ[ℚ] ℚ) ∧
      Nonempty ((rationalComplex hopf hopfOrientation 2).homology 0 ≃ₗ[ℚ] ℚ) ∧
      Nonempty ((rationalComplex hopf hopfOrientation 4).homology 2 ≃ₗ[ℚ] ℚ) ∧
      Nonempty ((rationalComplex hopf hopfOrientation 6).homology 2 ≃ₗ[ℚ] ℚ) ∧
      Nonempty ((rationalComplex hopf hopfOrientationNeg 0).homology 0 ≃ₗ[ℚ] ℚ) ∧
      Nonempty ((rationalComplex hopf hopfOrientationNeg (-2)).homology 0 ≃ₗ[ℚ] ℚ) ∧
      Nonempty ((rationalComplex hopf hopfOrientationNeg (-4)).homology (-2) ≃ₗ[ℚ] ℚ) ∧
      Nonempty ((rationalComplex hopf hopfOrientationNeg (-6)).homology (-2) ≃ₗ[ℚ] ℚ) := by
  have key (o : hopf.Orientation) (i j : ℤ) := homology_rationalComplex hopf o i j
  obtain ⟨a1⟩ := key hopfOrientation 0 0
  obtain ⟨a2⟩ := key hopfOrientation 0 2
  obtain ⟨a3⟩ := key hopfOrientation 2 4
  obtain ⟨a4⟩ := key hopfOrientation 2 6
  obtain ⟨b1⟩ := key hopfOrientationNeg 0 0
  obtain ⟨b2⟩ := key hopfOrientationNeg 0 (-2)
  obtain ⟨b3⟩ := key hopfOrientationNeg (-2) (-4)
  obtain ⟨b4⟩ := key hopfOrientationNeg (-2) (-6)
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩, -⟩ := homology_hopf ℚ
  obtain ⟨⟨f1⟩, ⟨f2⟩, ⟨f3⟩, ⟨f4⟩, -⟩ := homology_hopf_neg ℚ
  exact ⟨⟨a1.trans e1⟩, ⟨a2.trans e2⟩, ⟨a3.trans e3⟩, ⟨a4.trans e4⟩, ⟨b1.trans f1⟩,
    ⟨b2.trans f2⟩, ⟨b3.trans f3⟩, ⟨b4.trans f4⟩⟩

/-- Value. The homology of the complex of the right-handed trefoil, with three positive
crossings, has Poincaré polynomial `q + q³ + t²q⁵ + t³q⁹`: a line in each of the bidegrees
`(0, 1)`, `(0, 3)`, `(2, 5)`, `(3, 9)`, and nothing in the bidegree `(3, 7)`, where the homology
with integer coefficients is `ℤ/2`. -/
theorem homology_rationalComplex_trefoil :
    Nonempty ((rationalComplex trefoil trefoilOrientation 1).homology 0 ≃ₗ[ℚ] ℚ) ∧
      Nonempty ((rationalComplex trefoil trefoilOrientation 3).homology 0 ≃ₗ[ℚ] ℚ) ∧
      Nonempty ((rationalComplex trefoil trefoilOrientation 5).homology 2 ≃ₗ[ℚ] ℚ) ∧
      Nonempty ((rationalComplex trefoil trefoilOrientation 9).homology 3 ≃ₗ[ℚ] ℚ) ∧
      Subsingleton ((rationalComplex trefoil trefoilOrientation 7).homology 3) := by
  have key (i j : ℤ) := homology_rationalComplex trefoil trefoilOrientation i j
  obtain ⟨a1⟩ := key 0 1
  obtain ⟨a2⟩ := key 0 3
  obtain ⟨a3⟩ := key 2 5
  obtain ⟨a4⟩ := key 3 9
  obtain ⟨a5⟩ := key 3 7
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩⟩ := homology_trefoil ℚ
  obtain ⟨e5⟩ := homology_trefoil_three_seven ℚ
  have h5 : Subsingleton (ℚ ⧸ Ideal.span {((2 : ℤ) : ℚ)}) := by
    rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]
    exact IsUnit.mk0 _ (by norm_num)
  exact ⟨⟨a1.trans e1⟩, ⟨a2.trans e2⟩, ⟨a3.trans e3⟩, ⟨a4.trans e4⟩,
    (a5.trans e5).toEquiv.subsingleton⟩

/-! ### The choice of the signs -/

/-- The differential of the source for a choice `sgn` of the signs of the edges of the cube: the
sum of the maps of the saddles over the edges of the cube, the edge that leaves the vertex `s` and
changes the crossing `c` taken with the sign `sgn s c`.  The coefficient of the labelling `y` in
the image of the labelling `x` is the sum over the crossings `c` of the sign `sgn x.state c`
times the entry `KhovanovB.edgeIncidence` of the map `m` or `Δ` of the saddle at `c`. -/
def signedDifferential (D : PD) (sgn : D.State → D.Crossing → ℤ) :
    (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D → ℚ) :=
  Matrix.vecMulLinear (Matrix.of fun x y : EnhancedState D =>
    ((∑ c : D.Crossing, sgn x.state c * edgeIncidence mulCoeff comulCoeff D c x y : ℤ) : ℚ))

/-- Link (the signs of the complex are an admissible choice). The signs `KhovanovB.edgeSign` are
`1` or `-1`, their two products around every square of the cube are opposite, and the
differential of `rationalComplex D o q` is the sum of the maps of the saddles with these
signs. -/
theorem rationalComplex_d_eq_signedDifferential_edgeSign (D : PD) (o : D.Orientation) (x y : ℕ)
    (hx : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = x)
    (hy : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = y) (q : ℤ) :
    (∀ (s : D.State) (c : D.Crossing), edgeSign s c = 1 ∨ edgeSign s c = -1) ∧
      (∀ (s : D.State) (c c' : D.Crossing), c ≠ c' → s c = false → s c' = false →
        edgeSign s c * edgeSign (Function.update s c true) c' =
          -(edgeSign s c' * edgeSign (Function.update s c' true) c)) ∧
      ∃ e : ∀ i, (rationalComplex D o q).X i ≃ₗ[ℚ] ↥(bracketPiece ℚ D (i + x) (q + 2 * x - y)),
        ∀ (i : ℤ) (c : (rationalComplex D o q).X i),
          ((e (i + 1) (((rationalComplex D o q).d i (i + 1)).hom c) :
              ↥(bracketPiece ℚ D (i + 1 + x) (q + 2 * x - y))) : EnhancedState D → ℚ) =
            signedDifferential D edgeSign (e i c : ↥(bracketPiece ℚ D (i + x) (q + 2 * x - y))) := by
  refine ⟨fun s c => neg_one_pow_eq_or ℤ _, fun s c c' hne hc hc' =>
    CubeCommutes.edgeSign_antisymm s hne hc hc', ?_⟩
  obtain ⟨e, he, -⟩ := exists_rationalComplex_equiv D o x y hx hy q
  exact ⟨e, he⟩

/-- Property (the choice of the signs is harmless). Let `sgn` be any choice of a sign `1` or `-1`
for every edge of the cube such that the two products around every square of the cube are
opposite.  Then the sum of the maps of the saddles with the signs `sgn` squares to zero, and the
complex that it forms on the spaces of `rationalComplex D o q` is isomorphic to
`rationalComplex D o q`: the spaces are identified so that the differential of the complex
becomes the sum with the signs `sgn`. -/
theorem exists_rationalComplex_equiv_of_signs (D : PD) (o : D.Orientation) (x y : ℕ)
    (hx : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = x)
    (hy : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = y) (q : ℤ)
    (sgn : D.State → D.Crossing → ℤ) (h1 : ∀ s c, sgn s c = 1 ∨ sgn s c = -1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn s c * sgn (Function.update s c true) c' =
        -(sgn s c' * sgn (Function.update s c' true) c)) :
    signedDifferential D sgn ∘ₗ signedDifferential D sgn = 0 ∧
      ∃ e : ∀ i, (rationalComplex D o q).X i ≃ₗ[ℚ] ↥(bracketPiece ℚ D (i + x) (q + 2 * x - y)),
        ∀ (i : ℤ) (c : (rationalComplex D o q).X i),
          ((e (i + 1) (((rationalComplex D o q).d i (i + 1)).hom c) :
              ↥(bracketPiece ℚ D (i + 1 + x) (q + 2 * x - y))) : EnhancedState D → ℚ) =
            signedDifferential D sgn (e i c : ↥(bracketPiece ℚ D (i + x) (q + 2 * x - y))) := by
  have h1' : ∀ s c, sgn s c * sgn s c = 1 := fun s c => by
    rcases h1 s c with h | h <;> rw [h] <;> norm_num
  refine ⟨LinearMap.ext fun f => edgeSum_edgeSum D.isPlanar sgn h1' hanti f, ?_⟩
  obtain ⟨e, he, -⟩ := exists_rationalComplex_equiv D o x y hx hy q
  obtain ⟨η, hη, h⟩ := exists_sign_mul_differential ℚ D sgn h1' hanti
  refine ⟨fun i => (e i).trans (signEquiv η hη _ _), fun i c => funext fun z => ?_⟩
  rw [LinearEquiv.trans_apply, signEquiv_apply, he i c]
  exact (h _ z).symm

/-- Value (another admissible choice). The signs that count the crossings with the 1-resolution
after the crossing that changes, where those of `rationalComplex` count the ones before it, give
a complex isomorphic to `rationalComplex D o q`. -/
theorem exists_rationalComplex_equiv_of_signs_after (D : PD) (o : D.Orientation) (x y : ℕ)
    (hx : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = x)
    (hy : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = y) (q : ℤ) :
    ∃ e : ∀ i, (rationalComplex D o q).X i ≃ₗ[ℚ] ↥(bracketPiece ℚ D (i + x) (q + 2 * x - y)),
      ∀ (i : ℤ) (c : (rationalComplex D o q).X i),
        ((e (i + 1) (((rationalComplex D o q).d i (i + 1)).hom c) :
            ↥(bracketPiece ℚ D (i + 1 + x) (q + 2 * x - y))) : EnhancedState D → ℚ) =
          signedDifferential D
            (fun s c => (-1) ^ (Finset.univ.filter fun k => c < k ∧ s k = true).card)
            (e i c : ↥(bracketPiece ℚ D (i + x) (q + 2 * x - y))) :=
  (exists_rationalComplex_equiv_of_signs D o x y hx hy q _ (fun _ _ => neg_one_pow_eq_or ℤ _)
    fun s _ _ hne hc hc' => afterSign_antisymm s hne hc hc').2

set_option maxRecDepth 100000 in
/-- The two ways around the square of the cube of the Hopf link diagram from `v₊ ⊗ v₊` at the
vertex `00` to the labelling `v₋` of the circle through the dart `0` of the second crossing at the
vertex `11`, without signs, add up to `2`. -/
theorem sum_edgeIncidence_hopf :
    ∑ y, (∑ c : hopf.Crossing, 1 * edgeIncidence mulCoeff comulCoeff hopf c
          (mk hopf (hst false false) [] []) y) *
        (∑ c : hopf.Crossing, 1 * edgeIncidence mulCoeff comulCoeff hopf c y
          (mk hopf (hst true true) [hd 1 0] [])) = 2 := by
  decide +kernel

/-- Non-example (a choice that is not admissible). With the sign `1` on every edge of the cube
of the Hopf link diagram the two products around the square agree, and the sum of the maps of the
saddles does not square to zero: the image of `v₊ ⊗ v₊` at the vertex `00` under its square has
the coefficient `2` at a labelling of the vertex `11`.  So no identification of the spaces of
`rationalComplex hopf hopfOrientation 4` with the spaces of the labellings carries its
differential to this sum. -/
theorem not_exists_rationalComplex_equiv_of_signs_one :
    signedDifferential hopf (fun _ _ => 1) (signedDifferential hopf (fun _ _ => 1)
        (Pi.single (mk hopf (hst false false) [] []) 1)) (mk hopf (hst true true) [hd 1 0] []) =
        2 ∧
      ¬ ∃ e : ∀ i, (rationalComplex hopf hopfOrientation 4).X i ≃ₗ[ℚ] ↥(bracketPiece ℚ hopf i 2),
        ∀ (i : ℤ) (c : (rationalComplex hopf hopfOrientation 4).X i),
          ((e (i + 1) (((rationalComplex hopf hopfOrientation 4).d i (i + 1)).hom c) :
              ↥(bracketPiece ℚ hopf (i + 1) 2)) : EnhancedState hopf → ℚ) =
            signedDifferential hopf (fun _ _ => 1) (e i c : ↥(bracketPiece ℚ hopf i 2)) := by
  have hval : signedDifferential hopf (fun _ _ => 1) (signedDifferential hopf (fun _ _ => 1)
      (Pi.single (mk hopf (hst false false) [] []) 1)) (mk hopf (hst true true) [hd 1 0] []) =
      2 := by
    show ∑ y, (∑ x, (Pi.single (mk hopf (hst false false) [] []) (1 : ℚ) : _ → ℚ) x *
        ((∑ c : hopf.Crossing, 1 * edgeIncidence mulCoeff comulCoeff hopf c x y : ℤ) : ℚ)) *
      ((∑ c : hopf.Crossing, 1 * edgeIncidence mulCoeff comulCoeff hopf c y
        (mk hopf (hst true true) [hd 1 0] []) : ℤ) : ℚ) = 2
    have hx : ∀ y : EnhancedState hopf,
        ∑ x, (Pi.single (mk hopf (hst false false) [] []) (1 : ℚ) : _ → ℚ) x *
          ((∑ c : hopf.Crossing, 1 * edgeIncidence mulCoeff comulCoeff hopf c x y : ℤ) : ℚ) =
        ((∑ c : hopf.Crossing, 1 * edgeIncidence mulCoeff comulCoeff hopf c
          (mk hopf (hst false false) [] []) y : ℤ) : ℚ) := fun y => by
      rw [Finset.sum_eq_single (mk hopf (hst false false) [] [])
        (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul]
    simp only [hx]
    have h2 := congrArg (Int.cast : ℤ → ℚ) sum_edgeIncidence_hopf
    rw [Int.cast_sum] at h2
    simp only [Int.cast_mul] at h2
    rw [h2]
    norm_num
  refine ⟨hval, ?_⟩
  rintro ⟨e, he⟩
  have hmem : (Pi.single (mk hopf (hst false false) [] []) (1 : ℚ) : EnhancedState hopf → ℚ) ∈
      bracketPiece ℚ hopf 0 2 := by
    intro z hz
    have hzx : z = mk hopf (hst false false) [] [] := by
      by_contra hne
      exact hz (Pi.single_eq_of_ne hne _)
    rw [hzx]
    decide
  have h0 := he 0 ((e 0).symm ⟨_, hmem⟩)
  rw [LinearEquiv.apply_symm_apply] at h0
  have h1 := he (0 + 1) (((rationalComplex hopf hopfOrientation 4).d 0 (0 + 1)).hom
    ((e 0).symm ⟨_, hmem⟩))
  rw [h0] at h1
  have hdd : ((rationalComplex hopf hopfOrientation 4).d (0 + 1) (0 + 1 + 1)).hom
      (((rationalComplex hopf hopfOrientation 4).d 0 (0 + 1)).hom ((e 0).symm ⟨_, hmem⟩)) = 0 := by
    have := (rationalComplex hopf hopfOrientation 4).d_comp_d 0 (0 + 1) (0 + 1 + 1)
    exact congrArg (fun f => f.hom ((e 0).symm ⟨_, hmem⟩)) this
  rw [hdd, map_zero] at h1
  have h2 := congrFun h1 (mk hopf (hst true true) [hd 1 0] [])
  rw [hval] at h2
  norm_num at h2

end RationalComplexSanity

end KhovanovB
