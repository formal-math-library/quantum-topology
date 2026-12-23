/-
Tests for the unnormalized and the normalized Khovanov complex over a commutative ring.
-/
import Canon.Khovanov.NormalizedComplex
import Canon.Khovanov.KhovanovComplex.Sanity

/-!
# Tests for the Khovanov complexes of a diagram over a ring

The modules of `KhovanovB.unnormalizedComplex` are the modules of the chains of each height and
degree, its differential is the Khovanov differential and its homology is
`KhovanovB.bracketHomology`; the modules of `KhovanovB.normalizedComplex` are those of the
unnormalized complex moved by the numbers of negative and positive crossings, and its homology
is `KhovanovB.homology`.  Over the integers the two complexes are `KhovanovB.bracketComplex` and
`KhovanovB.khovanovComplex`.  The tests compute ranks and homology for the curl with one
crossing of either sign, where the unnormalized complexes of the two curls differ and the
normalized ones agree with the round circle, and the homology of the trefoil over the integers,
over the field with two elements and over a general ring.
-/

namespace KhovanovB

namespace NormalizedComplexSanity

open Diagram Diagram.Example BasicSanity HomologySanity

/-! ### The unnormalized complex -/

/-- Link. The module of `unnormalizedComplex R D j` in place `r` is identified with the module
`KhovanovB.bracketPiece R D r j` of the chains of height `r` and degree `j`; under these
identifications the differential is the Khovanov differential `KhovanovB.differential`; and the
homology in place `r` is `KhovanovB.bracketHomology R D r j`. -/
theorem exists_unnormalizedComplex_equiv (R : Type) [CommRing R] (D : PD) (j : ℤ) :
    ∃ e : ∀ r, (unnormalizedComplex R D j).X r ≃ₗ[R] ↥(bracketPiece R D r j),
      (∀ (r : ℤ) (c : (unnormalizedComplex R D j).X r),
        ((e (r + 1) (((unnormalizedComplex R D j).d r (r + 1)).hom c) :
            ↥(bracketPiece R D (r + 1) j)) : EnhancedState D → R) =
          differential R D (e r c : ↥(bracketPiece R D r j))) ∧
      ∀ r, Nonempty ((unnormalizedComplex R D j).homology r ≃ₗ[R] bracketHomology R D r j) :=
  exists_ofPieces_bracketPiece_equiv_zero R j _ _

/-- Link. Over the integers the unnormalized complex is the Khovanov bracket
`KhovanovB.bracketComplex`. -/
theorem unnormalizedComplex_int (D : PD) (j : ℤ) :
    unnormalizedComplex ℤ D j = bracketComplex D j :=
  rfl

/-- Property. Over a non-zero ring the module in place `r` and degree `j` is free, of rank the
number of the enhanced states of height `r` and degree `j`. -/
theorem finrank_unnormalizedComplex_X (R : Type) [CommRing R] [Nontrivial R] (D : PD)
    (r j : ℤ) :
    Module.finrank R ((unnormalizedComplex R D j).X r) =
      ((Finset.univ : Finset (EnhancedState D)).val.map
        fun s => (s.height, s.qDegree)).count (r, j) := by
  obtain ⟨e, -, -⟩ := exists_unnormalizedComplex_equiv R D j
  rw [(e r).finrank_eq, finrank_bracketPiece]

/-- Value. The unnormalized complex of the curl with one positive crossing is `A ⊗ A → A{-1}`:
over a non-zero ring the module in place `0` has rank `4`, spread over the degrees `-2`, `0`,
`0`, `2`, and the module in place `1` has rank `2`, in the degrees `0` and `2`. -/
theorem finrank_unnormalizedComplex_kink (R : Type) [CommRing R] [Nontrivial R] :
    Module.finrank R ((unnormalizedComplex R kink (-2)).X 0) = 1 ∧
      Module.finrank R ((unnormalizedComplex R kink 0).X 0) = 2 ∧
      Module.finrank R ((unnormalizedComplex R kink 2).X 0) = 1 ∧
      Module.finrank R ((unnormalizedComplex R kink 0).X 1) = 1 ∧
      Module.finrank R ((unnormalizedComplex R kink 2).X 1) = 1 := by
  have h (r j : ℤ) := finrank_unnormalizedComplex_X R kink r j
  simp only [degrees_kink] at h
  exact ⟨(h 0 (-2)).trans (by decide), (h 0 0).trans (by decide), (h 0 2).trans (by decide),
    (h 1 0).trans (by decide), (h 1 2).trans (by decide)⟩

/-- Value. Over the field with two elements, the module of the curl with one positive crossing
in place `0` and degree `-2` is a line, spanned by the smoothing with both circles carrying
`X`. -/
theorem finrank_unnormalizedComplex_kink_zero_neg_two :
    Module.finrank (ZMod 2) ((unnormalizedComplex (ZMod 2) kink (-2)).X 0) = 1 :=
  (finrank_unnormalizedComplex_kink (ZMod 2)).1

/-- Value. The homology of the unnormalized complexes of the two curls, over any ring `R`.  For
the positive curl it is `R` in place `0` and the degrees `0` and `-2`, and zero in place `1`,
where the differential is the multiplication; for the negative curl it is `R` in place `1` and
the degrees `1` and `3`, and zero in place `0`.  The two differ, though both curls are diagrams
of the unknot: the unnormalized complex is not an invariant of the link. -/
theorem homology_unnormalizedComplex_kink (R : Type) [CommRing R] :
    Nonempty ((unnormalizedComplex R kink 0).homology 0 ≃ₗ[R] R) ∧
      Nonempty ((unnormalizedComplex R kink (-2)).homology 0 ≃ₗ[R] R) ∧
      Subsingleton ((unnormalizedComplex R kink 0).homology 1) ∧
      Nonempty ((unnormalizedComplex R kinkNeg 1).homology 1 ≃ₗ[R] R) ∧
      Nonempty ((unnormalizedComplex R kinkNeg 3).homology 1 ≃ₗ[R] R) ∧
      Subsingleton ((unnormalizedComplex R kinkNeg 1).homology 0) := by
  have key (D : PD) (r j : ℤ) := (exists_unnormalizedComplex_equiv R D j).choose_spec.2 r
  obtain ⟨a1⟩ := key kink 0 0
  obtain ⟨a2⟩ := key kink 0 (-2)
  obtain ⟨a3⟩ := key kink 1 0
  obtain ⟨a4⟩ := key kinkNeg 1 1
  obtain ⟨a5⟩ := key kinkNeg 1 3
  obtain ⟨a6⟩ := key kinkNeg 0 1
  obtain ⟨e1⟩ := bracketHomology_kink_0_0 R
  obtain ⟨e2⟩ := bracketHomology_kink_0_neg2 R
  have h3 := bracketHomology_kink_1_0 R
  obtain ⟨e4⟩ := bracketHomology_kinkNeg_1_1 R
  obtain ⟨e5⟩ := bracketHomology_kinkNeg_1_3 R
  have h6 := bracketHomology_kinkNeg_0_1 R
  exact ⟨⟨a1.trans e1⟩, ⟨a2.trans e2⟩, a3.toEquiv.subsingleton, ⟨a4.trans e4⟩, ⟨a5.trans e5⟩,
    a6.toEquiv.subsingleton⟩

/-- Value. Over the field with two elements, the homology of the unnormalized complex of the
positive curl in place `1` and degree `0` is zero. -/
theorem subsingleton_homology_unnormalizedComplex_kink :
    Subsingleton ((unnormalizedComplex (ZMod 2) kink 0).homology 1) :=
  (homology_unnormalizedComplex_kink (ZMod 2)).2.2.1

/-- Value (the ground ring matters). For the trefoil with three positive crossings, the homology
of the unnormalized complex in place `3` and degree `4` is `R / 2R` over any ring `R`; in place
`2` and degree `4` it is zero over the integers and a line over the field with two elements. -/
theorem homology_unnormalizedComplex_trefoil (R : Type) [CommRing R] :
    Nonempty ((unnormalizedComplex R trefoil 4).homology 3 ≃ₗ[R]
        R ⧸ Ideal.span {((2 : ℤ) : R)}) ∧
      Subsingleton ((unnormalizedComplex ℤ trefoil 4).homology 2) ∧
      Nonempty ((unnormalizedComplex (ZMod 2) trefoil 4).homology 2 ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨a1⟩ := (exists_unnormalizedComplex_equiv R trefoil 4).choose_spec.2 3
  obtain ⟨a2⟩ := (exists_unnormalizedComplex_equiv ℤ trefoil 4).choose_spec.2 2
  obtain ⟨a3⟩ := (exists_unnormalizedComplex_equiv (ZMod 2) trefoil 4).choose_spec.2 2
  obtain ⟨e1⟩ := bracketHomology_trefoil_3_4 R
  have h2 := bracketHomology_trefoil_2_4 ℤ fun x hx => by simpa using hx
  obtain ⟨e3⟩ := bracketHomology_trefoil_2_4_zmod
  exact ⟨⟨a1.trans e1⟩, a2.toEquiv.subsingleton, ⟨a3.trans e3⟩⟩

/-! ### The normalized complex -/

/-- Link. For a diagram with `x` negative and `y` positive crossings, the module of
`normalizedComplex R D o j` in place `r` is identified with the module
`KhovanovB.bracketPiece R D (r + x) (j + 2x - y)` of the chains of height `r + x` and degree
`j + 2x - y`; under these identifications the differential is the Khovanov differential
`KhovanovB.differential`; and the homology in place `r` is the Khovanov homology
`KhovanovB.homology R D o r j` of the oriented diagram. -/
theorem exists_normalizedComplex_equiv (R : Type) [CommRing R] (D : PD) (o : D.Orientation)
    (x y : ℕ)
    (hx : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = x)
    (hy : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = y) (j : ℤ) :
    ∃ e : ∀ r, (normalizedComplex R D o j).X r ≃ₗ[R] ↥(bracketPiece R D (r + x) (j + 2 * x - y)),
      (∀ (r : ℤ) (c : (normalizedComplex R D o j).X r),
        ((e (r + 1) (((normalizedComplex R D o j).d r (r + 1)).hom c) :
            ↥(bracketPiece R D (r + 1 + x) (j + 2 * x - y))) : EnhancedState D → R) =
          differential R D (e r c : ↥(bracketPiece R D (r + x) (j + 2 * x - y)))) ∧
      ∀ r, Nonempty ((normalizedComplex R D o j).homology r ≃ₗ[R] homology R D o r j) := by
  subst hx hy
  obtain ⟨e, he, hh⟩ := exists_ofPieces_bracketPiece_equiv R
    ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ)
    (j + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) -
      ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℤ))
    (bracketPiece_condition R D.isPlanar _ _).1 (bracketPiece_condition R D.isPlanar _ _).2
  refine ⟨e, he, fun r => ?_⟩
  obtain ⟨E⟩ := hh r
  exact ⟨E.trans (homologyEquiv R D o r j _ _ rfl (by ring)).symm⟩

/-- Link (the formula `C(D) = ⟦D⟧[-n₋]{n₊ - 2n₋}` of the source). For a diagram with `x`
negative and `y` positive crossings, the module of the normalized complex in place `r` and
degree `j` is identified with the module of the unnormalized complex in place `r + x` and degree
`j + 2x - y`, and the differentials of the two complexes correspond, without a sign. -/
theorem exists_normalizedComplex_equiv_unnormalizedComplex (R : Type) [CommRing R] (D : PD)
    (o : D.Orientation) (x y : ℕ)
    (hx : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = x)
    (hy : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = y) (j : ℤ) :
    ∃ e : ∀ r, (normalizedComplex R D o j).X r ≃ₗ[R]
        (unnormalizedComplex R D (j + 2 * x - y)).X (r + x),
      ∀ (r : ℤ) (c : (normalizedComplex R D o j).X r),
        e (r + 1) (((normalizedComplex R D o j).d r (r + 1)).hom c) =
          ((unnormalizedComplex R D (j + 2 * x - y)).d (r + x) (r + 1 + x)).hom (e r c) := by
  obtain ⟨e₁, h₁, -⟩ := exists_normalizedComplex_equiv R D o x y hx hy j
  obtain ⟨e₂, h₂, -⟩ := exists_unnormalizedComplex_equiv R D (j + 2 * x - y)
  have key (r s : ℤ) (h : r + 1 = s) (z : (unnormalizedComplex R D (j + 2 * x - y)).X r) :
      ((e₂ s (((unnormalizedComplex R D (j + 2 * x - y)).d r s).hom z) :
          ↥(bracketPiece R D s (j + 2 * x - y))) : EnhancedState D → R) =
        differential R D (e₂ r z : ↥(bracketPiece R D r (j + 2 * x - y))) := by
    subst h
    exact h₂ r z
  refine ⟨fun r => (e₁ r).trans (e₂ (r + x)).symm, fun r c => ?_⟩
  apply (e₂ (r + 1 + x)).injective
  apply Subtype.ext
  rw [key (r + x) (r + 1 + x) (by ring)]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact h₁ r c

/-- Link. Over the integers the normalized complex is the Khovanov complex
`KhovanovB.khovanovComplex` of the oriented diagram. -/
theorem normalizedComplex_int (D : PD) (o : D.Orientation) (j : ℤ) :
    normalizedComplex ℤ D o j = khovanovComplex D o j :=
  rfl

/-- Property. Over a non-zero ring the module of the normalized complex of a diagram with `x`
negative and `y` positive crossings in place `r` and degree `j` is free, of rank the number of
the enhanced states of height `r + x` and degree `j + 2x - y`. -/
theorem finrank_normalizedComplex_X (R : Type) [CommRing R] [Nontrivial R] (D : PD)
    (o : D.Orientation) (x y : ℕ)
    (hx : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = x)
    (hy : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = y)
    (r j : ℤ) :
    Module.finrank R ((normalizedComplex R D o j).X r) =
      ((Finset.univ : Finset (EnhancedState D)).val.map
        fun s => (s.height, s.qDegree)).count (r + x, j + 2 * x - y) := by
  obtain ⟨e, -, -⟩ := exists_normalizedComplex_equiv R D o x y hx hy j
  rw [(e r).finrank_eq, finrank_bracketPiece]

/-- Property. The homology of the normalized complex of an oriented diagram is its Khovanov
homology `KhovanovB.homology` over the ring. -/
theorem homology_normalizedComplex (R : Type) [CommRing R] (D : PD) (o : D.Orientation)
    (r j : ℤ) : Nonempty ((normalizedComplex R D o j).homology r ≃ₗ[R] homology R D o r j) := by
  obtain ⟨-, -, h⟩ := exists_normalizedComplex_equiv R D o _ _ rfl rfl j
  exact h r

/-- Value. The normalized complex of the curl with one negative crossing, where `x = 1` and
`y = 0`, is `A → A ⊗ A` in the places `-1` and `0`: over a non-zero ring the module in place
`-1` has rank `2`, in the degrees `-3` and `-1`, and the module in place `0` has rank `4`,
spread over the degrees `-3`, `-1`, `-1`, `1`. -/
theorem finrank_normalizedComplex_kinkNeg (R : Type) [CommRing R] [Nontrivial R] :
    Module.finrank R ((normalizedComplex R kinkNeg kinkNegOrientation (-3)).X (-1)) = 1 ∧
      Module.finrank R ((normalizedComplex R kinkNeg kinkNegOrientation (-1)).X (-1)) = 1 ∧
      Module.finrank R ((normalizedComplex R kinkNeg kinkNegOrientation (-3)).X 0) = 1 ∧
      Module.finrank R ((normalizedComplex R kinkNeg kinkNegOrientation (-1)).X 0) = 2 ∧
      Module.finrank R ((normalizedComplex R kinkNeg kinkNegOrientation 1).X 0) = 1 := by
  obtain ⟨-, -, hn, hp⟩ := KhovanovComplexSanity.card_sign_kink
  have h (r j : ℤ) :=
    finrank_normalizedComplex_X R kinkNeg kinkNegOrientation 1 0 hn hp r j
  simp only [degrees_kinkNeg] at h
  exact ⟨(h (-1) (-3)).trans (by decide), (h (-1) (-1)).trans (by decide),
    (h 0 (-3)).trans (by decide), (h 0 (-1)).trans (by decide), (h 0 1).trans (by decide)⟩

/-- Value. Over the field with two elements, the module of the curl with one negative crossing
in place `-1` and degree `-3` is a line, spanned by the circle of the first smoothing carrying
`X`: it is the module of the unnormalized complex in place `0` and degree `-1`. -/
theorem finrank_normalizedComplex_kinkNeg_neg_one_neg_three :
    Module.finrank (ZMod 2)
      ((normalizedComplex (ZMod 2) kinkNeg kinkNegOrientation (-3)).X (-1)) = 1 :=
  (finrank_normalizedComplex_kinkNeg (ZMod 2)).1

/-- Value. Over any ring `R` the homology of the normalized complexes of the two curls is that
of the round circle, `R` in the places and degrees `(0, 1)` and `(0, -1)`: the normalization
makes the homology invariant under the first Reidemeister move.  In place `1` and degree `1` the
positive curl has no homology. -/
theorem homology_normalizedComplex_kink (R : Type) [CommRing R] :
    Nonempty ((normalizedComplex R kink kinkOrientation 1).homology 0 ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R kink kinkOrientation (-1)).homology 0 ≃ₗ[R] R) ∧
      Subsingleton ((normalizedComplex R kink kinkOrientation 1).homology 1) ∧
      Nonempty ((normalizedComplex R kinkNeg kinkNegOrientation 1).homology 0 ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R kinkNeg kinkNegOrientation (-1)).homology 0 ≃ₗ[R] R) ∧
      Subsingleton ((normalizedComplex R kinkNeg kinkNegOrientation (-1)).homology (-1)) := by
  obtain ⟨a1⟩ := homology_normalizedComplex R kink kinkOrientation 0 1
  obtain ⟨a2⟩ := homology_normalizedComplex R kink kinkOrientation 0 (-1)
  obtain ⟨a3⟩ := homology_normalizedComplex R kink kinkOrientation 1 1
  obtain ⟨a4⟩ := homology_normalizedComplex R kinkNeg kinkNegOrientation 0 1
  obtain ⟨a5⟩ := homology_normalizedComplex R kinkNeg kinkNegOrientation 0 (-1)
  obtain ⟨a6⟩ := homology_normalizedComplex R kinkNeg kinkNegOrientation (-1) (-1)
  obtain ⟨⟨e1⟩, ⟨e2⟩, -, h3, -⟩ := homology_kink R
  obtain ⟨e4⟩ := homology_kinkNeg_zero_one R
  obtain ⟨⟨e5⟩, -, h6, -⟩ := homology_kinkNeg R
  exact ⟨⟨a1.trans e1⟩, ⟨a2.trans e2⟩, a3.toEquiv.subsingleton, ⟨a4.trans e4⟩, ⟨a5.trans e5⟩,
    a6.toEquiv.subsingleton⟩

/-- Value. Over the field with two elements, the homology of the normalized complex of the
positive curl in place `1` and degree `1` is zero. -/
theorem subsingleton_homology_normalizedComplex_kink :
    Subsingleton ((normalizedComplex (ZMod 2) kink kinkOrientation 1).homology 1) :=
  (homology_normalizedComplex_kink (ZMod 2)).2.2.1

/-- Value. The homology of the normalized complex of the Hopf link diagram over any ring `R`.
With two positive crossings it is `R` in `(0, 0)`, `(0, 2)`, `(2, 4)`, `(2, 6)`; with two
negative crossings it is `R` in `(0, 0)`, `(0, -2)`, `(-2, -4)`, `(-2, -6)`. -/
theorem homology_normalizedComplex_hopf (R : Type) [CommRing R] :
    Nonempty ((normalizedComplex R hopf hopfOrientation 0).homology 0 ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R hopf hopfOrientation 2).homology 0 ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R hopf hopfOrientation 4).homology 2 ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R hopf hopfOrientation 6).homology 2 ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R hopf hopfOrientationNeg 0).homology 0 ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R hopf hopfOrientationNeg (-2)).homology 0 ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R hopf hopfOrientationNeg (-4)).homology (-2) ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R hopf hopfOrientationNeg (-6)).homology (-2) ≃ₗ[R] R) := by
  have key (o : hopf.Orientation) (r j : ℤ) := homology_normalizedComplex R hopf o r j
  obtain ⟨a1⟩ := key hopfOrientation 0 0
  obtain ⟨a2⟩ := key hopfOrientation 0 2
  obtain ⟨a3⟩ := key hopfOrientation 2 4
  obtain ⟨a4⟩ := key hopfOrientation 2 6
  obtain ⟨b1⟩ := key hopfOrientationNeg 0 0
  obtain ⟨b2⟩ := key hopfOrientationNeg 0 (-2)
  obtain ⟨b3⟩ := key hopfOrientationNeg (-2) (-4)
  obtain ⟨b4⟩ := key hopfOrientationNeg (-2) (-6)
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩, -⟩ := homology_hopf R
  obtain ⟨⟨f1⟩, ⟨f2⟩, ⟨f3⟩, ⟨f4⟩, -⟩ := homology_hopf_neg R
  exact ⟨⟨a1.trans e1⟩, ⟨a2.trans e2⟩, ⟨a3.trans e3⟩, ⟨a4.trans e4⟩, ⟨b1.trans f1⟩,
    ⟨b2.trans f2⟩, ⟨b3.trans f3⟩, ⟨b4.trans f4⟩⟩

/-- Value (the ground ring matters). The homology of the normalized complex of the right-handed
trefoil over a ring `R` is `R` in `(0, 1)`, `(0, 3)`, `(2, 5)`, `(3, 9)` and `R / 2R` in
`(3, 7)`; over the field with two elements there is one more line, in `(2, 7)`. -/
theorem homology_normalizedComplex_trefoil (R : Type) [CommRing R] :
    Nonempty ((normalizedComplex R trefoil trefoilOrientation 1).homology 0 ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R trefoil trefoilOrientation 3).homology 0 ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R trefoil trefoilOrientation 5).homology 2 ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R trefoil trefoilOrientation 9).homology 3 ≃ₗ[R] R) ∧
      Nonempty ((normalizedComplex R trefoil trefoilOrientation 7).homology 3 ≃ₗ[R]
        R ⧸ Ideal.span {((2 : ℤ) : R)}) ∧
      Nonempty ((normalizedComplex (ZMod 2) trefoil trefoilOrientation 7).homology 2 ≃ₗ[ZMod 2]
        ZMod 2) := by
  have key (r j : ℤ) := homology_normalizedComplex R trefoil trefoilOrientation r j
  obtain ⟨a1⟩ := key 0 1
  obtain ⟨a2⟩ := key 0 3
  obtain ⟨a3⟩ := key 2 5
  obtain ⟨a4⟩ := key 3 9
  obtain ⟨a5⟩ := key 3 7
  obtain ⟨a6⟩ := homology_normalizedComplex (ZMod 2) trefoil trefoilOrientation 2 7
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩⟩ := homology_trefoil R
  obtain ⟨e5⟩ := homology_trefoil_three_seven R
  obtain ⟨⟨e6⟩, -⟩ := homology_trefoil_zmod_two
  exact ⟨⟨a1.trans e1⟩, ⟨a2.trans e2⟩, ⟨a3.trans e3⟩, ⟨a4.trans e4⟩, ⟨a5.trans e5⟩,
    ⟨a6.trans e6⟩⟩

end NormalizedComplexSanity

end KhovanovB
