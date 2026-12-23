/-
Tests for reduced Khovanov homology with integer coefficients.
-/
import Canon.Khovanov.ReducedKhovanov
import Canon.Khovanov.Reduced.Sanity
import Canon.Lemmas.Homology.Subquotient

/-!
# Tests for reduced Khovanov homology with integer coefficients

* The group is `KhovanovB.reducedHomology` over the integers.
* The subcomplex model.  For a planar diagram the chains supported on the enhanced states
  whose marked circle carries the label of degree `-1` form a subcomplex of the Khovanov
  complex, and its homology in height `a` and degree `b - 1` is the reduced homology in height
  `a` and degree `b`: in the bigrading of an oriented diagram, the reduced group of bidegree
  `(i, j)` is the homology of the subcomplex in bidegree `(i, j - 1)`.
* Values: the round circle, two disjoint circles, the two diagrams of the unknot with one
  crossing, the Hopf link with both orientations and with either marked component, the two
  trefoils.
* It does not depend on the orientation of a diagram of a knot, nor on the code of the diagram,
  nor, for the trefoil, on the marked arc; for the split link of the trefoil and the unknot it
  depends on the marked component.
* Summed over all bidegrees it is infinite cyclic for the diagrams of the unknot and is not for
  the Hopf link and the trefoils.
-/

namespace KhovanovB

namespace ReducedKhovanovSanity

open Diagram ReducedSanity

open scoped DirectSum

/-! ### The definition -/

/-- The reduced Khovanov homology with integer coefficients is the reduced homology over the
ring of integers. -/
theorem reducedKhovanovHomology_eq (D : PD) (o : D.Orientation) (p : D.Edge) (i j : ℤ) :
    reducedKhovanovHomology D o p i j = reducedHomology ℤ D o p i j :=
  rfl

/-! ### The subcomplex model -/

/-- The chains of the Khovanov complex over the integers of height `a` and degree `b` that are
supported on the enhanced states whose marked circle carries the label `x`, of degree `-1`. -/
def minusPiece (D : PD) (p : D.Edge) (a b : ℤ) : Submodule ℤ (EnhancedState D → ℤ) where
  carrier := {f | ∀ x, f x ≠ 0 →
    x.label (D.circleOf x.state p) = true ∧ x.height = a ∧ x.qDegree = b}
  add_mem' := by
    intro f g hf hg x hx
    by_cases h : f x = 0
    · exact hg x (by simpa [h] using hx)
    · exact hf x h
  zero_mem' := by
    intro x hx
    exact absurd rfl hx
  smul_mem' := by
    intro r f hf x hx
    exact hf x (fun h => hx (by simp [h]))

/-- The homology in height `a` and degree `b` of the chains of the Khovanov complex supported on
the enhanced states whose marked circle is labelled `x`: the cycles of the Khovanov differential
among these chains of height `a` and degree `b`, modulo the boundaries of such chains of height
`a - 1`. -/
def minusHomology (D : PD) (p : D.Edge) (a b : ℤ) : Type :=
  ↥(LinearMap.ker (differential ℤ D) ⊓ minusPiece D p a b) ⧸
    ((minusPiece D p (a - 1) b).map (differential ℤ D)).comap
      (LinearMap.ker (differential ℤ D) ⊓ minusPiece D p a b).subtype
deriving AddCommGroup, Module ℤ

/-- Extension of a chain of the reduced complex to the Khovanov complex: the coefficient of an
enhanced state whose marked circle is labelled `1` is moved to the state with the marked circle
relabelled `x`, and the states whose marked circle is labelled `1` get the coefficient zero. -/
def extendMinus (D : PD) (p : D.Edge) : (ReducedState D p → ℤ) →ₗ[ℤ] (EnhancedState D → ℤ) where
  toFun f y := if h : ¬ y.label (D.circleOf y.state p) = false then
    f ((markXEquiv D p).symm ⟨y, h⟩) else 0
  map_add' f g := by
    funext y
    by_cases h : ¬ y.label (D.circleOf y.state p) = false
    · simp only [dif_pos h, Pi.add_apply]
    · simp only [dif_neg h, Pi.add_apply, add_zero]
  map_smul' r f := by
    funext y
    by_cases h : ¬ y.label (D.circleOf y.state p) = false
    · simp only [dif_pos h, Pi.smul_apply, RingHom.id_apply]
    · simp only [dif_neg h, Pi.smul_apply, RingHom.id_apply, smul_zero]

/-- The extended chain has the old coefficient at the relabelled state. -/
theorem extendMinus_markX {D : PD} {p : D.Edge} (f : ReducedState D p → ℤ)
    (x : ReducedState D p) : extendMinus D p f (markX x) = f x := by
  have h : ¬ (markX x).label (D.circleOf (markX x).state p) = false := by simp [markX_label]
  show (if h : ¬ (markX x).label (D.circleOf (markX x).state p) = false then
    f ((markXEquiv D p).symm ⟨markX x, h⟩) else 0) = f x
  rw [dif_pos h]
  exact congrArg f ((markXEquiv D p).symm_apply_apply x)

/-- The extended chain vanishes at the states whose marked circle is labelled `1`. -/
theorem extendMinus_of_label {D : PD} {p : D.Edge} (f : ReducedState D p → ℤ)
    (y : EnhancedState D) (hy : y.label (D.circleOf y.state p) = false) :
    extendMinus D p f y = 0 :=
  dif_neg (not_not.2 hy)

/-- Every enhanced state whose marked circle is labelled `x` is obtained by relabelling. -/
theorem exists_markX {D : PD} {p : D.Edge} (y : EnhancedState D)
    (hy : ¬ y.label (D.circleOf y.state p) = false) : ∃ x : ReducedState D p, markX x = y :=
  ⟨(markXEquiv D p).symm ⟨y, hy⟩, congrArg Subtype.val ((markXEquiv D p).apply_symm_apply ⟨y, hy⟩)⟩

/-- The extension is injective. -/
theorem extendMinus_injective (D : PD) (p : D.Edge) : Function.Injective (extendMinus D p) := by
  intro f g h
  funext x
  rw [← extendMinus_markX f x, ← extendMinus_markX g x, h]

/-- For a planar diagram the extension is a chain map from the reduced complex to the Khovanov
complex: the relabelled states span a subcomplex, on which the Khovanov differential has the
coefficients of the reduced differential. -/
theorem differential_extendMinus {D : PD} (hD : D.IsPlanar) (p : D.Edge)
    (f : ReducedState D p → ℤ) :
    differential ℤ D (extendMinus D p f) = extendMinus D p (reducedDifferential ℤ D p f) := by
  funext y
  rw [differential_apply, sum_enhancedState_eq D p]
  by_cases hy : y.label (D.circleOf y.state p) = false
  · rw [extendMinus_of_label _ y hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [extendMinus_of_label f x.1 x.2, zero_mul, zero_add,
      incidence_eq_zero_of_marked hD p (markX x) y (markX_label x) hy, Int.cast_zero, mul_zero]
  · obtain ⟨y', rfl⟩ := exists_markX y hy
    rw [extendMinus_markX, reducedDifferential_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [extendMinus_of_label f x.1 x.2, zero_mul, zero_add, extendMinus_markX,
      incidence_markX hD p x y']

/-- The extension carries the chains of height `a` and degree `b` of the reduced complex onto the
chains of height `a` and degree `b - 1` supported on the relabelled states: the relabelling
lowers the degree of a state by two, and the degree in the reduced complex is the degree of the
state lowered by one. -/
theorem map_extendMinus_reducedPiece (D : PD) (p : D.Edge) (a b : ℤ) :
    (reducedPiece ℤ D p a b).map (extendMinus D p) = minusPiece D p a (b - 1) := by
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩ y hy
    by_cases hl : y.label (D.circleOf y.state p) = false
    · exact absurd (extendMinus_of_label f y hl) hy
    · obtain ⟨x, rfl⟩ := exists_markX y hl
      rw [extendMinus_markX] at hy
      obtain ⟨h1, h2⟩ := hf x hy
      refine ⟨markX_label x, by rw [markX_height, h1], ?_⟩
      rw [markX_qDegree]
      omega
  · intro hg
    refine ⟨fun x => g (markX x), fun x hx => ?_, ?_⟩
    · obtain ⟨-, h1, h2⟩ := hg (markX x) hx
      rw [markX_height] at h1
      rw [markX_qDegree] at h2
      exact ⟨h1, by omega⟩
    · funext y
      by_cases hl : y.label (D.circleOf y.state p) = false
      · rw [extendMinus_of_label _ y hl]
        by_contra hy
        have := (hg y (Ne.symm hy)).1
        rw [hl] at this
        exact Bool.false_ne_true this
      · obtain ⟨x, rfl⟩ := exists_markX y hl
        exact extendMinus_markX _ x

/-- **The two models of the reduced complex have the same homology.**  For a planar diagram the
homology of the reduced complex in height `a` and degree `b` is the homology, in height `a` and
degree `b - 1`, of the subcomplex of the Khovanov complex spanned by the enhanced states whose
marked circle is labelled `x`. -/
theorem reducedBracketHomology_linearEquiv_minusHomology {D : PD} (hD : D.IsPlanar) (p : D.Edge)
    (a b : ℤ) :
    Nonempty (reducedBracketHomology ℤ D p a b ≃ₗ[ℤ] minusHomology D p a (b - 1)) := by
  have h := Submodule.nonempty_subquotient_linearEquiv_of_injective (differential ℤ D)
    (reducedDifferential ℤ D p) (extendMinus D p) (extendMinus_injective D p)
    (differential_extendMinus hD p) (reducedPiece ℤ D p a b) (reducedPiece ℤ D p (a - 1) b)
  rw [map_extendMinus_reducedPiece, map_extendMinus_reducedPiece] at h
  exact h

/-- **The subcomplex model with its degrees raised by one.**  For a planar diagram with the
orientation `o`, with `n₊` positive and `n₋` negative crossings, the reduced Khovanov homology of
bidegree `(i, j)` is the homology in bidegree `(i, j - 1)` of the subcomplex of the Khovanov
complex of the oriented diagram spanned by the enhanced states whose marked circle carries the
label of degree `-1`, that is, its homology in height `i + n₋` and degree
`j - 1 - n₊ + 2 n₋`. -/
theorem reducedKhovanovHomology_linearEquiv_minusHomology {D : PD} (hD : D.IsPlanar)
    (o : D.Orientation) (p : D.Edge) (i j : ℤ) :
    Nonempty (reducedKhovanovHomology D o p i j ≃ₗ[ℤ]
      minusHomology D p (i + nNeg D o) (j - 1 - nPos D o + 2 * nNeg D o)) := by
  have h := reducedBracketHomology_linearEquiv_minusHomology hD p (i + nNeg D o)
    (j - nPos D o + 2 * nNeg D o)
  rw [show j - nPos D o + 2 * nNeg D o - 1 = j - 1 - nPos D o + 2 * nNeg D o by ring] at h
  exact h

/-! ### Values -/

/-- Value. The round circle, with either orientation: the reduced Khovanov homology is infinite
cyclic in bidegree `(0, 0)` and zero in every other bidegree. -/
theorem reducedKhovanovHomology_unknot (o : Example.unknot.Orientation) :
    Nonempty (reducedKhovanovHomology Example.unknot o unknotArc 0 0 ≃ₗ[ℤ] ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 0) →
        Subsingleton (reducedKhovanovHomology Example.unknot o unknotArc i j) :=
  reducedHomology_unknot_zero_zero ℤ o

/-- Value. Two disjoint circles, marked on one of them: infinite cyclic in the bidegrees `(0, 1)`
and `(0, -1)`, the two degrees of the labels of the circle that is not marked, and zero
elsewhere. -/
theorem reducedKhovanovHomology_unlinkTwo (o : (Example.unlink 2).Orientation) :
    Nonempty (reducedKhovanovHomology (Example.unlink 2) o unlinkTwoArc 0 1 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (reducedKhovanovHomology (Example.unlink 2) o unlinkTwoArc 0 (-1) ≃ₗ[ℤ] ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 1) → (i, j) ≠ (0, -1) →
        Subsingleton (reducedKhovanovHomology (Example.unlink 2) o unlinkTwoArc i j) :=
  ⟨nonempty_linearEquiv_of_unique (reducedHomology_unlinkTwo ℤ o 0 1) 0 (by decide),
    nonempty_linearEquiv_of_unique (reducedHomology_unlinkTwo ℤ o 0 (-1)) 1 (by decide),
    fun i j h₁ h₂ => subsingleton_of_forall_ne (reducedHomology_unlinkTwo ℤ o i j) fun a => by
      fin_cases a
      · exact fun h' => h₁ h'.symm
      · exact fun h' => h₂ h'.symm⟩

/-- Value. The diagram of the unknot with one positive crossing has the reduced Khovanov
homology of the round circle: infinite cyclic in bidegree `(0, 0)` and zero elsewhere.  Here the
shift by the number of positive crossings enters. -/
theorem reducedKhovanovHomology_kink :
    Nonempty (reducedKhovanovHomology Example.kink Example.kinkOrientation kinkArc 0 0 ≃ₗ[ℤ] ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 0) →
        Subsingleton (reducedKhovanovHomology Example.kink Example.kinkOrientation kinkArc i j) :=
  reducedHomology_kink_zero_zero ℤ

/-- Value. The diagram of the unknot with one negative crossing has the reduced Khovanov
homology of the round circle as well.  Here the shifts by the number of negative crossings
enter. -/
theorem reducedKhovanovHomology_kinkNeg :
    Nonempty (reducedKhovanovHomology Example.kinkNeg Example.kinkNegOrientation kinkNegArc 0 0
        ≃ₗ[ℤ] ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 0) →
        Subsingleton
          (reducedKhovanovHomology Example.kinkNeg Example.kinkNegOrientation kinkNegArc i j) :=
  reducedHomology_kinkNeg_zero_zero ℤ

/-- Value. The Hopf link with two positive crossings: infinite cyclic in the bidegrees `(0, 1)`
and `(2, 5)` and zero elsewhere. -/
theorem reducedKhovanovHomology_hopf :
    Nonempty (reducedKhovanovHomology Example.hopf Example.hopfOrientation hopfArc 0 1 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (reducedKhovanovHomology Example.hopf Example.hopfOrientation hopfArc 2 5
        ≃ₗ[ℤ] ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 1) → (i, j) ≠ (2, 5) →
        Subsingleton (reducedKhovanovHomology Example.hopf Example.hopfOrientation hopfArc i j) :=
  ⟨nonempty_linearEquiv_of_unique (reducedHomology_hopf ℤ 0 1) 1 (by decide),
    nonempty_linearEquiv_of_unique (reducedHomology_hopf ℤ 2 5) 0 (by decide),
    fun i j h₁ h₂ => subsingleton_of_forall_ne (reducedHomology_hopf ℤ i j) fun a => by
      fin_cases a
      · exact fun h' => h₂ h'.symm
      · exact fun h' => h₁ h'.symm⟩

/-- Value. The Hopf link with one component reversed, so that both crossings are negative:
infinite cyclic in the bidegrees `(0, -1)` and `(-2, -5)` and zero elsewhere.  The orientation of
a link with several components matters. -/
theorem reducedKhovanovHomology_hopfNeg :
    Nonempty (reducedKhovanovHomology Example.hopf Example.hopfOrientationNeg hopfArc 0 (-1)
        ≃ₗ[ℤ] ℤ) ∧
      Nonempty (reducedKhovanovHomology Example.hopf Example.hopfOrientationNeg hopfArc (-2) (-5)
        ≃ₗ[ℤ] ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, -1) → (i, j) ≠ (-2, -5) →
        Subsingleton
          (reducedKhovanovHomology Example.hopf Example.hopfOrientationNeg hopfArc i j) :=
  ⟨nonempty_linearEquiv_of_unique (reducedHomology_hopfNeg ℤ 0 (-1)) 0 (by decide),
    nonempty_linearEquiv_of_unique (reducedHomology_hopfNeg ℤ (-2) (-5)) 1 (by decide),
    fun i j h₁ h₂ => subsingleton_of_forall_ne (reducedHomology_hopfNeg ℤ i j) fun a => by
      fin_cases a
      · exact fun h' => h₁ h'.symm
      · exact fun h' => h₂ h'.symm⟩

/-- Value. The right-handed trefoil: infinite cyclic in the bidegrees `(0, 2)`, `(2, 6)` and
`(3, 8)` and zero elsewhere. -/
theorem reducedKhovanovHomology_trefoilRight :
    Nonempty (reducedKhovanovHomology Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc 0 2 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (reducedKhovanovHomology Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc 2 6 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (reducedKhovanovHomology Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc 3 8 ≃ₗ[ℤ] ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 2) → (i, j) ≠ (2, 6) → (i, j) ≠ (3, 8) →
        Subsingleton (reducedKhovanovHomology Example.trefoilRight
          Example.trefoilRightOrientation trefoilRightArc i j) :=
  reducedHomology_trefoilRight_values ℤ

/-- Value. The left-handed trefoil: infinite cyclic in the bidegrees `(0, -2)`, `(-2, -6)` and
`(-3, -8)` and zero elsewhere. -/
theorem reducedKhovanovHomology_trefoilLeft :
    Nonempty (reducedKhovanovHomology Example.trefoilLeft Example.trefoilLeftOrientation
        trefoilLeftArc 0 (-2) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (reducedKhovanovHomology Example.trefoilLeft Example.trefoilLeftOrientation
        trefoilLeftArc (-2) (-6) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (reducedKhovanovHomology Example.trefoilLeft Example.trefoilLeftOrientation
        trefoilLeftArc (-3) (-8) ≃ₗ[ℤ] ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, -2) → (i, j) ≠ (-2, -6) → (i, j) ≠ (-3, -8) →
        Subsingleton (reducedKhovanovHomology Example.trefoilLeft
          Example.trefoilLeftOrientation trefoilLeftArc i j) :=
  reducedHomology_trefoilLeft_values ℤ

/-- The bigrading tells the trefoil from its mirror image: in bidegree `(3, 8)` the group of the
right-handed trefoil is infinite cyclic and that of the left-handed trefoil is zero. -/
theorem reducedKhovanovHomology_trefoil_three_eight :
    Nonempty (reducedKhovanovHomology Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc 3 8 ≃ₗ[ℤ] ℤ) ∧
      Subsingleton (reducedKhovanovHomology Example.trefoilLeft Example.trefoilLeftOrientation
        trefoilLeftArc 3 8) :=
  reducedHomology_trefoil_three_eight ℤ

/-! ### The orientation, the code and the marked point -/

/-- For a diagram of a knot, a diagram with one component, the reduced Khovanov homology does not
depend on the orientation. -/
theorem reducedKhovanovHomology_orientation (D : PD) (h1 : D.numComponentsB = 1)
    (o o' : D.Orientation) (p : D.Edge) (i j : ℤ) :
    Nonempty (reducedKhovanovHomology D o p i j ≃ₗ[ℤ] reducedKhovanovHomology D o' p i j) :=
  reducedHomology_orientation ℤ D h1 o o' p i j

/-- The reduced Khovanov homology does not depend on the code of a planar diagram: renumbering
the crossings and turning the numbering of the four ends at each crossing, with the orientation
and the marked arc carried along, gives an isomorphic group in every bidegree. -/
theorem reducedKhovanovHomology_relabel {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r) (hD : D.IsPlanar) (o : D.Orientation)
    (p : D.Edge) (i j : ℤ) :
    Nonempty (reducedKhovanovHomology D' (h.mapOrientation o) (h.edgeMap p) i j ≃ₗ[ℤ]
      reducedKhovanovHomology D o p i j) :=
  reducedHomology_relabel ℤ h hD o p i j

/-- For the right-handed trefoil the marked point may sit on any arc of the diagram: the group is
the same in every bidegree. -/
theorem reducedKhovanovHomology_trefoilRight_arc (p : Example.trefoilRight.Edge) (i j : ℤ) :
    Nonempty (reducedKhovanovHomology Example.trefoilRight Example.trefoilRightOrientation p i j
        ≃ₗ[ℤ]
      reducedKhovanovHomology Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc i j) :=
  reducedHomology_trefoilRight_arc ℤ p i j

/-- For the Hopf link the two components give the same groups: marking the other component does
not change the reduced Khovanov homology. -/
theorem reducedKhovanovHomology_hopf_marked (i j : ℤ) :
    Nonempty (reducedKhovanovHomology Example.hopf Example.hopfOrientation hopfArc i j ≃ₗ[ℤ]
      reducedKhovanovHomology Example.hopf Example.hopfOrientation hopfOtherArc i j) :=
  reducedHomology_hopf_marked ℤ i j

/-- **The marked component matters.**  For the split link of the right-handed trefoil and the
unknot, the group of bidegree `(3, 7)` is infinite cyclic when the marked point is on the trefoil
and is killed by `2` when it is on the unknot: the two groups are not isomorphic.  With integer
coefficients the reduced homology of a link depends on the component that carries the marked
point. -/
theorem reducedKhovanovHomology_trefoilRightCircle :
    Nonempty (reducedKhovanovHomology trefoilRightCircle trefoilRightCircleOrientation
        trefoilRightCircleArc 3 7 ≃ₗ[ℤ] ℤ) ∧
      (∀ x : reducedKhovanovHomology trefoilRightCircle trefoilRightCircleOrientation
        trefoilRightCircleLoopArc 3 7, (2 : ℤ) • x = 0) ∧
      ¬ Nonempty (reducedKhovanovHomology trefoilRightCircle trefoilRightCircleOrientation
          trefoilRightCircleArc 3 7 ≃+
        reducedKhovanovHomology trefoilRightCircle trefoilRightCircleOrientation
          trefoilRightCircleLoopArc 3 7) :=
  ⟨nonempty_linearEquiv_of_unique (reducedHomology_trefoilRightCircle ℤ 3 7) 5 (by decide),
    two_smul_reducedHomology_trefoilRightCircle_loop ℤ,
    not_nonempty_reducedHomology_trefoilRightCircle_addEquiv⟩

/-! ### Without the gradings -/

/-- Summed over all bidegrees, the reduced Khovanov homology of a planar diagram is the homology
of the whole reduced complex: the cycles of the reduced differential modulo its boundaries. -/
theorem directSum_reducedKhovanovHomology_linearEquiv {D : PD} (hD : D.IsPlanar)
    (o : D.Orientation) (p : D.Edge) :
    Nonempty ((⨁ q : ℤ × ℤ, reducedKhovanovHomology D o p q.1 q.2) ≃ₗ[ℤ]
      (↥(LinearMap.ker (reducedDifferential ℤ D p)) ⧸
        (LinearMap.range (reducedDifferential ℤ D p)).submoduleOf
          (LinearMap.ker (reducedDifferential ℤ D p)))) :=
  directSum_reducedHomology_linearEquiv ℤ hD o p

/-- Summed over all bidegrees, the reduced Khovanov homology is infinite cyclic for the round
circle and for the two diagrams of the unknot with one crossing. -/
theorem directSum_reducedKhovanovHomology_unknot (o : Example.unknot.Orientation) :
    Nonempty ((⨁ q : ℤ × ℤ, reducedKhovanovHomology Example.unknot o unknotArc q.1 q.2) ≃+ ℤ) ∧
      Nonempty ((⨁ q : ℤ × ℤ,
        reducedKhovanovHomology Example.kink Example.kinkOrientation kinkArc q.1 q.2) ≃+ ℤ) ∧
      Nonempty ((⨁ q : ℤ × ℤ, reducedKhovanovHomology Example.kinkNeg
        Example.kinkNegOrientation kinkNegArc q.1 q.2) ≃+ ℤ) :=
  ⟨reducedHomology_unknot_int o, reducedHomology_kink_int, reducedHomology_kinkNeg_int⟩

/-- Summed over all bidegrees, the reduced Khovanov homology is not infinite cyclic for the Hopf
link, for either trefoil, or for two disjoint circles. -/
theorem directSum_reducedKhovanovHomology_not_int (o : (Example.unlink 2).Orientation) :
    ¬ Nonempty ((⨁ q : ℤ × ℤ,
        reducedKhovanovHomology Example.hopf Example.hopfOrientation hopfArc q.1 q.2) ≃+ ℤ) ∧
      ¬ Nonempty ((⨁ q : ℤ × ℤ, reducedKhovanovHomology Example.trefoilRight
        Example.trefoilRightOrientation trefoilRightArc q.1 q.2) ≃+ ℤ) ∧
      ¬ Nonempty ((⨁ q : ℤ × ℤ, reducedKhovanovHomology Example.trefoilLeft
        Example.trefoilLeftOrientation trefoilLeftArc q.1 q.2) ≃+ ℤ) ∧
      ¬ Nonempty ((⨁ q : ℤ × ℤ,
        reducedKhovanovHomology (Example.unlink 2) o unlinkTwoArc q.1 q.2) ≃+ ℤ) :=
  ⟨reducedHomology_hopf_not_int, reducedHomology_trefoilRight_not_int,
    reducedHomology_trefoilLeft_not_int, reducedHomology_unlinkTwo_not_int o⟩

end ReducedKhovanovSanity

end KhovanovB
