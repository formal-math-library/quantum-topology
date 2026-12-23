/-
Tests for the Khovanov homology of an oriented link diagram over the integers.
-/
import Canon.BarNatan.KhovanovGroup
import Canon.Khovanov.KhovanovHomology
import Canon.Khovanov.Homology.Sanity
import Canon.Lemmas.BarNatan.CodeHomology
import Canon.Lemmas.Khovanov.ChainHomology
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Tests for the Khovanov homology of an oriented link diagram

The groups `KhovanovB.khovanovHomology D o r m` are computed for the empty diagram, the round
circle, the two diagrams of the unknot with one crossing, the Hopf link with both relative
orientations of its components and Bar-Natan's diagram of the right-handed trefoil, where the
group of bidegree `(3, 7)` is cyclic of order two.  The one-crossing diagrams give the groups of
the round circle, and in general the groups do not change under an oriented Reidemeister move:
this is what the two shifts are for.  The groups are finitely generated, they vanish outside the
homological degrees from `-n₋` to `n₊`, and they are the groups `KhovanovB.homology` with integer
coefficients.  For the code of a link diagram drawn in the plane they are the homogeneous parts of
the graded groups `BarNatan.khovanovHomology`, which come from the complex of cobordisms of the
drawing.
-/

namespace KhovanovB

namespace KhovanovHomologySanity

open Diagram Diagram.Example BasicSanity HomologySanity

/-! ### Comparison with the bracket and with `KhovanovB.homology` -/

/-- The Khovanov homology in the bidegree `(r, m)` is the homology of the bracket in the bidegree
`(r', m')` when `r' = r + n₋` and `m' = m - (n₊ - 2 n₋)`. -/
noncomputable def bracketEquiv (D : PD) (o : D.Orientation) (r m r' m' : ℤ)
    (hr : r + ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) = r')
    (hm : m - (((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)) = m') :
    khovanovHomology D o r m ≃ₗ[ℤ] bracketHomology ℤ D r' m' := by
  subst hr hm
  exact LinearEquiv.refl ℤ _

/-- The comparison of the two forms of the homology of an oriented diagram. -/
noncomputable def toHomology (D : PD) (o : D.Orientation) (r m : ℤ) :
    khovanovHomology D o r m ≃ₗ[ℤ] homology ℤ D o r m :=
  (bracketEquiv D o r m _ _ rfl (by ring)).trans (homologyEquiv ℤ D o r m _ _ rfl rfl).symm

/-- Link. In every bidegree the group is the Khovanov homology `KhovanovB.homology` of the
oriented diagram with coefficients in the integers. -/
theorem khovanovHomology_linearEquiv_homology (D : PD) (o : D.Orientation) (r m : ℤ) :
    Nonempty (khovanovHomology D o r m ≃ₗ[ℤ] homology ℤ D o r m) :=
  ⟨toHomology D o r m⟩

/-- Link. For a link diagram `D` drawn in the plane, the group of its code in the bidegree `(r, m)`
is the part of degree `m` of the graded group `BarNatan.khovanovHomology` of `D` in homological
degree `r`, which Khovanov's topological field theory makes of the formal complex of cobordisms
of `D`. -/
theorem khovanovHomology_toCode_linearEquiv_part (D : BarNatan.OrientedTangleDiagram [])
    (so : LinearOrder D.State) (r m : ℤ) :
    Nonempty (khovanovHomology D.toCode.1 D.toCode.2 r m ≃ₗ[ℤ]
      ↥((BarNatan.khovanovHomology D Fin.instLinearOrder so r).part m)) := by
  obtain ⟨e⟩ := D.nonempty_khovanovHomologyPart_linearEquiv so r m
  exact ⟨(toHomology _ _ r m).trans e.symm⟩

/-- Property. A diagram all of whose crossings are positive has no shift in the homological
grading: its Khovanov homology in the bidegree `(r, m)` is the homology of the bracket in height
`r` and degree `m - n`, where `n` is the number of crossings. -/
theorem khovanovHomology_of_forall_sign_eq_one (D : PD) (o : D.Orientation)
    (h : ∀ c, D.sign o c = 1) (r m : ℤ) :
    Nonempty (khovanovHomology D o r m ≃ₗ[ℤ] bracketHomology ℤ D r (m - D.numCrossings)) := by
  have hp : (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1) = Finset.univ :=
    Finset.filter_true_of_mem fun c _ => h c
  have hn : (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1) = ∅ :=
    Finset.filter_false_of_mem fun c _ => by rw [h c]; decide
  exact ⟨bracketEquiv D o r m _ _ (by rw [hn]; simp) (by rw [hp, hn]; simp)⟩

/-- Property. A diagram all of whose crossings are negative is shifted by the number `n` of its
crossings in the homological grading and by `2 n` in the other one: its Khovanov homology in the
bidegree `(r, m)` is the homology of the bracket in height `r + n` and degree `m + 2 n`. -/
theorem khovanovHomology_of_forall_sign_eq_neg_one (D : PD) (o : D.Orientation)
    (h : ∀ c, D.sign o c = -1) (r m : ℤ) :
    Nonempty (khovanovHomology D o r m ≃ₗ[ℤ]
      bracketHomology ℤ D (r + D.numCrossings) (m + 2 * D.numCrossings)) := by
  have hn : (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1) = Finset.univ :=
    Finset.filter_true_of_mem fun c _ => h c
  have hp : (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1) = ∅ :=
    Finset.filter_false_of_mem fun c _ => by rw [h c]; decide
  exact ⟨bracketEquiv D o r m _ _ (by rw [hn]; simp) (by rw [hp, hn]; simp)⟩

/-! ### Values -/

/-- Value. The empty diagram: the group of bidegree `(0, 0)` is infinite cyclic and all others
vanish. -/
theorem khovanovHomology_empty (o : (unlink 0).Orientation) :
    Nonempty (khovanovHomology (unlink 0) o 0 0 ≃ₗ[ℤ] ℤ) ∧
      ∀ r m : ℤ, (r, m) ≠ (0, 0) → Subsingleton (khovanovHomology (unlink 0) o r m) := by
  obtain ⟨⟨e⟩, h⟩ := homology_empty ℤ o
  exact ⟨⟨(toHomology _ o 0 0).trans e⟩, fun r m hrm =>
    ((toHomology _ o r m).toEquiv.subsingleton_congr).2 (h r m hrm)⟩

/-- Value. The round circle, with either orientation: the groups of bidegrees `(0, 1)` and
`(0, -1)` are infinite cyclic and all others vanish. -/
theorem khovanovHomology_unknot (o : unknot.Orientation) :
    Nonempty (khovanovHomology unknot o 0 1 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology unknot o 0 (-1) ≃ₗ[ℤ] ℤ) ∧
      ∀ r m : ℤ, (r, m) ≠ (0, 1) ∧ (r, m) ≠ (0, -1) →
        Subsingleton (khovanovHomology unknot o r m) := by
  obtain ⟨⟨e1⟩, ⟨e2⟩⟩ := homology_unknot ℤ o
  exact ⟨⟨(toHomology _ o 0 1).trans e1⟩, ⟨(toHomology _ o 0 (-1)).trans e2⟩, fun r m hrm =>
    ((toHomology _ o r m).toEquiv.subsingleton_congr).2 (homology_unknot_eq_zero ℤ o r m hrm)⟩

/-- Value. The diagram of the unknot with one positive crossing has the groups of the round
circle in the five bidegrees that carry chains: infinite cyclic in `(0, 1)` and `(0, -1)`, trivial
in `(0, 3)`, `(1, 1)` and `(1, 3)`.  Here `n₊ = 1` and `n₋ = 0`. -/
theorem khovanovHomology_kink :
    Nonempty (khovanovHomology kink kinkOrientation 0 1 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology kink kinkOrientation 0 (-1) ≃ₗ[ℤ] ℤ) ∧
      Subsingleton (khovanovHomology kink kinkOrientation 0 3) ∧
      Subsingleton (khovanovHomology kink kinkOrientation 1 1) ∧
      Subsingleton (khovanovHomology kink kinkOrientation 1 3) := by
  obtain ⟨⟨e1⟩, ⟨e2⟩, h3, h4, h5⟩ := homology_kink ℤ
  exact ⟨⟨(toHomology _ _ 0 1).trans e1⟩, ⟨(toHomology _ _ 0 (-1)).trans e2⟩,
    ((toHomology _ _ 0 3).toEquiv.subsingleton_congr).2 h3,
    ((toHomology _ _ 1 1).toEquiv.subsingleton_congr).2 h4,
    ((toHomology _ _ 1 3).toEquiv.subsingleton_congr).2 h5⟩

/-- Value. The diagram of the unknot with one negative crossing has the groups of the round
circle as well: infinite cyclic in the bidegrees `(0, 1)` and `(0, -1)`, trivial in `(0, -3)`,
`(-1, -1)` and `(-1, -3)`.  Here `n₊ = 0` and `n₋ = 1`, and both shifts are needed: the chains
of the bracket sit in the heights `0` and `1`. -/
theorem khovanovHomology_kinkNeg :
    Nonempty (khovanovHomology kinkNeg kinkNegOrientation 0 1 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology kinkNeg kinkNegOrientation 0 (-1) ≃ₗ[ℤ] ℤ) ∧
      Subsingleton (khovanovHomology kinkNeg kinkNegOrientation 0 (-3)) ∧
      Subsingleton (khovanovHomology kinkNeg kinkNegOrientation (-1) (-1)) ∧
      Subsingleton (khovanovHomology kinkNeg kinkNegOrientation (-1) (-3)) := by
  obtain ⟨e1⟩ := homology_kinkNeg_zero_one ℤ
  obtain ⟨⟨e2⟩, h3, h4, h5⟩ := homology_kinkNeg ℤ
  exact ⟨⟨(toHomology _ _ 0 1).trans e1⟩, ⟨(toHomology _ _ 0 (-1)).trans e2⟩,
    ((toHomology _ _ 0 (-3)).toEquiv.subsingleton_congr).2 h3,
    ((toHomology _ _ (-1) (-1)).toEquiv.subsingleton_congr).2 h4,
    ((toHomology _ _ (-1) (-3)).toEquiv.subsingleton_congr).2 h5⟩

/-- Value. The Hopf link with two positive crossings: the groups of bidegrees `(0, 0)`, `(0, 2)`,
`(2, 4)` and `(2, 6)` are infinite cyclic, and the groups of the four other bidegrees that carry
chains are trivial. -/
theorem khovanovHomology_hopf :
    Nonempty (khovanovHomology hopf hopfOrientation 0 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology hopf hopfOrientation 0 2 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology hopf hopfOrientation 2 4 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology hopf hopfOrientation 2 6 ≃ₗ[ℤ] ℤ) ∧
      Subsingleton (khovanovHomology hopf hopfOrientation 0 4) ∧
      Subsingleton (khovanovHomology hopf hopfOrientation 1 2) ∧
      Subsingleton (khovanovHomology hopf hopfOrientation 1 4) ∧
      Subsingleton (khovanovHomology hopf hopfOrientation 2 2) := by
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩, h5, h6, h7, h8⟩ := homology_hopf ℤ
  exact ⟨⟨(toHomology _ _ 0 0).trans e1⟩, ⟨(toHomology _ _ 0 2).trans e2⟩,
    ⟨(toHomology _ _ 2 4).trans e3⟩, ⟨(toHomology _ _ 2 6).trans e4⟩,
    ((toHomology _ _ 0 4).toEquiv.subsingleton_congr).2 h5,
    ((toHomology _ _ 1 2).toEquiv.subsingleton_congr).2 h6,
    ((toHomology _ _ 1 4).toEquiv.subsingleton_congr).2 h7,
    ((toHomology _ _ 2 2).toEquiv.subsingleton_congr).2 h8⟩

/-- Value. The same diagram with one component reversed has two negative crossings, and the
groups move with the orientation: they are infinite cyclic in the bidegrees `(0, 0)`, `(0, -2)`,
`(-2, -4)` and `(-2, -6)`, and the group of bidegree `(2, 4)`, which is infinite cyclic for the
first orientation, is trivial. -/
theorem khovanovHomology_hopf_neg :
    Nonempty (khovanovHomology hopf hopfOrientationNeg 0 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology hopf hopfOrientationNeg 0 (-2) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology hopf hopfOrientationNeg (-2) (-4) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology hopf hopfOrientationNeg (-2) (-6) ≃ₗ[ℤ] ℤ) ∧
      Subsingleton (khovanovHomology hopf hopfOrientationNeg 2 4) := by
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩, h5⟩ := homology_hopf_neg ℤ
  exact ⟨⟨(toHomology _ _ 0 0).trans e1⟩, ⟨(toHomology _ _ 0 (-2)).trans e2⟩,
    ⟨(toHomology _ _ (-2) (-4)).trans e3⟩, ⟨(toHomology _ _ (-2) (-6)).trans e4⟩,
    ((toHomology _ _ 2 4).toEquiv.subsingleton_congr).2 h5⟩

/-- Value. The right-handed trefoil, with three positive crossings: the groups of bidegrees
`(0, 1)`, `(0, 3)`, `(2, 5)` and `(3, 9)` are infinite cyclic, the group of bidegree `(3, 7)` is
cyclic of order two, and all other groups vanish. -/
theorem khovanovHomology_trefoil :
    Nonempty (khovanovHomology trefoil trefoilOrientation 0 1 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology trefoil trefoilOrientation 0 3 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology trefoil trefoilOrientation 2 5 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology trefoil trefoilOrientation 3 9 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomology trefoil trefoilOrientation 3 7 ≃+ ZMod 2) ∧
      ∀ r m : ℤ, (r, m) ∉ [((0 : ℤ), (1 : ℤ)), (0, 3), (2, 5), (3, 9), (3, 7)] →
        Subsingleton (khovanovHomology trefoil trefoilOrientation r m) := by
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩⟩ := homology_trefoil ℤ
  obtain ⟨e5⟩ := homology_trefoil_int
  exact ⟨⟨(toHomology _ _ 0 1).trans e1⟩, ⟨(toHomology _ _ 0 3).trans e2⟩,
    ⟨(toHomology _ _ 2 5).trans e3⟩, ⟨(toHomology _ _ 3 9).trans e4⟩,
    ⟨(toHomology _ _ 3 7).toAddEquiv.trans e5⟩, fun r m hrm =>
    ((toHomology _ _ r m).toEquiv.subsingleton_congr).2
      (homology_trefoil_eq_zero ℤ (fun x hx => by omega) r m hrm)⟩

/-! ### Properties -/

/-- Property. The Khovanov homology does not change under an oriented Reidemeister move between
planar diagrams, of any of the three types and in any of its oriented forms: the groups of the
two diagrams are isomorphic in every bidegree. -/
theorem khovanovHomology_of_isOrientedMove
    (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool) (X Y : Σ D : PD, D.Orientation)
    (h : PD.IsOrientedMove τ X Y) (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar) (r m : ℤ) :
    Nonempty (khovanovHomology X.1 X.2 r m ≃ₗ[ℤ] khovanovHomology Y.1 Y.2 r m) := by
  obtain ⟨e⟩ := nonempty_homologyEquiv_of_isPlanarStep ℤ ⟨hX, hY, Or.inr ⟨τ, Or.inl h⟩⟩ r m
  exact ⟨((toHomology X.1 X.2 r m).trans e).trans (toHomology Y.1 Y.2 r m).symm⟩

/-- Property. Two planar codes of one oriented diagram, which differ by a relabelling of the
crossings and of their darts that carries the directions, have isomorphic Khovanov homology. -/
theorem khovanovHomology_of_isoCarrying (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
    (h : PD.IsoCarrying D D' o.out o'.out) (hD : D.IsPlanar) (r m : ℤ) :
    Nonempty (khovanovHomology D' o' r m ≃ₗ[ℤ] khovanovHomology D o r m) := by
  obtain ⟨e⟩ := homology_isoCarrying ℤ D D' o o' h hD r m
  exact ⟨((toHomology D' o' r m).trans e).trans (toHomology D o r m).symm⟩

/-- Property. Every group is a finitely generated abelian group. -/
theorem khovanovHomology_finite (D : PD) (o : D.Orientation) (r m : ℤ) :
    Module.Finite ℤ (khovanovHomology D o r m) := by
  have hN : IsNoetherian ℤ (EnhancedState D → ℤ) := isNoetherian_pi
  exact Module.Finite.of_surjective
    (Submodule.mkQ (((bracketPiece ℤ D _ _).map (differential ℤ D)).comap
      (LinearMap.ker (differential ℤ D) ⊓ bracketPiece ℤ D _ _).subtype))
    (Submodule.mkQ_surjective _)

/-- Property. The groups vanish outside the homological degrees from `-n₋` to `n₊`: the chains
of the bracket sit in the heights from `0` to the number of crossings. -/
theorem khovanovHomology_subsingleton_of_lt (D : PD) (o : D.Orientation) (r m : ℤ)
    (h : r < -((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) ∨
      ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) < r) :
    Subsingleton (khovanovHomology D o r m) := by
  refine ((bracketEquiv D o r m _ _ rfl rfl).toEquiv.subsingleton_congr).2
    (subsingleton_bracketHomology ℤ D _ _ fun x hx => ?_)
  have h0 : 0 ≤ x.height := by
    unfold EnhancedState.height
    positivity
  have h1 : x.height ≤ D.numCrossings := by
    unfold EnhancedState.height
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  have h2 : ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) +
      ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) = D.numCrossings := by
    have hdisj : Disjoint (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1)
        (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1) :=
      Finset.disjoint_filter.2 fun c _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    have hunion : (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1) ∪
        (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1) = Finset.univ := by
      ext c
      simpa using D.sign_eq_one_or o c
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  rcases h with h | h <;> omega

end KhovanovHomologySanity

end KhovanovB
