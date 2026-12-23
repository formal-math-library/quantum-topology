/-
Tests of link diagrams as tangle diagrams.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Khovanov.ArcAlgebra.Link
import Canon.Lemmas.Khovanov.ArcAlgebra.ArcAlgebraZero
import Canon.Lemmas.Khovanov.ArcAlgebra.LinkTangleComplex
import Canon.Lemmas.Tangle.SmallCodes

/-!
# Tests of link diagrams as tangle diagrams

The tangle diagram keeps crossings and circles; of the kinks with one positive and one negative
crossing the first has `y = 1`, the second `x = 1`; the Hopf link and the trefoils have as many
negative crossings as `x`; the resolutions of the kink have one and two circles, and the
generators of the round circle have the degrees `1` and `-1`; the empty diagram is the empty
flat tangle, with the complex `ℤ` in degree zero.  In every internal degree the
complex is Khovanov's complex of the diagram.
-/

namespace KhovanovArc.LinkSanity

open CategoryTheory TangleB

theorem numCrossings_linkTangle (D : Diagram.PD) :
    (linkTangle D).numCrossings = D.numCrossings ∧ (linkTangle D).loops = D.loops :=
  ⟨rfl, rfl⟩

theorem out_linkTangle (D : Diagram.PD) (o : D.Orientation) (d : D.Dart) :
    (linkTangleOrientation o).out (Sum.inl d) = o.out d :=
  rfl

/-- The tangle diagram has the arcs and the crossing information of the link diagram. -/
theorem edge_linkTangle (D : Diagram.PD) (d : D.Dart) :
    (linkTangle D).edge (Sum.inl d) = Sum.inl (D.edge d) ∧
      (linkTangle D).oddOver d.1 = D.isOver (d.1, 1) :=
  ⟨rfl, rfl⟩

/-- Every tangle diagram code without end points comes from exactly one link diagram code. -/
theorem linkTangle_bijective : Function.Bijective linkTangle :=
  ⟨fun D D' h => (TangleB.PD.toLinkCode_ofLinkCode D).symm.trans
      ((congrArg TangleB.PD.toLinkCode h).trans (TangleB.PD.toLinkCode_ofLinkCode D')),
    fun D => ⟨TangleB.PD.toLinkCode D, TangleB.PD.ofLinkCode_toLinkCode D⟩⟩

/-- The closed components without crossings keep their directions. -/
theorem loopDir_linkTangle (D : Diagram.PD) (o : D.Orientation) (l : Fin D.loops) :
    (linkTangleOrientation o).loopDir l = o.loopDir l :=
  rfl

/-- The Hopf link with both components directed upwards keeps that direction when it is read as
a link diagram and then as a tangle diagram without end points. -/
theorem out_linkTangleOrientation_hopfUp (c : Fin 2) :
    let out := fun i : ZMod 4 =>
      (linkTangleOrientation PD.Example.hopfUp.toLinkCode).out (Sum.inl (c, i))
    out 0 = false ∧ out 1 = true ∧ out 2 = true ∧ out 3 = false := by
  fin_cases c <;> decide

/-- Reading an oriented tangle diagram without end points as an oriented link diagram and then as
a tangle diagram again gives back each direction, at crossings and on the other circles. -/
theorem linkTangleOrientation_toLinkCode {D : PD (2 * 0) (2 * 0)} (o : D.Orientation) :
    (∀ d, (linkTangleOrientation o.toLinkCode).out (Sum.inl d) = o.out (Sum.inl d)) ∧
      ∀ l, (linkTangleOrientation o.toLinkCode).loopDir l = o.loopDir l :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The direction of the kinks. -/
def kinkOrientation : Diagram.Example.kink.Orientation :=
  ⟨fun d => d.2 == 1 || d.2 == 2, by decide, by decide, fun i => i.elim0⟩

/-- The same direction on the other kink. -/
def kinkNegOrientation : Diagram.Example.kinkNeg.Orientation :=
  ⟨fun d => d.2 == 1 || d.2 == 2, by decide, by decide, fun i => i.elim0⟩

theorem counts_kink :
    (linkTangle Diagram.Example.kink).xCount (linkTangleOrientation kinkOrientation) = 0 ∧
      (linkTangle Diagram.Example.kink).yCount (linkTangleOrientation kinkOrientation) = 1 ∧
      Diagram.Example.kink.sign kinkOrientation (0 : Fin 1) = 1 := by
  decide +kernel

theorem counts_kinkNeg :
    (linkTangle Diagram.Example.kinkNeg).xCount (linkTangleOrientation kinkNegOrientation) = 1 ∧
      (linkTangle Diagram.Example.kinkNeg).yCount (linkTangleOrientation kinkNegOrientation) = 0 ∧
      Diagram.Example.kinkNeg.sign kinkNegOrientation (0 : Fin 1) = -1 := by
  decide +kernel

theorem card_unknot :
    Fintype.card (Generator (linkTangle Diagram.Example.unknot) fun k => k.elim0) = 2 ∧
      (Finset.univ.image fun v : Generator (linkTangle Diagram.Example.unknot)
        (fun k => k.elim0) => v.degree) = {-1, 1} := by
  decide +kernel

theorem card_kink :
    ({Fintype.card (Generator (linkTangle Diagram.Example.kink) fun _ => false),
      Fintype.card (Generator (linkTangle Diagram.Example.kink) fun _ => true)} : Finset ℕ) =
      {2, 4} := by
  decide +kernel

theorem linkTangleComplex_X (D : Diagram.PD) (o : D.Orientation) (j i : ℤ) :
    (linkTangleComplex D o j).X i = (pieceFunctor (-j)).obj
      ((tangleComplex (linkTangle D) (linkTangleOrientation o)).X i) :=
  rfl

theorem nontrivial_piece (D : Diagram.PD) (o : D.Orientation) (j : ℤ)
    (L : Finset (linkTangle D).Crossing) {i : ℤ}
    (h : (L.card : ℤ) = i + (linkTangle D).xCount (linkTangleOrientation o))
    (g : Generator (linkTangle D) (resolutionAt (linkTangle D) L))
    (hg : g.degree = -j - (2 * ((linkTangle D).xCount (linkTangleOrientation o) : ℤ) -
      (linkTangle D).yCount (linkTangleOrientation o) - L.card)) :
    Nontrivial ((linkTangleComplex D o j).X i) := by
  let f := fun K : {K : Finset (linkTangle D).Crossing //
      (K.card : ℤ) = i + (linkTangle D).xCount (linkTangleOrientation o)} =>
    (tangleCube (linkTangle D) (2 * ((linkTangle D).xCount (linkTangleOrientation o) : ℤ) -
      (linkTangle D).yCount (linkTangleOrientation o))).obj K.1
  let v : Generator (linkTangle D) (resolutionAt (linkTangle D) L) → ℤ := Pi.single g 1
  have hm : (Limits.biproduct.ι f ⟨L, h⟩).1 v ∈
      ((tangleComplex (linkTangle D) (linkTangleOrientation o)).X i).deg (-j) :=
    (Limits.biproduct.ι f ⟨L, h⟩).2.2.2 (-j) v fun u hu => by
      rcases eq_or_ne u g with rfl | hne
      · exact hg
      · exact (hu (by simp [v, hne])).elim
  refine ⟨(⟨_, hm⟩ : ↥(((tangleComplex (linkTangle D) (linkTangleOrientation o)).X i).deg (-j))),
    0, fun e => ?_⟩
  have hπ : (Limits.biproduct.π f ⟨L, h⟩).1 ((Limits.biproduct.ι f ⟨L, h⟩).1 v) = v :=
    congrArg (fun φ : f ⟨L, h⟩ ⟶ f ⟨L, h⟩ => φ.1 v) (Limits.biproduct.ι_π_self f ⟨L, h⟩)
  have hz : (0 : Generator (linkTangle D) (resolutionAt (linkTangle D) L) → ℤ) = v :=
    ((congrArg (Limits.biproduct.π f ⟨L, h⟩).1 (congrArg Subtype.val e)).trans
      (map_zero _)).symm.trans hπ
  have h1 := congrFun hz g
  simp [v] at h1

/-- For every diagram the counts of the tangle diagram with the transported orientation are those
of the negative and of the positive crossings of the link diagram. -/
theorem counts_eq_sign (D : Diagram.PD) (o : D.Orientation) :
    (linkTangle D).xCount (linkTangleOrientation o) =
        (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card ∧
      (linkTangle D).yCount (linkTangleOrientation o) =
        (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card :=
  xCount_yCount_linkTangle D o

/-- Value. Reversing one component of the Hopf link exchanges the two counts. -/
theorem counts_hopf :
    (linkTangle Diagram.Example.hopf).xCount
          (linkTangleOrientation Diagram.Example.hopfOrientation) = 0 ∧
      (linkTangle Diagram.Example.hopf).yCount
          (linkTangleOrientation Diagram.Example.hopfOrientation) = 2 ∧
      (linkTangle Diagram.Example.hopf).xCount
          (linkTangleOrientation Diagram.Example.hopfOrientationNeg) = 2 ∧
      (linkTangle Diagram.Example.hopf).yCount
          (linkTangleOrientation Diagram.Example.hopfOrientationNeg) = 0 := by
  decide +kernel

/-- A diagram of the unknot with one positive crossing. -/
def positiveKink : Diagram.PD where
  numCrossings := 1
  edge x := (x.1, if x.2 = 0 ∨ x.2 = 2 then x.2 + 1 else x.2 - 1)
  edge_edge := by decide
  edge_ne := by decide
  isOver := Diagram.PD.overOfOdd fun _ => true
  isOver_rot := Diagram.PD.overOfOdd_rot _
  loops := 0
  planar := ⟨by decide⟩

/-- Its direction. -/
def positiveKinkOrientation : positiveKink.Orientation :=
  ⟨fun d => d.2 == 1 || d.2 == 2, by decide, by decide, fun i => i.elim0⟩

theorem positiveKink_counts :
    (linkTangle positiveKink).xCount (linkTangleOrientation positiveKinkOrientation) = 0 ∧
      (linkTangle positiveKink).yCount (linkTangleOrientation positiveKinkOrientation) = 1 := by
  decide +kernel

theorem exists_kink_degree :
    ∃ g : Generator (linkTangle positiveKink) (resolutionAt _ ∅), g.degree = -2 := by
  decide +kernel

theorem kink_degree_three :
    Nontrivial ((linkTangleComplex positiveKink positiveKinkOrientation 3).X 0) := by
  obtain ⟨g, hg⟩ := exists_kink_degree
  refine nontrivial_piece _ _ 3 ∅ ?_ g ?_
  · rw [positiveKink_counts.1]; rfl
  · rw [hg, positiveKink_counts.1, positiveKink_counts.2]; rfl

theorem subsingleton_piece (D : Diagram.PD) (o : D.Orientation) (j i : ℤ)
    (hdeg : ∀ L : Finset (linkTangle D).Crossing,
      (L.card : ℤ) = i + (linkTangle D).xCount (linkTangleOrientation o) →
      ∀ g : Generator (linkTangle D) (resolutionAt (linkTangle D) L),
        g.degree ≠ -j - (2 * ((linkTangle D).xCount (linkTangleOrientation o) : ℤ) -
          (linkTangle D).yCount (linkTangleOrientation o) - L.card)) :
    Subsingleton ((linkTangleComplex D o j).X i) := by
  let f := fun K : {K : Finset (linkTangle D).Crossing //
      (K.card : ℤ) = i + (linkTangle D).xCount (linkTangleOrientation o)} =>
    (tangleCube (linkTangle D) (2 * ((linkTangle D).xCount (linkTangleOrientation o) : ℤ) -
      (linkTangle D).yCount (linkTangleOrientation o))).obj K.1
  have key : ∀ u : (Limits.biproduct f).carrier,
      u ∈ ((tangleComplex (linkTangle D) (linkTangleOrientation o)).X i).deg (-j) → u = 0 := by
    intro u hu
    let ev : (Limits.biproduct f ⟶ Limits.biproduct f) →+ (Limits.biproduct f).carrier :=
      AddMonoidHom.mk' (fun φ => φ.1 u) fun _ _ => rfl
    refine ((congrArg ev (Limits.biproduct.total (f := f))).symm.trans
      (map_sum ev (fun K => Limits.biproduct.π f K ≫ Limits.biproduct.ι f K) Finset.univ)).trans
      (Finset.sum_eq_zero fun K _ => ?_)
    have hm : (Limits.biproduct.π f K).1 u ∈ (f K).deg (-j) :=
      (Limits.biproduct.π f K).2.2.2 (-j) u hu
    have hz : (Limits.biproduct.π f K).1 u = 0 :=
      funext fun g => by_contra fun hne => hdeg K.1 K.2 g (hm g hne)
    exact (congrArg (Limits.biproduct.ι f K).1 hz).trans (map_zero _)
  exact ⟨fun a b => Subtype.ext ((key _ a.2).trans (key _ b.2).symm)⟩

theorem kink_degree_neg_three :
    Subsingleton ((linkTangleComplex positiveKink positiveKinkOrientation (-3)).X 0) := by
  refine subsingleton_piece _ _ _ _ ?_
  rw [positiveKink_counts.1, positiveKink_counts.2]
  decide +kernel

theorem exists_kinkNeg_degree :
    ∃ g : Generator (linkTangle Diagram.Example.kinkNeg) (resolutionAt _ ∅), g.degree = 1 := by
  decide +kernel

/-- The complex of the negative kink starts in the cohomological degree `-1`; its extreme internal
degree there is `-3`, and in the degree `3` it is zero. -/
theorem kinkNeg_degree :
    Nontrivial ((linkTangleComplex Diagram.Example.kinkNeg kinkNegOrientation (-3)).X (-1)) ∧
      Subsingleton ((linkTangleComplex Diagram.Example.kinkNeg kinkNegOrientation 3).X (-1)) := by
  constructor
  · obtain ⟨g, hg⟩ := exists_kinkNeg_degree
    refine nontrivial_piece _ _ (-3) ∅ ?_ g ?_
    · rw [counts_kinkNeg.1]; rfl
    · rw [hg, counts_kinkNeg.1, counts_kinkNeg.2.1]; rfl
  · refine subsingleton_piece _ _ _ _ ?_
    rw [counts_kinkNeg.1, counts_kinkNeg.2.1]
    decide +kernel

/-- In every internal degree the complex is Khovanov's complex of the diagram. -/
theorem linkTangleComplex_iso_khovanovComplex (D : Diagram.PD) (o : D.Orientation) (j : ℤ) :
    Nonempty (linkTangleComplex D o j ≅ KhovanovB.khovanovComplex D o j) :=
  nonempty_linkTangleComplex_iso D o j

/-- Example. The empty link diagram is the empty flat tangle from no points to no points. -/
theorem linkTangle_empty : linkTangle Diagram.Example.empty = vertical 0 := by
  apply PD.toRaw_injective
  refine (congrArg₂ (fun e o => (⟨0, e.1, e.2.1, e.2.2, o, 0⟩ : RawPD (2 * 0) (2 * 0)))
    (Subtype.ext (funext fun x => ?_) :
      (⟨(linkTangle Diagram.Example.empty).edge, (linkTangle Diagram.Example.empty).edge_edge,
          (linkTangle Diagram.Example.empty).edge_ne⟩ :
          {e : (Fin 0 × ZMod 4) ⊕ (Fin (2 * 0) ⊕ Fin (2 * 0)) →
              (Fin 0 × ZMod 4) ⊕ (Fin (2 * 0) ⊕ Fin (2 * 0)) //
            (∀ d, e (e d) = d) ∧ ∀ d, e d ≠ d}) =
        ⟨(vertical 0).edge, (vertical 0).edge_edge, (vertical 0).edge_ne⟩)
    (funext fun c => c.elim0 :
      (linkTangle Diagram.Example.empty).oddOver = (vertical 0).oddOver))
  rcases x with x | i | i
  · exact x.1.elim0
  · exact i.elim0
  · exact i.elim0

/-- Example. The complex of the empty diagram is `H⁰ = ℤ`: its only resolution has one
labelling, in internal degree zero and height zero, and nothing stands in other heights. -/
theorem complex_empty (o : Diagram.Example.empty.Orientation) :
    (Fintype.card (Generator (linkTangle Diagram.Example.empty) fun k => k.elim0) = 1 ∧
      ∀ g : Generator (linkTangle Diagram.Example.empty) (fun k => k.elim0), g.degree = 0) ∧
    Nonempty (ArcAlgebra 0 ≃+* ℤ) ∧
    Nontrivial ((linkTangleComplex Diagram.Example.empty o 0).X 0) ∧
    ∀ i ≠ 0, Subsingleton ((linkTangleComplex Diagram.Example.empty o 0).X i) := by
  have hx : (linkTangle Diagram.Example.empty).xCount (linkTangleOrientation o) = 0 ∧
      (linkTangle Diagram.Example.empty).yCount (linkTangleOrientation o) = 0 :=
    ⟨Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0),
      Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)⟩
  have hg : ∀ g : Generator (linkTangle Diagram.Example.empty)
      (resolutionAt (linkTangle Diagram.Example.empty) ∅), g.degree = 0 := by decide +kernel
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨arcAlgebraZeroEquiv⟩, ?_, fun i hi => ?_⟩
  · obtain ⟨g⟩ : Nonempty (Generator (linkTangle Diagram.Example.empty)
        (resolutionAt (linkTangle Diagram.Example.empty) ∅)) :=
      Fintype.card_pos_iff.1 (by decide +kernel)
    refine nontrivial_piece _ _ 0 ∅ (by rw [hx.1]; rfl) g ?_
    rw [hg g, hx.1, hx.2]
    rfl
  · refine subsingleton_piece _ _ _ _ fun L hL => absurd ?_ hi
    have hc : L.card = 0 :=
      Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)
    rw [hc, hx.1] at hL
    omega

end KhovanovArc.LinkSanity
