/-
Tests for the closure link of a bottom tangle diagram.
-/
import Canon.Diagram.BottomClosure
import Canon.Diagram.BottomTangle.Sanity
import Canon.Diagram.FramedDiagram
import Canon.Diagram.Linking.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Lemmas.Diagram.BottomWords
import Canon.Lemmas.Diagram.ClosureUnlink
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Kirby.HopfDiagram
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for the closure link of a bottom tangle diagram

* general facts: only diagrams of bottom tangles have a closure; the link of the closure has the
  code of the closed word as a diagram; the property depends only on the isotopy class of the link
  and on the framings; a diagram of a bottom tangle without crossings closes to a trivial link,
  and a one-component diagram with at most two crossings to a trivial knot;
* examples: the empty word; the closure of the trivial arc is exactly the unknot with framing `0`
  and the closure of the positive curl exactly the unknot with framing `1`; the trivial link with
  two components; the left-handed trefoil with framing `-3` as the closure of an arc with three
  crossings; two components that cross each other: the closure of the clasp with both crossings
  changed is the complex Hopf link of the 3-sphere, the two great circles, of linking number `1`,
  and the closure of the clasp is the mirror image of the flat copy `Kirby.flatHopf` of that
  link, with the framings `0`; the closed curl is a diagram of its closure in the sense of
  `Diagram.PD.IsFramedDiagramOfSphere`, every component framed by its writhe;
* linking matrices: for the clasp, the clasp with both crossings changed and the trivial bottom
  tangle with two components, the linking matrix `Knot.Link.linkingMatrix` of the closure is the
  linking matrix of the bottom tangle; the linking numbers are `-1`, `1` and `0`;
* the numbering of the components: for the clasp with a trivial arc to its right, a bottom tangle
  with three components, the linking matrix of the closure is the linking matrix of the bottom
  tangle, which no other numbering of the three components has;
* framed links that are not the closure: a wrong framing on the unknot or the trefoil; any framed
  knot for a word that is not a diagram of a bottom tangle; the trefoil for the trivial arc and
  for the curl; the Hopf link for the trivial bottom tangle and for the clasp with both crossings
  changed; the trivial link for the clasp; the flat Hopf link, of linking number `1`, for the
  clasp.
-/

namespace Diagram.Sliced.BottomClosureSanity

open scoped Manifold ContDiff

open Elementary BottomWord

/-! ### General facts -/

/-- The link of the closure of a bottom tangle word has the code of the closed word, with some
direction, as a diagram in the sense of `Diagram.PD.IsDiagramOfSphere`. -/
theorem isDiagramOfSphere_of_isClosureLink {w : List (List Elementary)} {n : ℕ}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsClosureLink w n K) :
    ∃ o : (toPD (closure w n)).Orientation,
      (toPD (closure w n)).IsDiagramOfSphere o K.toLink := by
  obtain ⟨-, -, o, D, comp, par, L', hm, hD, hiso, -⟩ := h
  exact ⟨o, L', hiso, D, ⟨comp, par, hm⟩, hD⟩

/-- Only diagrams of bottom tangles have a closure. -/
theorem isBottomTangle_of_isClosureLink {w : List (List Elementary)} {n : ℕ}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsClosureLink w n K) : IsBottomTangle w n :=
  h.1

/-- A framed link with the same framings whose link is isotopic to the link of the closure is the
closure. -/
theorem isClosureLink_of_isotopic {w : List (List Elementary)} {n : ℕ}
    {K K₂ : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsClosureLink w n K) (hL : K.toLink.IsotopicB K₂.toLink)
    (hf : ∀ i, K₂.framing i = K.framing i) : IsClosureLink w n K₂ := by
  obtain ⟨hb, hfr, o, D, comp, par, L', hm, hD, hiso, hd⟩ := h
  exact ⟨hb, fun i => (hf i).trans (hfr i), o, D, comp, par, L', hm, hD, hL.symm.trans hiso, hd⟩

/-- If the closed word of a bottom tangle has no crossings and `n` circles, its closure is the
trivial link with `n` components, framed by the diagonal of the linking matrix of the word. -/
theorem isClosureLink_unlink_of_numCrossings_eq_zero {w : List (List Elementary)} {n : ℕ}
    (hb : IsBottomTangle w n) (h0 : (toPD (closure w n)).numCrossings = 0)
    (hl : (toPD (closure w n)).loops = n) :
    IsClosureLink w n
      { toLink := (Knot.unlink n).toSphere, framing := fun i => bottomLinkingMatrix w n i i } :=
  Diagram.Sliced.isClosureLink_unlink_of_numCrossings_eq_zero hb h0 hl

/-- If the closed word has no crossings, any two components of its closure have linking number
`0`. -/
theorem sphereLinkingNumber_of_numCrossings_eq_zero {w : List (List Elementary)} {n : ℕ}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsClosureLink w n K) (h0 : (toPD (closure w n)).numCrossings = 0) {i j : Fin n}
    (hij : i ≠ j) : K.toLink.sphereLinkingNumber i j = 0 := by
  obtain ⟨-, -, o, D, comp, par, L', hm, ⟨L'', hiso', hproj⟩, hiso, -⟩ := h
  have hp : (toPD (closure w n)).Presents o D := ⟨comp, par, hm⟩
  have hc : D.crossings = ∅ := D.crossingNumber_eq_zero_iff.1 (hp.numCrossings_eq ▸ h0)
  have h2 := hproj.two_mul_linkingNumber_eq hij
  rw [hc, Set.empty_inter, finsum_mem_empty] at h2
  rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso, hiso'.linkingNumber_eq]
  omega

/-- The closure of a one-component bottom tangle drawn with at most two crossings is a trivial
knot. -/
theorem isotopic_unknot_of_isClosureLink {w : List (List Elementary)}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsClosureLink w 1 K) (hc : (toPD (closure w 1)).numCrossings ≤ 2) :
    K.toLink.IsotopicB Knot.unknot.toSphere := by
  obtain ⟨-, -, o, D, comp, par, L', hm, hD, hiso, -⟩ := h
  have hp : (toPD (closure w 1)).Presents o D := ⟨comp, par, hm⟩
  exact hiso.trans (hD.isotopic_unknot_of_crossingNumber_le_two (hp.numCrossings_eq ▸ hc)).toSphere

/-! ### Examples -/

/-- The closure of the empty bottom tangle is the empty link. -/
theorem isClosureLink_nil :
    IsClosureLink [] 0 { toLink := (Knot.unlink 0).toSphere, framing := fun _ => 0 } :=
  Diagram.Sliced.isClosureLink_nil

/-- The framed links that are the closure of the trivial bottom tangle with one component are
exactly the trivial knots with framing `0`. -/
theorem isClosureLink_trivial_one_iff
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsClosureLink (trivial 1) 1 K ↔
      K.toLink.IsotopicB Knot.unknot.toSphere ∧ K.framing 0 = 0 := by
  constructor
  · intro h
    exact ⟨isotopic_unknot_of_isClosureLink h (by decide), (h.2.1 0).trans (by decide)⟩
  · rintro ⟨h, hf⟩
    have h1 := isClosureLink_unlink_of_numCrossings_eq_zero (w := trivial 1) (n := 1)
      (by decide) (by decide) (by decide)
    have h2 : (Knot.unlink 1).IsotopicB Knot.unknot := by
      obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unlink_crossingNumber_eq_zero 1
      exact hD.isotopic_unknot_of_crossingNumber_le_two (by omega)
    refine isClosureLink_of_isotopic h1 (h2.toSphere.trans h.symm) fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hf.trans (by decide)

/-- The closure of the trivial bottom tangle with two components is the trivial link with two
components, both framed by `0`. -/
theorem isClosureLink_trivial_two :
    IsClosureLink (trivial 2) 2 { toLink := (Knot.unlink 2).toSphere, framing := fun _ => 0 } :=
  isClosureLink_of_isotopic
    (isClosureLink_unlink_of_numCrossings_eq_zero (by decide) (by decide) (by decide))
    (Knot.Link.IsotopicB.refl _) (by decide)

/-- The code of the closed positive curl is the code `Diagram.Example.kinkCode true` of the
figure-eight curve with the labels of the darts rotated by one step. -/
theorem isIsoVia_kinkCode_closure_kink :
    (Example.kinkCode true).IsIsoVia (toPD (closure kink 1)) (finCongr (by decide))
      (fun _ => 1) := by
  unfold PD.IsIsoVia
  decide

/-- The framed links that are the closure of the arc with a positive curl are exactly the trivial
knots with framing `1`: the closed curl is the figure-eight curve `Diagram.Example.kinkPlane`, run
in the direction of the tangle, and its writhe is `1`. -/
theorem isClosureLink_kink_iff
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsClosureLink kink 1 K ↔ K.toLink.IsotopicB Knot.unknot.toSphere ∧ K.framing 0 = 1 := by
  constructor
  · intro h
    exact ⟨isotopic_unknot_of_isClosureLink h (by decide), (h.2.1 0).trans (by decide)⟩
  · rintro ⟨h, hf⟩
    obtain ⟨comp, par, hm⟩ := PD.PresentsSanity.presents_kinkCode_true
    have hp : (Example.kinkCode true).Presents (Example.kinkCodeOrientation true)
        Example.kinkPlane := ⟨comp, par, hm⟩
    refine ⟨by decide, fun i => ?_,
      isIsoVia_kinkCode_closure_kink.mapOrientation (Example.kinkCodeOrientation true),
      Example.kinkPlane, _, _, Knot.unknot, isIsoVia_kinkCode_closure_kink.isMarking hm,
      Example.kinkPlane.isDiagramOf_unknot_of_crossingNumber_le_two ?_, h, ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      exact hf.trans (by decide)
    · rw [← hp.numCrossings_eq]
      decide
    · intro d
      refine ⟨fun i _ => Subsingleton.elim _ _, ?_⟩
      revert d
      decide

/-- The code of the closed arc with three `crossNeg` crossings is the standard code
`Diagram.Example.trefoilCode true` of the left-handed trefoil, crossing by crossing and dart by
dart. -/
theorem isIsoVia_trefoilCode_closure_trefoil :
    (Example.trefoilCode true).IsIsoVia (toPD (closure trefoil 1)) (finCongr (by decide))
      (fun _ => 0) := by
  unfold PD.IsIsoVia
  decide

/-- The left-handed trefoil `Knot.leftTrefoil` with framing `-3` is the closure of the arc with
three `crossNeg` crossings: its plane diagram `Diagram.Example.trefoilPlane` has the code of the
closed word, read in the direction of the tangle, and the writhe of this diagram is `-3`. -/
theorem isClosureLink_trefoil :
    IsClosureLink trefoil 1 { toLink := Knot.leftTrefoil.toSphere, framing := fun _ => -3 } := by
  obtain ⟨comp, par, hm⟩ := PD.PresentsSanity.presents_trefoilCode_true
  refine ⟨by decide, by decide,
    isIsoVia_trefoilCode_closure_trefoil.mapOrientation (Example.trefoilCodeOrientation true),
    Example.trefoilPlane, _, _, Knot.leftTrefoil, isIsoVia_trefoilCode_closure_trefoil.isMarking hm,
    ⟨Knot.leftTrefoil, Knot.Link.IsotopicB.refl _, Example.trefoilPlane_isProjectionOf⟩,
    Knot.Link.IsotopicB.refl _, ?_⟩
  intro d
  refine ⟨fun i _ => Subsingleton.elim _ _, ?_⟩
  revert d
  decide

/-- The code of the closed clasp with both crossings changed is the standard code
`LinkPoly.HomflyExample.hopf` of the Hopf link, with its two crossings exchanged. -/
theorem isIsoVia_hopf_closure_claspNeg :
    LinkPoly.HomflyExample.hopf.IsIsoVia (toPD (closure claspNeg 2))
      ((Equiv.swap (0 : Fin 2) 1).trans (finCongr (by decide))) (fun _ => 0) := by
  unfold PD.IsIsoVia
  decide

/-- The code of the closed clasp is the mirror image of the standard code of the Hopf link, with
its two crossings exchanged. -/
theorem isIsoVia_mirror_hopf_closure_clasp :
    LinkPoly.HomflyExample.hopf.mirror.IsIsoVia (toPD (closure clasp 2))
      ((Equiv.swap (0 : Fin 2) 1).trans (finCongr (by decide))) (fun _ => 0) := by
  unfold PD.IsIsoVia
  decide

/-- Two components that cross each other.  The flat Hopf link `Kirby.flatHopf`, the unit circle
of the horizontal plane and a circle through its disc, with linking number `1` and the framings
`0`, is the closure of the clasp with both crossings changed: its plane diagram
`Kirby.flatHopfDiagram` has the code of the closed word, the first circle being the closure of
the first component and the second circle the closure of the second, each run in the direction
of the tangle. -/
theorem isClosureLink_claspNeg :
    IsClosureLink claspNeg 2 { toLink := Kirby.flatHopf.toSphere, framing := fun _ => 0 } := by
  refine ⟨by decide, by decide,
    isIsoVia_hopf_closure_claspNeg.mapOrientation Kirby.flatHopfOrientation,
    Kirby.flatHopfDiagram, _, _, Kirby.flatHopf,
    isIsoVia_hopf_closure_claspNeg.isMarking Kirby.isMarking_hopf,
    ⟨Kirby.flatHopf, Knot.Link.IsotopicB.refl _, Kirby.flatHopfDiagram_isProjectionOf⟩,
    Knot.Link.IsotopicB.refl _, ?_⟩
  decide

/-- The complex Hopf link of the 3-sphere, the two great circles `t ↦ (e^{it}, 0)` and
`t ↦ (0, e^{it})`, with the framings `0`, is the closure of the clasp with both crossings
changed. -/
theorem isClosureLink_claspNeg_complexHopf :
    IsClosureLink claspNeg 2 { toLink := Kirby.complexHopf, framing := fun _ => 0 } :=
  isClosureLink_of_isotopic isClosureLink_claspNeg Kirby.isotopic_complexHopf_flatHopf.symm
    fun _ => rfl

/-- The mirror image of the flat Hopf link, with the framings `0`, is the closure of the clasp:
the mirror image of the diagram `Kirby.flatHopfDiagram` has the code of the closed word. -/
theorem isClosureLink_clasp :
    IsClosureLink clasp 2
      { toLink := Kirby.flatHopf.mirror.toSphere, framing := fun _ => 0 } := by
  refine ⟨by decide, by decide,
    isIsoVia_mirror_hopf_closure_clasp.mapOrientation
      ⟨Kirby.flatHopfOrientation.out, Kirby.flatHopfOrientation.out_edge,
        Kirby.flatHopfOrientation.out_opp, Kirby.flatHopfOrientation.loopDir⟩,
    Kirby.flatHopfDiagram.mirror, _, _, Kirby.flatHopf.mirror,
    isIsoVia_mirror_hopf_closure_clasp.isMarking Kirby.isMarking_hopf.mirror,
    PlaneDiagram.IsDiagramOf.mirror
      ⟨Kirby.flatHopf, Knot.Link.IsotopicB.refl _, Kirby.flatHopfDiagram_isProjectionOf⟩,
    Knot.Link.IsotopicB.refl _, ?_⟩
  decide

/-- The closed curl, with its component framed by its writhe as `Diagram.PD.linking` reads it off
the code, is a diagram of the closure in the sense of `Diagram.PD.IsFramedDiagramOfSphere`: the
framing of the closure is the blackboard framing. -/
theorem isFramedDiagramOfSphere_of_isClosureLink_kink
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsClosureLink kink 1 K) :
    ∃ o : (toPD (closure kink 1)).Orientation,
      (toPD (closure kink 1)).IsFramedDiagramOfSphere o
        (fun s => (toPD (closure kink 1)).linking o s s) K := by
  obtain ⟨-, hf, o, D, comp, par, L', hm, ⟨L'', hiso', hproj⟩, hiso, hd⟩ := h
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  refine ⟨o, L'', D, comp, par, e, hiso.trans hiso'.toSphere, hproj, hm, he, fun s => ?_⟩
  rw [Subsingleton.elim (e s) 0, hf 0]
  rcases (toPD (closure kink 1)).exists_eq_componentOf_or_loopComponent s with ⟨d, rfl⟩ | ⟨l, -⟩
  · exact BottomTangleSanity.linking_closure_kink o (fun x => (hd x).2) d d
  · have hl : (toPD (closure kink 1)).loops = 0 := by decide
    have hl' : l.val < (toPD (closure kink 1)).loops := l.isLt
    omega

/-! ### Linking matrices -/

/-- Two different components of the closure of the clasp have the linking number recorded by the
linking matrix of the bottom tangle. -/
theorem sphereLinkingNumber_of_isClosureLink_clasp
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsClosureLink clasp 2 K) {i j : Fin 2} (hij : i ≠ j) :
    K.toLink.sphereLinkingNumber i j = bottomLinkingMatrix clasp 2 i j := by
  obtain ⟨-, -, o, D, comp, par, L', hm, ⟨L'', hiso', hproj⟩, hiso, hd⟩ := h
  have hex : ∀ i : Fin 2, ∃ d : (toPD (closure clasp 2)).Dart,
      closureDartEnd clasp 2 d ∈ bottomPath clasp i := by decide
  obtain ⟨d, hd0⟩ := hex i
  obtain ⟨d', hd1⟩ := hex j
  have h0 : comp d = i := (hd d).1 i (Or.inl hd0)
  have h1 : comp d' = j := (hd d').1 j (Or.inl hd1)
  have hne : comp d ≠ comp d' := by rw [h0, h1]; exact hij
  have key := PD.LinkingSanity.linking_eq_linkingNumber_of_isMarking hm hproj hne
  rw [h0, h1] at key
  rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso, hiso'.linkingNumber_eq, ← key]
  exact BottomTangleSanity.linking_closure_clasp o (fun x => (hd x).2) d d' i j (Or.inl hd0)
    (Or.inl hd1)

/-- The linking matrix of the closure of the clasp, in the sense of `Knot.Link.linkingMatrix`, is
the linking matrix of the bottom tangle: framings `0` and linking number `-1`. -/
theorem linkingMatrix_of_isClosureLink_clasp
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsClosureLink clasp 2 K) :
    K.toLink.linkingMatrix K.framing = bottomLinkingMatrix clasp 2 ∧
      K.toLink.linkingMatrix K.framing = !![0, -1; -1, 0] := by
  have h1 : K.toLink.linkingMatrix K.framing = bottomLinkingMatrix clasp 2 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Knot.Link.linkingMatrix_apply_self]
      exact h.2.1 i
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij]
      exact sphereLinkingNumber_of_isClosureLink_clasp h hij
  refine ⟨h1, ?_⟩
  rw [h1]
  decide

/-- With both crossings of the clasp changed, the linking matrix of the closure is again the
linking matrix of the bottom tangle, now with linking number `1`. -/
theorem linkingMatrix_of_isClosureLink_claspNeg
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsClosureLink claspNeg 2 K) :
    K.toLink.linkingMatrix K.framing = bottomLinkingMatrix claspNeg 2 ∧
      K.toLink.linkingMatrix K.framing = !![0, 1; 1, 0] := by
  have h1 : K.toLink.linkingMatrix K.framing = bottomLinkingMatrix claspNeg 2 := by
    obtain ⟨-, hf, o, D, comp, par, L', hm, ⟨L'', hiso', hproj⟩, hiso, hd⟩ := h
    have hex : ∀ i : Fin 2, ∃ d : (toPD (closure claspNeg 2)).Dart,
        closureDartEnd claspNeg 2 d ∈ bottomPath claspNeg i := by decide
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Knot.Link.linkingMatrix_apply_self]
      exact hf i
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij]
      obtain ⟨d, hd0⟩ := hex i
      obtain ⟨d', hd1⟩ := hex j
      have h0 : comp d = i := (hd d).1 i (Or.inl hd0)
      have h1 : comp d' = j := (hd d').1 j (Or.inl hd1)
      have hne : comp d ≠ comp d' := by rw [h0, h1]; exact hij
      have key := PD.LinkingSanity.linking_eq_linkingNumber_of_isMarking hm hproj hne
      rw [h0, h1] at key
      rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso, hiso'.linkingNumber_eq,
        ← key]
      exact BottomTangleSanity.linking_closure_claspNeg o (fun x => (hd x).2) d d' i j
        (Or.inl hd0) (Or.inl hd1)
  refine ⟨h1, ?_⟩
  rw [h1]
  decide

/-- The linking matrix of the closure of the trivial bottom tangle with two components is zero,
as is the linking matrix of the bottom tangle. -/
theorem linkingMatrix_of_isClosureLink_trivial_two
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsClosureLink (trivial 2) 2 K) :
    K.toLink.linkingMatrix K.framing = bottomLinkingMatrix (trivial 2) 2 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Knot.Link.linkingMatrix_apply_self]
    exact h.2.1 i
  · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
      sphereLinkingNumber_of_numCrossings_eq_zero h (by decide) hij,
      BottomTangleSanity.bottomLinkingMatrix_trivial_two]
    rfl

/-! ### The numbering of the components

The clasp with a trivial arc to its right has three components, and the third is told from the
other two by its linking numbers. -/

/-- A diagram of a three-component bottom tangle: the clasp `Diagram.Sliced.BottomWord.clasp`
with a trivial arc to its right. -/
def claspTrivial : List (List Elementary) :=
  [[max, max, max], [id, crossPos, id, id, id], [id, crossPos, id, id, id]]

/-- The orientation of the code of the closed clasp with a trivial arc beside it that is induced
by the tangle. -/
def claspTrivialOrientation : (toPD (closure claspTrivial 3)).Orientation :=
  ⟨BottomTangleSanity.closureOut claspTrivial 3, by decide, by decide, fun _ => true⟩

/-- On the closed clasp with a trivial arc beside it, directed as the bottom tangle, the linking
number read off the code by `Diagram.PD.linking` of the components through darts on the `i`-th and
the `j`-th arc is the entry `(i, j)` of the linking matrix of the bottom tangle. -/
theorem linking_closure_claspTrivial (o : (toPD (closure claspTrivial 3)).Orientation)
    (ho : ∀ d, o.out d = true ↔
      ∃ i : Fin 3, closureDartEnd claspTrivial 3 d ∈ bottomPath claspTrivial i)
    (d d' : (toPD (closure claspTrivial 3)).Dart) (i j : Fin 3)
    (hd : closureDartEnd claspTrivial 3 d ∈ bottomPath claspTrivial i ∨
      closureDartEnd claspTrivial 3 d ∈ (bottomPath claspTrivial i).map (exit claspTrivial))
    (hd' : closureDartEnd claspTrivial 3 d' ∈ bottomPath claspTrivial j ∨
      closureDartEnd claspTrivial 3 d' ∈ (bottomPath claspTrivial j).map (exit claspTrivial)) :
    (toPD (closure claspTrivial 3)).linking o ((toPD (closure claspTrivial 3)).componentOf d)
      ((toPD (closure claspTrivial 3)).componentOf d') = bottomLinkingMatrix claspTrivial 3 i j := by
  rw [BottomTangleSanity.linking_congr _ o claspTrivialOrientation fun x => by
    rw [Bool.eq_iff_iff, ho x]; exact decide_eq_true_iff.symm]
  revert hd hd'
  revert d d'
  fin_cases i <;> fin_cases j <;> decide

/-- **The components of the closure are numbered as the components of the bottom tangle.** For
the clasp with a trivial arc to its right, the linking matrix of the closure in the sense of
`Knot.Link.linkingMatrix` is the linking matrix of the bottom tangle: the first two components
have linking number `-1`, and the third has linking number `0` with both.  No other numbering of
the three components has this matrix. -/
theorem linkingMatrix_of_isClosureLink_claspTrivial
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (h : IsClosureLink claspTrivial 3 K) :
    K.toLink.linkingMatrix K.framing = bottomLinkingMatrix claspTrivial 3 ∧
      K.toLink.linkingMatrix K.framing = !![0, -1, 0; -1, 0, 0; 0, 0, 0] := by
  have h1 : K.toLink.linkingMatrix K.framing = bottomLinkingMatrix claspTrivial 3 := by
    obtain ⟨-, hf, o, D, comp, par, L', hm, ⟨L'', hiso', hproj⟩, hiso, hd⟩ := h
    -- every dart lies on one of the two clasped arcs
    have hall : ∀ d : (toPD (closure claspTrivial 3)).Dart,
        (closureDartEnd claspTrivial 3 d ∈ bottomPath claspTrivial 0 ∨
          closureDartEnd claspTrivial 3 d ∈
            (bottomPath claspTrivial 0).map (exit claspTrivial)) ∨
        (closureDartEnd claspTrivial 3 d ∈ bottomPath claspTrivial 1 ∨
          closureDartEnd claspTrivial 3 d ∈
            (bottomPath claspTrivial 1).map (exit claspTrivial)) := by decide
    have hcomp : ∀ d, comp d ≠ 2 := by
      intro d h2
      rcases hall d with h0 | h0
      · exact absurd (((hd d).1 0 h0).symm.trans h2) (by decide)
      · exact absurd (((hd d).1 1 h0).symm.trans h2) (by decide)
    -- the third curve has no crossing, so its linking number with the other curves is zero
    have hzero : ∀ i j : Fin 3, i ≠ j → (i = 2 ∨ j = 2) → L''.linkingNumber i j = 0 := by
      intro i j hij h2
      have h3 := hproj.two_mul_linkingNumber_eq hij
      have hempty : D.crossings ∩ (Set.range (D i) ∩ Set.range (D j)) = ∅ := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hp, ⟨s, rfl⟩, ⟨t, ht⟩⟩
        rcases h2 with rfl | rfl
        · obtain ⟨d, hd2⟩ := hm.exists_comp_eq hp
          exact hcomp d hd2
        · obtain ⟨d, hd2⟩ := hm.exists_comp_eq (ht ▸ hp)
          exact hcomp d hd2
      rw [hempty, finsum_mem_empty] at h3
      omega
    have hex : ∀ i : Fin 3, i ≠ 2 → ∃ d : (toPD (closure claspTrivial 3)).Dart,
        closureDartEnd claspTrivial 3 d ∈ bottomPath claspTrivial i := by decide
    have hmat : ∀ i : Fin 3, bottomLinkingMatrix claspTrivial 3 i 2 = 0 ∧
        bottomLinkingMatrix claspTrivial 3 2 i = 0 := by decide
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Knot.Link.linkingMatrix_apply_self]
      exact hf i
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
        Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso, hiso'.linkingNumber_eq]
      by_cases h2 : i = 2 ∨ j = 2
      · rw [hzero i j hij h2]
        rcases h2 with rfl | rfl
        · exact (hmat j).2.symm
        · exact (hmat i).1.symm
      · rw [not_or] at h2
        obtain ⟨d, hd0⟩ := hex i h2.1
        obtain ⟨d', hd1⟩ := hex j h2.2
        have h0 : comp d = i := (hd d).1 i (Or.inl hd0)
        have h1 : comp d' = j := (hd d').1 j (Or.inl hd1)
        have hne : comp d ≠ comp d' := by rw [h0, h1]; exact hij
        have key := PD.LinkingSanity.linking_eq_linkingNumber_of_isMarking hm hproj hne
        rw [h0, h1] at key
        rw [← key]
        exact linking_closure_claspTrivial o (fun x => (hd x).2) d d' i j (Or.inl hd0)
          (Or.inl hd1)
  refine ⟨h1, ?_⟩
  rw [h1]
  decide

/-! ### Framed links that are not the closure -/

/-- The unknot with framing `0` is not the closure of the curl, the unknot with framing `1` is
not the closure of the trivial arc, and the trefoil with framing `0` is not the closure of the arc
with three crossings: the framing of the closure is the writhe of the diagram. -/
theorem not_isClosureLink_of_framing :
    ¬ IsClosureLink kink 1 { toLink := Knot.unknot.toSphere, framing := fun _ => 0 } ∧
      ¬ IsClosureLink (trivial 1) 1 { toLink := Knot.unknot.toSphere, framing := fun _ => 1 } ∧
      ¬ IsClosureLink trefoil 1 { toLink := Knot.leftTrefoil.toSphere, framing := fun _ => 0 } :=
  ⟨fun h => absurd (h.2.1 0) (by decide), fun h => absurd (h.2.1 0) (by decide),
    fun h => absurd (h.2.1 0) (by decide)⟩

/-- A word that draws an arc and a circle, or two strands from top to bottom, is not a diagram of
a bottom tangle, and no framed link is its closure. -/
theorem not_isClosureLink_of_not_isBottomTangle
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsClosureLink [[max], [min], [max]] 1 K ∧ ¬ IsClosureLink [[id, id]] 1 K :=
  ⟨fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide)⟩

/-- The trefoil, with any framing, is neither the closure of the trivial arc nor the closure of
the curl. -/
theorem not_isClosureLink_leftTrefoil (f : Fin 1 → ℤ) :
    ¬ IsClosureLink (trivial 1) 1 { toLink := Knot.leftTrefoil.toSphere, framing := f } ∧
      ¬ IsClosureLink kink 1 { toLink := Knot.leftTrefoil.toSphere, framing := f } := by
  constructor
  · intro h
    exact Knot.not_isotopic_leftTrefoil_unknot
      (Knot.Link.isotopic_toSphere_iff.1 ((isClosureLink_trivial_one_iff _).1 h).1)
  · intro h
    exact Knot.not_isotopic_leftTrefoil_unknot
      (Knot.Link.isotopic_toSphere_iff.1 ((isClosureLink_kink_iff _).1 h).1)

/-- The Hopf link, whose linking number is `-1`, is not the closure of the trivial bottom tangle
with two components, whatever the framings. -/
theorem not_isClosureLink_trivial_two_hopfLink (f : Fin 2 → ℤ) :
    ¬ IsClosureLink (trivial 2) 2 { toLink := Knot.hopfLink.toSphere, framing := f } := by
  intro h
  have h1 := sphereLinkingNumber_of_numCrossings_eq_zero h (by decide)
    (show (0 : Fin 2) ≠ 1 by decide)
  rw [Knot.Link.sphereLinkingNumber_toSphere,
    Knot.Link.linkingNumber_hopfLink (by decide)] at h1
  exact absurd h1 (by decide)

/-- The trivial link with two components is not the closure of the clasp, whatever the
framings. -/
theorem not_isClosureLink_clasp_unlink (f : Fin 2 → ℤ) :
    ¬ IsClosureLink clasp 2 { toLink := (Knot.unlink 2).toSphere, framing := f } := by
  intro h
  have h1 := sphereLinkingNumber_of_isClosureLink_clasp h (show (0 : Fin 2) ≠ 1 by decide)
  rw [Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.linkingNumber_unlink] at h1
  exact absurd h1 (by decide)

/-- The Hopf link `Knot.hopfLink`, whose linking number is `-1`, is not the closure of the clasp
with both crossings changed, whose linking number is `1`. -/
theorem not_isClosureLink_claspNeg_hopfLink (f : Fin 2 → ℤ) :
    ¬ IsClosureLink claspNeg 2 { toLink := Knot.hopfLink.toSphere, framing := f } := by
  intro h
  have h1 := congrFun (congrFun (linkingMatrix_of_isClosureLink_claspNeg h).2 0) 1
  rw [Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide), Knot.Link.sphereLinkingNumber_toSphere,
    Knot.Link.linkingNumber_hopfLink (by decide)] at h1
  exact absurd h1 (by decide)

/-- The flat Hopf link itself, whose linking number is `1`, is not the closure of the clasp,
whatever the framings: the closure of the clasp is its mirror image. -/
theorem not_isClosureLink_clasp_flatHopf (f : Fin 2 → ℤ) :
    ¬ IsClosureLink clasp 2 { toLink := Kirby.flatHopf.toSphere, framing := f } := by
  intro h
  have h1 := congrFun (congrFun (linkingMatrix_of_isClosureLink_clasp h).2 0) 1
  have h2 :=
    congrFun (congrFun (linkingMatrix_of_isClosureLink_claspNeg isClosureLink_claspNeg).2 0) 1
  rw [Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide)] at h1 h2
  exact absurd (h2.symm.trans h1) (by decide)

end Diagram.Sliced.BottomClosureSanity
