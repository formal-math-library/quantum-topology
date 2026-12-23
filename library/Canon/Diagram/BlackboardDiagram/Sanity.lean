/-
Tests for blackboard diagrams of framed links.
-/
import Canon.Diagram.BlackboardDiagram
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.PresentsSelfWrithe
import Canon.Lemmas.Diagram.SelfCrossings
import Canon.Lemmas.Knot.FramedTwistLinking

/-!
# Tests for blackboard diagrams of framed links

The code without crossings and with one loop is a diagram of the round unknots with horizontal
normals and not of the horizontally framed curl, whose self-linking number is not zero.  The
relation depends on the isotopy class of the framed link alone, and the numbering of the
components follows the plane diagram.  The writhe and the writhe of every numbered component are
invariants of the framed link, so that beside a circle a kink has to get its own number, and the
signs of the crossings are those of the picture, so that no negative kink draws the curl.
-/

namespace Diagram

namespace PD

namespace BlackboardDiagramSanity

open Example

variable {P : PD} {o : P.Orientation} {k : ℕ}
  {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {e : P.Component ≃ Fin k}

/-- Isotopic framed links have the same diagrams. -/
theorem isBlackboardDiagramOf_of_isotopic (h : P.IsBlackboardDiagramOf o L e)
    (hL : L'.IsotopicB L) : P.IsBlackboardDiagramOf o L' e := by
  obtain ⟨K, D, comp, par, hK, hD, hm, hc⟩ := h
  exact ⟨K, D, comp, par, hL.trans hK, hD, hm, hc⟩

/-- One plane diagram serves for the code and for the numbering: it has the code and is the
picture of an isotopic framed link, and a component of the code through a crossing is numbered by
a curve through a crossing. -/
theorem exists_crossing_on_component (h : P.IsBlackboardDiagramOf o L e) :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) (D : PlaneDiagram k),
      L.IsotopicB K ∧ D.IsBlackboardProjectionOf K ∧ P.Presents o D ∧
        ∀ d, ∃ t, D (e (P.componentOf d)) t ∈ D.crossings := by
  obtain ⟨K, D, comp, par, hK, hD, hm, hc⟩ := h
  exact ⟨K, D, hK, hD, ⟨comp, par, hm⟩, fun d => ⟨par d, by rw [hc d]; exact hm.mem_crossings d⟩⟩

/-- The round circle numbered. -/
def circleComponents : (unlink 1).Component ≃ Fin 1 where
  toFun _ := 0
  invFun _ := Sum.inr ⟨0, Nat.one_pos⟩
  left_inv
    | Sum.inl q => Quotient.inductionOn q fun d => d.1.elim0
    | Sum.inr i => congrArg Sum.inr (Fin.ext (Nat.lt_one_iff.1 i.isLt).symm)
  right_inv _ := Subsingleton.elim _ _

/-- The code without crossings and with one loop is a diagram of the round unknot with the
normals that point to the centre, whatever its direction. -/
theorem isBlackboardDiagramOf_inwardUnknot (o : (unlink 1).Orientation) :
    (unlink 1).IsBlackboardDiagramOf o inwardUnknot circleComponents := by
  refine ⟨inwardUnknot, roundCircle, fun d => d.1.elim0, fun d => d.1.elim0,
    Knot.FramedLink.IsotopicB.refl _, ?_, ?_, fun d => d.1.elim0⟩
  · exact ⟨roundCircle_isProjectionOf_unknot, fun _ _ => ⟨rfl, inner_leftNormal_self _⟩⟩
  · refine ⟨fun d => d.1.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
      fun d => d.1.elim0, ?_⟩
    · rw [crossings_roundCircle]
      exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
    · show 1 = Nat.card {i : Fin 1 // ∀ t, roundCircle i t ∉ roundCircle.crossings}
      rw [crossings_roundCircle]
      simp

/-- A diagram without crossings is not a diagram of a framed knot with a blackboard picture of
nonzero writhe. -/
theorem not_isBlackboardDiagramOf_of_writhe {P : PD} {o : P.Orientation}
    (hP : P.numCrossings = 0) {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {e : P.Component ≃ Fin 1} {D₀ : PlaneDiagram 1} (hD₀ : D₀.IsBlackboardProjectionOf L)
    (hw : D₀.writhe ≠ 0) : ¬ P.IsBlackboardDiagramOf o L e := by
  rintro ⟨K, D, comp, par, hK, hD, hm, -⟩
  have hempty : D.crossings = ∅ := by
    rw [← hm.2.2.2.2.1.image_eq, Set.image_eq_empty]
    exact Set.eq_empty_of_forall_notMem fun c _ => (Fin.cast hP c).elim0
  exact hw ((hD₀.1.writhe_eq_of_framed_isotopic hD₀.2 hD.1 hD.2 hK).trans
    (PlaneDiagram.writhe_eq_zero_of_crossings_eq_empty _ hempty))

/-- The code without crossings is not a diagram of the horizontally framed curl, an unknot with
self-linking number one. -/
theorem not_isBlackboardDiagramOf_horizontalCurl (o : (unlink 1).Orientation)
    (e : (unlink 1).Component ≃ Fin 1) :
    ¬ (unlink 1).IsBlackboardDiagramOf o horizontalCurl e :=
  not_isBlackboardDiagramOf_of_writhe rfl
    ⟨curlDiagram_isProjectionOf_curl, fun _ _ => ⟨rfl, inner_leftNormal_self _⟩⟩
    (by rw [Knot.writhe_curlDiagram]; exact one_ne_zero)

/-- The kink is a diagram of the unknot with framing one: of some framed knot, of which the code
without crossings is no diagram. -/
theorem exists_isBlackboardDiagramOf_kink :
    ∃ (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (e : kink.Component ≃ Fin 1),
      kink.IsBlackboardDiagramOf Example.kinkOrientation L e ∧
        ∀ (o : (unlink 1).Orientation) (e' : (unlink 1).Component ≃ Fin 1),
          ¬ (unlink 1).IsBlackboardDiagramOf o L e' := by
  obtain ⟨L, hL⟩ := kinkPlane.exists_isProjectionOf
  have h1 : ∀ d, kink.componentOf d = kink.componentOf (⟨0, Nat.one_pos⟩, 1) := by decide +kernel
  let e : kink.Component ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => kink.componentOf (⟨0, Nat.one_pos⟩, 1)
      left_inv := fun c => match c with
        | Sum.inl q => Quotient.inductionOn q fun d => (h1 d).symm
        | Sum.inr i => i.elim0
      right_inv := fun _ => Subsingleton.elim _ _ }
  obtain ⟨comp, par, hm⟩ := PresentsSanity.presents_kinkCode_true
  have hbb : kinkPlane.IsBlackboardProjectionOf (horizontalFramed L hL.deriv_horizontal) :=
    ⟨hL, fun _ _ => ⟨rfl, inner_leftNormal_self _⟩⟩
  exact ⟨horizontalFramed L hL.deriv_horizontal, e,
    ⟨_, kinkPlane, comp, par, Knot.FramedLink.IsotopicB.refl _, hbb, hm,
      fun d => Subsingleton.elim _ _⟩,
    fun o e' => not_isBlackboardDiagramOf_of_writhe rfl hbb
      (by rw [kinkPlane_writhe]; exact one_ne_zero)⟩

/-! ### Invariance and numbering -/

section Invariants

variable {k : ℕ}

/-- The writhe of a component is the signed count of the self-crossings of its curve. -/
theorem linking_self_eq {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
    {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par) {e : P.Component ≃ Fin k}
    (he : ∀ d, e (P.componentOf d) = comp d) (x : P.Component) :
    P.linking o x x = ∑ᶠ p ∈ D.overCrossings (e x) (e x), D.localWrithe p := by
  rcases x with q | l
  · induction q using Quotient.inductionOn with
    | h d =>
      show P.linking o (P.componentOf d) (P.componentOf d) = _
      rw [hm.linking_self_eq_finsum d, ← he d]
      rfl
  · have hne : ∀ d, comp d ≠ e (Sum.inr l) := fun d hd =>
      Sum.inl_ne_inr (e.injective ((he d).trans hd))
    have hempty : D.overCrossings (e (Sum.inr l)) (e (Sum.inr l)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨s, t, hs, -, -, -⟩ := id hp
      obtain ⟨d, hd⟩ := hm.exists_comp_eq (hs ▸ D.overCrossings_subset _ _ hp)
      exact hne d hd
    rw [hempty, finsum_mem_empty]
    unfold PD.linking
    refine Finset.sum_eq_zero fun c hc => ?_
    simp only [Finset.mem_filter] at hc
    exact absurd hc.2.1 Sum.inl_ne_inr

/-- **The writhes of the components are invariants of the framed link**, matched by the
numberings. -/
theorem linking_self_eq_of_diagrams {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {e : P.Component ≃ Fin k}
    {e' : P'.Component ≃ Fin k} (h : P.IsBlackboardDiagramOf o L e)
    (h' : P'.IsBlackboardDiagramOf o' L e') {x : P.Component} {x' : P'.Component}
    (hx : e x = e' x') : P.linking o x x = P'.linking o' x' x' := by
  obtain ⟨K, D, comp, par, hLK, hD, hm, he⟩ := h
  obtain ⟨K', D', comp', par', hLK', hD', hm', he'⟩ := h'
  rw [linking_self_eq hm he, linking_self_eq hm' he', hx]
  exact hD.1.finsum_overCrossings_eq_of_framed_isotopic hD.2 hD'.1 hD'.2 (hLK.symm.trans hLK') _ _

/-- Renumbering the components of the framed link renumbers those of its diagrams. -/
theorem reindex {P : PD} {o : P.Orientation} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    {e : P.Component ≃ Fin k} (h : P.IsBlackboardDiagramOf o L e) (σ : Equiv.Perm (Fin k)) :
    P.IsBlackboardDiagramOf o (L.reindex σ) (e.trans σ.symm) := by
  obtain ⟨K, D, comp, par, hLK, hD, hm, he⟩ := h
  exact ⟨K.reindex σ, D.reindex σ, fun d => σ.symm (comp d), par, hLK.reindex σ,
    ⟨hD.1.reindex σ, fun i t => hD.2 (σ i) t⟩, hm.reindex σ, fun d => congrArg σ.symm (he d)⟩

/-- The writhe of the diagram is an invariant of the framed link. -/
theorem writhe_eq_of_diagrams {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {e : P.Component ≃ Fin k}
    {e' : P'.Component ≃ Fin k} (h : P.IsBlackboardDiagramOf o L e)
    (h' : P'.IsBlackboardDiagramOf o' L e') : P.writhe o = P'.writhe o' := by
  obtain ⟨K, D, comp, par, hLK, hD, hm, -⟩ := h
  obtain ⟨K', D', comp', par', hLK', hD', hm', -⟩ := h'
  rw [hm.writhe_eq, hm'.writhe_eq]
  exact hD.1.writhe_eq_of_framed_isotopic hD.2 hD'.1 hD'.2 (hLK.symm.trans hLK')

/-- **The code has the crossing signs of the picture**, so it is not that of the mirror image. -/
theorem writhe_eq_of_picture {P : PD} {o : P.Orientation}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {e : P.Component ≃ Fin k}
    {D₀ : PlaneDiagram k} (hD₀ : D₀.IsBlackboardProjectionOf L)
    (h : P.IsBlackboardDiagramOf o L e) : P.writhe o = D₀.writhe := by
  obtain ⟨K, D, comp, par, hK, hD, hm, -⟩ := h
  rw [hm.writhe_eq]
  exact (hD₀.1.writhe_eq_of_framed_isotopic hD₀.2 hD.1 hD.2 hK).symm

/-- The horizontally framed curl, of writhe one, is not drawn by the negative kink. -/
theorem not_isBlackboardDiagramOf_kinkNeg (e : kinkNeg.Component ≃ Fin 1) :
    ¬ kinkNeg.IsBlackboardDiagramOf Example.kinkNegOrientation horizontalCurl e := by
  intro h
  have hw := writhe_eq_of_picture (D₀ := Knot.curlDiagram)
    ⟨curlDiagram_isProjectionOf_curl, fun _ _ => ⟨rfl, inner_leftNormal_self _⟩⟩ h
  rw [Knot.writhe_curlDiagram] at hw
  exact absurd hw (by decide +kernel)

/-- The positive kink, and not the negative one, is a diagram of the framed knot of the plane kink
of writhe one. -/
theorem exists_kink_not_kinkNeg :
    ∃ (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (e : kink.Component ≃ Fin 1),
      kinkPlane.IsBlackboardProjectionOf L ∧
        kink.IsBlackboardDiagramOf Example.kinkOrientation L e ∧
          ∀ e' : kinkNeg.Component ≃ Fin 1,
            ¬ kinkNeg.IsBlackboardDiagramOf Example.kinkNegOrientation L e' := by
  obtain ⟨L, hL⟩ := kinkPlane.exists_isProjectionOf
  have h1 : ∀ d, kink.componentOf d = kink.componentOf (⟨0, Nat.one_pos⟩, 1) := by decide +kernel
  let e : kink.Component ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => kink.componentOf (⟨0, Nat.one_pos⟩, 1)
      left_inv := fun c => match c with
        | Sum.inl q => Quotient.inductionOn q fun d => (h1 d).symm
        | Sum.inr i => i.elim0
      right_inv := fun _ => Subsingleton.elim _ _ }
  obtain ⟨comp, par, hm⟩ := PresentsSanity.presents_kinkCode_true
  have hbb : kinkPlane.IsBlackboardProjectionOf (horizontalFramed L hL.deriv_horizontal) :=
    ⟨hL, fun _ _ => ⟨rfl, inner_leftNormal_self _⟩⟩
  refine ⟨horizontalFramed L hL.deriv_horizontal, e, hbb,
    ⟨_, kinkPlane, comp, par, Knot.FramedLink.IsotopicB.refl _, hbb, hm,
      fun d => Subsingleton.elim _ _⟩, fun e' h => ?_⟩
  have hw := writhe_eq_of_picture hbb h
  rw [kinkPlane_writhe] at hw
  exact absurd hw (by decide +kernel)

/-- The numbering of the one-crossing code, the kink first. -/
def kinkEquiv (n : ℕ)
    (h : ∀ d, (kinkCode n).componentOf d = (kinkCode n).componentOf ((0 : Fin 1), (0 : ZMod 4))) :
    (kinkCode n).Component ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases ((kinkCode n).componentOf ((0 : Fin 1), (0 : ZMod 4))) Sum.inr
  left_inv
    | Sum.inl q => Quotient.inductionOn q fun d => (h d).symm
    | Sum.inr _ => rfl
  right_inv := Fin.cases rfl fun _ => rfl

theorem kink_one_component : ∀ d,
    (kinkCode 1).componentOf d = (kinkCode 1).componentOf ((0 : Fin 1), (0 : ZMod 4)) := by
  decide +kernel

/-- Beside a circle the kink has to get the number of the curled component. -/
theorem not_isBlackboardDiagramOf_swap {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2}
    (h : (kinkCode 1).IsBlackboardDiagramOf (Diagram.kinkOrientation 1) L
      (kinkEquiv 1 kink_one_component)) :
    ¬ (kinkCode 1).IsBlackboardDiagramOf (Diagram.kinkOrientation 1) L
      ((kinkEquiv 1 kink_one_component).trans (Equiv.swap 0 1)) := by
  intro h'
  exact absurd (linking_self_eq_of_diagrams h h'
    (x := (kinkCode 1).componentOf ((0 : Fin 1), (0 : ZMod 4)))
    (x' := (kinkCode 1).loopComponent ⟨0, Nat.one_pos⟩) rfl) (by decide +kernel)

end Invariants

end BlackboardDiagramSanity

end PD

end Diagram
