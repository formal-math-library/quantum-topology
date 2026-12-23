/-
A curl added to a blackboard diagram of a framed link twists the framing of its component.
-/
import Canon.Diagram.BlackboardDiagram
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.CurlMarking
import Canon.Lemmas.Diagram.CurlUnique
import Canon.Lemmas.Diagram.FramedTrade
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.Diagram.PlaneCode
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.PresentsMoves
import Canon.Lemmas.Diagram.PresentsSelfWrithe
import Canon.Lemmas.Knot.FramedTwistLinking

/-!
# Curls and blackboard framings

Let a code be read off a plane diagram and let a curl be added to the code, on any arc or on a
component without crossings.  The code with the curl is read off the plane diagram with a kink at
the place of the curl, a diagram of the same link; its blackboard framing differs by one twist,
the sign of the curl, on the component of the curl.

## Main results

* `Diagram.PD.IsBlackboardDiagramOf.twist_of_curl`: the twist of the framing.
* `Diagram.PD.IsBlackboardDiagramOf.twist_of_negative_curl`: a negative curl is the twist `-1`.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

/-- **A curl twists the blackboard framing.**  Let `P` be a blackboard diagram of `L` and let
`P'` be `P` with a curl at the dart `d` added, directions and numbers of the components being
carried along.  Then `P'` is a blackboard diagram of `L` with one twist, the sign of the curl,
added on the component of the curl. -/
theorem IsBlackboardDiagramOf.twist_of_curl {k : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation} {e : P.Component ≃ Fin k} {e' : P'.Component ≃ Fin k}
    (hP : P.IsBlackboardDiagramOf o L e) {d : P'.Dart} (hd : P'.edge d = P'.rot d)
    (hc : P'.ErasesCarryingTo [d.1] P (LabelledCode.track ⟨P', o', e', e'.injective⟩)
      (LabelledCode.track ⟨P, o, e, e.injective⟩)) :
    P'.IsBlackboardDiagramOf o'
      (L.twist (Pi.single (e' (P'.componentOf d)) (P'.sign o' d.1))) e' := by
  obtain ⟨K, D, comp, par, hLK, hD, hm, he⟩ := hP
  obtain ⟨f, r, hE, ht⟩ := hc
  obtain ⟨D', comp', par', hiff, hm', he'⟩ :=
    IsMarking.exists_curl_marking (X := ⟨P, o, e, e.injective⟩)
      (Y := ⟨P', o', e', e'.injective⟩) hm he hD.1 hd hE fun z => ht z.1 z.2
  obtain ⟨L', hiso, hproj⟩ := (hiff K.toLink).1 hD.1.isDiagramOf
  refine ⟨horizontalFramed L' hproj.deriv_horizontal, D', comp', par', ?_,
    ⟨hproj, fun i t => ⟨rfl, inner_leftNormal_self _⟩⟩, hm', he'⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Pi.single (M := fun _ : Fin k => ℤ) (e' (P'.componentOf d))
      (P'.sign o' d.1) := ⟨_, rfl⟩
  rw [← hv]
  refine (hLK.twist v).trans
    (Knot.FramedLink.isotopic_of_isotopic_toLink_of_linkingIntegral_eq hiso ?_)
  -- the self-crossings of a curve: those of the old curve, and the curl
  have hlab : ∀ x j, comp' (f x, j + r x) = comp (x, j) := fun x j =>
    (he' _).symm.trans ((congrArg Prod.snd (ht x j)).trans (he _))
  have hfour : ∀ {Q : PD} {oQ : Q.Orientation} {E : PlaneDiagram k} {cQ : Q.Dart → Fin k}
      {pQ : Q.Dart → ℝ}, Q.IsMarking oQ E cQ pQ → ∀ (x : Q.Crossing) (i : Fin k),
      (cQ (x, 0) = i ∧ cQ (x, 1) = i) ↔ ∀ j, cQ (x, j) = i := by
    intro Q oQ E cQ pQ hQ x i
    refine ⟨fun h j => ?_, fun h => ⟨h 0, h 1⟩⟩
    rcases zmod_four_cases j with rfl | rfl | rfl | rfl
    exacts [h.1, h.2, (hQ.comp_opp (x, 0)).trans h.1, (hQ.comp_opp (x, 1)).trans h.2]
  have hcurl : ∀ j, comp' (d.1, j) = e' (P'.componentOf d) := by
    intro j
    rw [← he' (d.1, j)]
    show e' _ = e' _
    have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 1 + 2 := by decide
    rcases key d.2 j with h | h | h | h <;> subst h
    · rfl
    · show e' (P'.componentOf (P'.rot d)) = _
      rw [← hd, P'.componentOf_edge_eq]
    · show e' (P'.componentOf (P'.opp d)) = _
      rw [P'.componentOf_opp_eq]
    · show e' (P'.componentOf (P'.opp (P'.rot d))) = _
      rw [P'.componentOf_opp_eq, ← hd, P'.componentOf_edge_eq]
  have hsum : ∀ i, ∑ᶠ p ∈ D'.overCrossings i i, D'.localWrithe p =
      (∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p) + v i := by
    classical
    intro i
    rw [← hm'.sum_sign_self i, ← hm.sum_sign_self i, Finset.sum_filter, Finset.sum_filter,
      hE.sum_eq fun c => if comp' (c, 0) = i ∧ comp' (c, 1) = i then P'.sign o' c else 0,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ?_) ?_
    · refine if_congr ?_ (sign_eq_of_dart_eq o o' x (f x) (r x) (hE.2.2.2.2 x)
        fun j => congrArg Prod.fst (ht x j)) rfl
      rw [hfour hm', hfour hm]
      exact ⟨fun h j => (hlab x j).symm.trans (h _),
        fun h j => by rw [← sub_add_cancel j (r x), hlab]; exact h _⟩
    · rw [hcurl, hcurl, hv, Pi.single_apply]
      exact if_congr (and_self_iff.trans eq_comm) rfl rfl
  choose ε₁ hε₁ h1 using fun i => hD.1.exists_pos_linkingIntegral_pushoff_eq hD.2 i
  choose ε₂ hε₂ h2 using fun i => hproj.exists_pos_linkingIntegral_pushoff_eq
    (K := horizontalFramed L' hproj.deriv_horizontal)
    (fun i t => ⟨rfl, inner_leftNormal_self _⟩) i
  obtain ⟨η₁, hη₁, hle₁⟩ := NormalBand.exists_pos_forall_le ε₁ hε₁
  obtain ⟨η₂, hη₂, hle₂⟩ := NormalBand.exists_pos_forall_le ε₂ hε₂
  obtain ⟨η₃, hη₃, h3⟩ := K.exists_pos_forall_linkingIntegral_pushoff_twist v
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), fun ε hε hle i => ?_⟩
  show Knot.linkingIntegral (K.toFun i) ((K.twist v).pushoff i ε) = _
  rw [h3 ε hε (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) i,
    h1 i ε hε ((hle.trans (min_le_left _ _)).trans (hle₁ i)),
    h2 i ε hε ((hle.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hle₂ i)), hsum i]
  push_cast
  ring

/-- **A negative curl is the twist `-1`.**  If the curl is passed clockwise and first along the
undercrossing, one negative twist is added on its component. -/
theorem IsBlackboardDiagramOf.twist_of_negative_curl {k : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation} {e : P.Component ≃ Fin k} {e' : P'.Component ≃ Fin k}
    (hP : P.IsBlackboardDiagramOf o L e) {d : P'.Dart} (hd : P'.edge d = P'.rot d)
    (hover : P'.isOver (P'.rot d) = false) {j : Fin k} (hj : e' (P'.componentOf d) = j)
    (hc : P'.ErasesCarryingTo [d.1] P (LabelledCode.track ⟨P', o', e', e'.injective⟩)
      (LabelledCode.track ⟨P, o, e, e.injective⟩)) :
    P'.IsBlackboardDiagramOf o' (L.twist (Pi.single j (-1))) e' := by
  have h := hP.twist_of_curl hd hc
  have hov : P'.isOver d = true := by
    have h1 : P'.isOver (P'.rot d) = !P'.isOver d := P'.isOver_rot d.1 d.2
    rw [hover] at h1
    simpa using h1.symm
  rwa [P'.sign_of_edge_eq_rot o' d hd, if_pos hov, hj] at h

end PD

end Diagram
