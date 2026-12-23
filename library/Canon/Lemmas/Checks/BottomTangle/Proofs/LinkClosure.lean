import Canon.Bridge.Proofs.Diagram.ClosureLinkExists
import Canon.Bridge.Proofs.Diagram.DiagramWord
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Bridge.Proofs.HenningsSmall.State
import Canon.Lemmas.Checks.BottomTangle.Proofs.ArcPieces
import Canon.Lemmas.Checks.BottomTangle.Proofs.LoweredArcs

/-!
# Every framed link is the closure of a bottom tangle

An oriented, ordered framed link in the 3-sphere is the closure of a bottom tangle. A diagram of the
link, its strands numbered by the components, is isotopic to one that starts with the arcs below a
bottom tangle; the part above the arcs is a bottom tangle, and the diagram is one of its closure,
with the same numbers, directions and self-writhes.

## Main results

* `Checks.BottomTangle.exists_isNumberedDiagram_closure`: the closure of a word as a numbered
  diagram.
* `Checks.BottomTangle.exists_isClosureLink`: every framed link in the 3-sphere is the closure of a
  bottom tangle word.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon Canon.SlicedTangle Canon.BottomTangleDiagram Diagram Diagram.Sliced

namespace Checks.BottomTangle

variable {κ κ' : Type} {n : ℕ}

/-- In a closed word every end is at the top of a slice. -/
theorem exists_mem_tgt {w : List (Slice κ (NoCoupon κ))} (hw : IsPath [] w [])
    {x : Slice κ (NoCoupon κ)} (hx : x ∈ w) {a : TangleEnd κ} (ha : a ∈ x.src ++ x.tgt) :
    ∃ y ∈ w, a ∈ y.tgt := by
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
    obtain ⟨s, hp, hq⟩ := isPath_append_iff.1 hw
    obtain rfl : x.src = s := hq.1
    rcases hp.eq_or_exists_tgt with e | ⟨y, hy, e⟩
    · rw [e] at ha
      exact absurd ha List.not_mem_nil
    · exact ⟨y, List.mem_append_left _ hy, e ▸ ha⟩
  · exact ⟨x, hx, ha⟩

/-- Colours given twice, the second time back to the first ones, are unchanged. -/
theorem recolour_recolour {g : κ → κ'} {g' : κ' → κ} (hg : Function.LeftInverse g' g)
    (w : List (Slice κ (NoCoupon κ))) : recolour g' (recolour g w) = w := by
  rw [recolour, recolour, List.map_map]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id w)
  exact (Slice.colourStrands_colourStrands g g' x).trans
    ((congrArg (fun f => x.colourStrands f) hg.comp_eq_id).trans (colourStrands_id x))

/-- A bijective recolouring keeps a word colour-connected. -/
theorem colourConnected_recolour {w : List (Slice κ (NoCoupon κ))} (h : ColourConnected w)
    (g : κ ≃ κ') : ColourConnected (recolour g w) := fun _ f v hv hrec x hx a ha y hy b hb hab => by
  refine h (g.symm ∘ f) v hv ?_ x hx a ha y hy b hb (congrArg g.symm hab)
  rw [← recolour_recolour g.symm_apply_apply w, ← hrec, recolour, recolour, recolour, List.map_map]
  exact List.map_congr_left fun x _ => (Slice.colourStrands_colourStrands f g.symm x).symm

/-- If all labels occur and no two colours of the same shape lie over one label, the labels are
those of the components. -/
theorem isComponentLabelled_of_colourConnected
    {d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []} (h : ColourConnected d.slices)
    (hocc : ∀ i, ∃ x ∈ d.slices, ∃ a ∈ x.src ++ x.tgt, a.1 = i) : d.IsComponentLabelled := by
  refine isComponentLabelled_of_colourings d hocc fun {α} _ {v} hv hrec => ?_
  obtain ⟨u, rfl, hu⟩ := exists_pairedWord hrec
  have hp : IsPath [] u [] := isPath_of_pairs (s := []) (t := []) hv (hu ▸ d.isPath)
  have hg : ∀ i, ∃ c, ∀ x ∈ u, ∀ a ∈ x.tgt, a.1.2 = i → a.1.1 = c := fun i => by
    obtain ⟨x, hx, a, ha, rfl⟩ := hocc i
    obtain ⟨y, hy, ha⟩ := exists_mem_tgt d.isPath hx ha
    rw [← hu] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [Slice.tgt_colourStrands] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨b.1.1, fun x hx a ha e => congrArg Prod.fst (h Prod.snd u hp hu x hx a ha z hz b hb e)⟩
  choose g hg using hg
  refine ⟨g, fun x hx a ha => ?_⟩
  obtain ⟨y, hy, ha⟩ := exists_mem_tgt hv hx ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  rw [Slice.tgt_colourStrands] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact ⟨b.1.2, (hg _ z hz b hb rfl).symm⟩

/-- A word above the arcs of all colours is determined by its shape if the word with the arcs is
colour-connected. -/
theorem eq_of_colourConnected {v v' : List (Slice (Fin n) (NoCoupon (Fin n)))}
    (h : ColourConnected (colouredArcs _root_.id 0 ++ v)) (hv : IsPath (pairEnds _root_.id) v [])
    (hv' : IsPath (pairEnds _root_.id) v' [])
    (hrec : recolour (fun _ => ()) v = recolour (fun _ => ()) v') : v = v' := by
  have ha := isPath_colouredArcs (_root_.id : Fin n → Fin n) 0
  obtain ⟨p, hp, hp'⟩ := exists_pairedWord (w := colouredArcs _root_.id 0 ++ v)
    (w' := colouredArcs _root_.id 0 ++ v') (by
      rw [recolour, recolour, List.map_append, List.map_append]
      exact congrArg _ hrec)
  have hpath : IsPath [] p [] := isPath_of_pairs (s := []) (t := []) (hp ▸ ha.append hv)
    (hp' ▸ ha.append hv')
  have hc := h Prod.fst p hpath hp
  obtain ⟨p₁, p₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hp
  rw [recolour, List.map_append] at hp'
  obtain ⟨h₁', h₂'⟩ := List.append_inj hp' (by rw [← h₁, List.length_map, List.length_map])
  have hdiag : ∀ x ∈ p₁ ++ p₂, ∀ a ∈ x.src ++ x.tgt, a.1.1 = a.1.2 := fun x hx a hxa => by
    obtain ⟨y, hy, hya⟩ := exists_mem_tgt hpath hx hxa
    obtain ⟨_, hz₀, _, hb₀, e⟩ := exists_mem_colouredArcs (_root_.id : Fin n → Fin n) 0 a.1.1
    rw [← h₁] at hz₀
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hz₀
    have hends := congrArg (fun x => x.src ++ x.tgt) (List.map_inj_left.1 (h₁.trans h₁'.symm) z hz)
    simp only [Slice.src_colourStrands, Slice.tgt_colourStrands, ← List.map_append] at hb₀ hends
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb₀
    obtain ⟨z', hz', hb'⟩ := exists_mem_tgt hpath (List.mem_append_left _ hz) hb
    rw [hc y hy a hya z' hz' b hb' e.symm]
    exact congrArg Prod.fst (List.map_inj_left.1 hends b hb)
  rw [← h₂, ← h₂']
  exact List.map_congr_left fun x hx =>
    Slice.colourStrands_congr fun a ha => hdiag x (List.mem_append_right _ hx) a ha

/-- New colours leave the code of a closed diagram and the order of its crossings alone. -/
theorem exists_crossingEquiv_colourStrands (g : κ → κ') (d : SlicedTangle κ (NoCoupon κ) [] [])
    {d' : SlicedTangle κ' (NoCoupon κ') [] []} (hd : d.colourStrands g = d') :
    ∃ E : Fin d.linkDiagram.numCrossings ≃ Fin d'.linkDiagram.numCrossings,
      (∀ c, (E c).1 = c.1) ∧
      (∀ c, d'.linkDiagram.isPositive (E c) = d.linkDiagram.isPositive c) ∧
      ∀ x, Prod.map E _root_.id (d.linkDiagram.edge x) =
        d'.linkDiagram.edge (Prod.map E _root_.id x) := by
  subst hd
  obtain ⟨i, hlab, -⟩ := d.exists_colouredValue
  let := i
  rw [colourStrands_eq_redirect]
  obtain ⟨E, hE, -, hpos, hedge⟩ := linkDiagram_redirect g (fun _ => false) d
    (fun c => d.linkDiagram.colour (c, 1)) (fun c => d.linkDiagram.colour (c, 0)) hlab
  exact ⟨E, hE, fun c => by simpa using hpos c, fun x => by simpa [Prod.map] using (hedge x).symm⟩

/-- The closure of a bottom tangle word, its strands numbered by the components, is a numbered
diagram of each link that has the code of the closed word, when the curves are the components in
their directions. -/
theorem exists_isNumberedDiagram_closure {w : List (List Elementary)} (hT : IsBottomTangle w n)
    {o : (toPD (Sliced.closure w n)).Orientation} {D : PlaneDiagram n}
    {comp : (toPD (Sliced.closure w n)).Dart → Fin n}
    {par : (toPD (Sliced.closure w n)).Dart → ℝ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hm : (toPD (Sliced.closure w n)).IsMarking o D comp par) (hD : D.IsProjectionOf L)
    (hcomp : ∀ d (i : Fin n), o.out d = true → closureDartEnd w n d ∈ bottomPath w i →
      comp d = i)
    (ho : ∀ d, o.out d = true → ∃ i : Fin n, closureDartEnd w n d ∈ bottomPath w i) :
    ∃ (v : List (Slice (Fin n) (NoCoupon (Fin n)))) (hv : IsPath (pairEnds _root_.id) v []),
      recolour (fun _ => ()) v = hT.toDiagram.diagram.slices ∧
      (∀ i j, labelCrossings v (i, j) = bottomLinkingMatrix w n i j) ∧
      IsNumberedDiagram (F := L.toPeriodOne.blackboard hD.isGeneric_toPeriodOne.immersed)
        ⟨_, (isPath_colouredArcs _root_.id 0).append hv⟩ := by
  obtain ⟨v, hv, hrec, hlk, e, hpos, hedge, hlab⟩ := hT.exists_colouring_crossingEquiv o ho comp
    (fun c a b h => (hm.eq_of_isOver_eq c a b h).1) hcomp
  refine ⟨v, hv, hrec, hlk, ?_⟩
  set d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] [] :=
    ⟨_, (isPath_colouredArcs _root_.id 0).append hv⟩ with hd
  obtain ⟨e₀, he₀, hpos₀, hedge₀⟩ := exists_crossingEquiv_colourStrands (fun _ => ()) d
    (d' := hT.toDiagram.framedClosure 0) (SlicedTangle.ext (by
      refine (List.map_append ..).trans ?_
      rw [colourStrands_colouredArcs, hrec]
      exact congrArg (· ++ _) (colouredArcs_unit 0)))
  let E := e₀.trans e
  have hE : ∀ x, Prod.map E.symm _root_.id (((toPD (Sliced.closure w n)).toLinkDiagram o).edge x) =
      d.linkDiagram.edge (Prod.map E.symm _root_.id x) := fun x => by
    obtain ⟨y, rfl⟩ : ∃ y, Prod.map e _root_.id (Prod.map e₀ _root_.id y) = x :=
      ⟨Prod.map E.symm _root_.id x, Prod.ext (E.apply_symm_apply x.1) rfl⟩
    refine (congrArg (Prod.map E.symm _root_.id)
      ((congrArg (Prod.map e _root_.id) (hedge₀ y)).trans (hedge _)).symm).trans ?_
    simp [Prod.map, E]
  have hEc : ∀ c, E.symm (e (e₀ c)) = c := E.symm_apply_apply
  refine hm.isNumberedDiagram hD E.symm ?_ (fun c => ?_) hE (fun c => ?_) fun i => ?_
  · obtain ⟨V, -⟩ := hm.exists_visits_toLinkDiagram hD
    exact numFreeCircles_eq_of_crossingEquiv E.symm hE
      ((LinkDiagram.IsProjectionOf.numComponents_eq ⟨V.generic, V.strand, V.isProjectionVia⟩).trans
        (hT.toDiagram.isComponentLabelled_colouredArcs hrec 0 _).1.symm)
  · obtain ⟨c, rfl⟩ : ∃ c', e (e₀ c') = c := E.surjective c
    exact (congrArg d.linkDiagram.isPositive (hEc c)).trans
      ((hpos₀ c).symm.trans (hpos (e₀ c)).symm)
  · obtain ⟨c, rfl⟩ : ∃ c', e (e₀ c') = c := E.surjective c
    refine (congrArg (fun c => d.crossingLabels[c.1]?) (hEc c)).trans ?_
    have hc : d.crossingLabels = v.filterMap Slice.crossingLabels := by
      refine (List.filterMap_append ..).trans ?_
      rw [filterMap_crossingLabels_colouredArcs, List.nil_append]
    rw [hc, ← he₀, hlab]
    refine congrArg some (Prod.ext (hm.eq_of_isOver_eq _ _ _ ?_).1 (hm.eq_of_isOver_eq _ _ _ ?_).1)
    all_goals
      refine (PD.isOver_slotDart _ o _).trans ?_
      rw [PD.isOver_eq]
      cases (toPD (Sliced.closure w n)).oddOver (e (e₀ c)) <;> rfl
  · obtain ⟨x, hx, h⟩ := exists_mem_colouredArcs (_root_.id : Fin n → Fin n) 0 i
    exact ⟨x, List.mem_append_left _ hx, h⟩

/-- The self-writhe of a number in a numbered diagram counts its crossings with itself. -/
theorem selfWrithe_eq_labelCrossings {F : SpatialFramedLink}
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) (i : Fin F.numComponents) :
    selfWrithe i d.slices = labelCrossings d.slices (i, i) :=
  (hd.selfWrithe_eq i).trans
    ((framingNumber_eq_linkingMatrix F i).trans (hd.labelCrossings_eq i i).symm)

/-- Every framed link in space has a numbered diagram. -/
theorem exists_isNumberedDiagram (F : SpatialFramedLink) :
    ∃ d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] [],
      d.IsNumberedDiagram := by
  obtain ⟨_, T, hT⟩ := F.exists_bottomTangle
  obtain ⟨r, hr⟩ := exists_representsFramed_reverseComponents hT
  obtain ⟨d, hd, -⟩ := SlicedTangle.exists_isNumberedDiagram hr
  have e : (F.reverseComponents r).reverseComponents r = F :=
    (F.reverseComponents_reverseComponents r r).trans ((congrArg F.reverseComponents
      (funext fun i => Bool.xor_self (r i))).trans F.reverseComponents_false)
  exact e ▸ (⟨_, hd.redirect r⟩ : ∃ d : SlicedTangle _ _ [] [],
    IsNumberedDiagram (F := (F.reverseComponents r).reverseComponents r) d)

/-- **Every framed link in the 3-sphere is the closure of a bottom tangle**, with its numbering,
its directions and its framings. -/
theorem exists_isClosureLink
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ w, IsClosureLink w n K := by
  obtain ⟨k, hk⟩ := K.toLink.exists_isotopic_toSphere
  obtain ⟨F, e, hF⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne ⟨k, K.framing⟩
  have hlink : Knot.Link.ofPeriodOne F.toLink e = k := congrArg Knot.IntFramedLink.toLink hF
  have hfr : ∀ i, F.framingNumber (e i) = K.framing i := fun i =>
    congrFun (congrArg Knot.IntFramedLink.framing hF) i
  obtain ⟨d, hd⟩ := exists_isNumberedDiagram F
  -- a diagram of the link that starts with the arcs of its components
  obtain ⟨v, hv, hiso⟩ : ∃ v, IsPath (pairEnds (_root_.id : Fin n → Fin n)) v [] ∧
      WordIsotopic [] [] (recolour e.symm d.slices) (colouredArcs _root_.id 0 ++ v) := by
    obtain ⟨v, hv, hiso⟩ := exists_lowered_arcs (c := (_root_.id : Fin n → Fin n))
      Function.injective_id (d.isPath.colourStrands (Coupon := NoCoupon (Fin n)) e.symm)
      (fun _ _ h => absurd h List.not_mem_nil) fun i => by
        obtain ⟨x, hx, a, ha, h⟩ := hd.isComponentLabelled.2 (e i)
        obtain ⟨y, hy, ha⟩ := exists_mem_tgt d.isPath hx ha
        refine ⟨_, List.mem_map_of_mem hy, Prod.map e.symm _root_.id a, ?_, e.symm_apply_eq.2 h⟩
        rw [Slice.tgt_colourStrands]
        exact List.mem_map_of_mem (f := Prod.map e.symm _root_.id) ha
    exact ⟨v, hv, map_whisker_nil (colouredArcs (_root_.id : Fin n → Fin n) 0) ▸ hiso⟩
  have hself : ∀ i, selfWrithe i (colouredArcs _root_.id 0 ++ v) = K.framing i := fun i => by
    rw [← hiso.selfWrithe_eq i, ← hfr, ← hd.selfWrithe_eq,
      ← selfWrithe_colourStrands e.symm.injective (e i), e.symm_apply_apply]
  have hc : ColourConnected (colouredArcs _root_.id 0 ++ v) :=
    (colourConnected_recolour hd.colourConnected e.symm).of_plainIsotopic hiso.plain
  have hlab := isComponentLabelled_of_colourConnected
    (d := ⟨_, (isPath_colouredArcs _root_.id 0).append hv⟩) hc fun i => by
      obtain ⟨x, hx, h⟩ := exists_mem_colouredArcs (_root_.id : Fin n → Fin n) 0 i
      exact ⟨x, List.mem_append_left _ hx, h⟩
  -- the part above the arcs is a bottom tangle
  obtain ⟨T, hT⟩ := exists_bottomTangleDiagram hv hlab.1
  obtain ⟨w, hw, rfl⟩ := T.exists_toDiagram_eq
  obtain ⟨-, -, -, o, D, comp, par, L', hm, ⟨L'', hiso', hD'⟩, -, hdart⟩ := hw.exists_isClosureLink
  obtain ⟨v', hv', hrec, hlk, hnum⟩ := exists_isNumberedDiagram_closure hw hm hD'
    (fun d i _ hi => (hdart d).1 i (Or.inl hi)) fun d hout => (hdart d).2.1 hout
  obtain rfl : v = v' := eq_of_colourConnected hc hv hv' (hT.symm.trans hrec.symm)
  -- its closure has a numbered diagram isotopic to that of the link
  obtain ⟨e', ψ, r, H, he'⟩ :=
    (hd.isIsotopicMatching_of_plainIsotopic hnum e.symm hiso.plain).symm
  have he : e' = e := Equiv.ext fun i =>
    (congrArg e' (e.symm_apply_apply i)).symm.trans (he' (e i))
  subst he
  refine ⟨w, hw, fun i => ?_, o, D, comp, par, L', hm, ⟨L'', hiso', hD'⟩, ?_, hdart⟩
  · have h : selfWrithe i (colouredArcs _root_.id 0 ++ v) =
        labelCrossings (colouredArcs _root_.id 0 ++ v) (i, i) := selfWrithe_eq_labelCrossings hnum i
    rw [← hself, h, labelCrossings_append, labelCrossings_colouredArcs, zero_add, hlk]
  · subst hlink
    exact hk.trans (hiso'.trans (Knot.Link.isotopicB_ofPeriodOne e' ψ r H)).symm.toSphere

end Checks.BottomTangle
