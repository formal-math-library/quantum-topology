/-
The edges of the cube of a link diagram, in the two parts of the library.
-/
import Canon.Bridge.Proofs.BarNatan.Relations
import Canon.Bridge.Proofs.BarNatan.StateCircles
import Canon.Lemmas.BarNatan.GradedCube
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelIso
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleBracket

/-!
# The edge cobordisms of the cube of a link diagram

After the curves of the smoothings are named by the circles of the states, the cobordism
`BarNatan.TangleDiagram.cubeCob` along an edge is the saddle
`Canon.UnorientedVirtualTangleDiagram.stateSaddle`, and the signs of the edges agree.

## Main results

* `BarNatan.OrientedTangleDiagram.smoothingIso`: the isomorphism of a smoothing with the
  smoothing of the state.
* `BarNatan.OrientedTangleDiagram.smoothingIso_hom_comp_edgeEntry`: it carries the signed edges
  to the signed edges.
-/

namespace BarNatan.OrientedTangleDiagram

open CategoryTheory
open Canon.BarNatan (ComponentData Atom atomMap)
open Canon.UnorientedVirtualTangleDiagram (stateSmoothing stateSaddle atomPiece sweepClass
  sweepClass_closureUnder sweepClass_singleton_eq_iff edgeEntry)

variable (T : OrientedTangleDiagram []) (hD : T.linkTangle.IsPlanar)

/-- The smoothings without ends have the empty matching. -/
theorem matching_eq (S S' : Canon.BarNatan.Smoothing 0) : S.matching = S'.matching := by
  have h : ∀ M M' : Canon.PlanarMatching 0 0, M = M' := by
    rintro ⟨p, _, _, _⟩ ⟨p', _, _, _⟩
    congr 1
    funext x
    rcases x with i | i <;> exact i.elim0
  exact h _ _

variable {T} {s s' : T.State}

/-- The ports between two smoothings, as atoms between the two states. -/
noncomputable def stateAtomOfPort (s s' : T.State) :
    Port (T.smoothing s) (T.smoothing s') →
      Atom (stateSmoothing hD (T.stateSet s)) (stateSmoothing hD (T.stateSet s')) :=
  atomMap (S' := otherSmoothing (T.smoothing s)) (T' := otherSmoothing (T.smoothing s'))
    (T.loopCircleEquiv hD s) (T.loopCircleEquiv hD s') id ∘ portAtom _ _

theorem stateAtomOfPort_bijective (s s' : T.State) :
    Function.Bijective (stateAtomOfPort hD s s') := by
  refine Function.Bijective.comp ?_ (portAtom _ _).bijective
  exact (T.loopCircleEquiv hD s).bijective.sumMap
    ((T.loopCircleEquiv hD s').bijective.sumMap Function.bijective_id)

/-- The piece between two states at a place of the surface over an edge. -/
noncomputable def vertexPiece (s s' : T.State) :
    T.arcs.MapVertex (fun c => crossingSmoothing (T.oddOver c) (s c))
        (fun c => crossingSmoothing (T.oddOver c) (s' c)) →
      Finset ((Fin T.numCrossings × Fin 4) ⊕ Fin 0) ⊕ Fin T.arcs.loops
  | Sum.inl x => atomPiece hD (T.stateSet s) (T.stateSet s') (stateAtomOfPort hD s s' x)
  | Sum.inr ⟨c, Sum.inl p⟩ =>
      Sum.inl (T.linkTangle.sweepClass (T.stateSet s) (T.stateSet s') {T.dartPlace c p})
  | Sum.inr ⟨_, Sum.inr (Sum.inl l)⟩ => Fin.elim0 l
  | Sum.inr ⟨_, Sum.inr (Sum.inr l)⟩ => Fin.elim0 l

theorem vertexPiece_seamVertex
    (z : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    vertexPiece hD s s' (T.arcs.seamVertex _ _ z) =
      Sum.inl (T.linkTangle.sweepClass (T.stateSet s) (T.stateSet s') {T.seamPlace z}) := by
  rcases z with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
  · exact q.elim0
  · rfl
  · rfl
  · exact y.1.elim0

theorem vertexPiece_botLoop_seamLoop
    (z : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    vertexPiece hD s s' (T.arcs.botLoop _ _ (T.seamLoop s z)) =
      Sum.inl (T.linkTangle.sweepClass (T.stateSet s) (T.stateSet s') {T.seamPlace z}) :=
  congrArg Sum.inl (sweepClass_closureUnder (D := T.linkTangle.toUnorientedVirtualTangleDiagram)
    (B := T.stateSet s) (B' := T.stateSet s') (.inl rfl) (T.seamPlace z))

theorem vertexPiece_topLoop_seamLoop
    (z : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    vertexPiece hD s s' (T.arcs.topLoop _ _ (T.seamLoop s' z)) =
      Sum.inl (T.linkTangle.sweepClass (T.stateSet s) (T.stateSet s') {T.seamPlace z}) :=
  congrArg Sum.inl (sweepClass_closureUnder (D := T.linkTangle.toUnorientedVirtualTangleDiagram)
    (B := T.stateSet s) (B' := T.stateSet s') (.inr rfl) (T.seamPlace z))

/-- Adjacent places of the surface over an edge lie on one piece between the two states. -/
theorem vertexPiece_eq_of_mapAdj
    {u v : T.arcs.MapVertex (fun c => crossingSmoothing (T.oddOver c) (s c))
      (fun c => crossingSmoothing (T.oddOver c) (s' c))}
    (h : T.arcs.mapAdj (fun c => crossingCob (T.oddOver c) (s c) (s' c)) u v) :
    vertexPiece hD s s' u = vertexPiece hD s s' v := by
  rcases h with ⟨c, p, q, rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨_, l, -⟩ | ⟨_, l, -⟩ |
    ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, -⟩ | ⟨q, -⟩
  · rcases p with p | l | l
    swap
    · exact Fin.elim0 l
    swap
    · exact Fin.elim0 l
    rcases q with q | l | l
    swap
    · exact Fin.elim0 l
    swap
    · exact Fin.elim0 l
    have key : ∀ ov b b' : Bool, ∀ p q : Fin 4,
        crossingLabel ov b b' (Sum.inl p) = crossingLabel ov b b' (Sum.inl q) →
        q = p ∨ q = (crossingSmoothing ov b).pair p ∨ q = (crossingSmoothing ov b').pair p ∨
          q = (crossingSmoothing ov b).pair ((crossingSmoothing ov b').pair p) := by decide
    refine congrArg Sum.inl (sweepClass_singleton_eq_iff.2 ?_)
    have h₁ : ∀ p, T.linkTangle.sweepSetoid (T.stateSet s) (T.stateSet s') (T.dartPlace c p)
        (T.dartPlace c ((crossingSmoothing (T.oddOver c) (s c)).pair p)) := fun p =>
      (le_sup_left : T.linkTangle.stateSetoid (T.stateSet s) ≤ _)
        (.rel _ _ (.inr (T.smoothPartner_dartPlace s c p)))
    have h₂ : T.linkTangle.sweepSetoid (T.stateSet s) (T.stateSet s') (T.dartPlace c p)
        (T.dartPlace c ((crossingSmoothing (T.oddOver c) (s' c)).pair p)) :=
      (le_sup_right : T.linkTangle.stateSetoid (T.stateSet s') ≤ _)
        (.rel _ _ (.inr (T.smoothPartner_dartPlace s' c p)))
    rcases key _ _ _ p q h with rfl | rfl | rfl | rfl
    exacts [Setoid.refl' _ _, h₁ p, h₂, Setoid.trans' _ h₂ (h₁ _)]
  · have he : ∀ x, vertexPiece hD s s' (T.arcs.endVertex _ _ x) = Sum.inl
        (T.linkTangle.sweepClass (T.stateSet s) (T.stateSet s') {T.seamPlace (Sum.inl x)}) :=
      fun x => vertexPiece_seamVertex hD (Sum.inl x)
    rw [he, he]
    exact congrArg Sum.inl (sweepClass_singleton_eq_iff.2
      ((le_sup_left : T.linkTangle.stateSetoid (T.stateSet s) ≤ _)
        (.rel _ _ (.inl (T.seamPlace_pair x).symm))))
  · rfl
  · exact Fin.elim0 l
  · exact Fin.elim0 l
  · obtain ⟨γ, hγ⟩ := γ
    subst hz
    exact (vertexPiece_botLoop_seamLoop hD z).trans (vertexPiece_seamVertex hD z).symm
  · obtain ⟨γ, hγ⟩ := γ
    subst hz
    exact (vertexPiece_topLoop_seamLoop hD z).trans (vertexPiece_seamVertex hD z).symm
  · exact Fin.elim0 q
  · exact Fin.elim0 q

theorem mapGlue_seamVertex_of_sweep {x y : (Fin T.numCrossings × Fin 4) ⊕ Fin 0}
    (h : T.linkTangle.sweepSetoid (T.stateSet s) (T.stateSet s') x y) :
    (T.arcs.mapGlue (fun c => crossingCob (T.oddOver c) (s c) (s' c))).r
      (T.arcs.seamVertex _ _ (T.placeSeam x)) (T.arcs.seamVertex _ _ (T.placeSeam y)) := by
  refine (sup_le ?_ ?_ : T.linkTangle.sweepSetoid (T.stateSet s) (T.stateSet s') ≤
    Setoid.comap (fun x => T.arcs.seamVertex _ _ (T.placeSeam x))
      (T.arcs.mapGlue (fun c => crossingCob (T.oddOver c) (s c) (s' c)))) h
  · exact fun {x y} h =>
      T.arcs.mapGlue_seamVertex_of_curveSetoid _ (T.curve_of_stateSetoid h)
  · exact fun {x y} h =>
      T.arcs.mapGlue_seamVertex_of_curveSetoid' _ (T.curve_of_stateSetoid h)

/-- A port of the surface over an edge is a free circle or lies at a place. -/
theorem port_cases (x : Port (T.smoothing s) (T.smoothing s')) :
    (∃ j, (x = Sum.inr (Sum.inl (Sum.inl j)) ∨ x = Sum.inr (Sum.inr (Sum.inl j))) ∧
      vertexPiece hD s s' (Sum.inl x) = Sum.inr j) ∨
    ∃ p, (T.arcs.mapGlue (fun c => crossingCob (T.oddOver c) (s c) (s' c))).r (Sum.inl x)
        (T.arcs.seamVertex _ _ (T.placeSeam p)) ∧
      vertexPiece hD s s' (Sum.inl x) =
        Sum.inl (T.linkTangle.sweepClass (T.stateSet s) (T.stateSet s') {p}) := by
  rcases x with i | l | l
  · exact i.elim0
  · rcases T.exists_seamLoop_eq s l with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · exact .inl ⟨j, .inl rfl, rfl⟩
    · refine .inr ⟨T.seamPlace z, ?_, vertexPiece_botLoop_seamLoop hD z⟩
      exact (T.arcs.mapGlue _).trans (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inl ⟨_, z, rfl, rfl, rfl⟩))
        (T.arcs.mapGlue_seamVertex_of_curveSetoid _ (T.seamSetoid_placeSeam s z))
  · rcases T.exists_seamLoop_eq s' l with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · exact .inl ⟨j, .inr rfl, rfl⟩
    · refine .inr ⟨T.seamPlace z, ?_, vertexPiece_topLoop_seamLoop hD z⟩
      exact (T.arcs.mapGlue _).trans (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, z, rfl, rfl, rfl⟩))
        (T.arcs.mapGlue_seamVertex_of_curveSetoid' _ (T.seamSetoid_placeSeam s' z))

/-- Two ports of the surface over an edge lie on one component exactly when they lie on one piece
between the states. -/
theorem rel_cubeCob_iff (x y : Port (T.smoothing s) (T.smoothing s')) :
    (T.cubeCob s s').rel.r x y ↔
      atomPiece hD (T.stateSet s) (T.stateSet s') (stateAtomOfPort hD s s' x) =
        atomPiece hD (T.stateSet s) (T.stateSet s') (stateAtomOfPort hD s s' y) := by
  constructor
  · intro h
    have : ∀ u v, (T.arcs.mapGlue (fun c => crossingCob (T.oddOver c) (s c) (s' c))).r u v →
        vertexPiece hD s s' u = vertexPiece hD s s' v := by
      intro u v h
      induction h with
      | rel u v h => exact vertexPiece_eq_of_mapAdj hD h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact this (Sum.inl x) (Sum.inl y) h
  · intro h
    change vertexPiece hD s s' (Sum.inl x) = vertexPiece hD s s' (Sum.inl y) at h
    change (T.arcs.mapGlue (fun c => crossingCob (T.oddOver c) (s c) (s' c))).r (Sum.inl x)
      (Sum.inl y)
    rcases port_cases hD x with ⟨j, hj, hx⟩ | ⟨p, hp, hx⟩ <;>
      rcases port_cases hD y with ⟨j', hj', hy⟩ | ⟨p', hp', hy⟩ <;> rw [hx, hy] at h
    · obtain rfl := Sum.inr_injective h
      have hl : (T.arcs.mapGlue (fun c => crossingCob (T.oddOver c) (s c) (s' c))).r
          (T.arcs.botLoop _ _ (Sum.inl j)) (T.arcs.topLoop _ _ (Sum.inl j)) :=
        Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inl ⟨j, rfl, rfl⟩)
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
      exacts [(T.arcs.mapGlue _).refl _, hl, (T.arcs.mapGlue _).symm hl,
        (T.arcs.mapGlue _).refl _]
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inl_ne_inr
    · exact (T.arcs.mapGlue _).trans hp ((T.arcs.mapGlue _).trans
        (mapGlue_seamVertex_of_sweep (sweepClass_singleton_eq_iff.1 (Sum.inl_injective h)))
        ((T.arcs.mapGlue _).symm hp'))

include hD in
/-- Every component over an edge has circles of both states. -/
theorem exists_rel_ne (x : Port (T.smoothing s) (T.smoothing s')) :
    ∃ y, y ≠ x ∧ (T.cubeCob s s').rel.r x y := by
  rcases x with i | l | l
  · exact i.elim0
  · rcases T.exists_seamLoop_eq s l with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl j)), by simp, (rel_cubeCob_iff hD _ _).2 rfl⟩
    · exact ⟨Sum.inr (Sum.inr (T.seamLoop s' z)), by simp, (rel_cubeCob_iff hD _ _).2
        ((vertexPiece_botLoop_seamLoop hD z).trans (vertexPiece_topLoop_seamLoop hD z).symm)⟩
  · rcases T.exists_seamLoop_eq s' l with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨Sum.inr (Sum.inl (Sum.inl j)), by simp, (rel_cubeCob_iff hD _ _).2 rfl⟩
    · exact ⟨Sum.inr (Sum.inl (T.seamLoop s z)), by simp, (rel_cubeCob_iff hD _ _).2
        ((vertexPiece_topLoop_seamLoop hD z).trans (vertexPiece_botLoop_seamLoop hD z).symm)⟩

include hD in
theorem two_le_card_cls (x : Port (T.smoothing s) (T.smoothing s')) :
    2 ≤ ((T.cubeCob s s').cls x).card := by
  obtain ⟨y, hy, hxy⟩ := exists_rel_ne hD x
  exact Finset.one_lt_card.2 ⟨x, (T.cubeCob s s').mem_cls.2 ((T.cubeCob s s').rel.refl x), y,
    (T.cubeCob s s').mem_cls.2 hxy, hy.symm⟩

theorem closed_cubeCob (s s' : T.State) : (T.cubeCob s s').closed = 0 :=
  show (∑ c, (crossingCob (T.oddOver c) (s c) (s' c)).closed) = 0 from
    Finset.sum_eq_zero fun _ _ => rfl

include hD in
/-- The surface over an edge has genus zero. -/
theorem genus_cubeCob (hcov : IsCubeEdge s s') (x : Port (T.smoothing s) (T.smoothing s')) :
    (T.cubeCob s s').genus x = 0 := by
  have hdeg : (T.cubeCob s s').degree = -1 := by
    rw [TangleDiagram.degree_cubeCob, sum_ite_eq_neg_one_of_isCubeEdge hcov]
  rw [Cobordism.degree, closed_cubeCob, Multiset.map_zero, Multiset.sum_zero, add_zero] at hdeg
  have hw : ∀ r ∈ Finset.univ.image (T.cubeCob s s').cls,
      partWeight (T.smoothing s) (T.smoothing s') (r.sup (T.cubeCob s s').genus) r ≤
        -2 * ((r.sup (T.cubeCob s s').genus : ℕ) : ℤ) := by
    intro r hr
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hr
    have h2 := two_le_card_cls hD y
    simp only [partWeight, circleCount_eq_card, pointCount_eq_zero, Nat.zero_div, Nat.cast_zero,
      sub_zero]
    omega
  have hmem : (T.cubeCob s s').cls x ∈ Finset.univ.image (T.cubeCob s s').cls :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [← Finset.add_sum_erase _ _ hmem] at hdeg
  have hrest := Finset.sum_nonpos fun r (hr : r ∈ (Finset.univ.image (T.cubeCob s s').cls).erase
      ((T.cubeCob s s').cls x)) => (hw r (Finset.mem_of_mem_erase hr)).trans (by omega)
  have hx := hw _ hmem
  rw [Cobordism.sup_genus_cls] at hx hdeg
  omega

theorem isCubeEdge_iff_covBy : IsCubeEdge s s' ↔ T.stateSet s ⋖ T.stateSet s' := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := h.exists_update
    refine Finset.covBy_iff_exists_insert.2 ⟨c, by simp [hc], ?_⟩
    ext i
    by_cases hi : i = c
    · subst hi; simp
    · simp [hi]
  · intro h
    obtain ⟨c, hc, hins⟩ := Finset.covBy_iff_exists_insert.1 h
    have hc' : s c = false := by simpa using hc
    have he : s' = Function.update s c true := by
      funext i
      have hi := Finset.ext_iff.1 hins i
      simp only [Finset.mem_insert, mem_stateSet] at hi
      by_cases hic : i = c
      · subst hic; simpa using hi
      · simp only [hic, false_or] at hi
        rw [Function.update_of_ne hic]
        exact (Bool.eq_iff_iff.2 hi).symm
    exact he ▸ isCubeEdge_update hc'

/-- The saddle between the states consists of the components over the edge. -/
theorem stateSaddle_components (hcov : IsCubeEdge s s') :
    (stateSaddle hD (isCubeEdge_iff_covBy.1 hcov)).components =
      (otherCob (T.cubeCob s s')).components.map (ComponentData.map
        (atomMap (S := stateSmoothing hD (T.stateSet s))
          (T := stateSmoothing hD (T.stateSet s')) (T.loopCircleEquiv hD s)
          (T.loopCircleEquiv hD s') id)) := by
  classical
  set C := T.cubeCob s s' with hC
  rw [otherCob_components, Cobordism.otherClosed, closed_cubeCob, Multiset.map_zero, add_zero]
  refine (Canon.BarNatan.eq_of_forall_mem (fun a => ?_)
    (fun a => (stateSaddle hD (isCubeEdge_iff_covBy.1 hcov)).countP_eq_one a) ?_ ?_ ?_).symm
  · obtain ⟨x, rfl⟩ := (stateAtomOfPort_bijective hD s s').2 a
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    have hinj : Function.Injective (atomMap (S' := otherSmoothing (T.smoothing s))
        (T' := otherSmoothing (T.smoothing s')) (S := stateSmoothing hD (T.stateSet s))
        (T := stateSmoothing hD (T.stateSet s')) (T.loopCircleEquiv hD s)
        (T.loopCircleEquiv hD s') id) :=
      (T.loopCircleEquiv hD s).injective.sumMap
        ((T.loopCircleEquiv hD s').injective.sumMap Function.injective_id)
    simp only [ComponentData.map_boundary, stateAtomOfPort, Function.comp_apply,
      Finset.mem_image, hinj.eq_iff, exists_eq_right]
    exact C.countP_otherOpen _
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact (C.otherOpen_nonempty q hq).image _
  · intro p hp
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hP
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨x, rfl⟩ := C.mem_otherOpen.1 hq
  set P := atomPiece hD (T.stateSet s) (T.stateSet s') (stateAtomOfPort hD s s' x) with hP
  have hG : ({ boundary := {a | atomPiece hD (T.stateSet s) (T.stateSet s') a = P}
               degree := Sum.elim (fun K => -(({c ∈ T.stateSet s' \ T.stateSet s |
                  Sum.inl (c, 0) ∈ K}).card : ℤ)) (fun _ => 0) P
               dots := 0 } : ComponentData (Atom (stateSmoothing hD (T.stateSet s))
                  (stateSmoothing hD (T.stateSet s')))) ∈
      (stateSaddle hD (isCubeEdge_iff_covBy.1 hcov)).components :=
    show _ ∈ Canon.UnorientedVirtualTangleDiagram.sweepComponents hD (T.stateSet s)
      (T.stateSet s') from Multiset.mem_map.2
        ⟨P, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
            congr!; rename_i h; cases eq_of_heq h; rfl⟩
  refine (congrArg (· ∈ _) ?_).mpr hG
  have hb : ((C.otherPiece (C.cls x)).map (atomMap (S := stateSmoothing hD (T.stateSet s))
      (T := stateSmoothing hD (T.stateSet s')) (T.loopCircleEquiv hD s)
      (T.loopCircleEquiv hD s') id)).boundary =
      Finset.univ.filter fun a => atomPiece hD (T.stateSet s) (T.stateSet s') a = P := by
    ext a
    obtain ⟨y, rfl⟩ := (stateAtomOfPort_bijective hD s s').2 a
    simp only [Cobordism.otherPiece, surfacePiece, ComponentData.map_boundary,
      Finset.image_image, Finset.mem_filter, Finset.mem_univ, true_and]
    change stateAtomOfPort hD s s' y ∈ (C.cls x).image (stateAtomOfPort hD s s') ↔ _
    rw [(stateAtomOfPort_bijective hD s s').1.mem_finset_image, Cobordism.mem_cls, hC,
      rel_cubeCob_iff hD, hP, eq_comm]
  refine ComponentData.ext hb ?_ rfl
  have hcard : ({a | atomPiece hD (T.stateSet s) (T.stateSet s') a = P} :
      Finset (Atom (stateSmoothing hD (T.stateSet s)) (stateSmoothing hD (T.stateSet s')))).card =
      (C.cls x).card := by
    rw [← hb]
    simp only [Cobordism.otherPiece, surfacePiece, ComponentData.map_boundary, Finset.image_image]
    exact Finset.card_image_of_injective _ (stateAtomOfPort_bijective hD s s').1
  obtain ⟨g, hg⟩ := (Canon.BarNatan.ComponentData.isSurface_zero_iff _).1
    ((stateSaddle hD (isCubeEdge_iff_covBy.1 hcov)).isSurface _ hG)
  have hlow : (-1 : ℤ) ≤ Sum.elim (fun K => -(({c ∈ T.stateSet s' \ T.stateSet s |
      Sum.inl (c, 0) ∈ K}).card : ℤ)) (fun _ => 0) P := by
    obtain ⟨c, hc, hins⟩ := Finset.covBy_iff_exists_insert.1 (isCubeEdge_iff_covBy.1 hcov)
    rcases P with K | j
    · simp only [Sum.elim_inl]
      refine neg_le_neg (Nat.cast_le_one.2 ((Finset.card_filter_le _ _).trans ?_))
      rw [← hins]
      exact ((congrArg Finset.card (Finset.insert_sdiff_cancel hc)).trans
        (Finset.card_singleton c)).le
    · simp
  have h2 := two_le_card_cls hD x
  rw [← hC] at h2
  dsimp only at hg
  simp only [Cobordism.otherPiece, surfacePiece, ComponentData.map_degree,
    Finset.card_image_of_injective _ (portAtom _ _).injective]
  rw [Cobordism.sup_genus_cls, hC, genus_cubeCob hD hcov]
  rw [hcard] at hg
  rw [← hC]
  omega

variable (T) in
/-- A smoothing is isomorphic to the smoothing of the state, the curves going to their
circles. -/
noncomputable def smoothingIso (s : T.State) :
    toUndotted.obj (Cob3l.of (T.smoothing s)) ≅
      (⟨stateSmoothing hD (T.stateSet s)⟩ : Canon.BarNatan.UndottedCob ℤ 0) :=
  Canon.BarNatan.UndottedCob.relabelIso (S := otherSmoothing (T.smoothing s))
    (T.loopCircleEquiv hD s) (matching_eq _ _)

/-- The isomorphisms of the smoothings carry the cobordism over an edge to the saddle. -/
theorem smoothingIso_hom_comp_stateSaddle (hcov : IsCubeEdge s s') :
    (T.smoothingIso hD s).hom ≫ Canon.BarNatan.UndottedCob.ofCobordism
        (stateSaddle hD (isCubeEdge_iff_covBy.1 hcov))
        (Canon.UnorientedVirtualTangleDiagram.isUndotted_stateSaddle hD _) =
      toUndotted.map (Cob3l.homMk (T.cubeCob s s')) ≫ (T.smoothingIso hD s').hom := by
  refine Subtype.ext ?_
  show Canon.BarNatan.localComp (Canon.BarNatan.localClass _ _)
      (Canon.BarNatan.localClass _ _) = Canon.BarNatan.localComp
        (toUndotted.map (Cob3l.homMk (T.cubeCob s s'))).1 (Canon.BarNatan.localClass _ _)
  rw [toUndotted_map_homMk]
  exact (Canon.BarNatan.localComp_localClass _ _).trans ((congrArg _
    (Canon.BarNatan.Cobordism.relabel_comp_eq _ _ _ _ _ _ (stateSaddle_components hD hcov))).trans
      (Canon.BarNatan.localComp_localClass _ _).symm)

/-- The isomorphisms of the smoothings carry the signed edges to the signed edges. -/
theorem smoothingIso_hom_comp_edgeEntry (s s' : T.State) :
    (T.smoothingIso hD s).hom ≫ edgeEntry ℤ hD (T.stateSet s) (T.stateSet s') =
      toUndotted.map ((Cob3l.quotient 0).map (cubeEdge T.cubeFreeMap Fin.instLinearOrder s s')) ≫
        (T.smoothingIso hD s').hom := by
  by_cases h : IsCubeEdge s s'
  · obtain ⟨c, hc, hins⟩ := h.exists_update
    have hd : T.stateSet s' \ T.stateSet s = {c} := by
      subst hins
      ext i
      by_cases hi : i = c
      · subst hi; simp [hc]
      · simp [hi]
    have hsign : cubeSign (Fin.instLinearOrder (n := T.numCrossings)) s s' =
        (-1) ^ ((T.stateSet s).filter fun i => i < c).card := by
      rw [hins, cubeSign_update _ hc]
      congr 2
      ext i
      simp
    rw [cubeEdge_eq _ _ h, hsign, Functor.map_zsmul, Functor.map_zsmul]
    refine (congrArg ((T.smoothingIso hD s).hom ≫ ·)
      (Canon.UnorientedVirtualTangleDiagram.edgeEntry_eq hD (isCubeEdge_iff_covBy.1 h) hd)).trans
      (((Linear.comp_smul _ _ _ _ _ _).trans ?_).trans (Preadditive.zsmul_comp _ _ _).symm)
    exact (congrArg _ (smoothingIso_hom_comp_stateSaddle hD h)).trans (int_smul_eq_zsmul _ _ _)
  · rw [cubeEdge_eq_zero _ _ h, Functor.map_zero, Functor.map_zero]
    exact ((congrArg ((T.smoothingIso hD s).hom ≫ ·)
      (Canon.UnorientedVirtualTangleDiagram.edgeEntry_of_not_covBy
        (mt isCubeEdge_iff_covBy.2 h))).trans Limits.comp_zero).trans Limits.zero_comp.symm

end BarNatan.OrientedTangleDiagram
