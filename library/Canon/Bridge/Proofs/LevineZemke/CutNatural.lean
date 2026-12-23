/-
Dots outside the piece of a map commute with it.
-/
import Canon.Bridge.Proofs.LevineZemke.DotSlide
import Canon.Bridge.Proofs.LevineZemke.PointMatrix
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.EntryValues
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.SpotColour

/-!
# Maps in one piece commute with dots outside it

The map of two cut diagrams given by a map in one piece and identities elsewhere commutes with the
dots at any points of the two diagrams on the circles through one point outside the piece.

## Main results

* `Canon.BarNatan.Cut.exists_spotColour_point`: a point of the diagram for each point of a
  filling, with its colour in every colouring;
* `Canon.BarNatan.Cut.fillCircle_closedPoint_eq`: such a point lies on the circle through it;
* `Canon.BarNatan.Cut.formalChains_map_comp_pointDot`: the dots commute with the map.
-/

noncomputable section

open Sum CategoryTheory Function

namespace Canon.BarNatan.Cut

open UnorientedVirtualTangleDiagram LinkHomology
open VirtualTangleDiagram (castSpot ofLinkDiagram)

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram}

/-- Every point of a filling has a point of the diagram with its colour in every colouring. -/
theorem exists_spotColour_point (c : Cut A T (ofLinkDiagram D))
    (s : A.FillSpot fun i => (c.pieces i).Spot) :
    ∃ q, ∀ (κ : PointColouring D) G, c.IsSpotColour κ G → G s = κ q := by
  have key : ∀ y : (A.fill c.pieces).Spot, ∃ q, ∀ (κ : PointColouring D) G,
      c.IsSpotColour κ G → G (A.fillSpot c.pieces y) = κ q := fun y => by
    obtain ⟨q, hq⟩ := closedSpot_surjective
      (((renumberPlace (D := A.fill c.pieces) c.renumber).sumCongr c.freeEquiv) y)
    have hy : c.closedPoint q = A.fillSpot c.pieces y := by
      rw [closedPoint, hq, spot, Equiv.symm_apply_apply]
    exact ⟨q, fun κ G h => by rw [← hy, h.point]⟩
  have place : ∀ z, ∃ q, ∀ (κ : PointColouring D) G,
      c.IsSpotColour κ G → G (A.pieceSpot c.pieces z) = κ q := fun z => by
    rcases A.exists_glueSetoid_or_mem_loops (e := fun i => (c.pieces i).edge)
      (fun i => (c.pieces i).edge_edge) z with ⟨a, ha⟩ | hl
    · obtain ⟨q, hq⟩ := key (inl (A.fillPlace c.pieces a))
      refine ⟨q, fun κ G h => ?_⟩
      rw [← hq κ G h, h.glueSetoid ha]
      simp [ArcCode.fillSpot]
    · have hz : A.glueSetoid (fun i => (c.pieces i).edge)
          (ArcCode.EdgeLoop.point (D := A) (C := c.pieces) ⟨_, hl⟩) z :=
        (A.mem_loop_iff (fun i => (c.pieces i).edge_edge) hl
          (ArcCode.EdgeLoop.point_mem (D := A) (C := c.pieces) ⟨_, hl⟩)).1
            ((A.mem_glueClass_iff fun i => (c.pieces i).edge_edge).2 (.refl _))
      obtain ⟨q, hq⟩ := key (inr ((A.fillFreeEquiv c.pieces).symm (inr ⟨_, hl⟩)))
      refine ⟨q, fun κ G h => ?_⟩
      rw [← hq κ G h, ← h.glueSetoid hz]
      simp [ArcCode.fillSpot]
  rcases s with (⟨i, w | f⟩ | a) | f
  · exact place (inl ⟨i, w⟩)
  · simpa [ArcCode.fillSpot] using key (inr ((A.fillFreeEquiv c.pieces).symm (inl (inr ⟨i, f⟩))))
  · exact place (inr a)
  · simpa [ArcCode.fillSpot] using key (inr ((A.fillFreeEquiv c.pieces).symm (inl (inl f))))

/-- A point of the diagram with the colour of a point of the filling in every colouring lies on
the circle through that point. -/
theorem fillCircle_closedPoint_eq (c : Cut A T (ofLinkDiagram D)) (hT : ∀ i, (T i).IsPlanar)
    (hD : (ofLinkDiagram D).IsPlanar) {s : A.FillSpot fun i => (c.pieces i).Spot}
    {q : MarkedPoint D.toUnorientedDiagram}
    (hq : ∀ (κ : PointColouring D) G, c.IsSpotColour κ G → G s = κ q)
    (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    ArcCode.fillCircle c.pieces hT A B (c.closedPoint q) =
      ArcCode.fillCircle c.pieces hT A B s := by
  classical
  refine (c.circleEquiv hT hD B).injective ((c.circleEquiv_fillCircle hT hD B q).trans (Eq.trans ?_
    (congrArg _ ((c.exists_closedPoint hT s).choose_spec B))))
  refine Eq.trans ?_ (c.circleEquiv_fillCircle hT hD B (c.exists_closedPoint hT s).choose).symm
  set p := (c.exists_closedPoint hT s).choose
  let κ : PointColouring D := fun z =>
    decide (closedCircleOf hD (c.state B) z = closedCircleOf hD (c.state B) p)
  have hκ : IsColoured D (c.state B) κ :=
    isColoured_comp_closedCircleOf (c.state B) fun L => decide (L = closedCircleOf hD (c.state B) p)
  have h : κ p = κ q := hq κ _ (IsSpotColour.of_isColoured hT hD hκ)
  exact of_decide_eq_true (h.symm.trans (decide_eq_true rfl))

variable (c : Cut A T (ofLinkDiagram D)) (c' : Cut A T' (ofLinkDiagram D'))
  (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar) {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {i₀ : Fin d} (hsame : ∀ i, i ≠ i₀ → T i = T' i)

/-- An entry of the filling of a map in one piece lets a dot slide past it outside the piece. -/
theorem labelValue_mapEntry_slide (E : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀))
    (x : ∀ i, Σ s, (((T i).bracket ℤ (hT i)).X s).ι)
    (y : ∀ i, Σ s, (((T' i).bracket ℤ (hT' i)).X s).ι)
    (s : A.FillSpot fun i => {_w : (T i).Spot // i ≠ i₀})
    (a : (A.fillSmoothing (ArcCode.stateFamily c.pieces hT fun i => summandState (x i))).Circle →
      KhovanovLabel)
    (b : (A.fillSmoothing (ArcCode.stateFamily c'.pieces hT' fun i => summandState (y i))).Circle →
      KhovanovLabel) :
    let C := ArcCode.fillCircle c.pieces hT A (fun i => summandState (x i)) (c.outsideSpot s)
    let C' := ArcCode.fillCircle c'.pieces hT' A (fun i => summandState (y i))
      (outsideSpot' hsame c' s)
    let U : LocalHom (localRelations ℤ)
        (A.fillSmoothing (ArcCode.stateFamily c.pieces hT fun i => summandState (x i)))
        (A.fillSmoothing (ArcCode.stateFamily c'.pieces hT' fun i => summandState (y i))) :=
      A.fillLocal (localRelations ℤ) fun i =>
        (HomologicalComplex.homEntry (slotFamily i₀ E i) (x i) (y i)).1
    (if a C = .one then labelValue (update a C .x) b U else 0) =
      if b C' = .x then labelValue a (update b C' .one) U else 0 := by
  classical
  intro C C' U
  let SS := ArcCode.stateFamily c.pieces hT fun i => summandState (x i)
  let SS' := ArcCode.stateFamily c'.pieces hT' fun i => summandState (y i)
  let u : ∀ i, LocalHom (localRelations ℤ) (SS i) (SS' i) := fun i =>
    (HomologicalComplex.homEntry (slotFamily i₀ E i) (x i) (y i)).1
  show (if a C = .one then labelValue (update a C .x) b (A.fillLocal (localRelations ℤ) u) else 0) =
    if b C' = .x then labelValue a (update b C' .one) (A.fillLocal (localRelations ℤ) u) else 0
  by_cases hzero : ∃ i, i ≠ i₀ ∧ u i = 0
  · obtain ⟨i, -, hi⟩ := hzero
    simp [(A.fillLocal (localRelations ℤ)).map_coord_zero i hi]
  push Not at hzero
  have hid : ∀ i (hi : i ≠ i₀), ∃ g : Cobordism (stateSmoothing (hT i) (summandState (x i)))
      (stateSmoothing (hT' i) (summandState (y i))), u i = localClass _ g ∧ ∀ w,
        (∃ L L', stateComponent (hT i) (summandState (x i)) w = Smoothing.circleComponent L ∧
            stateComponent (hT' i) (summandState (y i)) (castSpot (hsame i hi).symm w) =
              Smoothing.circleComponent L' ∧
            ∃ p ∈ g.components, inl L ∈ p.boundary ∧ inr (inl L') ∈ p.boundary) ∨
          ∃ o, stateComponent (hT i) (summandState (x i)) w = Smoothing.endComponent o ∧
            stateComponent (hT' i) (summandState (y i)) (castSpot (hsame i hi).symm w) =
              Smoothing.endComponent o := fun i hi => by
    have he : u i = (HomologicalComplex.homEntry
        (eqToHom (by simp only [hsame i hi]) : (T i).bracket ℤ (hT i) ⟶ (T' i).bracket ℤ (hT' i))
          (x i) (y i)).1 := by
      show (HomologicalComplex.homEntry (slotFamily i₀ E i) (x i) (y i)).1 = _
      rw [slotFamily_of_ne hi, sameMap, dif_pos (hsame i hi)]
    obtain ⟨g, hg, hw⟩ := (VirtualTangleDiagram.homEntry_eqToHom_joins (hsame i hi) (hT i) (hT' i)
      _ (x i) (y i)).resolve_left (he ▸ hzero i hi)
    exact ⟨g, he.trans hg, hw⟩
  choose g hg hjoin using hid
  let Φ : LocalHom (localRelations ℤ) (A.fillSmoothing (ArcCode.stateFamily c.pieces hT
      fun i => summandState (x i))) (A.fillSmoothing (ArcCode.stateFamily c'.pieces hT'
      fun i => summandState (y i))) →ₗ[ℤ] ℤ :=
    (if a C = .one then (1 : ℤ) else 0) • labelValue (update a C .x) b -
      (if b C' = .x then (1 : ℤ) else 0) • labelValue a (update b C' .one)
  suffices h : Φ ∘ₗ (A.fillLocal (localRelations ℤ)).toLinearMap u i₀ = 0 by
    have h₀ := LinearMap.congr_fun h (u i₀)
    simp only [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, update_eq_self,
      LinearMap.zero_apply, Φ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ite_mul,
      one_mul, zero_mul, sub_eq_zero] at h₀
    exact h₀
  refine localHom_ext fun g₀ => ?_
  let G : ∀ i, Cobordism (ArcCode.stateFamily c.pieces hT (fun i => summandState (x i)) i)
      (ArcCode.stateFamily c'.pieces hT' (fun i => summandState (y i)) i) :=
    fun i => if hi : i = i₀ then hi ▸ g₀ else g i hi
  have hG : update u i₀ (localClass _ g₀) = fun i => localClass (localRelations ℤ) (G i) := by
    funext i
    rcases eq_or_ne i i₀ with rfl | hi
    · simp [G]
    · rw [update_of_ne hi]
      simp [G, hi, hg i hi]
  obtain ⟨q, hq, hC, hC'⟩ : ∃ q ∈ (A.fillCobordism G).components,
      inl C ∈ q.boundary ∧ inr (inl C') ∈ q.boundary := by
    rcases s with (⟨i, w, hi⟩ | z) | f
    · have hGi : G i = g i hi := dif_neg hi
      rcases hjoin i hi w with ⟨L, L', hL, hL', p, hp, hpL, hpL'⟩ | ⟨o, ho, ho'⟩
      · rw [show C = inl ⟨i, L⟩ from congrArg Smoothing.Component.toCircle
            (congrArg (A.holeComponent SS i) hL),
          show C' = inl ⟨i, L'⟩ from congrArg Smoothing.Component.toCircle
            (congrArg (A.holeComponent SS' i) hL')]
        exact A.exists_fillCobordism_hole G (hGi.symm ▸ hp) hpL hpL'
      · rw [show C = Smoothing.Component.toCircle (A.pointComponent SS (inl ⟨i, o⟩)) from
            congrArg Smoothing.Component.toCircle (congrArg (A.holeComponent SS i) ho),
          show C' = Smoothing.Component.toCircle (A.pointComponent SS' (inl ⟨i, o⟩)) from
            congrArg Smoothing.Component.toCircle (congrArg (A.holeComponent SS' i) ho')]
        exact A.exists_fillCobordism_point G _
    · exact A.exists_fillCobordism_point G z
    · exact A.exists_fillCobordism_free G f
  have h := cobordismCoeff_dot_slide (k := ℤ) _ hq hC hC' a b
  simp only [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, hG, A.fillLocal_localClass,
    Φ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
    labelValue_localClass, LinearMap.zero_apply, sub_eq_zero]
  exact h

variable {p : MarkedPoint D.toUnorientedDiagram} {p' : MarkedPoint D'.toUnorientedDiagram}
  {s : A.FillSpot fun i => {_w : (T i).Spot // i ≠ i₀}}

/-- The coefficients of a map in one piece let a dot slide past it outside the piece. -/
theorem entryValue_map_slide (E : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀))
    (hp : ∀ B, ArcCode.fillCircle c.pieces hT A B (c.closedPoint p) =
      ArcCode.fillCircle c.pieces hT A B (c.outsideSpot s))
    (hp' : ∀ B, ArcCode.fillCircle c'.pieces hT' A B (c'.closedPoint p') =
      ArcCode.fillCircle c'.pieces hT' A B (outsideSpot' hsame c' s))
    {r : ℤ} (S : (ofLinkDiagram D).Layer r) (S' : (ofLinkDiagram D').Layer r)
    (x : D.Circle (layerState S) → KhovanovLabel) (y : D'.Circle (layerState S') → KhovanovLabel) :
    let e := chainEntry ℤ hD hD' (c.map c' hD hD' (slotFamily i₀ E)) r S S'
    (if x (markedCircle p (layerState S)) = .one then
        entryValue (hD := hD) (hD' := hD') e (update x (markedCircle p (layerState S)) .x) y
      else 0) =
      if y (markedCircle p' (layerState S')) = .x then
        entryValue (hD := hD) (hD' := hD') e x (update y (markedCircle p' (layerState S')) .one)
      else 0 := by
  classical
  intro e
  obtain ⟨X, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective S
  obtain ⟨Y, rfl⟩ := (c'.layerEquiv (R := ℤ) hT' r).surjective S'
  set B := fun i => summandState (X.1 i)
  set B' := fun i => summandState (Y.1 i)
  set ε := c.circleEquiv hT hD B
  set ε' := c'.circleEquiv hT' hD' B'
  set C := ArcCode.fillCircle c.pieces hT A B (c.outsideSpot s)
  set C' := ArcCode.fillCircle c'.pieces hT' A B' (outsideSpot' hsame c' s)
  set U := A.fillLocal (localRelations ℤ) fun i =>
    (HomologicalComplex.homEntry (slotFamily i₀ E i) (X.1 i) (Y.1 i)).1
  obtain ⟨m, hm⟩ := c.exists_map_entry c' hD hD' (slotFamily i₀ E) r X Y
  have value : ∀ u v, entryValue (hD := hD) (hD' := hD') e u v = (-1) ^ m *
      labelValue (codeLabels hD (c.state B) u ∘ ε) (codeLabels hD' (c'.state B') v ∘ ε') U :=
    fun u v => by
      refine ((congrArg (fun F => entryValue (hD := hD) (hD' := hD') F u v) hm).trans
        (entryValue_smul (hD := hD) (hD' := hD') _ _ u v)).trans (congrArg (_ * ·) ?_)
      exact labelValue_relabel ε (c.matching_eq hT hD B) ε' (c'.matching_eq hT' hD' B') U _ _
  have hC : codeLabels hD (c.state B) x (ε C) = x (markedCircle p (c.state B)) := by
    rw [show ε C = closedCircleOf hD (c.state B) p from
      (congrArg ε (hp B).symm).trans (c.circleEquiv_fillCircle hT hD B p)]
    exact codeLabels_closedCircleOf hD _ x p
  have hC' : codeLabels hD' (c'.state B') y (ε' C') = y (markedCircle p' (c'.state B')) := by
    rw [show ε' C' = closedCircleOf hD' (c'.state B') p' from
      (congrArg ε' (hp' B').symm).trans (c'.circleEquiv_fillCircle hT' hD' B' p')]
    exact codeLabels_closedCircleOf hD' _ y p'
  have hx : ∀ l, codeLabels hD (c.state B) (update x (markedCircle p (c.state B)) l) ∘ ε =
      update (codeLabels hD (c.state B) x ∘ ε) C l := fun l => by
    have hm : (closedCircleEquiv hD (c.state B)).symm (ε C) = markedCircle p (c.state B) :=
      (Equiv.symm_apply_eq _).2 ((((congrArg ε (hp B).symm).trans
        (c.circleEquiv_fillCircle hT hD B p))).trans
          (closedCircleEquiv_circleOf hD _ p).symm)
    funext L
    show update x (markedCircle p (c.state B)) l
      ((closedCircleEquiv hD (c.state B)).symm (ε L)) = _
    rcases eq_or_ne L C with rfl | hL
    · rw [hm]
      simp only [Function.update]
      split_ifs <;> first | rfl | contradiction
    · simp only [Function.update]
      split_ifs with h
      · exact absurd (ε.injective
          ((closedCircleEquiv hD (c.state B)).symm.injective (h.trans hm.symm))) hL
      · rfl
  have hy : ∀ l, codeLabels hD' (c'.state B') (update y (markedCircle p' (c'.state B')) l) ∘ ε' =
      update (codeLabels hD' (c'.state B') y ∘ ε') C' l := fun l => by
    have hm : (closedCircleEquiv hD' (c'.state B')).symm (ε' C') = markedCircle p' (c'.state B') :=
      (Equiv.symm_apply_eq _).2 ((((congrArg ε' (hp' B').symm).trans
        (c'.circleEquiv_fillCircle hT' hD' B' p'))).trans
          (closedCircleEquiv_circleOf hD' _ p').symm)
    funext L
    show update y (markedCircle p' (c'.state B')) l
      ((closedCircleEquiv hD' (c'.state B')).symm (ε' L)) = _
    rcases eq_or_ne L C' with rfl | hL
    · rw [hm]
      simp only [Function.update]
      split_ifs <;> first | rfl | contradiction
    · simp only [Function.update]
      split_ifs with h
      · exact absurd (ε'.injective
          ((closedCircleEquiv hD' (c'.state B')).symm.injective (h.trans hm.symm))) hL
      · rfl
  have h : (if (codeLabels hD (c.state B) x ∘ ε) C = .one then
        labelValue (update (codeLabels hD (c.state B) x ∘ ε) C .x)
          (codeLabels hD' (c'.state B') y ∘ ε') U else 0) =
      if (codeLabels hD' (c'.state B') y ∘ ε') C' = .x then
        labelValue (codeLabels hD (c.state B) x ∘ ε)
          (update (codeLabels hD' (c'.state B') y ∘ ε') C' .one) U else 0 :=
    c.labelValue_mapEntry_slide c' hT hT' hsame E X.1 Y.1 s _ _
  simp only [Function.comp_apply, hC, hC'] at h
  show (if x (markedCircle p (c.state B)) = .one then _ else 0) =
    if y (markedCircle p' (c'.state B')) = .x then _ else 0
  rw [value, value]
  have h' := congrArg ((-1 : ℤ) ^ m * ·) h
  simp only [mul_ite, mul_zero, ← hx, ← hy] at h'
  exact h'

variable (R : Type*) [CommRing R]

/-- **A map in one piece commutes with the dots outside it.** -/
theorem formalChains_map_comp_pointDot
    (E : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀))
    (hp : ∀ B, ArcCode.fillCircle c.pieces hT A B (c.closedPoint p) =
      ArcCode.fillCircle c.pieces hT A B (c.outsideSpot s))
    (hp' : ∀ B, ArcCode.fillCircle c'.pieces hT' A B (c'.closedPoint p') =
      ArcCode.fillCircle c'.pieces hT' A B (outsideSpot' hsame c' s)) :
    formalChains R (hD := hD) (hD' := hD') (c.map c' hD hD' (slotFamily i₀ E)) ∘ₗ
        pointDot R D p =
      pointDot R D' p' ∘ₗ
        formalChains R (hD := hD) (hD' := hD') (c.map c' hD hD' (slotFamily i₀ E)) := by
  classical
  set φ := c.map c' hD hD' (slotFamily i₀ E)
  have coeff : ∀ (g : KhovanovGenerator D.toUnorientedDiagram)
      (g' : KhovanovGenerator D'.toUnorientedDiagram),
      (if g.label (markedCircle p g.state) = .one then familyCoeff (chainFamily φ)
          ⟨g.state, update g.label (markedCircle p g.state) .x⟩ g' else 0) =
        if g'.label (markedCircle p' g'.state) = .x then familyCoeff (chainFamily φ) g
          ⟨g'.state, update g'.label (markedCircle p' g'.state) .one⟩ else 0 := by
    rintro ⟨B, x⟩ ⟨B', y⟩
    by_cases hh : ((B.card : ℤ) - D.numNegative) = (B'.card : ℤ) - D'.numNegative
    swap
    · have h0 : ∀ x y, familyCoeff (chainFamily φ)
          (⟨B, x⟩ : KhovanovGenerator D.toUnorientedDiagram)
          (⟨B', y⟩ : KhovanovGenerator D'.toUnorientedDiagram) = 0 := fun x y =>
        familyCoeff_eq_zero _ (chainFamily_of_ne φ hh)
      simp [h0]
    let i : (ofLinkDiagram D).Layer ((B.card : ℤ) - D.numNegative) := ⟨B, rfl⟩
    let j : (ofLinkDiagram D').Layer ((B.card : ℤ) - D.numNegative) := ⟨B', hh.symm⟩
    have hv : ∀ u v, familyCoeff (chainFamily φ) (⟨B, u⟩ : KhovanovGenerator D.toUnorientedDiagram)
        (⟨B', v⟩ : KhovanovGenerator D'.toUnorientedDiagram) =
          (-1) ^ (B.card.choose 2 + B'.card.choose 2) *
            entryValue (hD := hD) (hD' := hD') (chainEntry ℤ hD hD' φ _ i j) u v := fun u v =>
      (familyCoeff_layer _ i j u v).trans (congrArg (fun F => _ * entryValue (hD := hD) (hD' := hD')
        (F i j) u v) (chainFamily_self φ _))
    have h : (if x (markedCircle p B) = .one then entryValue (hD := hD) (hD' := hD')
          (chainEntry ℤ hD hD' φ _ i j) (update x (markedCircle p B) .x) y else 0) =
        if y (markedCircle p' B') = .x then entryValue (hD := hD) (hD' := hD')
          (chainEntry ℤ hD hD' φ _ i j) x (update y (markedCircle p' B') .one) else 0 :=
      c.entryValue_map_slide c' hT hT' hsame E hp hp' i j x y
    have h' := congrArg ((-1 : ℤ) ^ (B.card.choose 2 + B'.card.choose 2) * ·) h
    simp only [mul_ite, mul_zero, ← hv] at h'
    exact h'
  refine comp_pointDot_of_single _ fun g g' => ?_
  have hF : ∀ u v, formalChains R (hD := hD) (hD' := hD') φ (Pi.single u 1) v =
      (familyCoeff (chainFamily φ) u v : R) := fun u v => by
    simp [formalChains, familyChains]
  rw [hF]
  refine Eq.trans ?_ ((congrArg (fun n : ℤ => (n : R)) (coeff g g')).trans ?_)
  · split_ifs
    · rfl
    · simp
  · split_ifs <;> simp [hF]

end Canon.BarNatan.Cut

end
