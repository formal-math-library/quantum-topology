/-
Dots carried along steps of movies without critical points.
-/
import Canon.Bridge.Proofs.LevineZemke.CutNatural
import Canon.Bridge.Proofs.LevineZemke.PointCalculus
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedMovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DrawnColourMotion
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.IsotopyMovie

/-!
# Dots are carried along steps without critical points

The formal map of a step of a movie that has no critical point takes the signed dot of each
component of the first link to that of a component of the last that lies in the same connected part
of the surface.

## Main definitions

* `Canon.LinkCobordism.IsLinked`: two components joined on the surface;
* `Canon.LinkCobordism.CarriesDots`: a map of chains takes each component's dot to a linked one's.

## Main results

* `Canon.LinkCobordism.ColumnCut.carriesDots`: the map of a column;
* `Canon.LinkHomology.MovieStep.IsSweptOut.carriesDots`: the map of a step.
-/

noncomputable section

open Set Function Sum

namespace Canon

namespace Link

open scoped Classical in
/-- The colour of the ends on one component is an end colouring. -/
theorem isEndColouring_range (L : Link) (i : Fin L.numComponents) :
    L.IsEndColouring (fun e => decide (e.1 ∈ range (L.curve i)))
      (fun C => decide (C = range (L.curve i))) := by
  have key : ∀ j s, (L.curve j s ∈ range (L.curve i)) ↔ j = i := fun j s =>
    ⟨fun ⟨t, ht⟩ => (L.eq_imp _ _ _ _ ht).1.symm, fun h => h ▸ ⟨s, rfl⟩⟩
  refine ⟨fun j s δ _ _ => ?_, fun j s _ => rfl, fun j s b _ => decide_eq_decide.2 ?_⟩
  · exact decide_eq_decide.2 ((key j s).trans (key j (s + δ)).symm)
  · exact (key j s).trans ⟨fun h => h ▸ rfl, fun h => (key j s).1 (h.subset ⟨s, rfl⟩)⟩

end Link

namespace LinkCobordism

open BarNatan LinkHomology CategoryTheory

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁) (a b : ℝ)

/-- Components of links at two times are joined on the surface between these times. -/
def IsLinked {L L' : Link} (i : Fin L.numComponents) (j : Fin L'.numComponents) : Prop :=
  ∃ s t, JoinedIn {p | p ∈ T.carrier ∧ p.2 ∈ Icc a b} (L.curve i s, a) (L'.curve j t, b)

/-- The map takes the variable of each component to that of a linked one, on homology. -/
def CarriesDots (R : Type*) [CommRing R] (X Y : DrawnDiagram)
    (F : Chains R X.diagram →ₗ[R] Chains R Y.diagram) : Prop :=
  ∀ i, ∃ j, T.IsLinked a b i j ∧
    EqOnHomology R (componentAction R Y (MvPolynomial.X j) ∘ₗ F)
      (F ∘ₗ componentAction R X (MvPolynomial.X i))

variable {T a b} {c : ℝ × ℝ} {r : ℝ} {X Y : DrawnDiagram}

open scoped Classical in
/-- The colour of the points on one component. -/
def componentColour (X : DrawnDiagram) (i : Fin X.link.numComponents) :
    PointColouring X.diagram :=
  fun p => decide (pointComponent X p = i)

open scoped Classical in
/-- At the slot of a crossing the colour of a component says whether the end lies on it. -/
theorem componentColour_slot (X : DrawnDiagram) (i : Fin X.link.numComponents)
    (x : Fin X.diagram.numCrossings) (s : Fin 4) :
    componentColour X i (inl (x, s)) =
      decide ((X.drawing.slotEnd x s).1 ∈ range (X.link.curve i)) :=
  decide_eq_decide.2 ⟨fun h => by subst h; exact ⟨_, rfl⟩,
    fun ⟨_, h⟩ => (X.link.eq_imp _ _ _ _ h).1.symm⟩

open scoped Classical in
/-- At a free circle the colour of a component says whether the circle is that component. -/
theorem componentColour_circle (X : DrawnDiagram) (i : Fin X.link.numComponents)
    (q : Fin X.diagram.numFreeCircles) :
    componentColour X i (inr q) = decide (X.drawing.circleSet q = range (X.link.curve i)) :=
  decide_eq_decide.2 ⟨fun h => by subst h; rfl,
    fun h => by
      obtain ⟨t, ht⟩ := h.subset (mem_range_self (0 : ℝ))
      exact (X.link.eq_imp _ _ _ _ ht).1.symm⟩

open scoped Classical in
/-- Where the first piece has no free circle and each of its strands reaches the rim, every
component has a point of the filling outside the disc: an end at a hole or an arc. -/
theorem ColumnCut.exists_outside_point (K : T.ColumnCut c r a b X.drawing Y.drawing)
    (hfree : IsEmpty (Fin (K.tangle K.discHole).numFreeCircles))
    (hrim : ∀ x, ∃ o, generatedSetoid (K.tangle K.discHole).edge (K.tangle K.discHole).opposite x
      (inr o)) (i : Fin X.link.numComponents) :
    (∃ y : Σ h, Fin (K.numEnds h), (K.hole y.1 y.2).1 ∈ range (X.link.curve i)) ∨
      ∃ f, K.circle f = range (X.link.curve i) := by
  set col : PictureEnd → Bool := fun e => decide (e.1 ∈ range (X.link.curve i))
  set circ : Set (EuclideanSpace ℝ (Fin 3)) → Bool := fun C => decide (C = range (X.link.curve i))
  set G := LinkDiagram.Drawing.cutColour (A := K.code) col circ K.hole K.circle K.ends
    K.innerCircle
  have hG : K.cut.IsSpotColour (componentColour X i) G :=
    K.isCutBy.isSpotColour_cutColour (X.link.isEndColouring_range i)
      (componentColour_slot X i) (componentColour_circle X i)
  obtain ⟨q, hq⟩ := pointComponent_surjective X i
  have h : G (K.cut.closedPoint q) = true := (hG.point q).trans (decide_eq_true hq)
  -- in a piece the colour of a point is that of an end at the hole
  have hplace : ∀ h w, ∃ o, G (inl (inl ⟨h, inl w⟩)) = G (inl (inl ⟨h, inl (inr o)⟩)) := by
    intro h w
    by_cases hh : h = K.discHole
    · subst hh
      obtain ⟨o, ho⟩ := hrim w
      refine ⟨o, ?_⟩
      generalize inr o = w' at ho ⊢
      induction ho with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · exact (hG.edge _ u).symm
        · rcases u with ⟨x, s⟩ | o'
          · show col (K.ends K.discHole x s) = col (K.ends K.discHole x (s + 2))
            rw [K.isCutBy.ends_eq_slotEnd]
            fin_cases s <;> rfl
          · rfl
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    · obtain ⟨P, hP⟩ := K.hole_discHole.2 h hh
      rcases w with ⟨x, s⟩ | o
      · have hf := (K.isFilling h).refines
        rw [hP] at hf
        rcases hf with ⟨_, _, hH, -⟩ | ⟨hk, -⟩
        · simp at hH
        · refine ⟨Fin.cast (hk.card_eq x) s, ?_⟩
          exact (hG.edge h (inl (x, s))).symm.trans (congrArg (fun w => G (inl (inl ⟨h, inl w⟩)))
            ((ArcCode.crossingPointEquiv _ _).symm_apply_eq.1 (hk.arc_eq x s)))
      · exact ⟨o, rfl⟩
  revert h
  generalize K.cut.closedPoint q = z
  rcases z with (⟨h, w | g⟩ | y) | f <;> intro hz
  · obtain ⟨o, ho⟩ := hplace h w
    exact .inl ⟨⟨h, o⟩, of_decide_eq_true (((hG.rim h o).symm.trans ho.symm).trans hz)⟩
  · by_cases hh : h = K.discHole
    · subst hh
      exact hfree.elim g
    · obtain ⟨P, hP⟩ := K.hole_discHole.2 h hh
      exact (Fin.cast (K.isCutBy.numCrossings_crossing hP).2 g).elim0
  · rcases y with y | o
    · exact .inl ⟨y, of_decide_eq_true hz⟩
    · exact o.elim0
  · exact .inr ⟨f, of_decide_eq_true hz⟩

/-- A point outside the disc is joined to the point to which the motion takes it. -/
theorem ColumnCut.joinedIn_spaceMap (K : T.ColumnCut c r a b X.drawing Y.drawing) (hab : a ≤ b)
    (hX : T.IsSliceAt a X.link) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ X.link.image)
    (hout : (z 0, z 1) ∉ openRoundDisc c r) :
    JoinedIn {p | p ∈ T.carrier ∧ p.2 ∈ Icc a b} (z, a) (K.motion.spaceMap z, b) := by
  refine JoinedIn.ofLine (f := fun u => K.motion.flow (u * (b - a)) (z, a)) ?_ ?_ ?_ ?_
  · exact (K.motion.contDiff_flow.continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const)).continuousOn
  · rw [zero_mul, K.motion.flow_zero]
  · rw [one_mul, K.motion.flow_eq_spaceMap]
  · rintro _ ⟨u, hu, rfl⟩
    have hσ : a + u * (b - a) ∈ Icc a b := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    obtain ⟨h, ht, -⟩ := K.motion.orbit_mem (p := (z, a)) (hX.1.symm.subset hz)
      (left_mem_Icc.2 hab) (.inl hout) hσ
    simp only [add_sub_cancel_left] at h ht
    exact ⟨h, ht ▸ hσ⟩

variable (R : Type*) [CommRing R]

open scoped Classical in
/-- **The map of a column whose disc begins with arcs alone carries the dots.** -/
theorem ColumnCut.carriesDots (K : T.ColumnCut c r a b X.drawing Y.drawing)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hfree : IsEmpty (Fin (K.tangle K.discHole).numFreeCircles))
    (hrim : ∀ x, ∃ o, generatedSetoid (K.tangle K.discHole).edge (K.tangle K.discHole).opposite x
      (inr o)) (g : K.discBracket ⟶ K.discBracket')
    {χ : drawnBracket X ⟶ drawnBracket Y} (hχ : (toKobUpToSign ℤ).map χ = K.map g) :
    T.CarriesDots a b R X Y (formalChains R χ) := by
  intro i
  have hmove : ∀ z ∈ X.link.image, (z 0, z 1) ∉ openRoundDisc c r →
      ∃ j, K.motion.spaceMap z ∈ range (Y.link.curve j) := fun z hz hout =>
    mem_iUnion.1 ((K.motion.spaceMap_mem_image_iff hcol.lt hX hY (.inl hout)).2 hz)
  have hcut' : Y.drawing.IsCutBy
      ((PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).map K.motion.planeMap)
      (fun i j => Prod.map K.motion.spaceMap id (K.hole i j))
      (fun j => K.motion.spaceMap '' K.circle j) K.point' K.ends' K.innerCircle' K.cut' :=
    ⟨K.isPiece', K.isFilling', K.crossingPoint_cut', K.circleSet_cut'⟩
  have hG := fun i => K.isCutBy.isSpotColour_cutColour (X.link.isEndColouring_range i)
    (componentColour_slot X i) (componentColour_circle X i)
  have hG' := fun j => hcut'.isSpotColour_cutColour (Y.link.isEndColouring_range j)
    (componentColour_slot Y j) (componentColour_circle Y j)
  obtain ⟨s, z, j, hz, hout, hjz, hsi, hsj⟩ : ∃ (s : K.code.FillSpot fun h =>
      {_w : (K.tangle h).Spot // h ≠ K.discHole}) (z : EuclideanSpace ℝ (Fin 3))
      (j : Fin Y.link.numComponents),
      z ∈ range (X.link.curve i) ∧ (z 0, z 1) ∉ openRoundDisc c r ∧
      K.motion.spaceMap z ∈ range (Y.link.curve j) ∧
      LinkDiagram.Drawing.cutColour (A := K.code) (fun e => decide (e.1 ∈ range (X.link.curve i)))
        (fun C => decide (C = range (X.link.curve i))) K.hole K.circle K.ends K.innerCircle
          (K.cut.outsideSpot s) = true ∧
      LinkDiagram.Drawing.cutColour (A := K.code) (fun e => decide (e.1 ∈ range (Y.link.curve j)))
        (fun C => decide (C = range (Y.link.curve j)))
        (fun h o => Prod.map K.motion.spaceMap id (K.hole h o))
        (fun f => K.motion.spaceMap '' K.circle f) K.ends' K.innerCircle'
          (Cut.outsideSpot' (i₀ := K.discHole) (fun _ => K.tangle_eq_of_ne) K.cut' s) = true := by
    rcases K.exists_outside_point hfree hrim i with ⟨⟨h, o⟩, hy⟩ | ⟨f, hf⟩
    · have hout := K.hole_notMem h o
      obtain ⟨j, hj⟩ := hmove _ (mem_iUnion.2 ⟨i, hy⟩) hout
      exact ⟨inl (inr (inl ⟨h, o⟩)), _, j, hy, hout, hj, decide_eq_true hy, decide_eq_true hj⟩
    · obtain ⟨i', hi', hin⟩ := K.isPiece.range_circle.subset (mem_range_self f)
      obtain rfl : i' = i := by
        obtain ⟨t, ht⟩ := (hi'.symm.trans hf).subset (mem_range_self (0 : ℝ))
        exact (X.link.eq_imp _ _ _ _ ht).1.symm
      have hout : X.link.shadow i' 0 ∉ openRoundDisc c r := fun h => (hin 0).2
        (mem_iUnion.2 ⟨Fin.castAdd K.numOutside 0, by
          simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_left]
          exact le_of_lt (α := ℝ) h⟩)
      obtain ⟨j, hj⟩ := hmove _ (mem_iUnion.2 ⟨i', 0, rfl⟩) hout
      obtain ⟨j', hj', -⟩ := K.isPiece'.range_circle.subset (mem_range_self f)
      have hj'' : K.motion.spaceMap '' K.circle f = range (Y.link.curve j) := by
        obtain ⟨t, ht⟩ := hj'.subset (mem_image_of_mem _ (hf.symm.subset (mem_range_self (0 : ℝ))))
        obtain ⟨t', ht'⟩ := hj
        obtain rfl : j' = j := (Y.link.eq_imp _ _ _ _ (ht.trans ht'.symm)).1
        exact hj'
      exact ⟨inr f, _, j, ⟨0, rfl⟩, hout, hj, decide_eq_true hf, decide_eq_true hj''⟩
  refine ⟨j, ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := hz
    obtain ⟨v, hv⟩ := hjz
    exact ⟨u, v, hv.symm ▸ K.joinedIn_spaceMap hcol.lt.le hX (mem_iUnion.2 ⟨i, u, rfl⟩) hout⟩
  obtain ⟨q, hq⟩ := K.cut.exists_spotColour_point (K.cut.outsideSpot s)
  obtain ⟨q', hq'⟩ := K.cut'.exists_spotColour_point
    (Cut.outsideSpot' (i₀ := K.discHole) (fun _ => K.tangle_eq_of_ne) K.cut' s)
  obtain rfl : pointComponent X q = i := of_decide_eq_true ((hq _ _ (hG i)).symm.trans hsi)
  obtain rfl : pointComponent Y q' = j := of_decide_eq_true ((hq' _ _ (hG' j)).symm.trans hsj)
  have hD := X.drawing.isPlanar_ofLinkDiagram
  have hD' := Y.drawing.isPlanar_ofLinkDiagram
  have hw : windingColour X q = windingColour Y q' := by
    obtain ⟨B, hB⟩ := K.cut.exists_state_eq
      (VirtualTangleDiagram.ofLinkDiagram X.diagram).orientedLayer.1
    obtain ⟨B', hB'⟩ := K.cut'.exists_state_eq
      (VirtualTangleDiagram.ofLinkDiagram Y.diagram).orientedLayer.1
    refine (hq _ _ (Cut.IsSpotColour.of_isColoured (B := B) K.isPlanar hD
      (hB.symm ▸ (isCanonicalColour_windingColour X).toIsColoured))).symm.trans
      ((isKeptOutside_windingColour K hcol hX hY s).trans ?_)
    exact hq' _ _ (Cut.IsSpotColour.of_isColoured (B := B') K.isPlanar' hD'
      (hB'.symm ▸ (isCanonicalColour_windingColour Y).toIsColoured))
  set F := formalChains R χ
  set m := formalChains R (hD := hD) (hD' := hD') (K.cut.map K.cut' hD hD'
    (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g))
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, EqOnHomology R F (ε • m) := by
    rcases homotopic_of_toKobUpToSign_map_eq hχ with ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩
    · obtain ⟨l, hl⟩ := exists_formalChains_eq_add (R := R) _ _ (isPlanar_diagram X)
        (isPlanar_diagram Y) H
      exact ⟨1, by rw [one_smul]; exact EqOnHomology.of_homotopy hl⟩
    · obtain ⟨l, hl⟩ := exists_formalChains_eq_add (R := R) _ _ (isPlanar_diagram X)
        (isPlanar_diagram Y) H
      rw [formalChains_neg] at hl
      exact ⟨-1, by rw [neg_one_smul]; exact EqOnHomology.of_homotopy hl⟩
  have hm : signedDot R Y q' ∘ₗ m = m ∘ₗ signedDot R X q := by
    have := K.cut.formalChains_map_comp_pointDot K.cut' K.isPlanar K.isPlanar'
      (fun _ => K.tangle_eq_of_ne) R g
      (K.cut.fillCircle_closedPoint_eq K.isPlanar hD hq)
      (K.cut'.fillCircle_closedPoint_eq K.isPlanar' hD' hq') (hD := hD) (hD' := hD')
    rw [signedDot, signedDot, ← hw, LinearMap.smul_comp, LinearMap.comp_smul, ← this]
  have hF := formalChains_comm (R := R) χ (isPlanar_diagram X) (isPlanar_diagram Y)
  refine ((eqOnHomology_componentAction_X R Y q').comp_right hF).trans
    ((hε.comp_left (khovanovDifferential_comp_signedDot R Y q')).trans
      (EqOnHomology.trans (EqOnHomology.of_eq ?_)
        ((hε.symm.comp_right (khovanovDifferential_comp_signedDot R X q)).trans
          ((eqOnHomology_componentAction_X R X q).symm.comp_left hF))))
  rw [LinearMap.comp_smul, LinearMap.smul_comp, hm]

/-- A step with the class of an equivalence over a resting isotopy window carries the dots. -/
theorem IsWindowMap.carriesDots {χ : drawnBracket X ⟶ drawnBracket Y}
    (h : T.IsWindowMap a X b Y ((toKobUpToSign ℤ).map χ)) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link) : T.CarriesDots a b R X Y (formalChains R χ) := by
  obtain ⟨c, r, K, E, hcol, hwin, -, -, -, hmap⟩ := h
  obtain ⟨hfree, hrim⟩ := K.exists_rim_of_descending_start hcol hX hwin.descending_start
  exact K.carriesDots R hcol hX hY hfree hrim E.hom hmap

/-- An isotopy of the plane carries the dots. -/
theorem IsPlanarIsotopyPiece.carriesDots {M : X.diagram.Relabelling Y.diagram}
    (h : T.IsPlanarIsotopyPiece a b X.drawing Y.drawing M) (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    {χ : drawnBracket X ⟶ drawnBracket Y}
    (hχ : (MovieStep.relabel M).IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram χ) :
    T.CarriesDots a b R X Y (formalChains R χ) := by
  obtain ⟨c, r, hK, hout⟩ := h.exists_column hab hsub
  obtain ⟨K⟩ := hK.exists_columnCut hX hY X.drawing Y.drawing
  have hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ := fun _ hτ => h.isGenericOver hτ
  obtain ⟨f, -, hmap⟩ := K.exists_renumberingMap hK hX hY hgen
    (h.crossingPoint_eq K.motion hX hgen) (h.circleSet_eq K.motion hX hY hgen) hχ
  obtain ⟨hfree, hrim⟩ := K.exists_rim_of_descending_start hK hX
    (isSteadilyDescendingOver_of_missed fun p hp _ => hout p hp)
  exact K.carriesDots R hK hX hY hfree hrim f hmap

end LinkCobordism

namespace LinkHomology

open LinkCobordism

/-- **A step without critical points carries the dots.** -/
theorem MovieStep.IsSweptOut.carriesDots {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁}
    {a b : ℝ} {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}
    {step : MovieStep D D'} (h : step.IsSweptOut T a b V V') (hs : step.IsIsotopyStep)
    (R : Type*) [CommRing R] (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L') {χ : _}
    (hχ : step.IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram χ) :
    T.CarriesDots a b R ⟨L, D, V⟩ ⟨L', D', V'⟩ (formalChains R χ) := by
  cases step with
  | relabel M =>
    exact IsPlanarIsotopyPiece.carriesDots (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) R h hab hsub
      hL hL' hχ
  | move m =>
    obtain ⟨c, r, hloc, hm⟩ := h
    refine IsWindowMap.carriesDots (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) R ?_ hL hL'
    cases m with
    | one M => exact hloc.isWindowMap_one hab hsub hL' hm hχ
    | two M => exact hloc.isWindowMap_two hab hsub hL' hm hχ
    | three M => exact hloc.isWindowMap_three hab hsub hL' hm hχ
    | mirrorThree M => exact hloc.isWindowMap_mirrorThree hab hsub hL' hm hχ
  | unmove m =>
    obtain ⟨c, r, hloc, hm⟩ := h
    refine IsWindowMap.carriesDots (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) R ?_ hL hL'
    cases m with
    | one M => exact hloc.isWindowMap_one_inverse hab hsub hL' hm hχ
    | two M => exact hloc.isWindowMap_two_inverse hab hsub hL' hm hχ
    | three M => exact hloc.isWindowMap_three_inverse hab hsub hL' hm hχ
    | mirrorThree M => exact hloc.isWindowMap_mirrorThree_inverse hab hsub hL' hm hχ
  | birth => exact hs.elim
  | death => exact hs.elim
  | saddle => exact hs.elim

end LinkHomology

end Canon

end
