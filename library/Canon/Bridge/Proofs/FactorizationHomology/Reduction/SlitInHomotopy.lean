/-
The two ways from two discs in layers in the slit to their product attached at the marked point.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitLayerSpace

/-!
# Two discs in layers in the slit, at the marked point

Both ways first carry the discs to the end of the marked plane, then move within the discs there.
Carrying commutes with the change of the maps of the discs, and in the slit that change is a change
of radial maps, of which there is only one up to homotopy.

* `FactorizationHomology.Bridge.slitRadialMaps`, `collapseSlit`: the radial maps in the slit.
* `inTurn_homotopic`: the two ways are homotopic.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor eastMapsSet

/-! ### In the slit -/

/-- The discs are not moved in the real part, and lie in three rings. -/
structure IsRadialOrder (be al al' ra rb rM : ℝ → ℝ) : Prop where
  zero : be 0 = 0
  fixed : ∀ x, al x = x
  fixed' : ∀ x, al' x = x
  outer : ∀ x y, ra y < rb x
  inner : ∀ x y, rb y < rM x

/-- The radial maps of two discs in the slit. -/
abbrev slitRadialMaps : Set EastMaps := eastMapsSet IsRadialOrder

theorem convex_slitRadialMaps : Convex ℝ slitRadialMaps := by
  intro p hp q hq a b h₀ h₁ hab
  refine ⟨hp.1.combo hq.1 h₀ h₁ hab, ?_, fun x => ?_, fun x => ?_,
    fun x y => combo_lt (hp.2.outer x y) (hq.2.outer x y) h₀ h₁ hab,
    fun x y => combo_lt (hp.2.inner x y) (hq.2.inner x y) h₀ h₁ hab⟩
  · show a * p.1.1 0 + b * q.1.1 0 = 0
    rw [hp.2.zero, hq.2.zero, mul_zero, mul_zero, add_zero]
  · show a * p.1.2.1 x + b * q.1.2.1 x = x
    rw [hp.2.fixed, hq.2.fixed, ← add_mul, hab, one_mul]
  · show a * p.1.2.2 x + b * q.1.2.2 x = x
    rw [hp.2.fixed', hq.2.fixed', ← add_mul, hab, one_mul]

theorem IsRadialOrder.toSlit {be al al' ra rb rM : ℝ → ℝ}
    (h : IsRadialOrder be al al' ra rb rM) : IsSlitOrder be al al' ra rb rM :=
  ⟨h.zero, Or.inl h.outer, fun x y => (h.outer 0 y).trans (h.inner x 0), h.inner⟩

/-- The radial maps as maps of the real part and radial maps. -/
def radialToSlit (p : slitRadialMaps) : eastMapsSet IsSlitOrder :=
  ⟨p.1, p.2.1, p.2.2.toSlit⟩

theorem continuous_radialToSlit : Continuous radialToSlit :=
  continuous_subtype_val.subtype_mk _

theorem collapse_apart {al al' ra rb : IncreasingMap} (h : EastApart al al' ra rb) (x y : ℝ) :
    (negConj al).comp ra y < (negConj al').comp rb x := by
  rcases h with h | ⟨h, h'⟩
  · exact h _ _
  · exact (ra.strictMono (negConj_lt (fun x y => h y x) x y)).trans_le (h' _)

/-- The discs in the slit given by radial maps only. -/
def collapseSlit (p : eastMapsSet IsSlitOrder) : slitRadialMaps :=
  point (be p) IncreasingMap.id IncreasingMap.id ((negConj (al p)).comp (ra p))
    ((negConj (al' p)).comp (rb p)) (rM p) (extendsToOrigin p)
    ⟨p.2.2.zero, fun _ => rfl, fun _ => rfl, collapse_apart p.2.2.discs,
      fun x _ => p.2.2.disc' x _⟩

theorem continuous_collapseSlit : Continuous collapseSlit := by
  have h : ∀ {a r : eastMapsSet IsSlitOrder → IncreasingMap},
      (Continuous fun q : eastMapsSet IsSlitOrder × ℝ => a q.1 q.2) →
      (Continuous fun q : eastMapsSet IsSlitOrder × ℝ => r q.1 q.2) →
      Continuous fun q : eastMapsSet IsSlitOrder × ℝ => (negConj (a q.1)).comp (r q.1) q.2 :=
    fun ha hr => hr.comp (continuous_fst.prodMk
      (ha.comp (continuous_fst.prodMk continuous_snd.neg)).neg)
  exact eastMapsSet.continuous_point _ _ continuous_be continuous_snd continuous_snd
    (h continuous_al continuous_ra) (h continuous_al' continuous_rb) continuous_rM
    exists_extension

theorem planeProd_slit (a r : IncreasingMap) :
    (planeProd.{w + 1} a IncreasingMap.id ≫ slitHom 0) ≫ radialPunctured r =
      slitHom 0 ≫ radialPunctured ((negConj a).comp r) := by
  have h := slitLayer_slit.{w + 1} (negConj a)
  rw [slitLayer, negConj_negConj] at h
  rw [h, Category.assoc, ← radialPunctured_comp]

theorem slitDiscs_collapse (hg : IsRayMonotone (slitHom.{w + 1} 0))
    (p : eastMapsSet IsSlitOrder) :
    slitDiscs (slitHom 0) hg (radialToSlit (collapseSlit p)) = slitDiscs (slitHom 0) hg p := by
  have key : ∀ a r : IncreasingMap,
      (planeProd.{w + 1} IncreasingMap.id IncreasingMap.id ≫ slitHom 0) ≫
          radialPunctured ((negConj a).comp r) =
        (planeProd a IncreasingMap.id ≫ slitHom 0) ≫ radialPunctured r := fun a r => by
    rw [planeProd_slit, planeProd_slit]
    exact congrArg (fun s => slitHom 0 ≫ radialPunctured s)
      (IncreasingMap.ext fun x => by simp [negConj_apply])
  exact markedTwoDiscs_congr rfl (key (al' p) (rb p)) (key (al p) (ra p)) _ _ _ _ _ _ _ _

/-! ### The two configurations -/

/-- Two layers in the slit, glued. -/
def layerConfig : eastMapsSet IsSlitOrder :=
  point IncreasingMap.id (negConj IncreasingMap.squeeze) (negConj innerRadial)
    IncreasingMap.squeeze IncreasingMap.squeeze innerRadial extendsToOrigin_innerRadial
    ⟨rfl, Or.inr ⟨fun x y => negConj_lt squeeze_lt_innerRadial y x, fun _ => le_rfl⟩,
      squeeze_lt_innerRadial, squeeze_lt_innerRadial⟩

/-- Two discs glued in turn. -/
def turnConfig : eastMapsSet IsSlitOrder :=
  point IncreasingMap.id IncreasingMap.id IncreasingMap.id IncreasingMap.squeeze
    (IncreasingMap.squeeze.comp innerRadial) (innerRadial.comp innerRadial)
    (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
    ⟨rfl, Or.inl squeeze_lt_squeeze_comp_inner, squeeze_lt_inner_comp,
      squeeze_comp_inner_lt_inner_comp⟩

theorem discThrough_strip (c : IncreasingMap) (hc0 : c 0 = 0) (r : IncreasingMap)
    (hr : ExtendsToOrigin r) (hf0) (hc : ∀ x, beyond.comp c x ≠ 0) :
    discThrough attachSector.{w + 1} (planeProd c IncreasingMap.id ≫ planeRadial r hr) hf0 =
      eastStrip (beyond.comp c) hc ≫ radialPunctured r := by
  have h := discThrough_attachSector_radial.{w} c r IncreasingMap.id hc0 hr hf0 hc
  rwa [radialPunctured_id, Category.comp_id, IncreasingMap.comp_id] at h

theorem glueBeside_eq (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) :
    besideArrow markedPlane g ≫ glueIn =
      inHom (planeRadial innerRadial extendsToOrigin_innerRadial)
        (toContinuousMap_planeRadial_zero _) (g ≫ radialPunctured IncreasingMap.squeeze)
        (fun z x => by
          rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
          exact inSeparated_glueIn z _) :=
  pairMap_inHom g _ _ _ inSeparated_glueIn

/-- The layers glued. -/
theorem layer_glue (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) (hg : IsRayMonotone g) :
    joinAfter markedPlane innerFirstPlanes ≫ besideArrow markedPlane g ≫ glueIn =
      slitDiscs g hg layerConfig := by
  have hs := discsApart_slit hg layerConfig.2.2.discs
  rw [glueBeside_eq]
  refine (joinAfter_inHom (slitLayer innerRadial) (slitLayer IncreasingMap.squeeze) _ _ _ _ _ _
    ?_ ?_ ?_).trans (markedTwoDiscs_congr ?_ (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
      _ _ _ _ _ _ _ _)
  · exact inSeparated_ring _
  · exact inSeparated_ring _
  · rw [← Category.assoc, ← Category.assoc]
    exact hs
  · exact ((congrArg (· ≫ _) planeProd_id).trans (Category.id_comp _)).symm
where
  /-- A disc in the outer ring misses the shrunk marked plane. -/
  inSeparated_ring (a : Surface.plane.{w + 1} false ⟶ Surface.plane false) :
      InSeparated (planeRadial innerRadial extendsToOrigin_innerRadial)
        (a ≫ g ≫ radialPunctured IncreasingMap.squeeze) := fun z x => by
    rw [← Category.assoc, Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    exact inSeparated_glueIn z _

/-- The discs glued in turn. -/
theorem turn_glue (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) (hg : IsRayMonotone g) :
    joinBefore MarkedPointSurface.plane (besideArrow markedPlane g ≫ glueIn) ≫
        besideArrow markedPlane g ≫ glueIn = slitDiscs g hg turnConfig := by
  rw [glueBeside_eq]
  have e₀ : planeRadial.{w + 1} innerRadial extendsToOrigin_innerRadial ≫
      planeRadial innerRadial extendsToOrigin_innerRadial =
      planeProd IncreasingMap.id IncreasingMap.id ≫
        planeRadial _ (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial) := by
    rw [planeProd_id, Category.id_comp, planeRadial_comp]
  have e₁ : discThrough (g ≫ radialPunctured IncreasingMap.squeeze)
        (planeRadial innerRadial extendsToOrigin_innerRadial) (toContinuousMap_planeRadial_zero _) =
      (planeProd IncreasingMap.id IncreasingMap.id ≫ g) ≫
        radialPunctured (IncreasingMap.squeeze.comp innerRadial) := by
    rw [discThrough_planeRadial, planeProd_id, Category.id_comp, radialPunctured_comp,
      Category.assoc]
  have e₂ : g ≫ radialPunctured IncreasingMap.squeeze =
      (planeProd IncreasingMap.id IncreasingMap.id ≫ g) ≫
        radialPunctured IncreasingMap.squeeze := by
    rw [planeProd_id, Category.id_comp]
  refine (joinBefore_inHom _ _ _ _ _ _ _ _
    (toContinuousMap_comp_zero (toContinuousMap_planeRadial_zero _)
      (toContinuousMap_planeRadial_zero _)) ?_ ?_ ?_).trans
    (markedTwoDiscs_congr e₀ e₁ e₂ _ _ _ _ _ _ _ _)
  · rw [e₀, e₁]; exact inSeparated_radial _ turnConfig.2.2.disc' _ _
  · rw [e₀, e₂]; exact inSeparated_radial _ turnConfig.2.2.disc _ _
  · rw [e₁, e₂]; exact discsApart_slit hg turnConfig.2.2.discs

/-! ### At the end of the plane -/

theorem isImagePath_symm {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {f : X → Z}
    {a b : X} {x y : Z} {P : Path x y} (h : IsImagePath f a b P) : IsImagePath f b a P.symm := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.symm, fun t => hp (σ t)⟩

theorem isImagePath_of_symm {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {f : X → Z}
    {a b : X} {x y : Z} {P : Path x y} (h : IsImagePath f a b P.symm) : IsImagePath f b a P := by
  simpa using isImagePath_symm h

theorem isImagePath_tail {be al al' ra rb rM : I → IncreasingMap}
    (hM : ∀ t, ExtendsToOrigin (rM t))
    (h : ∀ t, IsTailOrder (be t) (al t) (al' t) (ra t) (rb t) (rM t))
    (h₁ : Continuous fun q : I × ℝ => be q.1 q.2) (h₂ : Continuous fun q : I × ℝ => al q.1 q.2)
    (h₃ : Continuous fun q : I × ℝ => al' q.1 q.2) (h₄ : Continuous fun q : I × ℝ => ra q.1 q.2)
    (h₅ : Continuous fun q : I × ℝ => rb q.1 q.2) (h₆ : Continuous fun q : I × ℝ => rM q.1 q.2)
    (hH : ∃ H : I → C(ℂ, ℝ), Continuous H ∧
      ∀ t, IsExtension ⟨rM t, (rM t).differentiable.continuous⟩ (H t))
    {x y : markedTriple markedPlane.{w + 1} MarkedPointSurface.plane MarkedPointSurface.plane ⟶
      markedOne markedPlane} {P : Path x y}
    (hP : ∀ t, P t = tailDiscs (point (be t) (al t) (al' t) (ra t) (rb t) (rM t) (hM t) (h t))) :
    IsImagePath tailDiscs
      (point (be 0) (al 0) (al' 0) (ra 0) (rb 0) (rM 0) (hM 0) (h 0))
      (point (be 1) (al 1) (al' 1) (ra 1) (rb 1) (rM 1) (hM 1) (h 1)) P :=
  isImagePath_of_continuous
    (fun t => point (be t) (al t) (al' t) (ra t) (rb t) (rM t) (hM t) (h t))
    (eastMapsSet.continuous_point hM h h₁ h₂ h₃ h₄ h₅ h₆ hH) hP

/-- A disc attached, then a second one, at the end of the plane. -/
theorem joinBefore_tail (p : eastMapsSet IsTailOrder)
    (f f' : Surface.plane.{w + 1} false ⟶ Surface.plane false) (hf0 hf0')
    (g g' : Surface.plane.{w + 1} false ⟶ puncturedPlane) (h h')
    (e₀ : f ≫ f' = planeProd (be p) IncreasingMap.id ≫ planeRadial (rM p) (extendsToOrigin p))
    (e₁ : discThrough g f' hf0' =
      eastStrip (al' p) (fun x => (p.2.2.pos' x).ne') ≫ radialPunctured (rb p))
    (e₂ : g' = eastStrip (al p) (fun x => (p.2.2.pos x).ne') ≫ radialPunctured (ra p)) :
    joinBefore MarkedPointSurface.plane (inHom f hf0 g h) ≫ inHom f' hf0' g' h' =
      tailDiscs p := by
  subst e₂
  refine (joinBefore_inHom _ _ _ _ _ _ _ _ (toContinuousMap_comp_zero hf0 hf0') ?_ ?_ ?_).trans
    (markedTwoDiscs_congr e₀ e₁ rfl _ _ _ _ _ _ _ _)
  · rw [e₀, e₁]; exact inSeparated_eastApart p.2.2.pos' _ p.2.2.disc'
  · rw [e₀]; exact inSeparated_eastApart p.2.2.pos _ p.2.2.disc
  · rw [e₁]
    intro x y e
    rcases p.2.2.discs with h | ⟨h, h'⟩
    exacts [discsApart_radial h y x e.symm,
      discsApart_radial_of_rayBelow (rayBelow_eastStrip p.2.2.pos p.2.2.pos' h) h' y x e.symm]

/-- Two discs of the attached plane, at the end of the plane. -/
theorem joinAfter_tail (p : eastMapsSet IsTailOrder)
    (a b : Surface.plane.{w + 1} false ⟶ Surface.plane false) (hab hc)
    (f : Surface.plane.{w + 1} false ⟶ Surface.plane false) (hf0)
    (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) (h)
    (e₀ : f = planeProd (be p) IncreasingMap.id ≫ planeRadial (rM p) (extendsToOrigin p))
    (e₁ : a ≫ g = eastStrip (al' p) (fun x => (p.2.2.pos' x).ne') ≫ radialPunctured (rb p))
    (e₂ : b ≫ g = eastStrip (al p) (fun x => (p.2.2.pos x).ne') ≫ radialPunctured (ra p)) :
    joinAfter markedPlane (pairTo (D := MarkedPointSurface.plane) (unmarkedFunctor.map a)
      (unmarkedFunctor.map b) hab hc) ≫ inHom f hf0 g h = tailDiscs p := by
  subst e₀
  refine (joinAfter_inHom _ _ _ _ _ _ _ _ ?_ ?_ ?_).trans
    (markedTwoDiscs_congr rfl e₁ e₂ _ _ _ _ _ _ _ _)
  · rw [e₁]; exact inSeparated_eastApart p.2.2.pos' _ p.2.2.disc'
  · rw [e₂]; exact inSeparated_eastApart p.2.2.pos _ p.2.2.disc
  · rw [e₁, e₂]
    intro x y e
    rcases p.2.2.discs with h | ⟨h, h'⟩
    exacts [discsApart_radial h y x e.symm,
      discsApart_radial_of_rayBelow (rayBelow_eastStrip p.2.2.pos p.2.2.pos' h) h' y x e.symm]

theorem planeProd_attachSector (c r : IncreasingMap) :
    planeProd.{w + 1} c IncreasingMap.id ≫ attachSector ≫ radialPunctured r =
      eastStrip (c.comp beyond) (fun x => (beyond_pos (c x)).ne') ≫ radialPunctured r := by
  rw [← Category.assoc, attachSector_eq, planeProd_eastStrip]

theorem attachSector_strip (r : IncreasingMap) :
    attachSector.{w + 1} ≫ radialPunctured r =
      eastStrip beyond (fun x => (beyond_pos x).ne') ≫ radialPunctured r := by
  rw [attachSector_eq]

theorem dotHom_radial : dotHom.{w + 1} =
    inHom (planeProd IncreasingMap.squeeze IncreasingMap.id ≫
        planeRadial IncreasingMap.id extendsToOrigin_id)
      (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl)
        (toContinuousMap_planeRadial_zero _))
      (attachSector ≫ radialPunctured IncreasingMap.id)
      (by rw [planeRadial_id, radialPunctured_id, Category.comp_id, Category.comp_id]
          exact inSeparated_attachSector) :=
  inHom_congr (by rw [planeRadial_id, Category.comp_id])
    (by rw [radialPunctured_id, Category.comp_id]) _ _ _ _

/-- One disc attached, then another, as a function of the two attachments. -/
abbrev inTwice
    (q : (markedPair markedPlane.{w + 1} MarkedPointSurface.plane ⟶ markedOne markedPlane) ×
    (markedPair markedPlane.{w + 1} MarkedPointSurface.plane ⟶ markedOne markedPlane)) :
    markedTriple markedPlane.{w + 1} MarkedPointSurface.plane MarkedPointSurface.plane ⟶
      markedOne markedPlane :=
  joinBefore MarkedPointSurface.plane q.1 ≫ q.2

theorem continuous_inTwice : Continuous inTwice.{w} :=
  (coveringClass.continuous_comp _ _ _).comp
    (((continuous_joinBefore MarkedPointSurface.plane).comp continuous_fst).prodMk continuous_snd)

/-- The layers attached, as a function of the attachment. -/
abbrev inLayers
    (f : markedPair markedPlane.{w + 1} MarkedPointSurface.plane ⟶ markedOne markedPlane) :
    markedTriple markedPlane.{w + 1} MarkedPointSurface.plane MarkedPointSurface.plane ⟶
      markedOne markedPlane :=
  joinAfter markedPlane innerFirstPlanes ≫ f

theorem continuous_inLayers : Continuous inLayers.{w} :=
  (coveringClass.continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id)

theorem firstPushIn_order (t : I) :
    IsTailOrder IncreasingMap.squeeze beyond beyond IncreasingMap.squeeze
      ((IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze).comp innerRadial)
      ((IncreasingMap.mix t IncreasingMap.id innerRadial).comp innerRadial) :=
  ⟨squeeze_of_nonpos le_rfl, beyond_pos, beyond_pos,
    Or.inl fun _ y => squeeze_lt_innerRadial _ y, Or.inl fun _ y => squeeze_lt_innerRadial _ y,
    Or.inr ⟨squeeze_lt_beyond, fun x => innerRadial.strictMono.monotone (mix_id_squeeze_le t x)⟩⟩

theorem firstSpreadIn_order (t : I) :
    IsTailOrder (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id) beyond beyond
      IncreasingMap.squeeze (IncreasingMap.squeeze.comp innerRadial)
      (innerRadial.comp innerRadial) :=
  ⟨mix_squeeze_id_zero t, beyond_pos, beyond_pos, Or.inl squeeze_lt_squeeze_comp_inner,
    Or.inl squeeze_lt_inner_comp, Or.inl squeeze_comp_inner_lt_inner_comp⟩

theorem laterPushIn_order (t : I) :
    IsTailOrder (IncreasingMap.squeeze.comp IncreasingMap.squeeze) beyond
      (beyond.comp IncreasingMap.squeeze)
      (IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze)
      (IncreasingMap.mix t IncreasingMap.id innerRadial)
      (IncreasingMap.mix t IncreasingMap.id innerRadial) :=
  ⟨by simp [squeeze_of_nonpos], beyond_pos, fun x => zero_lt_squeeze (beyond_pos x),
    Or.inr ⟨fun _ y => squeeze_lt_beyond _ y, mix_id_squeeze_le t⟩,
    Or.inr ⟨fun _ y => squeeze_lt_beyond _ y, mix_id_squeeze_le t⟩,
    Or.inr ⟨fun x y => IncreasingMap.squeeze.strictMono (squeeze_lt_beyond x y), fun _ => le_rfl⟩⟩

theorem laterSpreadIn_order (t : I) :
    IsTailOrder (IncreasingMap.squeeze.comp
        (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id)) beyond
      (beyond.comp (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id))
      IncreasingMap.squeeze innerRadial innerRadial :=
  ⟨(dotSpread_order t).zero, beyond_pos, (dotSpread_order t).pos',
    Or.inl squeeze_lt_innerRadial, Or.inl squeeze_lt_innerRadial,
    Or.inr ⟨fun x y => (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id).strictMono
      (squeeze_lt_beyond x y), fun _ => le_rfl⟩⟩

theorem layerPushIn_order (t : I) :
    IsTailOrder IncreasingMap.squeeze ((negConj IncreasingMap.squeeze).comp beyond)
      ((negConj innerRadial).comp beyond)
      (IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze)
      (IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze)
      (IncreasingMap.mix t IncreasingMap.id innerRadial) :=
  ⟨squeeze_of_nonpos le_rfl, fun _ => beyond_pos _, fun _ => beyond_pos _,
    Or.inr ⟨fun x y => beyond.strictMono (negConj_lt squeeze_lt_innerRadial y x), fun _ => le_rfl⟩,
    Or.inr ⟨fun x _ => squeeze_lt_beyond x _, mix_id_squeeze_le t⟩,
    Or.inr ⟨fun x _ => squeeze_lt_beyond x _, mix_id_squeeze_le t⟩⟩

theorem layerSpreadIn_order (t : I) :
    IsTailOrder (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id)
      ((negConj IncreasingMap.squeeze).comp beyond) ((negConj innerRadial).comp beyond)
      IncreasingMap.squeeze IncreasingMap.squeeze innerRadial :=
  ⟨mix_squeeze_id_zero t, fun _ => beyond_pos _, fun _ => beyond_pos _,
    Or.inr ⟨fun x y => beyond.strictMono (negConj_lt squeeze_lt_innerRadial y x), fun _ => le_rfl⟩,
    Or.inl squeeze_lt_innerRadial, Or.inl squeeze_lt_innerRadial⟩

theorem joinedIn_order (t : I) :
    IsTailOrder IncreasingMap.squeeze
      ((IncreasingMap.mix t (negConj IncreasingMap.squeeze) IncreasingMap.exp).comp beyond)
      ((IncreasingMap.mix t (negConj innerRadial) negExp).comp beyond)
      IncreasingMap.id IncreasingMap.id IncreasingMap.id :=
  ⟨squeeze_of_nonpos le_rfl, fun _ => beyond_pos _, fun _ => beyond_pos _,
    Or.inr ⟨fun x y => beyond.strictMono (mix_lt_mix (negConj_lt squeeze_lt_innerRadial)
      (fun x y => (negExp_neg y).trans (IncreasingMap.exp_pos x)) t y x), fun _ => le_rfl⟩,
    Or.inr ⟨fun x _ => squeeze_lt_beyond x _, fun _ => le_rfl⟩,
    Or.inr ⟨fun x _ => squeeze_lt_beyond x _, fun _ => le_rfl⟩⟩

theorem assocIn_order (t : I) :
    IsTailOrder (IncreasingMap.mix t (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        IncreasingMap.squeeze)
      (IncreasingMap.mix t beyond (IncreasingMap.exp.comp beyond))
      (IncreasingMap.mix t (beyond.comp IncreasingMap.squeeze) (negExp.comp beyond))
      IncreasingMap.id IncreasingMap.id IncreasingMap.id :=
  ⟨(inStrips_order t).zero, (inStrips_order t).pos, (inStrips_order t).pos',
    Or.inr ⟨fun x y => (assocOrder_lt t x y).2, fun _ => le_rfl⟩,
    Or.inr ⟨fun x y => (assocOrder_lt t x 0).1.trans (assocOrder_lt t 0 y).2, fun _ => le_rfl⟩,
    Or.inr ⟨fun x y => (assocOrder_lt t x y).1, fun _ => le_rfl⟩⟩

theorem inSeparated_dotPush (t : I) :
    InSeparated (planeProd.{w + 1} IncreasingMap.squeeze IncreasingMap.id ≫
        planeRadial (IncreasingMap.mix t IncreasingMap.id innerRadial)
          (extendsToOrigin_id.mix extendsToOrigin_innerRadial t))
      (attachSector ≫
        radialPunctured (IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze)) :=
  inSeparated_attachSector.radial (isInward_range_planeProd (squeeze_of_nonpos le_rfl) rfl) _
    fun _ _ h => mix_id_lt t squeeze_lt_innerRadial h

theorem inSeparated_dotSpread (t : I) :
    InSeparated (planeProd.{w + 1} (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id)
        IncreasingMap.id ≫ planeRadial innerRadial extendsToOrigin_innerRadial)
      (attachSector ≫ radialPunctured IncreasingMap.squeeze) :=
  inSeparated_radial _ squeeze_lt_innerRadial _ _

/-- The second disc to be attached, before the first is. -/
theorem isImagePath_firstIn (hM₀ h₀ hM₁ h₁) :
    IsImagePath tailDiscs.{w}
      (point IncreasingMap.id beyond beyond IncreasingMap.squeeze
        (IncreasingMap.squeeze.comp innerRadial) (innerRadial.comp innerRadial) hM₀ h₀)
      (point IncreasingMap.squeeze beyond beyond IncreasingMap.squeeze innerRadial innerRadial
        hM₁ h₁)
      ((dotPath.prod (Path.refl (glueDiscIn attachSector))).map continuous_inTwice) := by
  have e : ∀ c c' : IncreasingMap,
      attachSector.{w + 1} ≫ radialPunctured c ≫ radialPunctured c' =
        eastStrip beyond (fun x => (beyond_pos x).ne') ≫ radialPunctured (c.comp c') :=
      fun c c' => by
    rw [← radialPunctured_comp, attachSector_eq]
  have hs := isImagePath_trans_of_continuous
      (g := fun F => inTwice.{w} (F, glueDiscIn attachSector))
      (P₁ := dotPushPath) (P₂ := dotSpreadPath)
      (P :=
        ((dotPath.prod (Path.refl (glueDiscIn attachSector.{w + 1}))).map continuous_inTwice).symm)
      (f := tailDiscs.{w}) (fun t => by simp [dotPath, Path.symm])
      (fun t => point _ _ _ _ _ _
        ((extendsToOrigin_id.mix extendsToOrigin_innerRadial t).comp extendsToOrigin_innerRadial)
        (firstPushIn_order t))
      (fun t => point _ _ _ _ _ _ (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
        (firstSpreadIn_order t))
      (eastMapsSet.continuous_point _ _ (continuous_const_map _) (continuous_const_map _)
        (continuous_const_map _) (continuous_const_map _) (continuous_mix_comp _ _ _)
        (continuous_mix_comp _ _ _) (exists_extension_id_inner_comp extendsToOrigin_innerRadial))
      (eastMapsSet.continuous_point _ _ (continuous_mix _ _) (continuous_const_map _)
        (continuous_const_map _) (continuous_const_map _) (continuous_const_map _)
        (continuous_const_map _)
        (exists_extension_const (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)))
      ?_ ?_ ?_
  · exact (isImagePath_of_symm hs).congr (point_congr _ _ _ _ (mix_one _ _) rfl rfl rfl rfl rfl)
      (point_congr _ _ _ _ rfl rfl rfl rfl (by rw [mix_zero, IncreasingMap.id_comp])
        (by rw [mix_zero, IncreasingMap.id_comp]))
  · intro t
    refine (congrArg (fun G => joinBefore MarkedPointSurface.plane (dotPushPath t) ≫ G)
      (pairMap_inHom attachSector _ _ _ inSeparated_glueIn)).trans
      (joinBefore_tail _ _ _ _ _ _ _ (inSeparated_dotPush t) _ ?_ ?_ (attachSector_strip _))
    · rw [Category.assoc, ← planeRadial_comp]
      rfl
    · rw [discThrough_planeRadial, Category.assoc]
      exact e _ _
  · intro t
    refine (congrArg (fun G => joinBefore MarkedPointSurface.plane (dotSpreadPath t) ≫ G)
      (pairMap_inHom attachSector _ _ _ inSeparated_glueIn)).trans
      (joinBefore_tail _ _ _ _ _ _ _ (inSeparated_dotSpread t) _ ?_ ?_ (attachSector_strip _))
    · rw [Category.assoc, ← planeRadial_comp]
      rfl
    · rw [discThrough_planeRadial, Category.assoc]
      exact e _ _
  · exact point_congr _ _ _ _ (mix_zero _ _).symm rfl rfl rfl (by rw [mix_one]) (by rw [mix_one])

/-- The second disc attached, the first being. -/
theorem isImagePath_laterIn (hM₀ h₀ hM₁ h₁) :
    IsImagePath tailDiscs.{w}
      (point IncreasingMap.squeeze beyond beyond IncreasingMap.squeeze innerRadial innerRadial
        hM₀ h₀)
      (point (IncreasingMap.squeeze.comp IncreasingMap.squeeze) beyond
        (beyond.comp IncreasingMap.squeeze) IncreasingMap.id IncreasingMap.id IncreasingMap.id
        hM₁ h₁)
      (((Path.refl dotHom).prod dotPath).map continuous_inTwice) := by
  have hs := isImagePath_trans_of_continuous
      (g := fun F => inTwice.{w} (dotHom, F)) (P₁ := dotPushPath) (P₂ := dotSpreadPath)
      (P := (((Path.refl dotHom.{w + 1}).prod dotPath).map continuous_inTwice).symm)
      (f := tailDiscs.{w}) (fun t => by simp [dotPath, Path.symm])
      (fun t => point _ _ _ _ _ _ (extendsToOrigin_id.mix extendsToOrigin_innerRadial t)
        (laterPushIn_order t))
      (fun t => point _ _ _ _ _ _ extendsToOrigin_innerRadial (laterSpreadIn_order t))
      (eastMapsSet.continuous_point _ _ (continuous_const_map _) (continuous_const_map _)
        (continuous_const_map _) (continuous_mix _ _) (continuous_mix _ _)
        (continuous_mix _ _) (exists_extension_mix extendsToOrigin_id extendsToOrigin_innerRadial))
      (eastMapsSet.continuous_point _ _ (continuous_comp_mix _ _ _) (continuous_const_map _)
        (continuous_comp_mix _ _ _) (continuous_const_map _) (continuous_const_map _)
        (continuous_const_map _) (exists_extension_const extendsToOrigin_innerRadial))
      ?_ ?_ ?_
  · refine (isImagePath_of_symm hs).congr (point_congr _ _ _ _ ?_ rfl ?_ rfl rfl rfl)
      (point_congr _ _ _ _ rfl rfl rfl (mix_zero _ _) (mix_zero _ _) (mix_zero _ _))
    · rw [mix_one, IncreasingMap.comp_id]
    · rw [mix_one, IncreasingMap.comp_id]
  · intro t
    refine joinBefore_tail _ _ _ _ _ _ _ inSeparated_attachSector (inSeparated_dotPush t) ?_ ?_
      (attachSector_strip _)
    · rw [← Category.assoc, planeProd_comp, IncreasingMap.comp_id]
      rfl
    · exact discThrough_strip _ (squeeze_of_nonpos le_rfl) _ _ _ _
  · intro t
    refine joinBefore_tail _ _ _ _ _ _ _ inSeparated_attachSector (inSeparated_dotSpread t) ?_ ?_
      (attachSector_strip _)
    · rw [← Category.assoc, planeProd_comp, IncreasingMap.comp_id]
      rfl
    · exact discThrough_strip _ (mix_squeeze_id_zero t) _ _ _ _
  · exact point_congr _ _ _ _ (by rw [mix_zero]) rfl (by rw [mix_zero]) (mix_one _ _) (mix_one _ _)
      (mix_one _ _)

/-- The layers attached. -/
theorem isImagePath_layerDot (hM₀ h₀ hM₁ h₁) :
    IsImagePath tailDiscs.{w}
      (point IncreasingMap.id ((negConj IncreasingMap.squeeze).comp beyond)
        ((negConj innerRadial).comp beyond) IncreasingMap.squeeze IncreasingMap.squeeze innerRadial
        hM₀ h₀)
      (point IncreasingMap.squeeze ((negConj IncreasingMap.squeeze).comp beyond)
        ((negConj innerRadial).comp beyond) IncreasingMap.id IncreasingMap.id IncreasingMap.id
        hM₁ h₁)
      (dotPath.map continuous_inLayers) := by
  have hs := isImagePath_trans_of_continuous (g := inLayers.{w})
      (P₁ := dotPushPath) (P₂ := dotSpreadPath) (P := (dotPath.map continuous_inLayers.{w}).symm)
      (f := tailDiscs.{w}) (fun t => by simp [dotPath, Path.symm])
      (fun t => point _ _ _ _ _ _ (extendsToOrigin_id.mix extendsToOrigin_innerRadial t)
        (layerPushIn_order t))
      (fun t => point _ _ _ _ _ _ extendsToOrigin_innerRadial (layerSpreadIn_order t))
      (eastMapsSet.continuous_point _ _ (continuous_const_map _) (continuous_const_map _)
        (continuous_const_map _) (continuous_mix _ _) (continuous_mix _ _) (continuous_mix _ _)
        (exists_extension_mix extendsToOrigin_id extendsToOrigin_innerRadial))
      (eastMapsSet.continuous_point _ _ (continuous_mix _ _) (continuous_const_map _)
        (continuous_const_map _) (continuous_const_map _) (continuous_const_map _)
        (continuous_const_map _) (exists_extension_const extendsToOrigin_innerRadial))
      ?_ ?_ ?_
  · exact (isImagePath_of_symm hs).congr (point_congr _ _ _ _ (mix_one _ _) rfl rfl rfl rfl rfl)
      (point_congr _ _ _ _ rfl rfl rfl (mix_zero _ _) (mix_zero _ _) (mix_zero _ _))
  · intro t
    exact joinAfter_tail _ (slitLayer innerRadial) (slitLayer IncreasingMap.squeeze) _ _ _ _ _
      (inSeparated_dotPush t) rfl
      (planeProd_attachSector _ _) (planeProd_attachSector _ _)
  · intro t
    exact joinAfter_tail _ (slitLayer innerRadial) (slitLayer IncreasingMap.squeeze) _ _ _ _ _
      (inSeparated_dotSpread t) rfl
      (planeProd_attachSector _ _) (planeProd_attachSector _ _)
  · exact point_congr _ _ _ _ (mix_zero _ _).symm rfl rfl (mix_one _ _) (mix_one _ _) (mix_one _ _)

/-- The attached layers joined to the product. -/
theorem isImagePath_joinedIn (hM₀ h₀ hM₁ h₁) :
    IsImagePath tailDiscs.{w}
      (point IncreasingMap.squeeze ((negConj IncreasingMap.squeeze).comp beyond)
        ((negConj innerRadial).comp beyond) IncreasingMap.id IncreasingMap.id IncreasingMap.id
        hM₀ h₀)
      (point IncreasingMap.squeeze (IncreasingMap.exp.comp beyond) (negExp.comp beyond)
        IncreasingMap.id IncreasingMap.id IncreasingMap.id hM₁ h₁)
      inRoutes.mulPath := by
  refine (isImagePath_tail (fun _ => extendsToOrigin_id) joinedIn_order (continuous_const_map _)
    (continuous_mix_comp _ _ _) (continuous_mix_comp _ _ _) (continuous_const_map _)
    (continuous_const_map _) (continuous_const_map _) (exists_extension_const extendsToOrigin_id)
    fun t => ?_).congr (point_congr _ _ _ _ rfl (by rw [mix_zero]) (by rw [mix_zero]) rfl rfl rfl)
      (point_congr _ _ _ _ rfl (by rw [mix_one]) (by rw [mix_one]) rfl rfl rfl)
  exact (congrArg (fun F => joinAfter markedPlane (innerFirstPath t) ≫ F) dotHom_radial).trans
    (joinAfter_tail _ _ _ _ (fun _ hq => absurd hq (Finset.notMem_empty _)) _ _ _ _ rfl
      (planeProd_attachSector _ _) (planeProd_attachSector _ _))

/-- The product attached, then taken apart. -/
theorem isImagePath_assocIn (hM₀ h₀ hM₁ h₁) :
    IsImagePath tailDiscs.{w}
      (point IncreasingMap.squeeze (IncreasingMap.exp.comp beyond) (negExp.comp beyond)
        IncreasingMap.id IncreasingMap.id IncreasingMap.id hM₀ h₀)
      (point (IncreasingMap.squeeze.comp IncreasingMap.squeeze) beyond
        (beyond.comp IncreasingMap.squeeze) IncreasingMap.id IncreasingMap.id IncreasingMap.id
        hM₁ h₁)
      inRoutes.assoc.symm := by
  refine isImagePath_symm ((isImagePath_tail (fun _ => extendsToOrigin_id) assocIn_order
    (continuous_mix _ _) (continuous_mix _ _) (continuous_mix _ _) (continuous_const_map _)
    (continuous_const_map _) (continuous_const_map _) (exists_extension_const extendsToOrigin_id)
    fun t => ?_).congr
      (point_congr _ _ _ _ (mix_zero _ _) (mix_zero _ _) (mix_zero _ _) rfl rfl rfl)
      (point_congr _ _ _ _ (mix_one _ _) (mix_one _ _) (mix_one _ _) rfl rfl rfl))
  have hb := (assocIn_order t)
  refine markedTwoDiscs_congr ?_ ?_ ?_ _
    (inSeparated_stripEnd (fun x => (hb.pos' x).ne') fun x y => (assocOrder_lt t x y).1.ne)
    (inSeparated_stripEnd (fun x => (hb.pos x).ne') fun x y =>
      ((assocOrder_lt t x 0).1.trans (assocOrder_lt t 0 y).2).ne) ?_ _ _ _ _
  · exact ((congrArg (_ ≫ ·) planeRadial_id).trans (Category.comp_id _)).symm
  · exact ((congrArg (_ ≫ ·) radialPunctured_id).trans (Category.comp_id _)).symm
  · exact ((congrArg (_ ≫ ·) radialPunctured_id).trans (Category.comp_id _)).symm
  · have h := discsApart_radial_of_rayBelow.{w} (rayBelow_eastStrip hb.pos hb.pos'
      fun x y => (assocOrder_lt t x y).2) (a := IncreasingMap.id) (b := IncreasingMap.id)
      fun _ => le_rfl
    simp only [radialPunctured_id, Category.comp_id] at h
    exact fun x y e => h y x e.symm

/-! ### The homotopy -/

theorem slitTriple_layersIn {b a₁ a₂ : IncreasingMap} (hb : ExtendsToOrigin b) (h₁ h₂)
    (hg : IsRayMonotone (slitHom.{w + 1} 0))
    (h : IsRadialOrder IncreasingMap.id IncreasingMap.id IncreasingMap.id a₂ a₁ b) :
    slitTriple markedPlane ≫ layersIn b a₁ a₂ hb h₁ h₂ =
      slitDiscs (slitHom 0) hg (radialToSlit (point IncreasingMap.id IncreasingMap.id
        IncreasingMap.id a₂ a₁ b hb h)) := by
  have e : ∀ r : IncreasingMap, slitHom.{w + 1} 0 ≫ radialPunctured r ≫ puncturedIncl =
      ((planeProd IncreasingMap.id IncreasingMap.id ≫ slitHom 0) ≫ radialPunctured r) ≫
        puncturedIncl := fun r => by
    rw [planeProd_id, Category.id_comp, Category.assoc]
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact tripleInr_congr ((Category.id_comp _).trans
      ((congrArg (· ≫ _) planeProd_id).trans (Category.id_comp _)).symm)
  · exact tripleInr_congr (e a₁)
  · exact tripleInr_congr (e a₂)

/-- The turn of the layers is a change of radial maps. -/
theorem exists_turn_radial :
    ∃ p : Path (collapseSlit layerConfig) (collapseSlit turnConfig), ∀ t,
      inRoutes.turn.{w} t = slitDiscs (slitHom 0) (isRayMonotone_sector _)
        (radialToSlit (p t)) := by
  have o : ∀ t : I, IsRadialOrder IncreasingMap.id IncreasingMap.id IncreasingMap.id
      (IncreasingMap.mix t IncreasingMap.squeeze (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
      (IncreasingMap.mix t (IncreasingMap.squeeze.comp innerRadial)
        (innerRadial.comp IncreasingMap.squeeze))
      (IncreasingMap.mix t (innerRadial.comp innerRadial) innerRadial) := fun t =>
    ⟨rfl, fun _ => rfl, fun _ => rfl,
      mix_lt_mix squeeze_lt_squeeze_comp_inner squeeze_comp_lt_inner_comp t,
      mix_lt_mix squeeze_comp_inner_lt_inner_comp inner_comp_squeeze_lt_innerRadial t⟩
  let q : I → slitRadialMaps := fun t => point _ _ _ _ _ _
    ((extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial).mix
      extendsToOrigin_innerRadial t) (o t)
  have hq : Continuous q := eastMapsSet.continuous_point _ _ (continuous_const_map _)
    (continuous_const_map _) (continuous_const_map _) (continuous_mix _ _) (continuous_mix _ _)
    (continuous_mix _ _) (exists_extension_mix
      (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial) extendsToOrigin_innerRadial)
  have e₁ : q 1 = collapseSlit layerConfig := point_congr _ _ _ _ rfl rfl rfl
    ((mix_one _ _).trans
      (congrArg (fun s : IncreasingMap => s.comp IncreasingMap.squeeze) (negConj_negConj _)).symm)
    ((mix_one _ _).trans
      (congrArg (fun s : IncreasingMap => s.comp IncreasingMap.squeeze) (negConj_negConj _)).symm)
    (mix_one _ _)
  have e₀ : q 0 = collapseSlit turnConfig := point_congr _ _ _ _ rfl rfl rfl
    ((mix_zero _ _).trans
      (IncreasingMap.ext fun x => congrArg IncreasingMap.squeeze (neg_neg x).symm))
    ((mix_zero _ _).trans (IncreasingMap.ext fun x =>
      congrArg (IncreasingMap.squeeze.comp innerRadial) (neg_neg x).symm))
    (mix_zero _ _)
  refine ⟨((⟨⟨q, hq⟩, rfl, rfl⟩ : Path (q 0) (q 1)).symm).cast e₁.symm e₀.symm, fun t => ?_⟩
  exact slitTriple_layersIn _ (o (σ t)).inner (o (σ t)).outer (isRayMonotone_sector _) (o (σ t))

/-- The slit glued, carried to the end of the plane. -/
abbrev eastGlue : Path (besideArrow markedPlane (slitHom.{w + 1} 0) ≫ glueIn)
    (glueDiscIn attachSector.{w + 1}) :=
  slitEast.map (continuous_besideGlue markedPlane glueIn)

/-- At the end of the plane one disc is attached, then the other. -/
abbrev dotTwice : Path (inTwice.{w} (glueDiscIn attachSector, glueDiscIn attachSector))
    (inTwice (dotHom, dotHom)) :=
  ((dotPath.prod (Path.refl (glueDiscIn attachSector))).map continuous_inTwice).trans
    (((Path.refl dotHom).prod dotPath).map continuous_inTwice)

/-- Attached one after the other, both discs may first be carried to the end of the plane. -/
theorem laterPath_trans_firstPath :
    (inRoutes.{w}.laterPath.trans inRoutes.firstPath).Homotopic
      (((eastGlue.prod eastGlue).map continuous_inTwice).trans dotTwice) := by
  obtain ⟨h₁, h₂⟩ := homotopic_prod_interchange inSlitPath.{w} inSlitPath.{w}
  obtain ⟨-, h₃⟩ := homotopic_prod_interchange dotPath.{w + 1} dotPath.{w + 1}
  have e : inSlitPath.{w}.prod inSlitPath = (eastGlue.prod eastGlue).trans (dotPath.prod dotPath) :=
    (Path.trans_prod_eq_prod_trans eastGlue dotPath eastGlue dotPath).symm
  have h := ((h₁.symm.trans h₂).trans (e ▸ (Path.Homotopic.refl _).hcomp h₃.symm)).map
    ⟨_, continuous_inTwice⟩
  simp only [Path.map_trans] at h
  exact h

theorem continuous_slitDiscs_right (g : Surface.plane.{w + 1} false ⟶ puncturedPlane)
    (hg : IsRayMonotone g) : Continuous fun p : eastMapsSet IsSlitOrder => slitDiscs g hg p := by
  have h := continuous_slitDiscs (g := fun _ : Unit => g) continuous_const fun _ => hg
  have h' := h.comp (Continuous.prodMk_right ())
  exact h'

/-- In the slit the turn is any change of maps between the two configurations. -/
theorem turn_homotopic (path : Path layerConfig turnConfig)
    {P : Path (joinAfter markedPlane innerFirstPlanes.{w + 1} ≫
        besideArrow markedPlane (slitHom.{w + 1} 0) ≫ glueIn)
      (inTwice (besideArrow markedPlane (slitHom.{w + 1} 0) ≫ glueIn,
        besideArrow markedPlane (slitHom.{w + 1} 0) ≫ glueIn))}
    (hP : ∀ t, P t = slitDiscs (slitHom 0) (isRayMonotone_sector _) (path t)) :
    inRoutes.{w}.turn.Homotopic P := by
  obtain ⟨q, hq⟩ := exists_turn_radial.{w}
  exact homotopic_image_of_convex convex_slitRadialMaps
    ((continuous_slitDiscs_right (slitHom.{w + 1} 0) (isRayMonotone_sector _)).comp
      continuous_radialToSlit)
    q (path.map continuous_collapseSlit) hq
    fun t => (hP t).trans (slitDiscs_collapse _ (path t)).symm

/-- The turn, then carrying both, is carrying the layers, then a change of maps at the end. -/
theorem exists_turn_square :
    ∃ P : Path (inLayers.{w} (glueDiscIn attachSector))
        (inTwice (glueDiscIn attachSector, glueDiscIn attachSector)),
      IsImagePath tailDiscs (toTail layerConfig) (toTail turnConfig) P ∧
      (inRoutes.{w}.turn.trans ((eastGlue.prod eastGlue).map continuous_inTwice)).Homotopic
        ((eastGlue.map continuous_inLayers).trans P) := by
  let Φ : I → eastMapsSet IsSlitOrder → _ := fun t p =>
    slitDiscs (slitEast.{w + 1} t) (isRayMonotone_slitEast t) p
  have hΦ : Continuous fun q : I × eastMapsSet IsSlitOrder => Φ q.1 q.2 :=
    continuous_slitDiscs (map_continuous slitEast) isRayMonotone_slitEast
  let centre : eastMapsSet IsSlitOrder := point IncreasingMap.id IncreasingMap.exp negExp
    (IncreasingMap.squeeze.comp innerRadial)
    (IncreasingMap.squeeze.comp (innerRadial.comp innerRadial))
    (innerRadial.comp (innerRadial.comp innerRadial))
    (extendsToOrigin_innerRadial.comp
      (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial))
    ⟨rfl, Or.inl fun x y => (three_layers_east x y).2.1,
      fun x y => (three_layers_east 0 y).2.1.trans (three_layers_east x 0).2.2.1,
      fun x y => (three_layers_east x y).2.2.1⟩
  have hconn : IsPathConnected (eastMapsSet IsSlitOrder) :=
    (starConvex_slitOrder centre.2 (fun x y => (three_layers_east x y).2.1)
      negExp_lt_exp).isPathConnected centre.2
  have := isPathConnected_iff_pathConnectedSpace.1 hconn
  let path := PathConnectedSpace.somePath layerConfig turnConfig
  let unit : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  have hcongr : ∀ {g g' : Surface.plane.{w + 1} false ⟶ puncturedPlane} (_ : g = g') (h h') p,
      slitDiscs g h p = slitDiscs g' h' p := by
    rintro _ _ rfl _ _ _
    rfl
  have hS : ∀ p, Φ 0 p = slitDiscs (slitHom 0) (isRayMonotone_sector _) p :=
    hcongr slitEast.source _ _
  have hE : ∀ p, Φ 1 p = tailDiscs (toTail p) := fun p =>
    (hcongr slitEast.target _ (slitEast.target ▸ isRayMonotone_slitEast 1) p).trans
      (slitDiscs_attachSector _ p)
  have hG : ∀ t, inLayers (eastGlue t) = Φ t layerConfig :=
    fun t => layer_glue _ (isRayMonotone_slitEast t)
  have hF : ∀ t, inTwice (eastGlue t, eastGlue t) = Φ t turnConfig :=
    fun t => turn_glue _ (isRayMonotone_slitEast t)
  have s₀ : joinAfter markedPlane innerFirstPlanes ≫
      besideArrow markedPlane (slitHom.{w + 1} 0) ≫ glueIn = Φ 0 layerConfig :=
    (congrArg inLayers eastGlue.source).symm.trans (hG 0)
  have s₁ : inTwice (besideArrow markedPlane (slitHom.{w + 1} 0) ≫ glueIn,
      besideArrow markedPlane (slitHom.{w + 1} 0) ≫ glueIn) = Φ 0 turnConfig :=
    (congrArg (fun f => inTwice (f, f)) eastGlue.source).symm.trans (hF 0)
  have t₀ : inLayers (glueDiscIn attachSector.{w + 1}) = Φ 1 layerConfig :=
    (congrArg inLayers eastGlue.target).symm.trans (hG 1)
  have t₁ : inTwice (glueDiscIn attachSector.{w + 1}, glueDiscIn attachSector) = Φ 1 turnConfig :=
    (congrArg (fun f => inTwice (f, f)) eastGlue.target).symm.trans (hF 1)
  let P₀ := (path.map (continuous_slitDiscs_right _ (isRayMonotone_slitEast 0))).cast s₀ s₁
  let P₁ := (path.map (continuous_slitDiscs_right _ (isRayMonotone_slitEast 1))).cast t₀ t₁
  refine ⟨P₁, ⟨path.map continuous_toTail, fun t => hE _⟩, ?_⟩
  have hturn : inRoutes.{w}.turn.Homotopic P₀ := turn_homotopic path fun t => hS _
  exact (hturn.hcomp (Path.Homotopic.refl _)).trans
    (homotopic_image_interchange hΦ (γ := unit) (Path.Homotopic.refl _) path hG (fun _ => rfl)
      (fun _ => rfl) hF).symm

/-- At the end of the plane a change of maps, then attaching both, joins the attached layers to
the product attached in turn. -/
theorem tail_homotopic {P : Path (inLayers.{w} (glueDiscIn attachSector))
      (inTwice (glueDiscIn attachSector, glueDiscIn attachSector))}
    (hP : IsImagePath tailDiscs (toTail layerConfig) (toTail turnConfig) P) :
    (P.trans dotTwice).Homotopic
      (((dotPath.map continuous_inLayers).trans inRoutes.mulPath).trans inRoutes.assoc.symm) := by
  have ec₀ : toTail layerConfig = point IncreasingMap.id
      ((negConj IncreasingMap.squeeze).comp beyond)
      ((negConj innerRadial).comp beyond) IncreasingMap.squeeze IncreasingMap.squeeze innerRadial
      extendsToOrigin_innerRadial (by simpa [mix_one] using layerSpreadIn_order 1) :=
    point_congr _ _ _ _ rfl rfl rfl rfl rfl rfl
  have ec₁ : toTail turnConfig = point IncreasingMap.id beyond beyond IncreasingMap.squeeze
      (IncreasingMap.squeeze.comp innerRadial) (innerRadial.comp innerRadial)
      (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
      (by simpa [mix_one] using firstSpreadIn_order 1) :=
    point_congr _ _ _ _ rfl (IncreasingMap.id_comp _) (IncreasingMap.id_comp _) rfl rfl rfl
  have hA₂ : IsImagePath tailDiscs.{w} _ _ dotTwice :=
    (isImagePath_firstIn (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
      (by simpa [mix_one] using firstSpreadIn_order 1)
      extendsToOrigin_innerRadial
      (by simpa [mix_zero, IncreasingMap.id_comp] using firstPushIn_order 0)).trans
      (isImagePath_laterIn extendsToOrigin_innerRadial _ extendsToOrigin_id
        (by simpa [mix_zero] using laterPushIn_order 0)) rfl
  obtain ⟨p, hp⟩ := (hP.congr ec₀ ec₁).trans hA₂ rfl
  obtain ⟨p', hp'⟩ := ((isImagePath_layerDot.{w} extendsToOrigin_innerRadial
      (by simpa [mix_one] using layerSpreadIn_order 1)
      extendsToOrigin_id (by simpa [mix_zero] using layerPushIn_order 0)).trans
    (isImagePath_joinedIn extendsToOrigin_id _ extendsToOrigin_id
      (by simpa [mix_one] using joinedIn_order 1)) rfl).trans
    (isImagePath_assocIn extendsToOrigin_id _ extendsToOrigin_id
      (by simpa [mix_zero] using assocIn_order 0)) rfl
  exact homotopic_image_of_starConvex
    (starConvex_tailOrder (point (O := IsTailOrder) IncreasingMap.squeeze
        (IncreasingMap.exp.comp beyond) (negExp.comp beyond)
        (IncreasingMap.squeeze.comp innerRadial)
        (IncreasingMap.squeeze.comp (innerRadial.comp innerRadial))
        (innerRadial.comp (innerRadial.comp innerRadial))
        (extendsToOrigin_innerRadial.comp
          (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial))
        ⟨eastCentre_order.zero, eastCentre_order.pos, eastCentre_order.pos',
          eastCentre_order.discs, eastCentre_order.disc, eastCentre_order.disc'⟩).2
      (fun x y => (three_layers_east x y).2.1) (fun x y => (three_layers_east x y).2.2.1)
      halves_lt (fun x _ => squeeze_lt_beyond x _))
    continuous_tailDiscs p p' hp hp'

/-- **The two ways at the marked point are homotopic.** -/
theorem inTurn_homotopic : inRoutes.{w}.turnRoute.Homotopic inRoutes.productRoute := by
  obtain ⟨P, hP, hsquare⟩ := exists_turn_square.{w}
  have hmap : inRoutes.{w}.layerPath = (eastGlue.trans dotPath).map continuous_inLayers := rfl
  refine ((Path.Homotopic.trans_assoc _ _ _).trans
    (((Path.Homotopic.refl _).hcomp laterPath_trans_firstPath).trans
      (Path.Homotopic.trans_assoc _ _ _).symm)).trans
    ((hsquare.hcomp (Path.Homotopic.refl _)).trans ((Path.Homotopic.trans_assoc _ _ _).trans
      (((Path.Homotopic.refl _).hcomp (tail_homotopic hP)).trans ?_)))
  rw [SlitRoutes.productRoute, hmap, Path.map_trans]
  exact (Path.Homotopic.trans_assoc _ _ _).symm.trans
    (((Path.Homotopic.trans_assoc _ _ _).symm).hcomp (Path.Homotopic.refl _))

end FactorizationHomology.Bridge

end
