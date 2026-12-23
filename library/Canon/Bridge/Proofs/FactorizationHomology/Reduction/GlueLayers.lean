/-
Three radial layers: gluing in turn, and gluing on either side of a puncture.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GlueMaps

/-!
# Three layers

Gluing two punctured planes in turn to the pushed punctured surface, or to the shrunk marked plane,
is gluing to it their two layers: both are triples of radial layers in one order, so they are
joined straight. In the same way a punctured plane glued to the punctured surface and then put with
the marked plane in the marked surface is joined to the one glued to the marked plane first.

* `FactorizationHomology.Bridge.layersOut`, `layersIn`, `layersMu`: three layers, with
  `layersOutPath`, `layersInPath`, `layersMuPath`, the straight isotopies between them.
* `glueOut_glueOut`, `glueR_glueOut`, `glueIn_glueIn`, `glueR_glueIn`, `glueOut_glueMu`,
  `glueIn_glueMu`: the composites.
* `assocOutPath`, `assocInPath`, `interchangePath`: the isotopies between them.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap

/-- Mixing keeps the values of two pairs of maps in their order. -/
theorem mix_lt_mix {a a' b b' : IncreasingMap} (h : ∀ x y, b y < a x) (h' : ∀ x y, b' y < a' x)
    (t : I) (x y : ℝ) : IncreasingMap.mix t b b' y < IncreasingMap.mix t a a' x := by
  simp only [IncreasingMap.mix_apply]
  rcases t.2.1.eq_or_lt with e | e
  · rw [← e]
    simpa using h x y
  · nlinarith [h x y, h' x y, t.2.2]

theorem tripleInr_congr {A B C D : MarkedPointSurface.{u}} {i : Fin 3}
    {f g : (markedTriple A B C).fam.2 i ⟶ D} (h : f.1 = g.1) :
    (Sum.inr ⟨(0 : Fin 1), f⟩ : Fam.Component (markedTriple A B C).fam (markedOne D).fam i) =
      Sum.inr ⟨(0 : Fin 1), g⟩ :=
  congrArg (fun f => (Sum.inr ⟨(0 : Fin 1), f⟩ :
    Fam.Component (markedTriple A B C).fam (markedOne D).fam i)) (Subtype.ext h)

theorem disjoint_discs_radial {a b : IncreasingMap} (h : ∀ x y, b y < a x) {M : MarkedPointSurface.{u}}
    (f : unmarked puncturedPlane ⟶ M) :
    Disjoint (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (radialPunctured b) ≫ f)))
      (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (radialPunctured a) ≫ f))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact radialPunctured_ne h x y (injective_markedForget_map f
    ((MarkedPointSurface.forget.map_comp_apply _ f y).symm.trans
      (hy.trans (MarkedPointSurface.forget.map_comp_apply _ f x))).symm)

/-! ### At a puncture -/

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- A radial embedding of the punctured plane, in the punctured surface. -/
def ringOut (a : IncreasingMap) : unmarked puncturedPlane.{u} ⟶ unmarked S' :=
  unmarkedFunctor.map (radialPunctured a ≫ punctureChart hr)

theorem disjoint_ringOut {a b : IncreasingMap} (h : ∀ x y, b y < a x) :
    Disjoint (range (MarkedPointSurface.forget.map (ringOut hr b)))
      (range (MarkedPointSurface.forget.map (ringOut hr a))) := by
  rw [ringOut, ringOut, unmarkedFunctor.map_comp, unmarkedFunctor.map_comp]
  exact disjoint_discs_radial h _

theorem disjoint_radialPush_ringOut {a β : IncreasingMap} (hβ : β.FixesNonpos)
    (h : ∀ x y, β y < a x) :
    Disjoint (range (MarkedPointSurface.forget.map
        (unmarkedFunctor.map (radialPush hr (RadialDepth.ofRadial β hβ)))))
      (range (MarkedPointSurface.forget.map (ringOut hr a))) := by
  refine disjoint_radialPush_chart hr ?_
  have h' := outSeparated_radial hβ h (𝟙 puncturedPlane.{u})
  rwa [Category.id_comp] at h'

/-- The punctured surface and two punctured planes, in layers towards the puncture. -/
def layersOut (β a₁ a₂ : IncreasingMap) (hβ : β.FixesNonpos) (h₁ : ∀ x y, β y < a₁ x)
    (h₂ : ∀ x y, a₁ y < a₂ x) :
    markedTriple (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane) ⟶
      markedOne (unmarked S') :=
  tripleTo (unmarkedFunctor.map (radialPush hr (RadialDepth.ofRadial β hβ))) (ringOut hr a₁)
    (ringOut hr a₂) (disjoint_radialPush_ringOut hr hβ h₁)
    (disjoint_radialPush_ringOut hr hβ fun x y => (h₁ 0 y).trans (h₂ x 0))
    (disjoint_ringOut hr h₂) fun _ hq => absurd hq (Finset.notMem_empty _)

theorem layersOut_congr {β β' a₁ a₁' a₂ a₂' : IncreasingMap} (e : β = β') (e₁ : a₁ = a₁')
    (e₂ : a₂ = a₂') (hβ h₁ h₂ hβ' h₁' h₂') :
    layersOut hr β a₁ a₂ hβ h₁ h₂ = layersOut hr β' a₁' a₂' hβ' h₁' h₂' := by
  subst e e₁ e₂
  rfl

/-- The straight isotopy between two triples of layers at a puncture. -/
def layersOutPath {β β' a₁ a₁' a₂ a₂' : IncreasingMap} (hβ : β.FixesNonpos)
    (h₁ : ∀ x y, β y < a₁ x) (h₂ : ∀ x y, a₁ y < a₂ x) (hβ' : β'.FixesNonpos)
    (h₁' : ∀ x y, β' y < a₁' x) (h₂' : ∀ x y, a₁' y < a₂' x) :
    Path (layersOut hr β a₁ a₂ hβ h₁ h₂) (layersOut hr β' a₁' a₂' hβ' h₁' h₂') where
  toFun t := layersOut hr (IncreasingMap.mix t β β') (IncreasingMap.mix t a₁ a₁')
    (IncreasingMap.mix t a₂ a₂') (hβ.mix hβ' t) (mix_lt_mix h₁ h₁' t) (mix_lt_mix h₂ h₂' t)
  continuous_toFun := by
    refine continuous_tripleTo _ _ _ ((continuous_unmarkedFunctor_map _ _).comp ?_)
      ((continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ (continuous_mix _ _)).prodMk continuous_const)))
      ((continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ (continuous_mix _ _)).prodMk continuous_const))) _ _ _ _
    refine continuous_radialPush hr _ ((RadialDepth.continuousOn_mix
      (RadialDepth.ofRadial β hβ) (RadialDepth.ofRadial β' hβ')).congr fun q _ => ?_)
    simp [RadialDepth.ofRadial]
  source' := layersOut_congr hr (mix_zero _ _) (mix_zero _ _) (mix_zero _ _) _ _ _ _ _ _
  target' := layersOut_congr hr (mix_one _ _) (mix_one _ _) (mix_one _ _) _ _ _ _ _ _

/-- The punctured plane glued to the pushed surface, next to a second one. -/
abbrev glueOutBeside :
    markedTriple (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) ⟶
      markedPair (unmarked S') (unmarked puncturedPlane) :=
  joinFirst (unmarkedFunctor.map
      (radialPush hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)))
    (ringOut hr innerRadial) (𝟙 _)
    (disjoint_radialPush_ringOut hr fixesNonpos_squeeze squeeze_lt_innerRadial)
    (fun _ hq => absurd hq (Finset.notMem_empty _)) (hits_id _)

/-- The two layers of the punctured plane, next to the punctured surface. -/
abbrev glueRBeside (S' : Surface.{u} false) :
    markedTriple (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) ⟶
      markedPair (unmarked S') (unmarked puncturedPlane) :=
  joinLast (𝟙 _) (unmarkedFunctor.map (radialPunctured IncreasingMap.squeeze))
    (unmarkedFunctor.map (radialPunctured innerRadial))
    (Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ =>
      radialPunctured_ne squeeze_lt_innerRadial x y (hx.trans hy.symm))
    (hits_id _) fun _ hq => absurd hq (Finset.notMem_empty _)

theorem squeeze_comp_lt_inner_comp (x y : ℝ) :
    IncreasingMap.squeeze.comp IncreasingMap.squeeze y <
      innerRadial.comp IncreasingMap.squeeze x :=
  IncreasingMap.squeeze.strictMono (squeeze_lt_innerRadial x y)

theorem squeeze_comp_inner_lt_inner_comp (x y : ℝ) :
    IncreasingMap.squeeze.comp innerRadial y < innerRadial.comp innerRadial x :=
  innerRadial.strictMono (squeeze_lt_innerRadial x y)

theorem inner_comp_squeeze_lt_innerRadial (x y : ℝ) :
    innerRadial.comp IncreasingMap.squeeze y < innerRadial x :=
  squeeze_lt_innerRadial x _

theorem squeeze_lt_squeeze_comp_inner (x y : ℝ) :
    IncreasingMap.squeeze y < IncreasingMap.squeeze.comp innerRadial x :=
  squeeze_lt_innerRadial _ y

theorem squeeze_comp_squeeze_lt_innerRadial (x y : ℝ) :
    IncreasingMap.squeeze.comp IncreasingMap.squeeze y < innerRadial x :=
  squeeze_lt_innerRadial x _

theorem squeeze_lt_inner_comp (x y : ℝ) :
    IncreasingMap.squeeze y < innerRadial.comp innerRadial x :=
  squeeze_lt_innerRadial _ y

/-- Gluing in turn at a puncture is three layers. -/
theorem glueOut_glueOut :
    glueOutBeside hr ≫ glueOut hr =
      layersOut hr (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (innerRadial.comp IncreasingMap.squeeze) innerRadial
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze) squeeze_comp_lt_inner_comp
        inner_comp_squeeze_lt_innerRadial := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  have e₀ : radialPush hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) ≫
      radialPush hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) =
      radialPush hr (RadialDepth.ofRadial (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze)) :=
    (radialPush_postcomp hr _ _ fixesNonpos_squeeze).symm.trans
      (congrArg (radialPush hr) (RadialDepth.ext rfl))
  have e₁ : (radialPunctured innerRadial ≫ punctureChart hr) ≫
      radialPush hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) =
      radialPunctured (innerRadial.comp IncreasingMap.squeeze) ≫ punctureChart hr := by
    rw [Category.assoc, punctureChart_radialPush_ofRadial, ← Category.assoc, radialPunctured_comp]
  fin_cases i
  · exact tripleInr_congr ( e₀)
  · exact tripleInr_congr ( e₁)
  · exact tripleInr_congr ( (Category.id_comp _))

/-- Gluing two layers at a puncture is three layers. -/
theorem glueR_glueOut :
    glueRBeside S' ≫ glueOut hr =
      layersOut hr IncreasingMap.squeeze (IncreasingMap.squeeze.comp innerRadial)
        (innerRadial.comp innerRadial) fixesNonpos_squeeze squeeze_lt_squeeze_comp_inner
        squeeze_comp_inner_lt_inner_comp := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  have e : ∀ a : IncreasingMap, radialPunctured a ≫ radialPunctured innerRadial ≫ punctureChart hr =
      radialPunctured (a.comp innerRadial) ≫ punctureChart hr := fun a => by
    rw [radialPunctured_comp, Category.assoc]
  fin_cases i
  · exact tripleInr_congr ( (Category.id_comp _))
  · exact tripleInr_congr ( (e _))
  · exact tripleInr_congr ( (e _))

/-- Gluing in turn at a puncture is gluing two layers. -/
def assocOutPath : Path (glueOutBeside hr ≫ glueOut hr) (glueRBeside S' ≫ glueOut hr) :=
  (layersOutPath hr (fixesNonpos_squeeze.comp fixesNonpos_squeeze) squeeze_comp_lt_inner_comp
    inner_comp_squeeze_lt_innerRadial fixesNonpos_squeeze squeeze_lt_squeeze_comp_inner
    squeeze_comp_inner_lt_inner_comp).cast (glueOut_glueOut hr) (glueR_glueOut hr)

/-! ### At a marked point -/

/-- A radial embedding of the punctured plane, in the marked plane. -/
abbrev ringIn (a : IncreasingMap) : unmarked puncturedPlane.{u} ⟶ markedPlane :=
  discIn (radialPunctured a)

theorem disjoint_markedEnd_ringIn {a b : IncreasingMap} (hb : ExtendsToOrigin b)
    (h : ∀ x y, a y < b x) :
    Disjoint (range (MarkedPointSurface.forget.map
        (markedEnd (planeRadial.{u} b hb) (toContinuousMap_planeRadial_zero hb))))
      (range (MarkedPointSurface.forget.map (ringIn a))) := by
  refine disjoint_markedEnd_discIn _ ?_
  have h' := inSeparated_radial hb h (𝟙 (Surface.plane.{u} false)) (𝟙 puncturedPlane.{u})
  rwa [Category.id_comp, Category.id_comp] at h'

theorem disjoint_ringIn {a b : IncreasingMap} (h : ∀ x y, b y < a x) :
    Disjoint (range (MarkedPointSurface.forget.map (ringIn.{u} b)))
      (range (MarkedPointSurface.forget.map (ringIn a))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact radialPunctured_ne h x y (Hom.injective puncturedIncl
    ((forget_map_comp_apply _ puncturedIncl y).symm.trans
      (hy.trans (forget_map_comp_apply _ puncturedIncl x))).symm)

/-- The marked plane and two punctured planes, in layers away from the marked point. -/
def layersIn (b a₁ a₂ : IncreasingMap) (hb : ExtendsToOrigin b) (h₁ : ∀ x y, a₁ y < b x)
    (h₂ : ∀ x y, a₂ y < a₁ x) :
    markedTriple markedPlane.{u} (unmarked puncturedPlane) (unmarked puncturedPlane) ⟶
      markedOne markedPlane :=
  tripleTo (markedEnd (planeRadial b hb) (toContinuousMap_planeRadial_zero hb)) (ringIn a₁)
    (ringIn a₂) (disjoint_markedEnd_ringIn hb h₁)
    (disjoint_markedEnd_ringIn hb fun x y => (h₂ 0 y).trans (h₁ x 0)) (disjoint_ringIn h₂).symm
    fun _ hq => Or.inl ⟨ModelDisk.ofPlane 0,
      (toContinuousMap_planeRadial_zero hb).trans (Finset.mem_singleton.1 hq).symm⟩

theorem layersIn_congr {b b' a₁ a₁' a₂ a₂' : IncreasingMap} (e : b = b') (e₁ : a₁ = a₁')
    (e₂ : a₂ = a₂') (hb h₁ h₂ hb' h₁' h₂') :
    layersIn.{u} b a₁ a₂ hb h₁ h₂ = layersIn b' a₁' a₂' hb' h₁' h₂' := by
  subst e e₁ e₂
  rfl

/-- The straight isotopy between two triples of layers at a marked point. -/
def layersInPath {b b' a₁ a₁' a₂ a₂' : IncreasingMap} (hb : ExtendsToOrigin b)
    (h₁ : ∀ x y, a₁ y < b x) (h₂ : ∀ x y, a₂ y < a₁ x) (hb' : ExtendsToOrigin b')
    (h₁' : ∀ x y, a₁' y < b' x) (h₂' : ∀ x y, a₂' y < a₁' x) :
    Path (layersIn.{u} b a₁ a₂ hb h₁ h₂) (layersIn b' a₁' a₂' hb' h₁' h₂') where
  toFun t := layersIn (IncreasingMap.mix t b b') (IncreasingMap.mix t a₁ a₁')
    (IncreasingMap.mix t a₂ a₂') (hb.mix hb' t) (mix_lt_mix h₁ h₁' t) (mix_lt_mix h₂ h₂' t)
  continuous_toFun := continuous_tripleTo _ _ _
    ((continuous_planeRadial_mix _ continuous_id _ _ hb hb').subtype_mk _)
    (((Surface.continuous_comp false _ _ _).comp
      ((continuous_radialPunctured _ (continuous_mix _ _)).prodMk continuous_const)).subtype_mk _)
    (((Surface.continuous_comp false _ _ _).comp
      ((continuous_radialPunctured _ (continuous_mix _ _)).prodMk continuous_const)).subtype_mk _)
    _ _ _ _
  source' := layersIn_congr (mix_zero _ _) (mix_zero _ _) (mix_zero _ _) _ _ _ _ _ _
  target' := layersIn_congr (mix_one _ _) (mix_one _ _) (mix_one _ _) _ _ _ _ _ _

/-- The punctured plane glued to the shrunk marked plane, next to a second one. -/
abbrev glueInBeside :
    markedTriple markedPlane.{u} (unmarked puncturedPlane) (unmarked puncturedPlane) ⟶
      markedPair markedPlane (unmarked puncturedPlane) :=
  joinFirst (markedEnd (planeRadial innerRadial extendsToOrigin_innerRadial)
      (toContinuousMap_planeRadial_zero _))
    (ringIn IncreasingMap.squeeze) (𝟙 _)
    (disjoint_markedEnd_ringIn _ squeeze_lt_innerRadial)
    (fun _ hq => Or.inl ⟨ModelDisk.ofPlane 0,
      (toContinuousMap_planeRadial_zero extendsToOrigin_innerRadial).trans
        (Finset.mem_singleton.1 hq).symm⟩) (hits_id _)

/-- The two layers of the punctured plane in the other order, next to the marked plane. -/
abbrev glueRBesideMarked :
    markedTriple markedPlane.{u} (unmarked puncturedPlane) (unmarked puncturedPlane) ⟶
      markedPair markedPlane (unmarked puncturedPlane) :=
  joinLast (𝟙 _) (unmarkedFunctor.map (radialPunctured innerRadial))
    (unmarkedFunctor.map (radialPunctured IncreasingMap.squeeze))
    (Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ =>
      radialPunctured_ne squeeze_lt_innerRadial y x (hy.trans hx.symm))
    (hits_id _) fun _ hq => absurd hq (Finset.notMem_empty _)

/-- Gluing in turn at a marked point is three layers. -/
theorem glueIn_glueIn :
    glueInBeside.{u} ≫ glueIn =
      layersIn (innerRadial.comp innerRadial) (IncreasingMap.squeeze.comp innerRadial)
        IncreasingMap.squeeze (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
        squeeze_comp_inner_lt_inner_comp squeeze_lt_squeeze_comp_inner := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact tripleInr_congr (
      (planeRadial_comp extendsToOrigin_innerRadial extendsToOrigin_innerRadial).symm)
  · exact tripleInr_congr (
      (show (radialPunctured IncreasingMap.squeeze ≫ puncturedIncl) ≫
          planeRadial innerRadial extendsToOrigin_innerRadial = _ by
        rw [Category.assoc, puncturedIncl_planeRadial, ← Category.assoc, ← radialPunctured_comp]
        rfl))
  · exact tripleInr_congr ( (Category.id_comp _))

/-- Gluing two layers at a marked point is three layers. -/
theorem glueR_glueIn :
    glueRBesideMarked.{u} ≫ glueIn =
      layersIn innerRadial (innerRadial.comp IncreasingMap.squeeze)
        (IncreasingMap.squeeze.comp IncreasingMap.squeeze) extendsToOrigin_innerRadial
        inner_comp_squeeze_lt_innerRadial squeeze_comp_lt_inner_comp := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  have e : ∀ a : IncreasingMap, radialPunctured.{u} a ≫ radialPunctured IncreasingMap.squeeze ≫
      puncturedIncl = radialPunctured (a.comp IncreasingMap.squeeze) ≫ puncturedIncl := fun a => by
    rw [radialPunctured_comp, Category.assoc]
  fin_cases i
  · exact tripleInr_congr ( (Category.id_comp _))
  · exact tripleInr_congr ( (e _))
  · exact tripleInr_congr ( (e _))

/-- Gluing in turn at a marked point is gluing two layers in the other order. -/
def assocInPath : Path (glueInBeside.{u} ≫ glueIn) (glueRBesideMarked ≫ glueIn) :=
  (layersInPath (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
    squeeze_comp_inner_lt_inner_comp squeeze_lt_squeeze_comp_inner extendsToOrigin_innerRadial
    inner_comp_squeeze_lt_innerRadial squeeze_comp_lt_inner_comp).cast glueIn_glueIn glueR_glueIn

/-! ### In the marked surface -/

/-- A radial embedding of the punctured plane, in the marked surface. -/
abbrev ringMu (e : Surface.plane.{u} false ⟶ S) (a : IncreasingMap) :
    unmarked puncturedPlane.{u} ⟶ ofChart e :=
  ringIn a ≫ chartHom e

theorem disjoint_muOuter_ringMu {a β : IncreasingMap} (hβ : β.FixesNonpos)
    (h : ∀ x y, β y < a x) :
    Disjoint (range (MarkedPointSurface.forget.map
        (muOuter hr (RadialDepth.ofRadial β hβ))))
      (range (MarkedPointSurface.forget.map (ringMu e a))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨x, hx⟩
  obtain ⟨z, hz, hq⟩ := exists_eq_map_of_radialPush hr (RadialDepth.ofRadial β hβ) (q := q)
    (((forget_map_comp_apply _ j q).symm.trans hx.symm).trans (forget_map_comp_apply _ e x))
  have h' := outSeparated_radial hβ h (𝟙 puncturedPlane.{u})
  rw [Category.id_comp] at h'
  exact h' z hz x (hq.symm.trans
    (congrArg (fun q : Surface.plane.{u} false => planeCoords.symm (ModelDisk.toPlane q))
      (forget_map_comp_apply _ puncturedIncl x)))

theorem disjoint_ringMu_muInner {a b : IncreasingMap} (hb : ExtendsToOrigin b)
    (h : ∀ x y, a y < b x) :
    Disjoint (range (MarkedPointSurface.forget.map (ringMu e a)))
      (range (MarkedPointSurface.forget.map
        (muInner e (planeRadial.{u} b hb) (toContinuousMap_planeRadial_zero hb)))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
  exact (disjoint_markedEnd_ringIn hb h).ne_of_mem ⟨p, rfl⟩ ⟨x, rfl⟩
    (injective_markedForget_map (chartHom e)
      (((forget_map_comp_apply _ e p).symm.trans hp).trans (forget_map_comp_apply _ e x)))

theorem disjoint_muOuter_muInner_radial {b β : IncreasingMap} (hβ : β.FixesNonpos)
    (hb : ExtendsToOrigin b) (h : ∀ x y, β y < b x) :
    Disjoint (range (MarkedPointSurface.forget.map
        (muOuter hr (RadialDepth.ofRadial β hβ))))
      (range (MarkedPointSurface.forget.map
        (muInner e (planeRadial b hb) (toContinuousMap_planeRadial_zero hb)))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨p, hp⟩
  obtain ⟨z, hz, hq⟩ := exists_eq_map_of_radialPush hr (RadialDepth.ofRadial β hβ) (q := q)
    (((forget_map_comp_apply _ j q).symm.trans hp.symm).trans (forget_map_comp_apply _ e p))
  replace hq : radialScale b (planeCoords.symm (ModelDisk.toPlane p)) =
      (RadialDepth.ofRadial β hβ).map z :=
    ((congrFun (planeComplexMap_planeRadial.{u} hb) _).symm.trans
      (planeComplexMap_apply_coord _ p)).trans hq
  rcases eq_or_ne (planeCoords.symm (ModelDisk.toPlane p)) 0 with h0 | h0
  · rw [h0, radialScale_zero] at hq
    exact RadialDepth.map_ne_zero _ hz hq.symm
  · exact (h _ _).ne' (neg_inj.1 (Real.exp_injective (((norm_radialScale b h0).symm.trans
      (congrArg norm hq)).trans ((RadialDepth.ofRadial β hβ).norm_map hz))))

/-- The punctured surface, a punctured plane and the marked plane, in layers. -/
def layersMu (β a b : IncreasingMap) (hβ : β.FixesNonpos) (hb : ExtendsToOrigin b)
    (h₁ : ∀ x y, β y < a x) (h₂ : ∀ x y, a y < b x) :
    markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane ⟶ markedOne (ofChart e) :=
  tripleTo (muOuter hr (RadialDepth.ofRadial β hβ)) (ringMu e a)
    (muInner e (planeRadial b hb) (toContinuousMap_planeRadial_zero hb))
    (disjoint_muOuter_ringMu hr hβ h₁)
    (disjoint_muOuter_muInner_radial hr hβ hb fun x y => (h₁ 0 y).trans (h₂ x 0))
    (disjoint_ringMu_muInner hb h₂) fun _ hq => Or.inr (Or.inr ⟨ModelDisk.ofPlane 0,
      ((forget_map_comp_apply _ e _).trans
        (congrArg ((Surface.forget false).map e) (toContinuousMap_planeRadial_zero hb))).trans
          (Finset.mem_singleton.1 hq).symm⟩)

theorem layersMu_congr {β β' a a' b b' : IncreasingMap} (e₀ : β = β') (e₁ : a = a')
    (e₂ : b = b') (hβ hb h₁ h₂ hβ' hb' h₁' h₂') :
    layersMu hr β a b hβ hb h₁ h₂ = layersMu hr β' a' b' hβ' hb' h₁' h₂' := by
  subst e₀ e₁ e₂
  rfl

/-- The straight isotopy between two triples of layers in the marked surface. -/
def layersMuPath {β β' a a' b b' : IncreasingMap} (hβ : β.FixesNonpos) (hb : ExtendsToOrigin b)
    (h₁ : ∀ x y, β y < a x) (h₂ : ∀ x y, a y < b x) (hβ' : β'.FixesNonpos)
    (hb' : ExtendsToOrigin b') (h₁' : ∀ x y, β' y < a' x) (h₂' : ∀ x y, a' y < b' x) :
    Path (layersMu hr β a b hβ hb h₁ h₂) (layersMu hr β' a' b' hβ' hb' h₁' h₂') where
  toFun t := layersMu hr (IncreasingMap.mix t β β') (IncreasingMap.mix t a a')
    (IncreasingMap.mix t b b') (hβ.mix hβ' t) (hb.mix hb' t) (mix_lt_mix h₁ h₁' t)
    (mix_lt_mix h₂ h₂' t)
  continuous_toFun := by
    refine continuous_tripleTo _ _ _
      (((Surface.continuous_comp false _ _ _).comp ((?_ : Continuous fun t => radialPush hr
        (RadialDepth.ofRadial (IncreasingMap.mix t β β') (hβ.mix hβ' t))).prodMk
          continuous_const)).subtype_mk _)
      (((Surface.continuous_comp false _ _ _).comp (((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ (continuous_mix _ _)).prodMk continuous_const)).prodMk
          continuous_const)).subtype_mk _)
      (((Surface.continuous_comp false _ _ _).comp ((continuous_planeRadial_mix _ continuous_id _ _
        hb hb').prodMk continuous_const)).subtype_mk _) _ _ _ _
    refine continuous_radialPush hr _ ((RadialDepth.continuousOn_mix
      (RadialDepth.ofRadial β hβ) (RadialDepth.ofRadial β' hβ')).congr fun q _ => ?_)
    simp [RadialDepth.ofRadial]
  source' := layersMu_congr hr (mix_zero _ _) (mix_zero _ _) (mix_zero _ _) _ _ _ _ _ _ _ _
  target' := layersMu_congr hr (mix_one _ _) (mix_one _ _) (mix_one _ _) _ _ _ _ _ _ _ _

/-- The punctured plane glued to the punctured surface, next to the marked plane. -/
abbrev glueOutBesideMarked :
    markedTriple (unmarked S') (unmarked puncturedPlane.{u}) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  joinFirst (unmarkedFunctor.map
      (radialPush hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)))
    (ringOut hr innerRadial) (𝟙 _)
    (disjoint_radialPush_ringOut hr fixesNonpos_squeeze squeeze_lt_innerRadial)
    (fun _ hq => absurd hq (Finset.notMem_empty _)) (hits_id _)

/-- The punctured plane glued to the marked plane, next to the punctured surface. -/
abbrev glueInBesideSurface (S' : Surface.{u} false) :
    markedTriple (unmarked S') (unmarked puncturedPlane.{u}) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  joinLast (𝟙 _) (ringIn IncreasingMap.squeeze)
    (markedEnd (planeRadial innerRadial extendsToOrigin_innerRadial)
      (toContinuousMap_planeRadial_zero _))
    (disjoint_markedEnd_ringIn _ squeeze_lt_innerRadial).symm (hits_id _)
    fun _ hq => Or.inr ⟨ModelDisk.ofPlane 0,
      (toContinuousMap_planeRadial_zero extendsToOrigin_innerRadial).trans
        (Finset.mem_singleton.1 hq).symm⟩

/-- Gluing to the punctured surface first is three layers. -/
theorem glueOut_glueMu :
    glueOutBesideMarked hr ≫ glueMu hr =
      layersMu hr (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (innerRadial.comp IncreasingMap.squeeze) innerRadial
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze) extendsToOrigin_innerRadial
        squeeze_comp_lt_inner_comp inner_comp_squeeze_lt_innerRadial := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  have e₀ : radialPush hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) ≫
      radialPush hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) ≫ j =
      radialPush hr (RadialDepth.ofRadial (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze)) ≫ j := by
    rw [← Category.assoc, ← radialPush_postcomp]
    exact congrArg (fun d => radialPush hr d ≫ j) (RadialDepth.ext rfl)
  have e₁ : (radialPunctured innerRadial ≫ punctureChart hr) ≫
      radialPush hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) ≫ j =
      (radialPunctured (innerRadial.comp IncreasingMap.squeeze) ≫ puncturedIncl) ≫ e := by
    rw [Category.assoc, ← Category.assoc (punctureChart hr), punctureChart_radialPush_ofRadial,
      Category.assoc, punctureChart_comp, radialPunctured_comp]
    simp only [Category.assoc]
  fin_cases i
  · exact tripleInr_congr ( e₀)
  · exact tripleInr_congr ( e₁)
  · exact tripleInr_congr ( (Category.id_comp _))

/-- Gluing to the marked plane first is three layers. -/
theorem glueIn_glueMu :
    glueInBesideSurface S' ≫ glueMu hr =
      layersMu hr IncreasingMap.squeeze (IncreasingMap.squeeze.comp innerRadial)
        (innerRadial.comp innerRadial) fixesNonpos_squeeze
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
        squeeze_lt_squeeze_comp_inner squeeze_comp_inner_lt_inner_comp := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact tripleInr_congr ( (Category.id_comp _))
  · exact tripleInr_congr (
      (show (radialPunctured IncreasingMap.squeeze ≫ puncturedIncl) ≫
          planeRadial innerRadial extendsToOrigin_innerRadial ≫ e = _ by
        rw [Category.assoc, ← Category.assoc puncturedIncl, puncturedIncl_planeRadial,
          Category.assoc, ← Category.assoc, ← radialPunctured_comp, ← Category.assoc]
        rfl))
  · exact tripleInr_congr (
      (show planeRadial innerRadial extendsToOrigin_innerRadial ≫
          planeRadial innerRadial extendsToOrigin_innerRadial ≫ e = _ by
        rw [← Category.assoc, ← planeRadial_comp]
        rfl))

/-- Gluing a punctured plane to the punctured surface or to the marked plane gives one embedding
in the marked surface, up to a straight isotopy. -/
def interchangePath :
    Path (glueOutBesideMarked hr ≫ glueMu hr) (glueInBesideSurface S' ≫ glueMu hr) :=
  (layersMuPath hr (fixesNonpos_squeeze.comp fixesNonpos_squeeze) extendsToOrigin_innerRadial
    squeeze_comp_lt_inner_comp inner_comp_squeeze_lt_innerRadial fixesNonpos_squeeze
    (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial) squeeze_lt_squeeze_comp_inner
    squeeze_comp_inner_lt_inner_comp).cast (glueOut_glueMu hr) (glueIn_glueMu hr)

end FactorizationHomology.Bridge

end
