/-
A punctured surface, two discs and the marked plane in the marked surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedBeside
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedQuadLayers

/-!
# Two discs between a punctured surface and a marked plane

A punctured surface pushed by a depth, two discs of the punctured plane and an embedding of the
marked plane, pairwise separated, give a morphism of the family of four to the marked surface.
Attaching discs one after the other and gluing gives morphisms of this form.

* `FactorizationHomology.Bridge.QuadSeparated`, `muQuad`: the morphisms.
* `quadFirstDisc`, `quadSecondDisc`, `quadHalfDiscs`: one attachment.
* `quadLeftDiscs`, `quadSplitDiscs`, `quadRightDiscs`: two attachments.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap

/-- Two embedded planes in the punctured plane have no common value. -/
def DiscsApart (ga gb : Surface.plane.{u} false ⟶ puncturedPlane) : Prop :=
  ∀ x y, Hom.toContinuousMap ga x ≠ Hom.toContinuousMap gb y

theorem disjoint_range_comp_of_apart {ga gb : Surface.plane.{u} false ⟶ puncturedPlane}
    {T : Surface.{u} false} (k : puncturedPlane ⟶ T) (h : DiscsApart ga gb) :
    Disjoint (range ((Surface.forget false).map (ga ≫ k)))
      (range ((Surface.forget false).map (gb ≫ k))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact h x y (Hom.injective k ((forget_map_comp_apply ga k x).symm.trans
    (hy.symm.trans (forget_map_comp_apply gb k y))))

/-- An embedded plane in the punctured plane carried by an embedding of the plane that fixes the
origin. -/
def discThrough (g : Surface.plane.{u} false ⟶ puncturedPlane)
    (f : Surface.plane.{u} false ⟶ Surface.plane false)
    (hf0 : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0) :
    Surface.plane.{u} false ⟶ puncturedPlane :=
  liftPunctured ((g ≫ puncturedIncl) ≫ f) fun x h => by
    rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply] at h
    exact range_puncturedIncl.subset ⟨Hom.toContinuousMap g x, rfl⟩
      ((forget_map_comp_apply g puncturedIncl x).symm.trans (Hom.injective f (h.trans hf0.symm)))

theorem discThrough_incl (g : Surface.plane.{u} false ⟶ puncturedPlane)
    (f : Surface.plane.{u} false ⟶ Surface.plane false) (hf0) :
    discThrough g f hf0 ≫ puncturedIncl = (g ≫ puncturedIncl) ≫ f :=
  liftPunctured_incl _ _

theorem discThrough_planeRadial (g : Surface.plane.{u} false ⟶ puncturedPlane)
    {a : IncreasingMap} (ha : ExtendsToOrigin a) (hf0) :
    discThrough g (planeRadial a ha) hf0 = g ≫ radialPunctured a :=
  hom_eq_of_comp_eq puncturedIncl ((discThrough_incl _ _ _).trans
    (((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (puncturedIncl_planeRadial ha))).trans
      (Category.assoc _ _ _).symm))

theorem discThrough_comp_radial (g : Surface.plane.{u} false ⟶ puncturedPlane)
    (f : Surface.plane.{u} false ⟶ Surface.plane false) (hf0) {a : IncreasingMap}
    (ha : ExtendsToOrigin a) (h0) :
    discThrough g (f ≫ planeRadial a ha) h0 = discThrough g f hf0 ≫ radialPunctured a :=
  hom_eq_of_comp_eq puncturedIncl (by
    rw [discThrough_incl, Category.assoc (discThrough g f hf0), ← puncturedIncl_planeRadial ha,
      ← Category.assoc (discThrough g f hf0), discThrough_incl]
    simp only [Category.assoc])

/-- A depth followed by another. -/
def RadialDepth.comp (d d' : RadialDepth) : RadialDepth :=
  RadialDepth.ofHom.{0} (d.hom ≫ d'.hom)
    (fun z hz => ⟨d'.factor (d.map z) * d.factor z, mul_pos (d'.factor_pos _) (d.factor_pos z), by
      rw [puncturedMap, dif_pos hz, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
        RadialDepth.puncturedCoord_hom, RadialDepth.puncturedCoord_hom,
        puncturedCoord_puncturedPoint]
      exact smul_smul _ _ _⟩)
    fun z hz => by
      have hz0 : z ≠ 0 := fun h => by norm_num [h] at hz
      rw [puncturedMap, dif_pos hz0, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
        RadialDepth.puncturedCoord_hom, RadialDepth.puncturedCoord_hom,
        puncturedCoord_puncturedPoint, d.map_of_one_le hz, d'.map_of_one_le hz]

theorem RadialDepth.comp_depth (d d' : RadialDepth) {z : ℂ} (hz : z ≠ 0) :
    (d.comp d').depth z = d'.depth (d.map z) := by
  show -Real.log ‖puncturedMap (d.hom.{0} ≫ d'.hom) z‖ = _
  rw [puncturedMap, dif_pos hz, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
    RadialDepth.puncturedCoord_hom, RadialDepth.puncturedCoord_hom, puncturedCoord_puncturedPoint,
    d'.norm_map (d.map_ne_zero hz), Real.log_exp, neg_neg]

theorem RadialDepth.hom_congr {d d' : RadialDepth} (h : ∀ z, z ≠ 0 → d.depth z = d'.depth z) :
    d.hom.{u} = d'.hom :=
  punctured_hom_ext fun x => by
    rw [RadialDepth.puncturedCoord_hom, RadialDepth.puncturedCoord_hom, RadialDepth.map,
      RadialDepth.map, RadialDepth.factor, RadialDepth.factor, h _ (puncturedCoord_ne_zero x)]

theorem RadialDepth.hom_comp (d d' : RadialDepth) :
    (d.comp d').hom.{u} = d.hom ≫ d'.hom :=
  punctured_hom_ext fun x => by
    have hz := puncturedCoord_ne_zero x
    rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, RadialDepth.puncturedCoord_hom,
      RadialDepth.puncturedCoord_hom, RadialDepth.puncturedCoord_hom]
    set z := puncturedCoord x
    have hl : Real.log ‖d.map z‖ = -d.depth z := by rw [d.norm_map hz, Real.log_exp]
    simp only [RadialDepth.map, RadialDepth.factor] at hl ⊢
    rw [hl, d.comp_depth d' hz, smul_smul, ← Real.exp_add]
    congr 2
    simp only [RadialDepth.map, RadialDepth.factor]
    ring

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem radialPush_congr {d d' : RadialDepth} (h : ∀ z, z ≠ 0 → d.depth z = d'.depth z) :
    radialPush hr d = radialPush hr d' :=
  extend_congr _ (RadialDepth.hom_congr h) _ _ _ _

theorem radialPush_depthComp (d d' : RadialDepth) :
    radialPush hr (d.comp d') = radialPush hr d ≫ radialPush hr d' := by
  refine Eq.symm ((extend_comp _ _ _ _ _ _ _ fun x hx => ?_).trans
    (extend_congr _ (d.hom_comp d').symm _ _ _ _))
  rw [← d.hom_comp d']
  exact hom_fixes _ x hx

theorem chart_radialPush_ofRadial (g : Surface.plane.{u} false ⟶ puncturedPlane) (β : IncreasingMap)
    (hβ : β.FixesNonpos) :
    (g ≫ punctureChart hr) ≫ radialPush hr (RadialDepth.ofRadial β hβ) =
      (g ≫ radialPunctured β) ≫ punctureChart hr := by
  rw [Category.assoc, punctureChart_radialPush_ofRadial, ← Category.assoc]

theorem chart_radialPush_comp (g : Surface.plane.{u} false ⟶ puncturedPlane) (β : IncreasingMap)
    (hβ : β.FixesNonpos) :
    (g ≫ punctureChart hr) ≫ radialPush hr (RadialDepth.ofRadial β hβ) ≫ j =
      ((g ≫ radialPunctured β) ≫ puncturedIncl) ≫ e := by
  rw [← Category.assoc, chart_radialPush_ofRadial, Category.assoc, punctureChart_comp,
    ← Category.assoc]

/-! ### The morphisms to the marked surface -/

/-- A pushed punctured surface, two embedded planes and an embedding of the plane are pairwise
separated. -/
structure QuadSeparated (d : RadialDepth) (ga gb : Surface.plane.{u} false ⟶ puncturedPlane)
    (f : Surface.plane.{u} false ⟶ Surface.plane false) : Prop where
  outer_left : OutSeparated d ga
  outer_right : OutSeparated d gb
  apart : DiscsApart ga gb
  left_inner : InSeparated f ga
  right_inner : InSeparated f gb
  outer_inner : ∀ z, z ≠ 0 → ∀ w, d.map z ≠ planeComplexMap f w

theorem disjoint_muOuter_disc {d : RadialDepth} {g : Surface.plane.{u} false ⟶ puncturedPlane}
    (h : OutSeparated d g) :
    Disjoint (range (MarkedPointSurface.forget.map (muOuter hr d)))
      (range (MarkedPointSurface.forget.map (discIn g ≫ chartHom e))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨x, hx⟩
  obtain ⟨z, hz, hq⟩ := exists_eq_map_of_radialPush hr d (q := q)
    (((forget_map_comp_apply _ j q).symm.trans hx.symm).trans (forget_map_comp_apply _ e x))
  exact h z hz x (hq.symm.trans (congrArg (fun p : Surface.plane.{u} false =>
    planeCoords.symm (ModelDisk.toPlane p)) (forget_map_comp_apply g puncturedIncl x)))

theorem disjoint_muOuter_inner {d : RadialDepth}
    {f : Surface.plane.{u} false ⟶ Surface.plane false} (hf0)
    (h : ∀ z, z ≠ 0 → ∀ w, d.map z ≠ planeComplexMap f w) :
    Disjoint (range (MarkedPointSurface.forget.map (muOuter hr d)))
      (range (MarkedPointSurface.forget.map (muInner e f hf0))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨p, hp⟩
  obtain ⟨z, hz, hq⟩ := exists_eq_map_of_radialPush hr d (q := q)
    (((forget_map_comp_apply _ j q).symm.trans hp.symm).trans (forget_map_comp_apply _ e p))
  exact h z hz _ (hq.symm.trans (planeComplexMap_apply_coord f p).symm)

theorem disjoint_range_comp_chartHom {A B : MarkedPointSurface.{u}} {u : A ⟶ markedPlane}
    {v : B ⟶ markedPlane}
    (h : Disjoint (range (MarkedPointSurface.forget.map u))
      (range (MarkedPointSurface.forget.map v))) :
    Disjoint (range (MarkedPointSurface.forget.map (u ≫ chartHom e)))
      (range (MarkedPointSurface.forget.map (v ≫ chartHom e))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  rw [MarkedPointSurface.forget.map_comp_apply, MarkedPointSurface.forget.map_comp_apply] at hy
  exact h.ne_of_mem ⟨x, rfl⟩ ⟨y, rfl⟩ (injective_markedForget_map (chartHom e) hy.symm)

/-- **The punctured surface, two discs and the marked plane** in the marked surface. -/
def muQuad (d : RadialDepth) (ga gb : Surface.plane.{u} false ⟶ puncturedPlane)
    (f : Surface.plane.{u} false ⟶ Surface.plane false)
    (hf0 : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (h : QuadSeparated d ga gb f) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedOne (ofChart e) :=
  quadHom (Y := markedOne (ofChart e)) ![0, 0, 0, 0] (muOuter hr d) (discIn ga ≫ chartHom e)
    (discIn gb ≫ chartHom e) (muInner e f hf0)
    ⟨quadValue_disjoint_of (disjoint_muOuter_disc hr h.outer_left),
      quadValue_disjoint_of (disjoint_muOuter_disc hr h.outer_right),
      quadValue_disjoint_of (disjoint_muOuter_inner hr hf0 h.outer_inner),
      quadValue_disjoint_of (disjoint_range_comp_chartHom
        (disjoint_range_comp_of_apart puncturedIncl h.apart)),
      quadValue_disjoint_of (disjoint_range_comp_chartHom
        (disjoint_markedEnd_discIn hf0 h.left_inner).symm),
      quadValue_disjoint_of (disjoint_range_comp_chartHom
        (disjoint_markedEnd_discIn hf0 h.right_inner).symm)⟩
    fun i q hq => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Or.inr ⟨ModelDisk.ofPlane 0, congrArg (Sigma.mk _)
        (((forget_map_comp_apply _ e _).trans
          (congrArg ((Surface.forget false).map e) hf0)).trans (Finset.mem_singleton.1 hq).symm)⟩

theorem muQuad_congr {d d' : RadialDepth} {ga ga' gb gb' : Surface.plane.{u} false ⟶ puncturedPlane}
    {f f' : Surface.plane.{u} false ⟶ Surface.plane false}
    (hd : ∀ z, z ≠ 0 → d.depth z = d'.depth z) (ha : ga = ga') (hb : gb = gb') (hf : f = f')
    (hf0 h hf0' h') : muQuad hr d ga gb f hf0 h = muQuad hr d' ga' gb' f' hf0' h' := by
  subst ha hb hf
  exact quadHom_congr _ (Subtype.ext (congrArg (· ≫ j) (radialPush_congr hr hd))) rfl rfl rfl
    _ _ _ _

theorem continuous_muQuad {T : Type*} [TopologicalSpace T] (d : T → RadialDepth)
    (hd : ContinuousOn (fun q : T × ℂ => (d q.1).depth q.2) (univ ×ˢ {0}ᶜ))
    (ga gb : T → (Surface.plane.{u} false ⟶ puncturedPlane)) (ha : Continuous ga)
    (hb : Continuous gb) (f : T → (Surface.plane.{u} false ⟶ Surface.plane false))
    (hf : Continuous f)
    (hf0 : ∀ t, Hom.toContinuousMap (f t) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (h : ∀ t, QuadSeparated (d t) (ga t) (gb t) (f t)) :
    Continuous fun t => muQuad hr (d t) (ga t) (gb t) (f t) (hf0 t) (h t) := by
  unfold muQuad
  have hg : ∀ g : T → (Surface.plane.{u} false ⟶ puncturedPlane), Continuous g →
      Continuous fun t => discIn (g t) ≫ chartHom e := fun g hg =>
    ((Surface.continuous_comp false _ _ _).comp (((Surface.continuous_comp false _ _ _).comp
      (hg.prodMk continuous_const)).prodMk continuous_const)).subtype_mk _
  exact continuous_quadHom (Y := markedOne (ofChart e)) _ _ _ _ _
    (((Surface.continuous_comp false _ _ _).comp
      ((continuous_radialPush hr d hd).prodMk continuous_const)).subtype_mk _)
    (hg ga ha) (hg gb hb)
    (((Surface.continuous_comp false _ _ _).comp (hf.prodMk continuous_const)).subtype_mk _) _ _

theorem quadOne_congr {i : Fin 4} {A B C D E : MarkedPointSurface.{u}}
    {f g : (markedQuad A B C D).fam.2 i ⟶ (markedOne E).fam.2 (0 : Fin 1)} (h : f.1 = g.1) :
    (Sum.inr ⟨(0 : Fin 1), f⟩ : Fam.Component (markedQuad A B C D).fam (markedOne E).fam i) =
      Sum.inr ⟨(0 : Fin 1), g⟩ :=
  congrArg (fun f => (Sum.inr ⟨(0 : Fin 1), f⟩ :
    Fam.Component (markedQuad A B C D).fam (markedOne E).fam i)) (Subtype.ext h)

/-! ### One attachment -/

variable (S') in
/-- The second disc and the marked plane in the marked plane. -/
def quadFirstDisc (f : Surface.plane.{u} false ⟶ Surface.plane false)
    (hf0 : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (g : Surface.plane.{u} false ⟶ puncturedPlane) (h : InSeparated f g) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedTriple (unmarked S') MarkedPointSurface.plane markedPlane :=
  quadHom (Y := markedTriple (unmarked S') MarkedPointSurface.plane markedPlane) ![0, 1, 2, 2]
    (𝟙 _) (𝟙 _) (discIn g) (markedEnd f hf0)
    ⟨quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint_of (disjoint_markedEnd_discIn hf0 h).symm⟩
    fun i q hq => by
      fin_cases i
      exacts [absurd hq (Finset.notMem_empty _), absurd hq (Finset.notMem_empty _),
        Or.inr ⟨ModelDisk.ofPlane 0, congrArg (Sigma.mk _)
          (hf0.trans (Finset.mem_singleton.1 hq).symm)⟩]

theorem quadFirstDisc_congr {f f' : Surface.plane.{u} false ⟶ Surface.plane false}
    {g g' : Surface.plane.{u} false ⟶ puncturedPlane} (hf : f = f') (hg : g = g')
    (hf0 h hf0' h') : quadFirstDisc S' f hf0 g h = quadFirstDisc S' f' hf0' g' h' := by
  subst hf hg
  rfl

theorem continuous_quadFirstDisc {T : Type*} [TopologicalSpace T]
    (f : T → (Surface.plane.{u} false ⟶ Surface.plane false)) (hf : Continuous f)
    (hf0 : ∀ t, Hom.toContinuousMap (f t) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (g : T → (Surface.plane.{u} false ⟶ puncturedPlane)) (hg : Continuous g)
    (h : ∀ t, InSeparated (f t) (g t)) :
    Continuous fun t => quadFirstDisc S' (f t) (hf0 t) (g t) (h t) := by
  unfold quadFirstDisc
  exact continuous_quadHom (Y := markedTriple (unmarked S') MarkedPointSurface.plane markedPlane)
    _ _ _ _ _ continuous_const continuous_const
    (((Surface.continuous_comp false _ _ _).comp (hg.prodMk continuous_const)).subtype_mk _)
    (hf.subtype_mk _) _ _

/-- The first disc in the pushed punctured surface. -/
def quadSecondDisc (d : RadialDepth) (g : Surface.plane.{u} false ⟶ puncturedPlane)
    (h : OutSeparated d g) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedTriple (unmarked S') MarkedPointSurface.plane markedPlane :=
  quadHom (Y := markedTriple (unmarked S') MarkedPointSurface.plane markedPlane) ![0, 0, 1, 2]
    (unmarkedFunctor.map (radialPush hr d)) (unmarkedFunctor.map (g ≫ punctureChart hr))
    (𝟙 _) (𝟙 _)
    ⟨quadValue_disjoint_of (disjoint_radialPush_chart hr h),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide)⟩
    fun i q hq => by
      fin_cases i
      exacts [absurd hq (Finset.notMem_empty _), absurd hq (Finset.notMem_empty _),
        Or.inr ⟨q, congrArg (Sigma.mk _)
          (MarkedPointSurface.forget.map_id_apply markedPlane q)⟩]

theorem quadSecondDisc_congr {d d' : RadialDepth} {g g' : Surface.plane.{u} false ⟶ puncturedPlane}
    (hd : d = d') (hg : g = g') (h h') :
    quadSecondDisc hr d g h = quadSecondDisc hr d' g' h' := by
  subst hd hg
  rfl

theorem continuous_quadSecondDisc {T : Type*} [TopologicalSpace T] (d : T → RadialDepth)
    (hd : ContinuousOn (fun q : T × ℂ => (d q.1).depth q.2) (univ ×ˢ {0}ᶜ))
    (g : T → (Surface.plane.{u} false ⟶ puncturedPlane)) (hg : Continuous g)
    (h : ∀ t, OutSeparated (d t) (g t)) :
    Continuous fun t => quadSecondDisc hr (d t) (g t) (h t) := by
  unfold quadSecondDisc
  exact continuous_quadHom (Y := markedTriple (unmarked S') MarkedPointSurface.plane markedPlane)
    _ _ _ _ _ ((continuous_unmarkedFunctor_map _ _).comp (continuous_radialPush hr d hd))
    ((continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
      (hg.prodMk continuous_const))) continuous_const continuous_const _ _

variable (S') in
/-- The two discs in one. -/
def quadHalfDiscs (ha hb : Surface.plane.{u} false ⟶ Surface.plane false)
    (h : Disjoint (range (MarkedPointSurface.forget.map (unmarkedFunctor.map ha)))
      (range (MarkedPointSurface.forget.map (unmarkedFunctor.map hb)))) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedTriple (unmarked S') MarkedPointSurface.plane markedPlane :=
  quadHom (Y := markedTriple (unmarked S') MarkedPointSurface.plane markedPlane) ![0, 1, 1, 2]
    (𝟙 _) (unmarkedFunctor.map ha) (unmarkedFunctor.map hb) (𝟙 _)
    ⟨quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint_of h,
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide)⟩
    fun i q hq => by
      fin_cases i
      exacts [absurd hq (Finset.notMem_empty _), absurd hq (Finset.notMem_empty _),
        Or.inr ⟨q, congrArg (Sigma.mk _)
          (MarkedPointSurface.forget.map_id_apply markedPlane q)⟩]

theorem quadHalfDiscs_congr {ha ha' hb hb' : Surface.plane.{u} false ⟶ Surface.plane false}
    (e₁ : ha = ha') (e₂ : hb = hb') (h h') :
    quadHalfDiscs S' ha hb h = quadHalfDiscs S' ha' hb' h' := by
  subst e₁ e₂
  rfl

theorem continuous_quadHalfDiscs {T : Type*} [TopologicalSpace T]
    (ha hb : T → (Surface.plane.{u} false ⟶ Surface.plane false)) (hac : Continuous ha)
    (hbc : Continuous hb)
    (h : ∀ t, Disjoint (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (ha t))))
      (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (hb t))))) :
    Continuous fun t => quadHalfDiscs S' (ha t) (hb t) (h t) := by
  unfold quadHalfDiscs
  exact continuous_quadHom (Y := markedTriple (unmarked S') MarkedPointSurface.plane markedPlane)
    _ _ _ _ _ continuous_const ((continuous_unmarkedFunctor_map _ _).comp hac)
    ((continuous_unmarkedFunctor_map _ _).comp hbc) continuous_const _ _

/-! ### Two attachments -/

variable (S') in
/-- Both discs in the marked plane. -/
def quadLeftDiscs (f : Surface.plane.{u} false ⟶ Surface.plane false)
    (hf0 : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (ga gb : Surface.plane.{u} false ⟶ puncturedPlane) (h : InSeparated f ga)
    (h' : InSeparated f gb) (hab : DiscsApart ga gb) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  quadHom (Y := markedPair (unmarked S') markedPlane) ![0, 1, 1, 1]
    (𝟙 _) (discIn ga) (discIn gb) (markedEnd f hf0)
    ⟨quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint_of (disjoint_range_comp_of_apart puncturedIncl hab),
      quadValue_disjoint_of (disjoint_markedEnd_discIn hf0 h).symm,
      quadValue_disjoint_of (disjoint_markedEnd_discIn hf0 h').symm⟩
    fun i q hq => by
      fin_cases i
      exacts [absurd hq (Finset.notMem_empty _), Or.inr ⟨ModelDisk.ofPlane 0,
        congrArg (Sigma.mk _) (hf0.trans (Finset.mem_singleton.1 hq).symm)⟩]

/-- The first disc in the pushed punctured surface and the second in the marked plane. -/
def quadSplitDiscs (d : RadialDepth) (ga : Surface.plane.{u} false ⟶ puncturedPlane)
    (f : Surface.plane.{u} false ⟶ Surface.plane false)
    (hf0 : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (gb : Surface.plane.{u} false ⟶ puncturedPlane) (h : OutSeparated d ga)
    (h' : InSeparated f gb) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  quadHom (Y := markedPair (unmarked S') markedPlane) ![0, 0, 1, 1]
    (unmarkedFunctor.map (radialPush hr d)) (unmarkedFunctor.map (ga ≫ punctureChart hr))
    (discIn gb) (markedEnd f hf0)
    ⟨quadValue_disjoint_of (disjoint_radialPush_chart hr h),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint_of (disjoint_markedEnd_discIn hf0 h').symm⟩
    fun i q hq => by
      fin_cases i
      exacts [absurd hq (Finset.notMem_empty _), Or.inr ⟨ModelDisk.ofPlane 0,
        congrArg (Sigma.mk _) (hf0.trans (Finset.mem_singleton.1 hq).symm)⟩]

/-- Both discs in the pushed punctured surface. -/
def quadRightDiscs (d : RadialDepth) (ga gb : Surface.plane.{u} false ⟶ puncturedPlane)
    (h : OutSeparated d ga) (h' : OutSeparated d gb) (hab : DiscsApart ga gb) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  quadHom (Y := markedPair (unmarked S') markedPlane) ![0, 0, 0, 1]
    (unmarkedFunctor.map (radialPush hr d)) (unmarkedFunctor.map (ga ≫ punctureChart hr))
    (unmarkedFunctor.map (gb ≫ punctureChart hr)) (𝟙 _)
    ⟨quadValue_disjoint_of (disjoint_radialPush_chart hr h),
      quadValue_disjoint_of (disjoint_radialPush_chart hr h'),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint_of (disjoint_range_comp_of_apart (punctureChart hr) hab),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide)⟩
    fun i q hq => by
      fin_cases i
      exacts [absurd hq (Finset.notMem_empty _), Or.inr ⟨q, congrArg (Sigma.mk _)
        (MarkedPointSurface.forget.map_id_apply markedPlane q)⟩]

theorem quadFirstDisc_inBeside (f f' : Surface.plane.{u} false ⟶ Surface.plane false) (hf0 hf0')
    (g g' : Surface.plane.{u} false ⟶ puncturedPlane) (h : InSeparated f g)
    (h' : InSeparated f' g') (hk₁ hk₂ hk₃) :
    quadFirstDisc S' f hf0 g h ≫ inBeside (unmarked S') f' hf0' g' h' =
      quadLeftDiscs S' (f ≫ f') (toContinuousMap_comp_zero hf0 hf0') g' (discThrough g f' hf0')
        hk₁ hk₂ hk₃ := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (discThrough_incl g f' hf0').symm
  · exact quadInr_congr rfl

theorem quadFirstDisc_outBeside (f : Surface.plane.{u} false ⟶ Surface.plane false) (hf0)
    (g g' : Surface.plane.{u} false ⟶ puncturedPlane) (h : InSeparated f g) (d : RadialDepth)
    (h' : OutSeparated d g') :
    quadFirstDisc S' f hf0 g h ≫ outBeside hr markedPlane d g' h' =
      quadSplitDiscs hr d g' f hf0 g h' h := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (Category.comp_id _)
  · exact quadInr_congr (Category.comp_id _)

theorem quadSecondDisc_inBeside (d : RadialDepth) (g g' : Surface.plane.{u} false ⟶ puncturedPlane)
    (h : OutSeparated d g) (f : Surface.plane.{u} false ⟶ Surface.plane false) (hf0)
    (h' : InSeparated f g') :
    quadSecondDisc hr d g h ≫ inBeside (unmarked S') f hf0 g' h' =
      quadSplitDiscs hr d g f hf0 g' h h' := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadInr_congr (Category.comp_id _)
  · exact quadInr_congr (Category.comp_id _)
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (Category.id_comp _)

theorem quadSecondDisc_outBeside (d d' : RadialDepth)
    (g g' : Surface.plane.{u} false ⟶ puncturedPlane) (h : OutSeparated d g)
    (h' : OutSeparated d' g') (hk₁ hk₂ hk₃) :
    quadSecondDisc hr d g h ≫ outBeside hr markedPlane d' g' h' =
      quadRightDiscs hr (d.comp d') (g ≫ d'.hom) g' hk₁ hk₂ hk₃ := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadInr_congr (radialPush_depthComp hr d d').symm
  · exact quadInr_congr (((Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) (punctureChart_radialPush hr d'))).trans (Category.assoc _ _ _).symm)
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (Category.id_comp _)

theorem quadHalfDiscs_inBeside (ha hb : Surface.plane.{u} false ⟶ Surface.plane false) (hd)
    (f : Surface.plane.{u} false ⟶ Surface.plane false) (hf0)
    (g : Surface.plane.{u} false ⟶ puncturedPlane) (h : InSeparated f g) (hk₁ hk₂ hk₃) :
    quadHalfDiscs S' ha hb hd ≫ inBeside (unmarked S') f hf0 g h =
      quadLeftDiscs S' f hf0 (ha ≫ g) (hb ≫ g) hk₁ hk₂ hk₃ := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (Category.assoc _ _ _).symm
  · exact quadInr_congr (Category.assoc _ _ _).symm
  · exact quadInr_congr (Category.id_comp _)

theorem quadHalfDiscs_outBeside (ha hb : Surface.plane.{u} false ⟶ Surface.plane false) (hd)
    (d : RadialDepth) (g : Surface.plane.{u} false ⟶ puncturedPlane) (h : OutSeparated d g)
    (hk₁ hk₂ hk₃) :
    quadHalfDiscs S' ha hb hd ≫ outBeside hr markedPlane d g h =
      quadRightDiscs hr d (ha ≫ g) (hb ≫ g) hk₁ hk₂ hk₃ := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (Category.assoc _ _ _).symm
  · exact quadInr_congr (Category.assoc _ _ _).symm
  · exact quadInr_congr (Category.id_comp _)

/-! ### Gluing -/

theorem quadLeftDiscs_glueMu (f : Surface.plane.{u} false ⟶ Surface.plane false) (hf0)
    (ga gb : Surface.plane.{u} false ⟶ puncturedPlane) (h h' hab) (hs) :
    quadLeftDiscs S' f hf0 ga gb h h' hab ≫ glueMu hr =
      muQuad hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
        (ga ≫ radialPunctured innerRadial) (gb ≫ radialPunctured innerRadial)
        (f ≫ planeRadial innerRadial extendsToOrigin_innerRadial)
        (toContinuousMap_comp_zero hf0 (toContinuousMap_planeRadial_zero _)) hs := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  have e' : ∀ g : Surface.plane.{u} false ⟶ puncturedPlane, (g ≫ puncturedIncl) ≫
      planeRadial innerRadial extendsToOrigin_innerRadial ≫ e =
      ((g ≫ radialPunctured innerRadial) ≫ puncturedIncl) ≫ e := fun g => by
    rw [← Category.assoc, Category.assoc g puncturedIncl, puncturedIncl_planeRadial,
      ← Category.assoc g]
  fin_cases i
  · exact quadOne_congr (Category.id_comp _)
  · exact quadOne_congr (e' ga)
  · exact quadOne_congr (e' gb)
  · exact quadOne_congr (Category.assoc _ _ _).symm

theorem quadRightDiscs_glueMu (d : RadialDepth)
    (ga gb : Surface.plane.{u} false ⟶ puncturedPlane) (h h' hab) (hs) :
    quadRightDiscs hr d ga gb h h' hab ≫ glueMu hr =
      muQuad hr (d.postcomp IncreasingMap.squeeze fixesNonpos_squeeze)
        (ga ≫ radialPunctured IncreasingMap.squeeze) (gb ≫ radialPunctured IncreasingMap.squeeze)
        (planeRadial innerRadial extendsToOrigin_innerRadial)
        (toContinuousMap_planeRadial_zero _) hs := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadOne_congr ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ j) (radialPush_postcomp hr d _ _).symm))
  · exact quadOne_congr (chart_radialPush_comp hr ga _ _)
  · exact quadOne_congr (chart_radialPush_comp hr gb _ _)
  · exact quadOne_congr (Category.id_comp _)

/-! ### Attaching in layers -/

section Layers

variable {β a b : IncreasingMap} (hβ : β.FixesNonpos) (hb : ExtendsToOrigin b)
  (h₁ : ∀ x y, β y < a x) (h₂ : ∀ x y, a y < b x) (g : Surface.plane.{u} false ⟶ puncturedPlane)

theorem quadFirstDisc_layersMu (f : Surface.plane.{u} false ⟶ Surface.plane false) (hf0)
    (g' : Surface.plane.{u} false ⟶ puncturedPlane) (h : InSeparated f g') (hs) :
    quadFirstDisc S' f hf0 g' h ≫
        (discBeside (unmarked S') markedPlane g ≫ layersMu hr β a b hβ hb h₁ h₂) =
      muQuad hr (RadialDepth.ofRadial β hβ) (g ≫ radialPunctured a) (g' ≫ radialPunctured b)
        (f ≫ planeRadial b hb)
        (toContinuousMap_comp_zero hf0 (toContinuousMap_planeRadial_zero _)) hs := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadOne_congr ((Category.id_comp _).trans (Category.id_comp _))
  · refine quadOne_congr ((Category.id_comp _).trans ?_)
    show g ≫ (radialPunctured a ≫ puncturedIncl) ≫ e =
      ((g ≫ radialPunctured a) ≫ puncturedIncl) ≫ e
    simp only [Category.assoc]
  · refine quadOne_congr ((congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_)
    show (g' ≫ puncturedIncl) ≫ planeRadial b hb ≫ e =
      ((g' ≫ radialPunctured b) ≫ puncturedIncl) ≫ e
    rw [← Category.assoc, Category.assoc g' puncturedIncl, puncturedIncl_planeRadial,
      ← Category.assoc g']
  · exact quadOne_congr ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.assoc _ _ _).symm)

theorem quadSecondDisc_layersMu (d : RadialDepth)
    (g' : Surface.plane.{u} false ⟶ puncturedPlane) (h : OutSeparated d g') (hs) :
    quadSecondDisc hr d g' h ≫
        (discBeside (unmarked S') markedPlane g ≫ layersMu hr β a b hβ hb h₁ h₂) =
      muQuad hr (d.postcomp β hβ) (g' ≫ radialPunctured β) (g ≫ radialPunctured a)
        (planeRadial b hb) (toContinuousMap_planeRadial_zero _) hs := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadOne_congr ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ j) (radialPush_postcomp hr d _ _).symm)))
  · exact quadOne_congr ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (chart_radialPush_comp hr g' _ _))
  · refine quadOne_congr ((Category.id_comp _).trans ?_)
    show g ≫ (radialPunctured a ≫ puncturedIncl) ≫ e =
      ((g ≫ radialPunctured a) ≫ puncturedIncl) ≫ e
    simp only [Category.assoc]
  · exact quadOne_congr ((Category.id_comp _).trans (Category.id_comp _))

theorem quadHalfDiscs_layersMu (ha₁ ha₂ : Surface.plane.{u} false ⟶ Surface.plane false) (hd)
    (hs) :
    quadHalfDiscs S' ha₁ ha₂ hd ≫
        (discBeside (unmarked S') markedPlane g ≫ layersMu hr β a b hβ hb h₁ h₂) =
      muQuad hr (RadialDepth.ofRadial β hβ) ((ha₁ ≫ g) ≫ radialPunctured a)
        ((ha₂ ≫ g) ≫ radialPunctured a) (planeRadial b hb)
        (toContinuousMap_planeRadial_zero _) hs := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadOne_congr ((Category.id_comp _).trans (Category.id_comp _))
  · refine quadOne_congr ?_
    show ha₁ ≫ g ≫ (radialPunctured a ≫ puncturedIncl) ≫ e =
      (((ha₁ ≫ g) ≫ radialPunctured a) ≫ puncturedIncl) ≫ e
    simp only [Category.assoc]
  · refine quadOne_congr ?_
    show ha₂ ≫ g ≫ (radialPunctured a ≫ puncturedIncl) ≫ e =
      (((ha₂ ≫ g) ≫ radialPunctured a) ≫ puncturedIncl) ≫ e
    simp only [Category.assoc]
  · exact quadOne_congr ((Category.id_comp _).trans (Category.id_comp _))

end Layers

end FactorizationHomology.Bridge

end
