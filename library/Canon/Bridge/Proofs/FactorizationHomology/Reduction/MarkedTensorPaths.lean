/-
The isotopies of the tensor law of the shift in the marked surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMuShift
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedQuadDiscs

/-!
# The isotopies of two discs shifted

Two discs attached at the marked point of the marked surface are glued one by one, exchanged, and
carried to the puncture one by one; or multiplied and shifted as one. These are the isotopies that
the two ways are made of, and two isotopies that join their middles.

* `FactorizationHomology.Bridge.RayBelow`: one disc is nearer to the origin on every common ray.
* `quadFirstPath`, `quadSecondPath`, `quadTurnPath`: one attachment glued, two discs exchanged.
* `quadInAssocPath`, `quadOutAssocPath`: two attachments made one.
* `eastJoin`, `westJoin`: two glued layers made one, east and west of the origin.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

/-! ### Separation -/

/-- On every common ray the values of the second map are nearer to the origin. -/
def RayBelow {α β : Type*} (f : α → ℂ) (g : β → ℂ) : Prop :=
  ∀ x y (k : ℝ), 0 < k → g y = k • f x → k < 1

/-- The coordinates of the values of a disc of the punctured plane. -/
abbrev discCoord (g : Surface.plane.{w + 1} false ⟶ puncturedPlane)
    (x : Surface.plane.{w + 1} false) : ℂ :=
  puncturedCoord (Hom.toContinuousMap g x)

theorem RayBelow.radialScale_ne {α β : Type*} {f : α → ℂ} {g : β → ℂ} (h : RayBelow f g)
    {a b : IncreasingMap} (hab : ∀ x, a x ≤ b x) {x : α} {y : β} (hx : f x ≠ 0) (hy : g y ≠ 0) :
    radialScale a (f x) ≠ radialScale b (g y) := fun e => by
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℝ, 0 < k ∧ g y = k • f x :=
    ⟨(Real.exp (-(b (-Real.log ‖g y‖) + Real.log ‖g y‖)))⁻¹ *
        Real.exp (-(a (-Real.log ‖f x‖) + Real.log ‖f x‖)), by positivity, by
      rw [mul_smul]
      exact (eq_inv_smul_iff₀ (Real.exp_ne_zero _)).2 e.symm⟩
  have hlt : -Real.log ‖f x‖ < -Real.log ‖g y‖ := by
    rw [hk', norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    exact neg_lt_neg (Real.log_lt_log (mul_pos hk (norm_pos_iff.2 hx))
      (mul_lt_of_lt_one_left (norm_pos_iff.2 hx) (h x y k hk hk')))
  have hd := (depth_radialScale a hx).symm.trans
    ((congrArg (fun v : ℂ => -Real.log ‖v‖) e).trans (depth_radialScale b hy))
  exact ((a.strictMono hlt).trans_le (hab _)).ne hd

theorem discsApart_radial_of_rayBelow {ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    (h : RayBelow (discCoord ga) (discCoord gb)) {a b : IncreasingMap} (hab : ∀ x, a x ≤ b x) :
    DiscsApart (ga ≫ radialPunctured a) (gb ≫ radialPunctured b) := fun x y e => by
  replace e := congrArg puncturedCoord e
  rw [Hom.toContinuousMap_comp, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
    ContinuousMap.comp_apply, puncturedCoord_radialPunctured,
    puncturedCoord_radialPunctured] at e
  exact h.radialScale_ne hab (puncturedCoord_ne_zero _) (puncturedCoord_ne_zero _) e

theorem discsApart_radial {ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    {a b : IncreasingMap} (h : ∀ x y, a y < b x) :
    DiscsApart (ga ≫ radialPunctured a) (gb ≫ radialPunctured b) := fun x y e => by
  rw [Hom.toContinuousMap_comp, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
    ContinuousMap.comp_apply] at e
  exact radialPunctured_ne h _ _ e

theorem outer_inner_radial {β b : IncreasingMap} (hβ : β.FixesNonpos) (hb : ExtendsToOrigin b)
    (h : ∀ x y, β y < b x) (f : Surface.plane.{w + 1} false ⟶ Surface.plane false) {z : ℂ}
    (hz : z ≠ 0) (v : ℂ) :
    (RadialDepth.ofRadial β hβ).map z ≠ planeComplexMap (f ≫ planeRadial b hb) v := by
  rw [planeComplexMap_comp, planeComplexMap_planeRadial, Function.comp_apply]
  intro e
  rcases eq_or_ne (planeComplexMap f v) 0 with h0 | h0
  · exact RadialDepth.map_ne_zero _ hz (e.trans (h0 ▸ radialScale_zero b))
  · exact (h _ _).ne (neg_inj.1 (Real.exp_injective (((RadialDepth.norm_map _ hz).symm.trans
      (congrArg norm e)).trans (norm_radialScale b h0))))

/-- Rings separate the punctured surface, two discs and the marked plane. -/
theorem quadSeparated_rings {β a a' b : IncreasingMap} (hβ : β.FixesNonpos)
    (hb : ExtendsToOrigin b) (ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane)
    (h₁ : ∀ x y, β y < a x) (h₁' : ∀ x y, β y < a' x) (h₂ : ∀ x y, a y < b x)
    (h₂' : ∀ x y, a' y < b x)
    (hab : DiscsApart (ga ≫ radialPunctured a) (gb ≫ radialPunctured a')) :
    QuadSeparated (RadialDepth.ofRadial β hβ) (ga ≫ radialPunctured a) (gb ≫ radialPunctured a')
      (planeRadial b hb) where
  outer_left := outSeparated_radial hβ h₁ ga
  outer_right := outSeparated_radial hβ h₁' gb
  apart := hab
  left_inner := by simpa using inSeparated_radial hb h₂ (𝟙 _) ga
  right_inner := by simpa using inSeparated_radial hb h₂' (𝟙 _) gb
  outer_inner z hz v := by
    simpa using outer_inner_radial hβ hb (fun x y => (h₁ 0 y).trans (h₂ x 0)) (𝟙 _) hz v

/-! ### One attachment glued -/

variable (S' : Surface.{w + 1} false)

/-- The later disc attached at the marked point. -/
abbrev quadFirstAttached :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedTriple (unmarked S') MarkedPointSurface.plane markedPlane :=
  quadFirstDisc S' (planeProd IncreasingMap.squeeze IncreasingMap.id)
    (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl) attachSector
    inSeparated_attachSector

/-- The later disc glued to the shrunk marked plane. -/
abbrev quadFirstGlued :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedTriple (unmarked S') MarkedPointSurface.plane markedPlane :=
  quadFirstDisc S' (planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_planeRadial_zero _) (attachSector ≫ radialPunctured IncreasingMap.squeeze)
    (inSeparated_glueDiscIn attachSector)

/-- The first stage of gluing the later disc. -/
def quadFirstPush : Path (quadFirstAttached S') (quadFirstDisc S'
    (planeProd IncreasingMap.squeeze IncreasingMap.id ≫
      planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl)
      (toContinuousMap_planeRadial_zero _))
    (attachSector ≫ radialPunctured IncreasingMap.squeeze)
    (inSeparated_radial _ squeeze_lt_innerRadial _ _)) where
  toFun t := quadFirstDisc S' (planeProd IncreasingMap.squeeze IncreasingMap.id ≫
      planeRadial (IncreasingMap.mix t IncreasingMap.id innerRadial)
        (extendsToOrigin_id.mix extendsToOrigin_innerRadial t))
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl)
      (toContinuousMap_planeRadial_zero _))
    (attachSector ≫ radialPunctured (IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze))
    (inSeparated_attachSector.radial (isInward_range_planeProd (squeeze_of_nonpos le_rfl) rfl) _
      fun _ _ h => mix_id_lt t squeeze_lt_innerRadial h)
  continuous_toFun := continuous_quadFirstDisc _ ((Surface.continuous_comp false _ _ _).comp
      (continuous_const.prodMk (continuous_planeRadial_mix _ continuous_id _ _ extendsToOrigin_id
        extendsToOrigin_innerRadial))) _ _
    ((Surface.continuous_comp false _ _ _).comp
      (continuous_const.prodMk (continuous_radialPunctured _ (continuous_mix _ _)))) _
  source' := quadFirstDisc_congr (by simp [IncreasingMap.mix_zero, planeRadial_id])
    (by simp [IncreasingMap.mix_zero, radialPunctured_id]) _ _ _ _
  target' := quadFirstDisc_congr (by simp [IncreasingMap.mix_one])
    (by simp [IncreasingMap.mix_one]) _ _ _ _

/-- The second stage of gluing the later disc. -/
def quadFirstSpread : Path (quadFirstDisc S'
    (planeProd IncreasingMap.squeeze IncreasingMap.id ≫
      planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl)
      (toContinuousMap_planeRadial_zero _))
    (attachSector ≫ radialPunctured IncreasingMap.squeeze)
    (inSeparated_radial _ squeeze_lt_innerRadial _ _)) (quadFirstGlued S') where
  toFun t := quadFirstDisc S'
    (planeProd (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id) IncreasingMap.id ≫
      planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (mix_squeeze_id_zero t) rfl)
      (toContinuousMap_planeRadial_zero _))
    (attachSector ≫ radialPunctured IncreasingMap.squeeze)
    (inSeparated_radial _ squeeze_lt_innerRadial _ _)
  continuous_toFun := continuous_quadFirstDisc _ ((Surface.continuous_comp false _ _ _).comp
    ((continuous_planeProd _ _ (continuous_mix _ _) continuous_snd).prodMk
      continuous_const)) _ _ continuous_const _
  source' := quadFirstDisc_congr (by simp [IncreasingMap.mix_zero]) rfl _ _ _ _
  target' := quadFirstDisc_congr (by simp [IncreasingMap.mix_one, planeProd_id]) rfl _ _ _ _

/-- The later disc glued to the marked plane. -/
def quadFirstPath : Path (quadFirstAttached S') (quadFirstGlued S') :=
  (quadFirstPush S').trans (quadFirstSpread S')

/-- Two discs in one, exchanged. -/
abbrev quadTurned (t : I) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedTriple (unmarked S') MarkedPointSurface.plane markedPlane :=
  quadHalfDiscs S' (planeTurned (planeProd negExp IncreasingMap.id) (π * (1 - t)))
    (planeTurned (planeProd IncreasingMap.exp IncreasingMap.id) (π * (1 - t)))
    (disjoint_planeTurned disjoint_halves _)

/-- Two discs in one, the exchanged ones carried back. -/
def quadTurnPath : Path (quadHalfDiscs S' (planeProd IncreasingMap.exp IncreasingMap.id)
      (planeProd negExp IncreasingMap.id) disjoint_halves.symm)
    (quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
      (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves) where
  toFun t := quadTurned S' t
  continuous_toFun := continuous_quadHalfDiscs _ _
    ((continuous_planeTurned _).comp (by fun_prop))
    ((continuous_planeTurned _).comp (by fun_prop)) _
  source' := quadHalfDiscs_congr (by simp [planeTurned_negExp]) (by simp [planeTurned_exp]) _ _
  target' := quadHalfDiscs_congr (by simp [planeTurned, planeRot_zero])
    (by simp [planeTurned, planeRot_zero]) _ _

/-! ### At the puncture -/

variable {S' : Surface.{w + 1} false} {S : Surface.{w + 1} false}
  {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem outSeparated_collarSqueeze :
    OutSeparated (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze)
      westAttach.{w + 1} := by
  have h := outSeparated_insPath.{w + 1} 1
  simp only [RadialDepth.mix_one, IncreasingMap.mix_one, radialPunctured_id,
    Category.comp_id] at h
  exact h

/-- The earlier disc glued to the pushed punctured surface. -/
abbrev quadSecondGlued :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedTriple (unmarked S') MarkedPointSurface.plane markedPlane :=
  quadSecondDisc hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
    (westAttach ≫ radialPunctured innerRadial)
    (outSeparated_radial fixesNonpos_squeeze squeeze_lt_innerRadial westAttach)

/-- The earlier disc attached along the collar of the puncture. -/
abbrev quadSecondAttached :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedTriple (unmarked S') MarkedPointSurface.plane markedPlane :=
  quadSecondDisc hr (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze) westAttach
    outSeparated_collarSqueeze

/-- The earlier glued disc attached along the collar. -/
def quadSecondPath : Path (quadSecondGlued hr) (quadSecondAttached hr) where
  toFun t := quadSecondDisc hr _ _ (outSeparated_insPath t)
  continuous_toFun := continuous_quadSecondDisc hr _ (RadialDepth.continuousOn_mix _ _) _
    ((Surface.continuous_comp false _ _ _).comp
      (continuous_const.prodMk (continuous_radialPunctured _ (continuous_mix _ _)))) _
  source' := quadSecondDisc_congr hr (RadialDepth.mix_zero _ _)
    (by rw [IncreasingMap.mix_zero]) _ _
  target' := quadSecondDisc_congr hr (RadialDepth.mix_one _ _)
    (by rw [IncreasingMap.mix_one, radialPunctured_id, Category.comp_id]) _ _

/-! ### Two attachments made one -/

/-- A strip of the plane east of the origin, as a disc of the punctured plane. -/
abbrev eastStrip (a : IncreasingMap) (ha : ∀ x, a x ≠ 0) :
    Surface.plane.{w + 1} false ⟶ puncturedPlane :=
  liftPunctured (planeProd a IncreasingMap.id) (planeProd_ne_zero ha)

theorem discsApart_planeProd {a b : IncreasingMap} (ha : ∀ x, a x ≠ 0) (hb : ∀ x, b x ≠ 0)
    (h : ∀ x y, b x < a y) : DiscsApart (eastStrip.{w} a ha) (eastStrip b hb) := fun x y hxy => by
  replace hxy := congrArg puncturedCoord hxy
  rw [puncturedCoord_comp, puncturedCoord_comp, liftPunctured_incl, liftPunctured_incl,
    planeComplexMap_planeProd, planeComplexMap_planeProd] at hxy
  exact (h _ _).ne (congrArg Complex.re hxy).symm

theorem eq_quadLeftDiscs_of {G : markedQuad (unmarked S') MarkedPointSurface.plane
      MarkedPointSurface.plane markedPlane ⟶ markedPair (unmarked S') markedPlane}
    {f f' : Surface.plane.{w + 1} false ⟶ Surface.plane false}
    {ga ga' gb gb' : Surface.plane.{w + 1} false ⟶ puncturedPlane} {hf0'}
    (hG : ∀ k k' kab, G = quadLeftDiscs S' f' hf0' ga' gb' k k' kab) (hf : f' = f) (ha : ga' = ga)
    (hb : gb' = gb) (hf0 h h' hab) : G = quadLeftDiscs S' f hf0 ga gb h h' hab := by
  subst hf ha hb
  exact hG _ _ _

/-- The marked plane and two strips east of the origin, along the isotopy of associativity. -/
abbrev quadInStrips (S' : Surface.{w + 1} false) (t : I) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  quadLeftDiscs S'
    (planeProd (IncreasingMap.mix t (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
      IncreasingMap.squeeze) IncreasingMap.id)
    (toContinuousMap_planeProd_zero (by simp [squeeze_of_nonpos]) rfl)
    (eastStrip (IncreasingMap.mix t beyond (IncreasingMap.exp.comp beyond))
      (fun x => (mix_assoc_ne_zero t x).2))
    (eastStrip (IncreasingMap.mix t (beyond.comp IncreasingMap.squeeze) (negExp.comp beyond))
      fun x => (mix_assoc_ne_zero t x).1)
    (inSeparated_stripEnd (fun x => (mix_assoc_ne_zero t x).2)
      fun x y => ((assocOrder_lt t x 0).1.trans (assocOrder_lt t 0 y).2).ne)
    (inSeparated_stripEnd (fun x => (mix_assoc_ne_zero t x).1)
      fun x y => (assocOrder_lt t x y).1.ne)
    (discsApart_planeProd (fun x => (mix_assoc_ne_zero t x).2)
      (fun x => (mix_assoc_ne_zero t x).1) fun x y => (assocOrder_lt t x y).2)

theorem attachSector_eq : attachSector.{w + 1} = eastStrip beyond beyond_ne_zero :=
  hom_eq_of_comp_eq puncturedIncl (attachSector_incl.trans (liftPunctured_incl _ _).symm)

/-- The two discs attached in turn at the marked point moved straight to their product. -/
def quadInAssocPath (S' : Surface.{w + 1} false) :
    Path (quadFirstAttached S' ≫ dotBeside (unmarked S'))
      (quadHalfDiscs S' (planeProd IncreasingMap.exp IncreasingMap.id)
          (planeProd negExp IncreasingMap.id) disjoint_halves.symm ≫
        dotBeside (unmarked S')) :=
  Path.cast
    { toFun := fun t => quadInStrips S' t
      continuous_toFun := continuous_quadHom (Y := markedPair (unmarked S') markedPlane) _ _ _ _ _
        continuous_const
        (((Surface.continuous_comp false _ _ _).comp ((continuous_liftPunctured _
          (continuous_planeProd _ _ (continuous_mix _ _) continuous_snd)
            (fun t => planeProd_ne_zero fun x => (mix_assoc_ne_zero t x).2)).prodMk
            continuous_const)).subtype_mk _)
        (((Surface.continuous_comp false _ _ _).comp ((continuous_liftPunctured _
          (continuous_planeProd _ _ (continuous_mix _ _) continuous_snd)
            (fun t => planeProd_ne_zero fun x => (mix_assoc_ne_zero t x).1)).prodMk
            continuous_const)).subtype_mk _)
        ((continuous_planeProd _ _ (continuous_mix _ _) continuous_snd).subtype_mk _) _ _
      source' := rfl
      target' := rfl }
    (eq_quadLeftDiscs_of (quadFirstDisc_inBeside _ _ _ _ _ _ _ _)
      (by simp [IncreasingMap.mix_zero, planeProd_comp]; rfl)
      (by simp [IncreasingMap.mix_zero, attachSector_eq])
      (hom_eq_of_comp_eq puncturedIncl (by
        rw [discThrough_incl, attachSector_incl, liftPunctured_incl, planeProd_comp,
          IncreasingMap.mix_zero]
        rfl)) _ _ _ _)
    (eq_quadLeftDiscs_of (quadHalfDiscs_inBeside _ _ _ _ _ _ _)
      (by simp [IncreasingMap.mix_one])
      (hom_eq_of_comp_eq puncturedIncl (by
        rw [Category.assoc, attachSector_incl, liftPunctured_incl, planeProd_comp,
          IncreasingMap.mix_one]
        rfl))
      (hom_eq_of_comp_eq puncturedIncl (by
        rw [Category.assoc, attachSector_incl, liftPunctured_incl, planeProd_comp,
          IncreasingMap.mix_one]
        rfl)) _ _ _ _)

theorem outSeparated_collarStrip {β a : IncreasingMap} (hβ : β.FixesNonpos)
    (h : ∀ x y, β x ≠ a y) :
    OutSeparated (collarDepth.{w + 1} β hβ)
      (planeProd.{w + 1} a IncreasingMap.id ≫ punctureCollar) := by
  intro z hz x e
  refine forget_map_push_ne punctureCollar isProperAtEnd_punctureCollar hβ
    (b := IncreasingMap.id) h (puncturedPoint z hz) x (puncturedCoord_injective ?_)
  have e' := (RadialDepth.puncturedCoord_hom (collarDepth.{w + 1} β hβ)
    (puncturedPoint.{w + 1} z hz))
  rw [hom_collarDepth, puncturedCoord_puncturedPoint, e] at e'
  exact e'

theorem discsApart_collarStrip {a b : IncreasingMap} (h : ∀ x y, a x ≠ b y) :
    DiscsApart (planeProd.{w + 1} a IncreasingMap.id ≫ punctureCollar)
      (planeProd b IncreasingMap.id ≫ punctureCollar) := fun x y hxy =>
  forget_map_planeProd_comp_ne punctureCollar (b := IncreasingMap.id) (b' := IncreasingMap.id)
    h x y hxy

/-- The pushed punctured surface and two strips of its collar, along the isotopy of
associativity. -/
abbrev quadOutStrips (t : I) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  quadRightDiscs hr
    (collarDepth.{w + 1} (IncreasingMap.mix t
        (IncreasingMap.squeeze.comp IncreasingMap.squeeze) IncreasingMap.squeeze)
      ((fixesNonpos_squeeze.comp fixesNonpos_squeeze).mix fixesNonpos_squeeze t))
    (planeProd (IncreasingMap.mix t (beyond.comp IncreasingMap.squeeze) (negExp.comp beyond))
      IncreasingMap.id ≫ punctureCollar)
    (planeProd (IncreasingMap.mix t beyond (IncreasingMap.exp.comp beyond)) IncreasingMap.id ≫
      punctureCollar)
    (outSeparated_collarStrip _ fun x y => (assocOrder_lt t x y).1.ne)
    (outSeparated_collarStrip _
      fun x y => ((assocOrder_lt t x 0).1.trans (assocOrder_lt t 0 y).2).ne)
    (discsApart_collarStrip fun x y => (assocOrder_lt t x y).2.ne)

theorem stripOut_eq (a : IncreasingMap) :
    (planeProd.{w + 1} a IncreasingMap.id ≫ punctureCollar) ≫ punctureChart hr =
      planeProd a IncreasingMap.id ≫ chartCollar hr :=
  Category.assoc _ _ _

theorem radialPush_collar (β : IncreasingMap) (hβ : β.FixesNonpos) :
    radialPush hr (collarDepth.{w + 1} β hβ) =
      Surface.push (chartCollar hr) (isProperAtEnd_chartCollar hr) β hβ :=
  radialPush_collarDepth hr (chartCollar_comp hr) (isProperAtEnd_chartCollar hr) β hβ

/-- The two discs attached in turn at the puncture moved straight to their product. -/
def quadOutAssocPath :
    Path (quadSecondAttached hr ≫ insBeside hr markedPlane)
      (quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
          (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves ≫
        insBeside hr markedPlane) :=
  Path.cast
    { toFun := fun t => quadOutStrips hr t
      continuous_toFun := continuous_quadHom (Y := markedPair (unmarked S') markedPlane) _ _ _ _ _
        (((continuous_unmarkedFunctor_map _ _).comp
          (continuous_push (chartCollar hr) (isProperAtEnd_chartCollar hr) _ _
            (continuous_mix _ _))).congr
          fun t => congrArg unmarkedFunctor.map (radialPush_collar hr _ _).symm)
        ((continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
          ((Mfld2Op.continuous_planeProd_mix_comp _ _ _).prodMk continuous_const)))
        ((continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
          ((Mfld2Op.continuous_planeProd_mix_comp _ _ _).prodMk continuous_const)))
        continuous_const _ _
      source' := rfl
      target' := rfl }
    (by
      obtain ⟨e₀, e₁⟩ := insHom_components hr
      refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
      fin_cases i
      · refine quadInr_congr ((congrArg₂ (· ≫ ·) e₀ e₀).trans ?_)
        refine (Surface.push_comp _ _ _ _ _ _).trans ?_
        show _ = radialPush hr _
        rw [radialPush_collar]
        simp [IncreasingMap.mix_zero]
      · refine quadInr_congr ((congrArg₂ (· ≫ ·) e₁ e₀).trans ?_)
        show _ = (planeProd _ _ ≫ punctureCollar) ≫ punctureChart hr
        rw [stripOut_eq, Category.assoc, Surface.comp_push, ← Category.assoc, planeProd_comp,
          IncreasingMap.mix_zero]
        rfl
      · refine quadInr_congr ((Category.id_comp _).trans (e₁.trans ?_))
        show _ = (planeProd _ _ ≫ punctureCollar) ≫ punctureChart hr
        rw [stripOut_eq, IncreasingMap.mix_zero]
      · exact quadInr_congr (Category.id_comp _))
    (by
      obtain ⟨e₀, e₁⟩ := insHom_components hr
      refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
      fin_cases i
      · refine quadInr_congr ((Category.id_comp _).trans (e₀.trans ?_))
        show _ = radialPush hr _
        rw [radialPush_collar]
        simp [IncreasingMap.mix_one]
      · refine quadInr_congr ((congrArg (_ ≫ ·) e₁).trans ?_)
        show planeProd negExp IncreasingMap.id ≫ planeProd beyond IncreasingMap.id ≫
          chartCollar hr =
          (planeProd _ IncreasingMap.id ≫ punctureCollar) ≫ punctureChart hr
        rw [stripOut_eq, IncreasingMap.mix_one, ← Category.assoc, planeProd_comp]
        rfl
      · refine quadInr_congr ((congrArg (_ ≫ ·) e₁).trans ?_)
        show planeProd IncreasingMap.exp IncreasingMap.id ≫ planeProd beyond IncreasingMap.id ≫
          chartCollar hr =
          (planeProd _ IncreasingMap.id ≫ punctureCollar) ≫ punctureChart hr
        rw [stripOut_eq, IncreasingMap.mix_one, ← Category.assoc, planeProd_comp]
        rfl
      · exact quadInr_congr (Category.id_comp _))

/-! ### Two layers made one -/

theorem RadialDepth.map_comp_map (d d' : RadialDepth) {z : ℂ} (hz : z ≠ 0) :
    (d.comp d').map z = d'.map (d.map z) := by
  have h := congrArg (fun f => puncturedCoord (Hom.toContinuousMap f (puncturedPoint.{0} z hz)))
    (d.hom_comp d')
  simp only [Hom.toContinuousMap_comp, ContinuousMap.comp_apply] at h
  simpa using h

theorem QuadSeparated.congr_depth {d d' : RadialDepth}
    {ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    {f : Surface.plane.{w + 1} false ⟶ Surface.plane false}
    (hd : ∀ z, z ≠ 0 → d.depth z = d'.depth z) (h : QuadSeparated d ga gb f) :
    QuadSeparated d' ga gb f := by
  have hm : ∀ z, z ≠ 0 → d'.map z = d.map z := fun z hz => by
    rw [RadialDepth.map, RadialDepth.map, RadialDepth.factor, RadialDepth.factor, hd z hz]
  exact ⟨fun z hz x e => h.outer_left z hz x ((hm z hz).symm.trans e),
    fun z hz x e => h.outer_right z hz x ((hm z hz).symm.trans e), h.apart, h.left_inner,
    h.right_inner, fun z hz v e => h.outer_inner z hz v ((hm z hz).symm.trans e)⟩

theorem discCoord_east (a : IncreasingMap) (x : Surface.plane.{w + 1} false) :
    discCoord (planeProd.{w + 1} a IncreasingMap.id ≫ attachSector) x =
      ⟨beyond (a (planeCoords.symm (ModelDisk.toPlane x)).re),
        (planeCoords.symm (ModelDisk.toPlane x)).im⟩ := by
  rw [discCoord, puncturedCoord_comp, Category.assoc, attachSector_incl, planeComplexMap_comp,
    Function.comp_apply, planeComplexMap_planeProd, planeComplexMap_planeProd]
  rfl

theorem discCoord_west (a : IncreasingMap) (x : Surface.plane.{w + 1} false) :
    discCoord (planeProd.{w + 1} a IncreasingMap.id ≫ westAttach) x =
      ⟨-Real.exp (-(beyond (a (planeCoords.symm (ModelDisk.toPlane x)).re) +
          (planeCoords.symm (ModelDisk.toPlane x)).im ^ 2)),
        Real.exp (-(beyond (a (planeCoords.symm (ModelDisk.toPlane x)).re) +
          (planeCoords.symm (ModelDisk.toPlane x)).im ^ 2)) *
            Real.arctan (planeCoords.symm (ModelDisk.toPlane x)).im⟩ := by
  rw [discCoord, puncturedCoord_comp, westAttach, Category.assoc, Category.assoc,
    punctureCollar_incl, planeComplexMap_comp, planeComplexMap_comp, Function.comp_apply,
    Function.comp_apply, planeComplexMap_planeProd, planeComplexMap_planeProd,
    planeComplexMap_punctureMap]
  rfl

theorem rayBelow_attachSector {a b : IncreasingMap} (h : ∀ x y, b x < a y) :
    RayBelow (discCoord (planeProd.{w + 1} a IncreasingMap.id ≫ attachSector))
      (discCoord (planeProd.{w + 1} b IncreasingMap.id ≫ attachSector)) := by
  intro x y k _ hxy
  rw [discCoord_east, discCoord_east] at hxy
  have e : beyond (b (planeCoords.symm (ModelDisk.toPlane y)).re) =
      k * beyond (a (planeCoords.symm (ModelDisk.toPlane x)).re) :=
    (congrArg Complex.re hxy).trans (by simp)
  have hlt := beyond.strictMono (h (planeCoords.symm (ModelDisk.toPlane y)).re
    (planeCoords.symm (ModelDisk.toPlane x)).re)
  have h0 := zero_lt_two.trans (two_lt_beyond (a (planeCoords.symm (ModelDisk.toPlane x)).re))
  nlinarith

theorem rayBelow_westAttach {a b : IncreasingMap} (h : ∀ x y, a x < b y) :
    RayBelow (discCoord (planeProd.{w + 1} a IncreasingMap.id ≫ westAttach))
      (discCoord (planeProd.{w + 1} b IncreasingMap.id ≫ westAttach)) := by
  intro x y k hk hxy
  rw [discCoord_west, discCoord_west] at hxy
  set z := planeCoords.symm (ModelDisk.toPlane x)
  set v := planeCoords.symm (ModelDisk.toPlane y)
  have e : -Real.exp (-(beyond (b v.re) + v.im ^ 2)) =
      k * -Real.exp (-(beyond (a z.re) + z.im ^ 2)) := (congrArg Complex.re hxy).trans (by simp)
  have e' : Real.exp (-(beyond (b v.re) + v.im ^ 2)) * Real.arctan v.im =
      k * (Real.exp (-(beyond (a z.re) + z.im ^ 2)) * Real.arctan z.im) :=
    (congrArg Complex.im hxy).trans (by simp)
  have him : v.im = z.im := by
    refine Real.arctan_injective (mul_left_cancel₀
      (Real.exp_ne_zero (-(beyond (b v.re) + v.im ^ 2))) ?_)
    linear_combination e' + Real.arctan z.im * e
  rw [him] at e
  have hlt : Real.exp (-(beyond (b v.re) + z.im ^ 2)) < Real.exp (-(beyond (a z.re) + z.im ^ 2)) :=
    Real.exp_lt_exp.2 (by linarith [beyond.strictMono (h z.re v.re)])
  nlinarith [Real.exp_pos (-(beyond (a z.re) + z.im ^ 2))]

theorem three_layers_east (x y : ℝ) :
    IncreasingMap.squeeze y < IncreasingMap.squeeze.comp innerRadial x ∧
      IncreasingMap.squeeze.comp innerRadial y <
        IncreasingMap.squeeze.comp (innerRadial.comp innerRadial) x ∧
      IncreasingMap.squeeze.comp (innerRadial.comp innerRadial) y <
        innerRadial.comp (innerRadial.comp innerRadial) x ∧
      IncreasingMap.squeeze.comp innerRadial y < innerRadial.comp innerRadial x := by
  simp only [IncreasingMap.comp_apply]
  have h2 : ∀ v, IncreasingMap.squeeze v < innerRadial (innerRadial v) := fun v =>
    squeeze_lt_innerRadial _ _
  exact ⟨squeeze_lt_innerRadial _ _, innerRadial.strictMono (squeeze_lt_innerRadial _ _),
    innerRadial.strictMono (innerRadial.strictMono (squeeze_lt_innerRadial _ _)),
    innerRadial.strictMono (squeeze_lt_innerRadial _ _)⟩

theorem three_layers_west (x y : ℝ) :
    IncreasingMap.squeeze.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze) y <
        innerRadial.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze) x ∧
      innerRadial.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze) y <
        innerRadial.comp IncreasingMap.squeeze x ∧
      innerRadial.comp IncreasingMap.squeeze y < innerRadial x ∧
      IncreasingMap.squeeze.comp IncreasingMap.squeeze y <
        innerRadial.comp IncreasingMap.squeeze x := by
  simp only [IncreasingMap.comp_apply]
  exact ⟨IncreasingMap.squeeze.strictMono (IncreasingMap.squeeze.strictMono
      (squeeze_lt_innerRadial _ _)),
    IncreasingMap.squeeze.strictMono (squeeze_lt_innerRadial _ _), squeeze_lt_innerRadial _ _,
    IncreasingMap.squeeze.strictMono (squeeze_lt_innerRadial _ _)⟩

theorem mix_le_mix {a a' b b' : IncreasingMap} (h : ∀ x, a x ≤ b x) (h' : ∀ x, a' x ≤ b' x) (t : I)
    (x : ℝ) : IncreasingMap.mix t a a' x ≤ IncreasingMap.mix t b b' x := by
  simp only [IncreasingMap.mix_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left (h x) (by linarith [t.2.2]))
    (mul_le_mul_of_nonneg_left (h' x) t.2.1)

theorem negExp_lt_exp (x y : ℝ) : negExp x < IncreasingMap.exp y :=
  (negExp_neg x).trans (IncreasingMap.exp_pos y)

theorem lt_mix_of_lt {a b c : IncreasingMap} (h : ∀ x y, a y < b x) (h' : ∀ x y, a y < c x)
    (t : I) (x y : ℝ) : a y < IncreasingMap.mix t b c x := by
  have := mix_lt_mix h h' t x y
  rw [IncreasingMap.mix_apply, ← add_mul, sub_add_cancel, one_mul] at this
  exact this

theorem le_mix_of_le {a b c : IncreasingMap} (h : ∀ x, a x ≤ b x) (h' : ∀ x, a x ≤ c x) (t : I)
    (x : ℝ) : a x ≤ IncreasingMap.mix t b c x := by
  have := mix_le_mix h h' t x
  rw [IncreasingMap.mix_apply, ← add_mul, sub_add_cancel, one_mul] at this
  exact this

theorem mix_lt_of_lt {a b c : IncreasingMap} (h : ∀ x y, a y < c x) (h' : ∀ x y, b y < c x)
    (t : I) (x y : ℝ) : IncreasingMap.mix t a b y < c x := by
  have := mix_lt_mix h h' t x y
  rw [IncreasingMap.mix_apply, IncreasingMap.mix_apply, ← add_mul, sub_add_cancel, one_mul] at this
  exact this

theorem mix_le_of_le {a b c : IncreasingMap} (h : ∀ x, a x ≤ c x) (h' : ∀ x, b x ≤ c x) (t : I)
    (x : ℝ) : IncreasingMap.mix t a b x ≤ c x := by
  have := mix_le_mix h h' t x
  rw [IncreasingMap.mix_apply, IncreasingMap.mix_apply, ← add_mul, sub_add_cancel, one_mul] at this
  exact this

theorem planeRadial_congr' {a a' : IncreasingMap} (h : a = a') (ha : ExtendsToOrigin a)
    (ha' : ExtendsToOrigin a') : planeRadial.{w + 1} a ha = planeRadial a' ha' := by
  subst h
  rfl

theorem continuousOn_depth_const {T : Type*} [TopologicalSpace T] (d : RadialDepth) :
    ContinuousOn (fun q : T × ℂ => d.depth q.2) (univ ×ˢ {0}ᶜ) :=
  ContinuousOn.comp (g := d.depth)
    (fun z hz => (d.contDiffAt z hz).continuousAt.continuousWithinAt) continuousOn_snd
    fun _ hq => hq.2

theorem continuous_stripRadial {T : Type*} [TopologicalSpace T] {a b : T → IncreasingMap}
    (g : Surface.plane.{w + 1} false ⟶ puncturedPlane)
    (ha : Continuous fun q : T × ℝ => a q.1 q.2) (hb : Continuous fun q : T × ℝ => b q.1 q.2) :
    Continuous fun t => (planeProd (a t) IncreasingMap.id ≫ g) ≫ radialPunctured (b t) :=
  (Surface.continuous_comp false _ _ _).comp
    (((Surface.continuous_comp false _ _ _).comp
      ((continuous_planeProd _ _ ha continuous_snd).prodMk continuous_const)).prodMk
        (continuous_radialPunctured _ hb))

/-- The two outer rings of the east join: the discs moved to the halves. -/
abbrev eastHalves (t : I) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedOne (ofChart e) :=
  muQuad hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
    ((planeProd (IncreasingMap.mix t IncreasingMap.id IncreasingMap.exp) IncreasingMap.id ≫
      attachSector) ≫ radialPunctured (IncreasingMap.squeeze.comp innerRadial))
    ((planeProd (IncreasingMap.mix t IncreasingMap.id negExp) IncreasingMap.id ≫
      attachSector) ≫ radialPunctured (IncreasingMap.squeeze.comp (innerRadial.comp innerRadial)))
    (planeRadial (innerRadial.comp (innerRadial.comp innerRadial))
      (extendsToOrigin_innerRadial.comp
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)))
    (toContinuousMap_planeRadial_zero _)
    (quadSeparated_rings _ _ _ _ (fun x y => (three_layers_east x y).1)
      (fun x y => (three_layers_east 0 y).1.trans (three_layers_east x 0).2.1)
      (fun x y => (three_layers_east 0 y).2.1.trans (three_layers_east x 0).2.2.1)
      (fun x y => (three_layers_east x y).2.2.1)
      (discsApart_radial fun x y => (three_layers_east x y).2.1))

/-- The rings of the east join made one. -/
abbrev eastRings (t : I) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedOne (ofChart e) :=
  muQuad hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
    ((planeProd IncreasingMap.exp IncreasingMap.id ≫ attachSector) ≫
      radialPunctured (IncreasingMap.squeeze.comp innerRadial))
    ((planeProd negExp IncreasingMap.id ≫ attachSector) ≫ radialPunctured (IncreasingMap.mix t
      (IncreasingMap.squeeze.comp (innerRadial.comp innerRadial))
      (IncreasingMap.squeeze.comp innerRadial)))
    (planeRadial (IncreasingMap.mix t (innerRadial.comp (innerRadial.comp innerRadial))
        (innerRadial.comp innerRadial))
      ((extendsToOrigin_innerRadial.comp
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)).mix
          (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial) t))
    (toContinuousMap_planeRadial_zero _)
    (quadSeparated_rings _ _ _ _ (fun x y => (three_layers_east x y).1)
      (lt_mix_of_lt (fun x y => (three_layers_east 0 y).1.trans (three_layers_east x 0).2.1)
        (fun x y => (three_layers_east x y).1) t)
      (lt_mix_of_lt (fun x y => (three_layers_east 0 y).2.1.trans (three_layers_east x 0).2.2.1)
        (fun x y => (three_layers_east x y).2.2.2) t)
      (mix_lt_mix (fun x y => (three_layers_east x y).2.2.1)
        (fun x y => (three_layers_east x y).2.2.2) t)
      (discsApart_radial_of_rayBelow (rayBelow_attachSector negExp_lt_exp)
        (le_mix_of_le (fun x => ((three_layers_east x x).2.1).le) (fun _ => le_rfl) t)))

/-- The rings of the west join: the discs moved to the halves. -/
abbrev westHalves (t : I) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedOne (ofChart e) :=
  muQuad hr (RadialDepth.ofRadial
      (IncreasingMap.squeeze.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
      (fixesNonpos_squeeze.comp (fixesNonpos_squeeze.comp fixesNonpos_squeeze)))
    ((planeProd (IncreasingMap.mix t IncreasingMap.id negExp) IncreasingMap.id ≫ westAttach) ≫
      radialPunctured (innerRadial.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze)))
    ((planeProd (IncreasingMap.mix t IncreasingMap.id IncreasingMap.exp) IncreasingMap.id ≫
      westAttach) ≫ radialPunctured (innerRadial.comp IncreasingMap.squeeze))
    (planeRadial innerRadial extendsToOrigin_innerRadial) (toContinuousMap_planeRadial_zero _)
    (quadSeparated_rings _ _ _ _ (fun x y => (three_layers_west x y).1)
      (fun x y => (three_layers_west 0 y).1.trans (three_layers_west x 0).2.1)
      (fun x y => (three_layers_west 0 y).2.1.trans (three_layers_west x 0).2.2.1)
      (fun x y => (three_layers_west x y).2.2.1)
      (discsApart_radial fun x y => (three_layers_west x y).2.1))

/-- The rings of the west join made one. -/
abbrev westRings (t : I) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedOne (ofChart e) :=
  muQuad hr (RadialDepth.ofRadial (IncreasingMap.mix t
      (IncreasingMap.squeeze.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
      (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
      ((fixesNonpos_squeeze.comp (fixesNonpos_squeeze.comp fixesNonpos_squeeze)).mix
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze) t))
    ((planeProd negExp IncreasingMap.id ≫ westAttach) ≫ radialPunctured (IncreasingMap.mix t
      (innerRadial.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
      (innerRadial.comp IncreasingMap.squeeze)))
    ((planeProd IncreasingMap.exp IncreasingMap.id ≫ westAttach) ≫
      radialPunctured (innerRadial.comp IncreasingMap.squeeze))
    (planeRadial innerRadial extendsToOrigin_innerRadial) (toContinuousMap_planeRadial_zero _)
    (quadSeparated_rings _ _ _ _
      (mix_lt_mix (fun x y => (three_layers_west x y).1)
        (fun x y => (three_layers_west x y).2.2.2) t)
      (mix_lt_of_lt (fun x y => (three_layers_west 0 y).1.trans (three_layers_west x 0).2.1)
        (fun x y => (three_layers_west x y).2.2.2) t)
      (mix_lt_of_lt (fun x y => (three_layers_west 0 y).2.1.trans (three_layers_west x 0).2.2.1)
        (fun x y => (three_layers_west x y).2.2.1) t)
      (fun x y => (three_layers_west x y).2.2.1)
      (discsApart_radial_of_rayBelow (rayBelow_westAttach negExp_lt_exp)
        (mix_le_of_le (fun x => ((three_layers_west x x).2.1).le) (fun _ => le_rfl) t)))

theorem quadFirstGlued_glue :
    quadFirstGlued S' ≫ muGlue hr (inDiscGlue attachSector) = eastHalves hr 0 := by
  refine ((congrArg (fun F => quadFirstGlued S' ≫ (F ≫ glueMu hr))
    (discBeside_glueInBesideSurface S' attachSector)).trans (Category.assoc _ _ _).symm).trans ?_
  refine ((congrArg (· ≫ glueMu hr) (quadFirstDisc_inBeside _ _ _ _ _ _ _ _ ?_ ?_ ?_)).trans
    (quadLeftDiscs_glueMu hr _ _ _ _ _ _ _ ?_)).trans
      (muQuad_congr hr (fun _ _ => rfl) ?_ ?_ ?_ _ _ _ _)
  · exact inSeparated_radial _ squeeze_lt_innerRadial _ _
  · rw [discThrough_planeRadial, Category.assoc, ← radialPunctured_comp]
    rw [← planeRadial_comp]
    simpa using inSeparated_radial (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
      (fun x y => (three_layers_east x y).2.2.2) (𝟙 _) attachSector
  · rw [discThrough_planeRadial, Category.assoc, ← radialPunctured_comp]
    exact discsApart_radial fun x y => squeeze_lt_innerRadial (IncreasingMap.squeeze x) y
  · rw [discThrough_planeRadial, Category.assoc, Category.assoc, ← radialPunctured_comp,
      Category.assoc, ← radialPunctured_comp, ← planeRadial_comp, ← planeRadial_comp]
    exact quadSeparated_rings _ _ _ _ (fun x y => (three_layers_east x y).1)
      (fun x y => (three_layers_east 0 y).1.trans (three_layers_east x 0).2.1)
      (fun x y => (three_layers_east 0 y).2.1.trans (three_layers_east x 0).2.2.1)
      (fun x y => (three_layers_east x y).2.2.1)
      (discsApart_radial fun x y => (three_layers_east x y).2.1)
  · rw [mix_zero, planeProd_id, Category.id_comp, Category.assoc, ← radialPunctured_comp]
  · rw [mix_zero, planeProd_id, Category.id_comp, discThrough_planeRadial, Category.assoc,
      Category.assoc, ← radialPunctured_comp, ← radialPunctured_comp]
  · rw [← planeRadial_comp, ← planeRadial_comp]
    rfl

theorem quadHalves_glueIn :
    quadHalfDiscs S' (planeProd IncreasingMap.exp IncreasingMap.id)
        (planeProd negExp IncreasingMap.id) disjoint_halves.symm ≫
      muGlue hr (inDiscGlue attachSector) = eastRings hr 1 := by
  refine ((congrArg (fun F => quadHalfDiscs S' (planeProd IncreasingMap.exp IncreasingMap.id)
      (planeProd negExp IncreasingMap.id) disjoint_halves.symm ≫ (F ≫ glueMu hr))
    (discBeside_glueInBesideSurface S' attachSector)).trans (Category.assoc _ _ _).symm).trans ?_
  refine ((congrArg (· ≫ glueMu hr) (quadHalfDiscs_inBeside _ _ _ _ _ _ _ ?_ ?_ ?_)).trans
    (quadLeftDiscs_glueMu hr _ _ _ _ _ _ _ ?_)).trans
      (muQuad_congr hr (fun _ _ => rfl) ?_ ?_ ?_ _ _ _ _)
  · rw [← Category.assoc]
    simpa using inSeparated_radial extendsToOrigin_innerRadial squeeze_lt_innerRadial (𝟙 _)
      (planeProd IncreasingMap.exp IncreasingMap.id ≫ attachSector)
  · rw [← Category.assoc]
    simpa using inSeparated_radial extendsToOrigin_innerRadial squeeze_lt_innerRadial (𝟙 _)
      (planeProd negExp IncreasingMap.id ≫ attachSector)
  · rw [← Category.assoc, ← Category.assoc]
    exact discsApart_radial_of_rayBelow (rayBelow_attachSector negExp_lt_exp) fun _ => le_rfl
  · rw [← Category.assoc, ← Category.assoc (planeProd negExp IncreasingMap.id), Category.assoc,
      ← radialPunctured_comp, Category.assoc (planeProd negExp IncreasingMap.id ≫ attachSector),
      ← radialPunctured_comp, ← planeRadial_comp]
    exact quadSeparated_rings _ _ _ _ (fun x y => (three_layers_east x y).1)
      (fun x y => (three_layers_east x y).1) (fun x y => (three_layers_east x y).2.2.2)
      (fun x y => (three_layers_east x y).2.2.2)
      (discsApart_radial_of_rayBelow (rayBelow_attachSector negExp_lt_exp) fun _ => le_rfl)
  · rw [← Category.assoc, Category.assoc, ← radialPunctured_comp]
  · rw [← Category.assoc, Category.assoc, ← radialPunctured_comp, mix_one]
  · rw [← planeRadial_comp]
    exact planeRadial_congr' (mix_one _ _).symm _ _

theorem eastRings_zero : eastHalves hr 1 = eastRings hr 0 :=
  muQuad_congr hr (fun _ _ => rfl) (by rw [mix_one]) (by rw [mix_one, mix_zero])
    (planeRadial_congr' (mix_zero _ _).symm _ _) _ _ _ _

theorem westRings_zero : westHalves hr 1 = westRings hr 0 :=
  muQuad_congr hr (fun z _ => by simp [RadialDepth.ofRadial, mix_zero])
    (by rw [mix_one, mix_zero]) (by rw [mix_one]) rfl
    _ _ _ _

theorem continuous_const_map {T : Type*} [TopologicalSpace T] (a : IncreasingMap) :
    Continuous fun q : T × ℝ => a q.2 :=
  a.differentiable.continuous.comp continuous_snd

theorem continuous_eastHalves : Continuous (eastHalves hr) :=
  continuous_muQuad hr _ (continuousOn_depth_const _) _ _
    (continuous_stripRadial _ (continuous_mix _ _) (continuous_const_map _))
    (continuous_stripRadial _ (continuous_mix _ _) (continuous_const_map _)) _ continuous_const _ _

theorem continuous_eastRings : Continuous (eastRings hr) :=
  continuous_muQuad hr _ (continuousOn_depth_const _) _ _ continuous_const
    (continuous_stripRadial _ (continuous_const_map _) (continuous_mix _ _)) _
    (continuous_planeRadial_mix _ continuous_id _ _
      (extendsToOrigin_innerRadial.comp
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial))
      (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)) _ _

theorem continuous_westHalves : Continuous (westHalves hr) :=
  continuous_muQuad hr _ (continuousOn_depth_const _) _ _
    (continuous_stripRadial _ (continuous_mix _ _) (continuous_const_map _))
    (continuous_stripRadial _ (continuous_mix _ _) (continuous_const_map _)) _ continuous_const _ _

theorem continuous_westRings : Continuous (westRings hr) :=
  continuous_muQuad hr _ ((RadialDepth.continuousOn_mix
      (RadialDepth.ofRadial (IncreasingMap.squeeze.comp
          (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
        (fixesNonpos_squeeze.comp (fixesNonpos_squeeze.comp fixesNonpos_squeeze)))
      (RadialDepth.ofRadial (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze))).congr
          fun q _ => by simp [RadialDepth.ofRadial]) _ _
    (continuous_stripRadial _ (continuous_const_map _) (continuous_mix _ _)) continuous_const _
    continuous_const _ _

/-- Two glued layers at the marked point made one ring of two halves. -/
def eastJoin : Path (quadFirstGlued S' ≫ muGlue hr (inDiscGlue attachSector))
    (quadHalfDiscs S' (planeProd IncreasingMap.exp IncreasingMap.id)
        (planeProd negExp IncreasingMap.id) disjoint_halves.symm ≫
      muGlue hr (inDiscGlue attachSector)) :=
  (((⟨⟨eastHalves hr, continuous_eastHalves hr⟩, rfl, rfl⟩ :
      Path (eastHalves hr 0) (eastHalves hr 1))).trans
    ((⟨⟨eastRings hr, continuous_eastRings hr⟩, rfl, rfl⟩ :
      Path (eastRings hr 0) (eastRings hr 1)).cast (eastRings_zero hr) rfl)).cast
    (quadFirstGlued_glue hr) (quadHalves_glueIn hr)

theorem hom_ofRadial_squeeze :
    (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze).hom.{w + 1} =
      radialPunctured IncreasingMap.squeeze :=
  RadialDepth.hom_ofRadial _ _

theorem comp_ofRadial_squeeze_depth {z : ℂ} (hz : z ≠ 0) :
    (((RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze).comp
        (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)).postcomp
          IncreasingMap.squeeze fixesNonpos_squeeze).depth z =
      (RadialDepth.ofRadial
        (IncreasingMap.squeeze.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
        (fixesNonpos_squeeze.comp (fixesNonpos_squeeze.comp fixesNonpos_squeeze))).depth z := by
  show IncreasingMap.squeeze ((RadialDepth.comp _ _).depth z) = _
  rw [RadialDepth.comp_depth _ _ hz]
  show IncreasingMap.squeeze (IncreasingMap.squeeze (-Real.log ‖RadialDepth.map _ z‖)) = _
  rw [RadialDepth.norm_map _ hz, Real.log_exp, neg_neg]
  rfl

theorem quadSecondGlued_glue :
    quadSecondGlued hr ≫ muGlue hr (outDiscGlue hr westAttach) = westHalves hr 0 := by
  refine ((congrArg (fun F => quadSecondGlued hr ≫ (F ≫ glueMu hr))
    (discBeside_glueOutBesideMarked hr westAttach)).trans (Category.assoc _ _ _).symm).trans ?_
  refine ((congrArg (· ≫ glueMu hr) (quadSecondDisc_outBeside hr _ _ _ _ _ _ ?_ ?_ ?_)).trans
    (quadRightDiscs_glueMu hr _ _ _ _ _ _ ?_)).trans
      (muQuad_congr hr (fun z hz => comp_ofRadial_squeeze_depth hz) ?_ ?_ rfl _ _ _ _)
  · intro z hz x e
    rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, RadialDepth.puncturedCoord_hom] at e
    exact outSeparated_radial fixesNonpos_squeeze squeeze_lt_innerRadial westAttach z hz x
      (RadialDepth.injOn_map _ (RadialDepth.map_ne_zero _ hz) (puncturedCoord_ne_zero _)
        ((RadialDepth.map_comp_map _ _ hz).symm.trans e))
  · intro z hz x e
    exact outSeparated_radial fixesNonpos_squeeze squeeze_lt_innerRadial westAttach _
      (RadialDepth.map_ne_zero _ hz) x ((RadialDepth.map_comp_map _ _ hz).symm.trans e)
  · rw [hom_ofRadial_squeeze, Category.assoc, ← radialPunctured_comp]
    exact discsApart_radial fun x y => squeeze_lt_innerRadial x (innerRadial y)
  · rw [hom_ofRadial_squeeze, Category.assoc, Category.assoc, ← radialPunctured_comp,
      ← radialPunctured_comp, Category.assoc westAttach, ← radialPunctured_comp]
    refine QuadSeparated.congr_depth (fun z hz => (comp_ofRadial_squeeze_depth hz).symm) ?_
    exact quadSeparated_rings _ _ _ _ (fun x y => (three_layers_west x y).1)
      (fun x y => (three_layers_west 0 y).1.trans (three_layers_west x 0).2.1)
      (fun x y => (three_layers_west 0 y).2.1.trans (three_layers_west x 0).2.2.1)
      (fun x y => (three_layers_west x y).2.2.1)
      (discsApart_radial fun x y => (three_layers_west x y).2.1)
  · rw [mix_zero, planeProd_id, Category.id_comp, hom_ofRadial_squeeze, Category.assoc,
      Category.assoc, ← radialPunctured_comp, ← radialPunctured_comp]
  · rw [mix_zero, planeProd_id, Category.id_comp, Category.assoc, ← radialPunctured_comp]

theorem quadHalves_glueOut :
    quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
        (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves ≫
      muGlue hr (outDiscGlue hr westAttach) = westRings hr 1 := by
  refine ((congrArg (fun F => quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
      (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves ≫ (F ≫ glueMu hr))
    (discBeside_glueOutBesideMarked hr westAttach)).trans (Category.assoc _ _ _).symm).trans ?_
  refine ((congrArg (· ≫ glueMu hr) (quadHalfDiscs_outBeside hr _ _ _ _ _ _ ?_ ?_ ?_)).trans
    (quadRightDiscs_glueMu hr _ _ _ _ _ _ ?_)).trans
      (muQuad_congr hr ?_ ?_ ?_ rfl _ _ _ _)
  · rw [← Category.assoc]
    exact outSeparated_radial fixesNonpos_squeeze squeeze_lt_innerRadial _
  · rw [← Category.assoc]
    exact outSeparated_radial fixesNonpos_squeeze squeeze_lt_innerRadial _
  · rw [← Category.assoc, ← Category.assoc]
    exact discsApart_radial_of_rayBelow (rayBelow_westAttach negExp_lt_exp) fun _ => le_rfl
  · rw [← Category.assoc, ← Category.assoc (planeProd IncreasingMap.exp IncreasingMap.id),
      Category.assoc, ← radialPunctured_comp,
      Category.assoc (planeProd IncreasingMap.exp IncreasingMap.id ≫ westAttach),
      ← radialPunctured_comp]
    exact quadSeparated_rings (fixesNonpos_squeeze.comp fixesNonpos_squeeze) _ _ _
      (fun x y => (three_layers_west x y).2.2.2) (fun x y => (three_layers_west x y).2.2.2)
      (fun x y => (three_layers_west x y).2.2.1) (fun x y => (three_layers_west x y).2.2.1)
      (discsApart_radial_of_rayBelow (rayBelow_westAttach negExp_lt_exp) fun _ => le_rfl)
  · intro z _
    simp [RadialDepth.ofRadial, RadialDepth.postcomp, mix_one]
  · rw [← Category.assoc, Category.assoc, ← radialPunctured_comp, mix_one]
  · rw [← Category.assoc, Category.assoc, ← radialPunctured_comp]

/-- Two glued layers at the puncture made one ring of two halves. -/
def westJoin : Path (quadSecondGlued hr ≫ muGlue hr (outDiscGlue hr westAttach))
    (quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
        (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves ≫
      muGlue hr (outDiscGlue hr westAttach)) :=
  (((⟨⟨westHalves hr, continuous_westHalves hr⟩, rfl, rfl⟩ :
      Path (westHalves hr 0) (westHalves hr 1))).trans
    ((⟨⟨westRings hr, continuous_westRings hr⟩, rfl, rfl⟩ :
      Path (westRings hr 0) (westRings hr 1)).cast (westRings_zero hr) rfl)).cast
    (quadSecondGlued_glue hr) (quadHalves_glueOut hr)

/-! ### The parts of the two ways -/

/-- The glued disc at the marked point carried to the puncture: the middle of the shift. -/
abbrev shiftMiddle :
    Path (muGlue hr (inDiscGlue attachSector.{w + 1})) (muGlue hr (outDiscGlue hr westAttach)) :=
  (interchangeAt hr attachSector).trans
    ((southShift.symm.map (continuous_discGlue (glueOutBesideMarked hr))).map
      (muGlue hr).continuous)

/-- One disc after the other, east of the origin. -/
def tensorEastTurns : Path (quadFirstAttached S' ≫ muGlue hr (dotBeside (unmarked S')))
    (quadFirstGlued S' ≫ muGlue hr (inDiscGlue attachSector)) :=
  (pathPrecomp coveringClass.continuous_comp (quadFirstAttached S')
      ((dotBesidePath S').symm.map (muGlue hr).continuous) rfl rfl).trans
    (pathPostcomp coveringClass.continuous_comp (quadFirstPath S')
      (muGlue hr (inDiscGlue attachSector)) rfl rfl)

/-- The product, east of the origin. -/
def tensorEastProduct : Path (quadFirstAttached S' ≫ muGlue hr (dotBeside (unmarked S')))
    (quadHalfDiscs S' (planeProd IncreasingMap.exp IncreasingMap.id)
        (planeProd negExp IncreasingMap.id) disjoint_halves.symm ≫
      muGlue hr (inDiscGlue attachSector)) :=
  (pathPostcomp coveringClass.continuous_comp (quadInAssocPath S') (glueMu hr)
      (Category.assoc _ _ _) (Category.assoc _ _ _)).trans
    (pathPrecomp coveringClass.continuous_comp
      (quadHalfDiscs S' (planeProd IncreasingMap.exp IncreasingMap.id)
        (planeProd negExp IncreasingMap.id) disjoint_halves.symm)
      ((dotBesidePath S').symm.map (muGlue hr).continuous) rfl rfl)

theorem quadFirstGlued_out :
    quadFirstGlued S' ≫ muGlue hr (outDiscGlue hr westAttach) =
      quadSecondGlued hr ≫ muGlue hr (inDiscGlue attachSector) := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ glueMu hr) ?_).trans (Category.assoc _ _ _))
  refine ((congrArg (quadFirstGlued S' ≫ ·) (discBeside_glueOutBesideMarked hr westAttach)).trans
    ?_).trans (congrArg (quadSecondGlued hr ≫ ·)
      (discBeside_glueInBesideSurface S' attachSector)).symm
  exact (quadFirstDisc_outBeside hr _ _ _ _ _ _ _).trans
    (quadSecondDisc_inBeside hr _ _ _ _ _ _ _).symm

/-- One disc after the other carried from east to west. -/
def tensorMiddleTurns : Path (quadFirstGlued S' ≫ muGlue hr (inDiscGlue attachSector))
    (quadSecondGlued hr ≫ muGlue hr (outDiscGlue hr westAttach)) :=
  (pathPrecomp coveringClass.continuous_comp (quadFirstGlued S') (shiftMiddle hr)
      rfl rfl).trans
    (pathPrecomp coveringClass.continuous_comp (quadSecondGlued hr) (shiftMiddle hr)
      (quadFirstGlued_out hr).symm rfl)

/-- The product exchanged and carried from east to west. -/
def tensorMiddleProduct : Path (quadHalfDiscs S' (planeProd IncreasingMap.exp IncreasingMap.id)
      (planeProd negExp IncreasingMap.id) disjoint_halves.symm ≫
      muGlue hr (inDiscGlue attachSector))
    (quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
        (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves ≫
      muGlue hr (outDiscGlue hr westAttach)) :=
  (pathPostcomp coveringClass.continuous_comp (quadTurnPath S')
      (muGlue hr (inDiscGlue attachSector)) rfl rfl).trans
    (pathPrecomp coveringClass.continuous_comp
      (quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
        (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves) (shiftMiddle hr) rfl rfl)

/-- One disc after the other, west of the origin. -/
def tensorWestTurns : Path (quadSecondGlued hr ≫ muGlue hr (outDiscGlue hr westAttach))
    (quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
        (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves ≫
      muGlue hr (insBeside hr markedPlane)) :=
  ((pathPostcomp coveringClass.continuous_comp (quadSecondPath hr)
      (muGlue hr (outDiscGlue hr westAttach)) rfl rfl).trans
    (pathPrecomp coveringClass.continuous_comp (quadSecondAttached hr)
      ((insBesidePath hr).map (muGlue hr).continuous) rfl rfl)).trans
    (pathPostcomp coveringClass.continuous_comp (quadOutAssocPath hr) (glueMu hr)
      (Category.assoc _ _ _) (Category.assoc _ _ _))

/-- The product, west of the origin. -/
def tensorWestProduct :
    Path (quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
        (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves ≫
      muGlue hr (outDiscGlue hr westAttach))
    (quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
        (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves ≫
      muGlue hr (insBeside hr markedPlane)) :=
  pathPrecomp coveringClass.continuous_comp
    (quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
      (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves)
    ((insBesidePath hr).map (muGlue hr).continuous) rfl rfl

end FactorizationHomology.Bridge

end
