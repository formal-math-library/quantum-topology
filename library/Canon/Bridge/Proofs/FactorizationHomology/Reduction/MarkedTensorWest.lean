/-
The tensor law of the shift west of the origin.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTensorPaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.WestLines
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.StarPaths

/-!
# Two discs west of the origin

Every stage of the two ways of carrying two glued discs to the puncture is a pushed punctured
surface and two discs along the lines of the collar, in order.  These form a convex set, so the
two ways are homotopic.

* `FactorizationHomology.Bridge.tensorWest_homotopic`: the homotopy.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

/-! ### Families of parameters -/

/-- A family of parameters given by a family of depths. -/
def westSegment (D : I → RadialDepth)
    (hD : ContinuousOn (fun q : I × ℂ => (D q.1).depth q.2) (univ ×ˢ {0}ᶜ))
    (A B : I → ℂ → ℝ) (hAc : Continuous fun q : I × ℂ => A q.1 q.2)
    (hBc : Continuous fun q : I × ℂ => B q.1 q.2) (h2 : ∀ t z, z ≠ 0 → (D t).depth z < 2)
    (hA : ∀ t, IsWestHeight (A t)) (hB : ∀ t, IsWestHeight (B t))
    (hDA : ∀ t a z, (D t).depth (westPoint a z.im) < A t z)
    (hAB : ∀ t z z', z.im = z'.im → A t z < B t z') (hB2 : ∀ t z, B t z < 2) :
    C(I, westLayers) where
  toFun t := ⟨(westFamily D hD A B hAc hBc hA hB hDA hAB t).1,
    (westFamily D hD A B hAc hBc hA hB hDA hAB t).2, fun z => h2 t z z.2, hB2 t⟩
  continuous_toFun := (continuous_subtype_val.comp
    (westFamily D hD A B hAc hBc hA hB hDA hAB).continuous).subtype_mk _

theorem westLayers_ext {p q : westLayers} (hd : ∀ z, p.1.1 z = q.1.1 z)
    (ha : ∀ z, p.1.2.1 z = q.1.2.1 z) (hb : ∀ z, p.1.2.2 z = q.1.2.2 z) : p = q :=
  Subtype.ext (Prod.ext (ContinuousMap.ext hd)
    (Prod.ext (ContinuousMap.ext ha) (ContinuousMap.ext hb)))

/-- The glued and the collar depth of the squeeze, mixed. -/
abbrev insDepth (t : I) : RadialDepth :=
  RadialDepth.mix t (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
    (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze)

theorem insDepth_westPoint (t : I) (a y : ℝ) :
    (insDepth.{w} t).depth (westPoint a y) = (1 - (t : ℝ)) * IncreasingMap.squeeze a +
      (t : ℝ) * (IncreasingMap.squeeze (a - westShift y) + westShift y) := by
  rw [RadialDepth.mix_depth, ofRadial_westPoint, collarDepth_westPoint]

theorem continuousOn_insDepth :
    ContinuousOn (fun q : I × ℂ => (insDepth.{w} q.1).depth q.2) (univ ×ˢ {0}ᶜ) :=
  RadialDepth.continuousOn_mix _ _

theorem comp_ofRadial_depth (d : RadialDepth) (β : IncreasingMap) (hβ : β.FixesNonpos) {z : ℂ}
    (hz : z ≠ 0) : (d.comp (RadialDepth.ofRadial β hβ)).depth z = β (d.depth z) := by
  rw [RadialDepth.comp_depth _ _ hz]
  show β (-Real.log ‖d.map z‖) = _
  rw [RadialDepth.norm_map _ hz, Real.log_exp, neg_neg]

theorem combo_add_lt {t : I} {a a' b b' : ℝ} (h : a < b) (h' : a' < b') :
    (1 - (t : ℝ)) * a + (t : ℝ) * a' < (1 - (t : ℝ)) * b + (t : ℝ) * b' :=
  add_lt_add_combo (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _) h h'

theorem continuous_lineValue (N : IncreasingMap) :
    Continuous fun q : I × ℂ => N q.2.re + westShift q.2.im :=
  (isWestHeight_line N).1.continuous.comp continuous_snd

/-- The earlier glued disc attached, then glued again. -/
def westGluedLayers : C(I, westLayers) :=
  westSegment
    (fun t => ((insDepth.{w} t).comp
      (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)).postcomp
        IncreasingMap.squeeze fixesNonpos_squeeze)
    ((IncreasingMap.squeeze.differentiable.continuous.comp
      IncreasingMap.squeeze.differentiable.continuous).comp_continuousOn
        continuousOn_insDepth.{w} |>.congr fun q hq =>
          congrArg IncreasingMap.squeeze (comp_ofRadial_depth _ _ _ hq.2))
    (fun t z => IncreasingMap.squeeze (IncreasingMap.squeeze
      (IncreasingMap.mix t innerRadial IncreasingMap.id (beyond z.re + westShift z.im))))
    (fun _ z => IncreasingMap.squeeze (innerRadial (beyond z.re + westShift z.im)))
    (IncreasingMap.squeeze.differentiable.continuous.comp
      (IncreasingMap.squeeze.differentiable.continuous.comp
        ((continuous_mix _ _).comp (continuous_fst.prodMk (continuous_lineValue beyond)))))
    (IncreasingMap.squeeze.differentiable.continuous.comp
      (innerRadial.differentiable.continuous.comp (continuous_lineValue beyond)))
    (fun _ _ _ => squeeze_lt _)
    (fun _ => (((isWestHeight_line beyond).postcomp _).postcomp _).postcomp _)
    (fun _ => ((isWestHeight_line beyond).postcomp _).postcomp _)
    (fun t a z => by
      refine IncreasingMap.squeeze.strictMono ?_
      rw [comp_ofRadial_depth _ _ _ (westPoint_ne_zero _ _), insDepth_westPoint]
      exact IncreasingMap.squeeze.strictMono (combo_add_lt (squeeze_lt_innerRadial _ _)
        (add_lt_add_left (squeeze_lt_beyond _ _) _)))
    (fun _ _ _ _ => IncreasingMap.squeeze.strictMono (squeeze_lt_innerRadial _ _))
    (fun _ _ => squeeze_lt _)

/-- The earlier disc attached, the later one carried to the collar. -/
def westAttachedLayers : C(I, westLayers) :=
  westSegment
    (fun t => ((collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze).comp
      (insDepth.{w} t)).postcomp IncreasingMap.squeeze fixesNonpos_squeeze)
    (IncreasingMap.squeeze.differentiable.continuous.comp_continuousOn
      ((continuousOn_insDepth.{w}.comp (continuousOn_fst.prodMk (ContinuousOn.comp
        (g := (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze).map)
        (fun z hz => (RadialDepth.contDiffAt_map _ hz).continuousAt.continuousWithinAt)
        continuousOn_snd fun _ hq => hq.2))
        fun q hq => ⟨mem_univ _, RadialDepth.map_ne_zero _ hq.2⟩).congr
          fun q hq => RadialDepth.comp_depth _ _ hq.2))
    (fun t z => IncreasingMap.squeeze ((1 - (t : ℝ)) *
      IncreasingMap.squeeze (beyond z.re + westShift z.im) +
        (t : ℝ) * (IncreasingMap.squeeze (beyond z.re) + westShift z.im)))
    (fun t z => IncreasingMap.squeeze
      (IncreasingMap.mix t innerRadial IncreasingMap.id (beyond z.re + westShift z.im)))
    (IncreasingMap.squeeze.differentiable.continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (IncreasingMap.squeeze.differentiable.continuous.comp (continuous_lineValue beyond))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_lineValue (beyond.comp IncreasingMap.squeeze)))))
    (IncreasingMap.squeeze.differentiable.continuous.comp
      ((continuous_mix _ _).comp (continuous_fst.prodMk (continuous_lineValue beyond))))
    (fun _ _ _ => squeeze_lt _)
    (fun t => (((isWestHeight_line beyond).postcomp _).mix
      (isWestHeight_line (beyond.comp IncreasingMap.squeeze)) t).postcomp _)
    (fun _ => ((isWestHeight_line beyond).postcomp _).postcomp _)
    (fun t a z => by
      refine IncreasingMap.squeeze.strictMono ?_
      rw [RadialDepth.comp_depth _ _ (westPoint_ne_zero _ _), RadialDepth.map_westPoint,
        collarDepth_westPoint, insDepth_westPoint, add_sub_cancel_right]
      exact combo_add_lt
        (IncreasingMap.squeeze.strictMono (add_lt_add_left (squeeze_lt_beyond _ _) _))
        (add_lt_add_left (IncreasingMap.squeeze.strictMono (squeeze_lt_beyond _ _)) _))
    (fun t z z' e => IncreasingMap.squeeze.strictMono (combo_add_lt (squeeze_lt_innerRadial _ _)
      (show IncreasingMap.squeeze (beyond z.re) + westShift z.im <
          beyond z'.re + westShift z'.im by
        rw [e]
        exact add_lt_add_left (squeeze_lt_beyond _ _) _)))
    (fun _ _ => squeeze_lt _)

/-- The two discs along the isotopy of associativity in the collar. -/
def westStripLayers : C(I, westLayers) :=
  westSegment
    (fun t => (collarDepth.{w + 1} (IncreasingMap.mix t
        (IncreasingMap.squeeze.comp IncreasingMap.squeeze) IncreasingMap.squeeze)
      ((fixesNonpos_squeeze.comp fixesNonpos_squeeze).mix fixesNonpos_squeeze t)).postcomp
        IncreasingMap.squeeze fixesNonpos_squeeze)
    (IncreasingMap.squeeze.differentiable.continuous.comp_continuousOn
      ((RadialDepth.continuousOn_mix
        (collarDepth.{w + 1} (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
          (fixesNonpos_squeeze.comp fixesNonpos_squeeze))
        (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze)).congr
          fun q _ => congrArg (fun d => RadialDepth.depth d q.2) (collarDepth_mix _ _ _ _ _)))
    (fun t z => IncreasingMap.squeeze (IncreasingMap.mix t (beyond.comp IncreasingMap.squeeze)
      (negExp.comp beyond) z.re + westShift z.im))
    (fun t z => IncreasingMap.squeeze (IncreasingMap.mix t beyond
      (IncreasingMap.exp.comp beyond) z.re + westShift z.im))
    (IncreasingMap.squeeze.differentiable.continuous.comp
      (((continuous_mix _ _).comp
        (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd))).add
        (contDiff_westShift.continuous.comp (Complex.continuous_im.comp continuous_snd))))
    (IncreasingMap.squeeze.differentiable.continuous.comp
      (((continuous_mix _ _).comp
        (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd))).add
        (contDiff_westShift.continuous.comp (Complex.continuous_im.comp continuous_snd))))
    (fun _ _ _ => squeeze_lt _)
    (fun _ => (isWestHeight_line _).postcomp _) (fun _ => (isWestHeight_line _).postcomp _)
    (fun t a z => IncreasingMap.squeeze.strictMono (by
      rw [collarDepth_westPoint]
      exact add_lt_add_left (assocOrder_lt t _ _).1 _))
    (fun t z z' e => IncreasingMap.squeeze.strictMono (by
      rw [e]
      exact add_lt_add_left (assocOrder_lt t _ _).2 _))
    (fun _ _ => squeeze_lt _)

/-- The discs of the west join moved to the halves. -/
def westHalvesLayers : C(I, westLayers) :=
  westSegment
    (fun _ => RadialDepth.ofRadial
      (IncreasingMap.squeeze.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
      (fixesNonpos_squeeze.comp (fixesNonpos_squeeze.comp fixesNonpos_squeeze)))
    (continuousOn_depth_const _)
    (fun t z => innerRadial.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
      (beyond (IncreasingMap.mix t IncreasingMap.id negExp z.re) + westShift z.im))
    (fun t z => innerRadial.comp IncreasingMap.squeeze
      (beyond (IncreasingMap.mix t IncreasingMap.id IncreasingMap.exp z.re) + westShift z.im))
    ((innerRadial.comp (IncreasingMap.squeeze.comp
      IncreasingMap.squeeze)).differentiable.continuous.comp
      ((beyond.differentiable.continuous.comp ((continuous_mix _ _).comp
        (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd)))).add
        (contDiff_westShift.continuous.comp (Complex.continuous_im.comp continuous_snd))))
    ((innerRadial.comp IncreasingMap.squeeze).differentiable.continuous.comp
      ((beyond.differentiable.continuous.comp ((continuous_mix _ _).comp
        (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd)))).add
        (contDiff_westShift.continuous.comp (Complex.continuous_im.comp continuous_snd))))
    (fun _ _ _ => squeeze_lt _)
    (fun t => (isWestHeight_line
      ((IncreasingMap.mix t IncreasingMap.id negExp).comp beyond)).postcomp _)
    (fun t => (isWestHeight_line
      ((IncreasingMap.mix t IncreasingMap.id IncreasingMap.exp).comp beyond)).postcomp _)
    (fun _ a z => by
      rw [ofRadial_westPoint]
      exact (three_layers_west _ _).1)
    (fun _ _ _ _ => (three_layers_west _ _).2.1)
    (fun _ _ => squeeze_lt _)

/-- The rings of the west join made one. -/
def westRingsLayers : C(I, westLayers) :=
  westSegment
    (fun t => RadialDepth.ofRadial (IncreasingMap.mix t
      (IncreasingMap.squeeze.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
      (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
      ((fixesNonpos_squeeze.comp (fixesNonpos_squeeze.comp fixesNonpos_squeeze)).mix
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze) t))
    ((RadialDepth.continuousOn_mix
      (RadialDepth.ofRadial (IncreasingMap.squeeze.comp
          (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
        (fixesNonpos_squeeze.comp (fixesNonpos_squeeze.comp fixesNonpos_squeeze)))
      (RadialDepth.ofRadial (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze))).congr
          fun q _ => by simp [RadialDepth.ofRadial])
    (fun t z => IncreasingMap.mix t
      (innerRadial.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
      (innerRadial.comp IncreasingMap.squeeze) (beyond (negExp z.re) + westShift z.im))
    (fun _ z => innerRadial.comp IncreasingMap.squeeze
      (beyond (IncreasingMap.exp z.re) + westShift z.im))
    ((continuous_mix _ _).comp
      (continuous_fst.prodMk (continuous_lineValue (negExp.comp beyond))))
    ((innerRadial.comp IncreasingMap.squeeze).differentiable.continuous.comp
      (continuous_lineValue (IncreasingMap.exp.comp beyond)))
    (fun _ _ _ => (combo_add_lt (squeeze_lt _) (squeeze_lt _)).trans_eq (by ring))
    (fun _ => (isWestHeight_line (negExp.comp beyond)).postcomp _)
    (fun _ => (isWestHeight_line (IncreasingMap.exp.comp beyond)).postcomp _)
    (fun t a z => by
      rw [ofRadial_westPoint]
      exact combo_add_lt (three_layers_west _ _).1 (three_layers_west _ _).2.2.2)
    (fun t z z' e => (combo_add_lt (three_layers_west _ _).2.1
      ((innerRadial.comp IncreasingMap.squeeze).strictMono (show
          beyond (negExp z.re) + westShift z.im <
            beyond (IncreasingMap.exp z'.re) + westShift z'.im by
        rw [e]
        exact add_lt_add_left (beyond.strictMono (negExp_lt_exp _ _)) _))).trans_eq (by ring))
    (fun _ _ => squeeze_lt _)

/-- The product attached along the collar. -/
def westProductLayers : C(I, westLayers) :=
  westSegment
    (fun t => (insDepth.{w} t).postcomp IncreasingMap.squeeze fixesNonpos_squeeze)
    (IncreasingMap.squeeze.differentiable.continuous.comp_continuousOn continuousOn_insDepth.{w})
    (fun t z => IncreasingMap.squeeze (IncreasingMap.mix t innerRadial IncreasingMap.id
      (beyond (negExp z.re) + westShift z.im)))
    (fun t z => IncreasingMap.squeeze (IncreasingMap.mix t innerRadial IncreasingMap.id
      (beyond (IncreasingMap.exp z.re) + westShift z.im)))
    (IncreasingMap.squeeze.differentiable.continuous.comp ((continuous_mix _ _).comp
      (continuous_fst.prodMk (continuous_lineValue (negExp.comp beyond)))))
    (IncreasingMap.squeeze.differentiable.continuous.comp ((continuous_mix _ _).comp
      (continuous_fst.prodMk (continuous_lineValue (IncreasingMap.exp.comp beyond)))))
    (fun _ _ _ => squeeze_lt _)
    (fun _ => ((isWestHeight_line (negExp.comp beyond)).postcomp _).postcomp _)
    (fun _ => ((isWestHeight_line (IncreasingMap.exp.comp beyond)).postcomp _).postcomp _)
    (fun t a z => IncreasingMap.squeeze.strictMono (by
      rw [insDepth_westPoint]
      exact combo_add_lt (squeeze_lt_innerRadial _ _)
        (add_lt_add_left (squeeze_lt_beyond _ _) _)))
    (fun t z z' e => IncreasingMap.squeeze.strictMono
      ((IncreasingMap.mix t innerRadial IncreasingMap.id).strictMono (by
        rw [e]
        exact add_lt_add_left (beyond.strictMono (negExp_lt_exp _ _)) _)))
    (fun _ _ => squeeze_lt _)

/-! ### The stages -/

variable {S' : Surface.{w + 1} false} {S : Surface.{w + 1} false}
  {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem exists_quadRightDiscs_glueMu (p : westLayers) (d : RadialDepth)
    (ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane)
    (hd : ∀ z (hz : z ≠ 0), IncreasingMap.squeeze (d.depth z) = p.1.1 ⟨z, hz⟩)
    (ha : OnWest (ga ≫ radialPunctured IncreasingMap.squeeze) p.1.2.1)
    (hb : OnWest (gb ≫ radialPunctured IncreasingMap.squeeze) p.1.2.2) :
    ∃ h h' hab, quadRightDiscs hr d ga gb h h' hab ≫ glueMu hr = westQuad hr p := by
  have hs := quadSeparated_west p (d := d.postcomp IncreasingMap.squeeze fixesNonpos_squeeze)
    hd ha hb
  have hout : ∀ g : Surface.plane.{w + 1} false ⟶ puncturedPlane,
      OutSeparated (d.postcomp IncreasingMap.squeeze fixesNonpos_squeeze)
        (g ≫ radialPunctured IncreasingMap.squeeze) → OutSeparated d g := by
    intro g hg z hz x he
    apply hg z hz x
    rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_radialPunctured, ← he]
    have h := congrArg (fun f => puncturedCoord (Hom.toContinuousMap f (puncturedPoint z hz)))
      (d.hom_postcomp.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze)
    simp only [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, RadialDepth.puncturedCoord_hom,
      RadialDepth.hom_ofRadial, puncturedCoord_radialPunctured, puncturedCoord_puncturedPoint] at h
    exact h
  have hab : DiscsApart ga gb := fun x y he => hs.apart x y (by
    rw [Hom.toContinuousMap_comp, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
      ContinuousMap.comp_apply, he])
  exact ⟨hout ga hs.outer_left, hout gb hs.outer_right, hab,
    (quadRightDiscs_glueMu hr _ _ _ _ _ _ hs).trans (muQuad_eq_westQuad hr p hd ha hb _ _)⟩

theorem westTurns_glued (t : I) :
    quadSecondPath hr t ≫ muGlue hr (outDiscGlue hr westAttach) =
      westQuad hr (westGluedLayers.{w} t) := by
  obtain ⟨h, h', hab, he⟩ := exists_quadRightDiscs_glueMu hr (westGluedLayers.{w} t)
    ((insDepth.{w} t).comp (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze))
    ((westAttach ≫ radialPunctured (IncreasingMap.mix t innerRadial IncreasingMap.id)) ≫
      (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze).hom)
    (westAttach ≫ radialPunctured innerRadial) (fun _ _ => rfl)
    (by
      rw [RadialDepth.hom_ofRadial]
      exact ((onWest_westAttach.radial _).radial _).radial _)
    ((onWest_westAttach.radial _).radial _)
  refine ((congrArg (fun F => quadSecondPath hr t ≫ (F ≫ glueMu hr))
    (discBeside_glueOutBesideMarked hr westAttach)).trans (Category.assoc _ _ _).symm).trans ?_
  exact (congrArg (· ≫ glueMu hr)
    (quadSecondDisc_outBeside hr _ _ _ _ (outSeparated_insPath t) _ h h' hab)).trans he

theorem westTurns_attached (t : I) :
    quadSecondAttached hr ≫ muGlue hr (insBesidePath hr t) =
      westQuad hr (westAttachedLayers.{w} t) := by
  obtain ⟨h, h', hab, he⟩ := exists_quadRightDiscs_glueMu hr (westAttachedLayers.{w} t)
    ((collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze).comp (insDepth.{w} t))
    (westAttach ≫ (insDepth.{w} t).hom)
    (westAttach ≫ radialPunctured (IncreasingMap.mix t innerRadial IncreasingMap.id))
    (fun _ _ => rfl)
    (((onWest_westAttach.depthHom _).radial _).congr fun z => congrArg IncreasingMap.squeeze (by
      rw [insDepth_westPoint, add_sub_cancel_right]))
    ((onWest_westAttach.radial _).radial _)
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ glueMu hr)
      (quadSecondDisc_outBeside hr _ _ _ _ _ (outSeparated_insPath t) h h' hab))).trans he

theorem westTurns_strips (t : I) :
    quadOutAssocPath hr t ≫ glueMu hr = westQuad hr (westStripLayers.{w} t) := by
  obtain ⟨h, h', hab, he⟩ := exists_quadRightDiscs_glueMu hr (westStripLayers.{w} t) _
    (planeProd.{w + 1} (IncreasingMap.mix t (beyond.comp IncreasingMap.squeeze)
      (negExp.comp beyond)) IncreasingMap.id ≫ punctureCollar)
    (planeProd.{w + 1} (IncreasingMap.mix t beyond (IncreasingMap.exp.comp beyond))
      IncreasingMap.id ≫ punctureCollar)
    (fun _ _ => rfl) ((onWest_collar _).radial _) ((onWest_collar _).radial _)
  exact he

theorem westHalves_eq (t : I) : westHalves hr t = westQuad hr (westHalvesLayers t) :=
  muQuad_eq_westQuad hr (westHalvesLayers t) (fun _ _ => rfl) ((onWest_attach _).radial _)
    ((onWest_attach _).radial _) _ _

theorem westRings_eq (t : I) : westRings hr t = westQuad hr (westRingsLayers t) :=
  muQuad_eq_westQuad hr (westRingsLayers t) (fun _ _ => rfl) ((onWest_attach _).radial _)
    ((onWest_attach _).radial _) _ _

theorem westProduct_eq (t : I) :
    quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
        (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves ≫
      muGlue hr (insBesidePath hr t) = westQuad hr (westProductLayers.{w} t) := by
  obtain ⟨h, h', hab, he⟩ := exists_quadRightDiscs_glueMu hr (westProductLayers.{w} t)
    (insDepth.{w} t)
    (planeProd negExp IncreasingMap.id ≫
      westAttach ≫ radialPunctured (IncreasingMap.mix t innerRadial IncreasingMap.id))
    (planeProd IncreasingMap.exp IncreasingMap.id ≫
      westAttach ≫ radialPunctured (IncreasingMap.mix t innerRadial IncreasingMap.id))
    (fun _ _ => rfl)
    (by
      rw [← Category.assoc (planeProd _ _) westAttach]
      exact ((onWest_attach _).radial _).radial _)
    (by
      rw [← Category.assoc (planeProd _ _) westAttach]
      exact ((onWest_attach _).radial _).radial _)
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ glueMu hr)
      (quadHalfDiscs_outBeside hr _ _ _ _ _ (outSeparated_insPath t) h h' hab))).trans he

/-! ### The homotopy -/

theorem westGluedLayers_one : westGluedLayers.{w} 1 = westAttachedLayers.{w} 0 := by
  refine westLayers_ext (fun z => ?_) (fun z => ?_) fun z => ?_
  · show IncreasingMap.squeeze ((RadialDepth.comp _ _).depth z.1) =
      IncreasingMap.squeeze ((RadialDepth.comp _ _).depth z.1)
    rw [comp_ofRadial_depth _ _ _ z.2, RadialDepth.comp_depth _ _ z.2, insDepth, insDepth,
      RadialDepth.mix_one, RadialDepth.mix_zero]
    show IncreasingMap.squeeze _ = IncreasingMap.squeeze (IncreasingMap.squeeze (-Real.log _))
    rw [RadialDepth.norm_map _ z.2, Real.log_exp, neg_neg]
  · simp [westGluedLayers, westAttachedLayers, westSegment, westFamily]
  · simp [westGluedLayers, westAttachedLayers, westSegment, westFamily]

theorem westAttachedLayers_one : westAttachedLayers.{w} 1 = westStripLayers.{w} 0 := by
  refine westLayers_ext (fun z => ?_) (fun z => ?_) fun z => ?_
  · show IncreasingMap.squeeze ((RadialDepth.comp _ _).depth z.1) =
      IncreasingMap.squeeze ((collarDepth.{w + 1} _ _).depth z.1)
    rw [insDepth, RadialDepth.mix_one, collarDepth_comp _ _ _ _ z.2]
    simp [mix_zero]
  · simp [westAttachedLayers, westStripLayers, westSegment, westFamily]
  · simp [westAttachedLayers, westStripLayers, westSegment, westFamily]

theorem westHalvesLayers_one : westHalvesLayers 1 = westRingsLayers 0 :=
  westLayers_ext (fun z => by simp [westHalvesLayers, westRingsLayers, westSegment, westFamily,
    RadialDepth.ofRadial])
    (fun z => by simp [westHalvesLayers, westRingsLayers, westSegment, westFamily])
    fun z => by simp [westHalvesLayers, westRingsLayers, westSegment, westFamily]

theorem westRingsLayers_one : westRingsLayers 1 = westProductLayers.{w} 0 :=
  westLayers_ext (fun z => by simp [westProductLayers, westRingsLayers, westSegment, westFamily,
    RadialDepth.ofRadial, RadialDepth.postcomp])
    (fun z => by simp [westProductLayers, westRingsLayers, westSegment, westFamily])
    fun z => by simp [westProductLayers, westRingsLayers, westSegment, westFamily]

theorem westHalvesLayers_zero : westGluedLayers.{w} 0 = westHalvesLayers 0 := by
  refine westLayers_ext (fun z => ?_) (fun z => ?_) fun z => ?_
  · show IncreasingMap.squeeze ((RadialDepth.comp _ _).depth z.1) = _
    rw [comp_ofRadial_depth _ _ _ z.2]
    simp [westHalvesLayers, westSegment, westFamily, RadialDepth.ofRadial]
  · simp [westGluedLayers, westHalvesLayers, westSegment, westFamily]
  · simp [westGluedLayers, westHalvesLayers, westSegment, westFamily]

theorem westStripLayers_one : westStripLayers.{w} 1 = westProductLayers.{w} 1 :=
  westLayers_ext (fun z => by simp [westStripLayers, westProductLayers, westSegment, westFamily,
    RadialDepth.postcomp, mix_one, insDepth])
    (fun z => by simp [westStripLayers, westProductLayers, westSegment, westFamily])
    fun z => by simp [westStripLayers, westProductLayers, westSegment, westFamily]

/-- The times of a family, as a path. -/
def westTimes (f : C(I, westLayers)) : Path (f 0) (f 1) :=
  ⟨f, rfl, rfl⟩

theorem tensorWest_homotopic :
    (tensorWestTurns hr).Homotopic ((westJoin hr).trans (tensorWestProduct hr)) := by
  refine homotopic_image_of_starConvex (convex_westLayers.starConvex (westGluedLayers.{w} 0).2)
    (continuous_westQuad hr)
    (((westTimes westGluedLayers.{w}).trans
      ((westTimes westAttachedLayers.{w}).cast westGluedLayers_one rfl)).trans
        ((westTimes westStripLayers.{w}).cast westAttachedLayers_one rfl))
    ((((westTimes westHalvesLayers).trans
      ((westTimes westRingsLayers).cast westHalvesLayers_one rfl)).trans
        ((westTimes westProductLayers.{w}).cast westRingsLayers_one rfl)).cast
      westHalvesLayers_zero westStripLayers_one) (fun t => ?_) fun t => ?_
  · simp only [tensorWestTurns, Path.trans_apply, Path.cast_coe, pathPostcomp_apply,
      pathPrecomp_apply, Path.map_coe, Function.comp_apply]
    split_ifs
    exacts [westTurns_glued hr _, westTurns_attached hr _, westTurns_strips hr _]
  · simp only [tensorWestProduct, westJoin, Path.trans_apply, Path.cast_coe, pathPrecomp_apply,
      Path.map_coe, Function.comp_apply]
    split_ifs
    exacts [westHalves_eq hr _, westRings_eq hr _, westProduct_eq hr _]

end FactorizationHomology.Bridge

end
