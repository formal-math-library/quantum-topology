/-
Two discs in the slit carried to the puncture, in turn or as one union.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitOutSquare
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTensorWest

/-!
# The two ways at the puncture

Two discs in layers in the slit, glued and carried to the puncture one after the other, or carried
as one union and joined to their product, move along homotopic isotopies. What is left after the
square along the isotopy of the slit lies in the convex parameters of two discs along the lines of
the collar.

* `FactorizationHomology.Bridge.outWest`: the morphisms of those parameters.
* `outTurn_homotopic`: the homotopy.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

/-! ### The families of parameters -/

theorem continuous_endLine (m : IncreasingMap) :
    Continuous fun q : I × ℂ =>
      innerRadial (layerRadius m q.1 (beyond (layerShape m q.1 q.2.re) + westShift q.2.im)) := by
  have hs : Continuous fun q : I × ℂ => layerShape m q.1 q.2.re :=
    Continuous.comp (g := fun p : I × ℝ => layerShape m p.1 p.2)
      (f := fun q : I × ℂ => (q.1, q.2.re)) (continuous_layerShape m) (by fun_prop)
  have hv : Continuous fun q : I × ℂ => beyond (layerShape m q.1 q.2.re) + westShift q.2.im :=
    (beyond.differentiable.continuous.comp hs).add
      (contDiff_westShift.continuous.comp (Complex.continuous_im.comp continuous_snd))
  have hr : Continuous fun q : I × ℂ =>
      layerRadius m q.1 (beyond (layerShape m q.1 q.2.re) + westShift q.2.im) :=
    Continuous.comp (g := fun p : I × ℝ => layerRadius m p.1 p.2)
      (f := fun q : I × ℂ => (q.1, beyond (layerShape m q.1 q.2.re) + westShift q.2.im))
      (continuous_layerRadius m) (continuous_fst.prodMk hv)
  exact innerRadial.differentiable.continuous.comp hr

/-- The move at the end of the square. -/
def endLayers : C(I, westOrdered) :=
  westFamily (fun _ => RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
    (continuousOn_depth_const _)
    (fun μ z => innerRadial (layerRadius IncreasingMap.squeeze μ
      (beyond (layerShape IncreasingMap.squeeze μ z.re) + westShift z.im)))
    (fun μ z => innerRadial (layerRadius innerRadial μ
      (beyond (layerShape innerRadial μ z.re) + westShift z.im)))
    (continuous_endLine _) (continuous_endLine _)
    (fun μ => ((isWestHeight_line ((layerShape _ μ).comp beyond)).postcomp _).postcomp _)
    (fun μ => ((isWestHeight_line ((layerShape _ μ).comp beyond)).postcomp _).postcomp _)
    (fun μ a z => by
      rw [ofRadial_westPoint]
      exact squeeze_lt_innerRadial _ _)
    (fun μ z z' e => innerRadial.strictMono (by
      rw [e]
      exact layer_lt μ (f := fun x => beyond x + westShift z'.im)
        (beyond.strictMono.add_const _) _ _))

/-- The rings of two glued discs made one, in the west. -/
def assocLayers : C(I, westOrdered) :=
  westFamily
    (fun τ => RadialDepth.ofRadial (IncreasingMap.mix τ
      (IncreasingMap.squeeze.comp IncreasingMap.squeeze) IncreasingMap.squeeze)
      ((fixesNonpos_squeeze.comp fixesNonpos_squeeze).mix fixesNonpos_squeeze τ))
    ((RadialDepth.continuousOn_mix
      (RadialDepth.ofRadial (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze))
      (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)).congr
        fun q _ => by simp [RadialDepth.ofRadial])
    (fun τ z => IncreasingMap.mix τ (innerRadial.comp IncreasingMap.squeeze)
      (IncreasingMap.squeeze.comp innerRadial) (beyond z.re + westShift z.im))
    (fun τ z => IncreasingMap.mix τ innerRadial (innerRadial.comp innerRadial)
      (beyond z.re + westShift z.im))
    ((IncreasingMap.continuous_mix _ _).comp
      (continuous_fst.prodMk (continuous_lineValue beyond)))
    ((IncreasingMap.continuous_mix _ _).comp
      (continuous_fst.prodMk (continuous_lineValue beyond)))
    (fun _ => (isWestHeight_line beyond).postcomp _)
    (fun _ => (isWestHeight_line beyond).postcomp _)
    (fun τ a z => by
      rw [ofRadial_westPoint]
      exact mix_lt_mix squeeze_comp_lt_inner_comp squeeze_lt_squeeze_comp_inner τ _ _)
    (fun τ _ _ _ => mix_lt_mix inner_comp_squeeze_lt_innerRadial
      squeeze_comp_inner_lt_inner_comp τ _ _)

theorem insDepth_lt (t : I) (a : ℝ) (z : ℂ) :
    (insDepth.{w} t).depth (westPoint a z.im) <
      IncreasingMap.mix t innerRadial IncreasingMap.id (beyond z.re + westShift z.im) := by
  rw [insDepth_westPoint]
  exact combo_add_lt (squeeze_lt_innerRadial _ _) (add_lt_add_left (squeeze_lt_beyond _ _) _)

theorem insDepth_strictMono (t : I) (y : ℝ) :
    StrictMono fun a => (insDepth.{w} t).depth (westPoint a y) := fun a b h => by
  simp only [insDepth_westPoint]
  exact combo_add_lt (IncreasingMap.squeeze.strictMono h)
    (add_lt_add_left (IncreasingMap.squeeze.strictMono (sub_lt_sub_right h _)) _)

theorem continuousOn_insDepth_comp :
    ContinuousOn (fun q : I × ℂ => ((insDepth.{w} q.1).comp (insDepth.{w} q.1)).depth q.2)
      (univ ×ˢ {0}ᶜ) := by
  have hd := continuousOn_insDepth.{w}
  have hm : ContinuousOn (fun q : I × ℂ => (insDepth.{w} q.1).map q.2) (univ ×ˢ {0}ᶜ) :=
    (Real.continuous_exp.comp_continuousOn (hd.add (continuousOn_snd.norm.log
      fun q hq => norm_ne_zero_iff.2 hq.2)).neg).smul continuousOn_snd
  exact (hd.comp (continuousOn_fst.prodMk hm) fun q hq =>
    ⟨mem_univ _, RadialDepth.map_ne_zero _ hq.2⟩).congr fun q hq =>
      RadialDepth.comp_depth _ _ hq.2

/-- Two discs attached in turn along the collar. -/
def twiceLayers : C(I, westOrdered) :=
  westFamily (fun t => (insDepth.{w} t).comp (insDepth.{w} t)) continuousOn_insDepth_comp.{w}
    (fun t z => (1 - (t : ℝ)) * IncreasingMap.squeeze
        (IncreasingMap.mix t innerRadial IncreasingMap.id (beyond z.re + westShift z.im)) +
      (t : ℝ) * (IncreasingMap.squeeze (IncreasingMap.mix t innerRadial IncreasingMap.id
        (beyond z.re + westShift z.im) - westShift z.im) + westShift z.im))
    (fun t z => IncreasingMap.mix t innerRadial IncreasingMap.id (beyond z.re + westShift z.im))
    (by
      have hm : Continuous fun q : I × ℂ => IncreasingMap.mix q.1 innerRadial IncreasingMap.id
          (beyond q.2.re + westShift q.2.im) :=
        (IncreasingMap.continuous_mix _ _).comp
          (continuous_fst.prodMk (continuous_lineValue beyond))
      have hc : Continuous fun q : I × ℂ => westShift q.2.im :=
        contDiff_westShift.continuous.comp (Complex.continuous_im.comp continuous_snd)
      have ht : Continuous fun q : I × ℂ => (q.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ht).mul (IncreasingMap.squeeze.differentiable.continuous.comp
        hm)).add (ht.mul ((IncreasingMap.squeeze.differentiable.continuous.comp
          (hm.sub hc)).add hc)))
    ((IncreasingMap.continuous_mix _ _).comp
      (continuous_fst.prodMk (continuous_lineValue beyond)))
    (fun t => (((isWestHeight_line beyond).postcomp _).postcomp _).mix
      (((isWestHeight_line beyond).postcomp _).postcomp_line _) t)
    (fun _ => (isWestHeight_line beyond).postcomp _)
    (fun t a z => by
      rw [RadialDepth.comp_depth _ _ (westPoint_ne_zero _ _), RadialDepth.map_westPoint,
        ← insDepth_westPoint.{w}]
      exact insDepth_strictMono t z.im (insDepth_lt t a z))
    (fun t z z' e => by
      rw [← insDepth_westPoint.{w}, e]
      exact insDepth_lt t _ z')

/-- Two layers attached along the collar. -/
def layersAttached : C(I, westOrdered) :=
  westFamily (fun t => insDepth.{w} t) continuousOn_insDepth.{w}
    (fun t z => IncreasingMap.mix t innerRadial IncreasingMap.id
      (beyond (IncreasingMap.squeeze z.re) + westShift z.im))
    (fun t z => IncreasingMap.mix t innerRadial IncreasingMap.id
      (beyond (innerRadial z.re) + westShift z.im))
    ((IncreasingMap.continuous_mix _ _).comp
      (continuous_fst.prodMk (continuous_lineValue (IncreasingMap.squeeze.comp beyond))))
    ((IncreasingMap.continuous_mix _ _).comp
      (continuous_fst.prodMk (continuous_lineValue (innerRadial.comp beyond))))
    (fun _ => (isWestHeight_line (IncreasingMap.squeeze.comp beyond)).postcomp _)
    (fun _ => (isWestHeight_line (innerRadial.comp beyond)).postcomp _)
    (fun t a z => by
      rw [insDepth_westPoint]
      exact combo_add_lt (squeeze_lt_innerRadial _ _)
        (add_lt_add_left (squeeze_lt_beyond _ _) _))
    (fun t z z' e => (IncreasingMap.mix t innerRadial IncreasingMap.id).strictMono (by
      rw [e]
      exact add_lt_add_left (beyond.strictMono (squeeze_lt_innerRadial _ _)) _))

/-- The layers in the collar joined to the product. -/
def layersMerged : C(I, westOrdered) :=
  westFamily (fun _ => collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze)
    (continuousOn_depth_const _)
    (fun s z => beyond (IncreasingMap.mix s IncreasingMap.squeeze negExp z.re) + westShift z.im)
    (fun s z => beyond (IncreasingMap.mix s innerRadial IncreasingMap.exp z.re) + westShift z.im)
    ((beyond.differentiable.continuous.comp ((IncreasingMap.continuous_mix _ _).comp
      (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd)))).add
        (contDiff_westShift.continuous.comp (Complex.continuous_im.comp continuous_snd)))
    ((beyond.differentiable.continuous.comp ((IncreasingMap.continuous_mix _ _).comp
      (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd)))).add
        (contDiff_westShift.continuous.comp (Complex.continuous_im.comp continuous_snd)))
    (fun s => isWestHeight_line ((IncreasingMap.mix s _ _).comp beyond))
    (fun s => isWestHeight_line ((IncreasingMap.mix s _ _).comp beyond))
    (fun s a z => by
      rw [collarDepth_westPoint]
      exact add_lt_add_left (squeeze_lt_beyond _ _) _)
    (fun s z z' e => by
      rw [e]
      exact add_lt_add_left (beyond.strictMono
        (mix_lt_mix squeeze_lt_innerRadial (fun x y => negExp_lt_exp y x) s _ _)) _)

/-- The strips of associativity. -/
def stripLayers : C(I, westOrdered) :=
  westFamily
    (fun τ => collarDepth.{w + 1} (IncreasingMap.mix τ
        (IncreasingMap.squeeze.comp IncreasingMap.squeeze) IncreasingMap.squeeze)
      ((fixesNonpos_squeeze.comp fixesNonpos_squeeze).mix fixesNonpos_squeeze τ))
    ((RadialDepth.continuousOn_mix
        (collarDepth.{w + 1} (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
          (fixesNonpos_squeeze.comp fixesNonpos_squeeze))
        (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze)).congr
          fun q _ => congrArg (fun d => RadialDepth.depth d q.2) (collarDepth_mix _ _ _ _ _))
    (fun τ z => IncreasingMap.mix τ (beyond.comp IncreasingMap.squeeze)
      (negExp.comp beyond) z.re + westShift z.im)
    (fun τ z => IncreasingMap.mix τ beyond (IncreasingMap.exp.comp beyond) z.re + westShift z.im)
    (((IncreasingMap.continuous_mix _ _).comp
        (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd))).add
      (contDiff_westShift.continuous.comp (Complex.continuous_im.comp continuous_snd)))
    (((IncreasingMap.continuous_mix _ _).comp
        (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd))).add
      (contDiff_westShift.continuous.comp (Complex.continuous_im.comp continuous_snd)))
    (fun _ => isWestHeight_line _) (fun _ => isWestHeight_line _)
    (fun τ a z => by
      rw [collarDepth_westPoint]
      exact add_lt_add_left (assocOrder_lt τ _ _).1 _)
    (fun τ z z' e => by
      rw [e]
      exact add_lt_add_left (assocOrder_lt τ _ _).2 _)

/-- The times of a family of parameters, as a path. -/
def outTimes (f : C(I, westOrdered)) : Path (f 0) (f 1) :=
  ⟨f, rfl, rfl⟩

theorem endLayers_zero : endLayers 0 = assocLayers 1 :=
  westOrdered_ext (fun z => by simp [endLayers, assocLayers, westFamily, RadialDepth.ofRadial])
    (fun z => by simp [endLayers, assocLayers, westFamily, layer_zero])
    fun z => by simp [endLayers, assocLayers, westFamily, layer_zero]

theorem assocLayers_zero : assocLayers 0 = twiceLayers.{w} 0 := by
  refine westOrdered_ext (fun z => ?_) (fun z => ?_) fun z => ?_
  · simp only [assocLayers, twiceLayers, westFamily, ContinuousMap.coe_mk]
    rw [insDepth, RadialDepth.mix_zero, comp_ofRadial_depth _ _ _ z.2]
    simp [RadialDepth.ofRadial]
  · simp [assocLayers, twiceLayers, westFamily]
  · simp [assocLayers, twiceLayers, westFamily]

theorem twiceLayers_one : twiceLayers.{w} 1 = stripLayers.{w} 0 := by
  refine westOrdered_ext (fun z => ?_) (fun z => ?_) fun z => ?_
  · show (RadialDepth.comp _ _).depth z.1 = (collarDepth.{w + 1} _ _).depth z.1
    rw [insDepth, RadialDepth.mix_one, collarDepth_comp _ _ _ _ z.2]
    simp [mix_zero]
  · simp [twiceLayers, stripLayers, westFamily]
  · simp [twiceLayers, stripLayers, westFamily]

theorem endLayers_one : endLayers 1 = layersAttached.{w} 0 :=
  westOrdered_ext
    (fun z => by simp [endLayers, layersAttached, westFamily, RadialDepth.ofRadial, insDepth])
    (fun z => by simp [endLayers, layersAttached, westFamily, layer_one])
    fun z => by simp [endLayers, layersAttached, westFamily, layer_one]

theorem layersAttached_one : layersAttached.{w} 1 = layersMerged.{w} 0 :=
  westOrdered_ext (fun z => by simp [layersAttached, layersMerged, westFamily, insDepth])
    (fun z => by simp [layersAttached, layersMerged, westFamily])
    fun z => by simp [layersAttached, layersMerged, westFamily]

theorem layersMerged_one : layersMerged.{w} 1 = stripLayers.{w} 1 :=
  westOrdered_ext (fun z => by simp [layersMerged, stripLayers, westFamily, mix_one])
    (fun z => by simp [layersMerged, stripLayers, westFamily])
    fun z => by simp [layersMerged, stripLayers, westFamily]

/-! ### Their morphisms -/

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem separated_westDisc (p : westOrdered) :
    OutSeparated (westDepth p) (westDisc.{w + 1} p.1.2.1 (isWestHeight_first p)) ∧
      OutSeparated (westDepth p) (westDisc.{w + 1} p.1.2.2 (isWestHeight_second p)) ∧
        DiscsApart (westDisc.{w + 1} p.1.2.1 (isWestHeight_first p))
          (westDisc.{w + 1} p.1.2.2 (isWestHeight_second p)) :=
  outSeparated_west p (fun _ hz => westDepth_depth p hz) (onWest_westDisc _) (onWest_westDisc _)

/-- The punctured surface and two discs along the lines in it. -/
def outWest (p : westOrdered) :
    markedTriple (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane ⟶
      markedOne (unmarked S') :=
  outDiscs hr (westDepth p) (westDisc p.1.2.1 (isWestHeight_first p))
    (westDisc p.1.2.2 (isWestHeight_second p)) (separated_westDisc p).1 (separated_westDisc p).2.1
    (separated_westDisc p).2.2

theorem continuous_outWest : Continuous (outWest hr) :=
  continuous_outDiscs hr _ continuousOn_westDepth _ _
    (continuous_westDisc (fun p : westOrdered => p.1.2.1)
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)) _)
    (continuous_westDisc (fun p : westOrdered => p.1.2.2)
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) _) _ _ _

theorem exists_outDiscs_eq_outWest (p : westOrdered) {d : RadialDepth}
    {ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    (hd : ∀ z (hz : z ≠ 0), d.depth z = p.1.1 ⟨z, hz⟩) (ha : OnWest ga p.1.2.1)
    (hb : OnWest gb p.1.2.2) :
    ∃ k₁ k₂ k₃, outDiscs hr d ga gb k₁ k₂ k₃ = outWest hr p :=
  ⟨(outSeparated_west p hd ha hb).1, (outSeparated_west p hd ha hb).2.1,
    (outSeparated_west p hd ha hb).2.2,
    outDiscs_congr hr (fun z hz => (hd z hz).trans (westDepth_depth p hz).symm)
      (ha.eq (onWest_westDisc _)) (hb.eq (onWest_westDisc _)) _ _ _ _ _ _⟩

theorem slitSquare_west (μ : I) : slitSquare hr (μ, 1) = outWest hr (endLayers μ) := by
  have hm : ∀ m : IncreasingMap, squareDisc.{w} m (μ, 1) =
      (planeProd (layerShape m μ) IncreasingMap.id ≫ westAttach) ≫
        radialPunctured ((layerRadius m μ).comp innerRadial) := fun m => by
    rw [squareDisc, Path.target, Path.target, planeTurned_neg_pi_slitLayer]
  obtain ⟨_, _, _, he⟩ := exists_outDiscs_eq_outWest hr (endLayers μ)
    (d := RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) (fun _ _ => rfl)
    (ga := squareDisc IncreasingMap.squeeze (μ, 1)) (gb := squareDisc innerRadial (μ, 1))
    (hm _ ▸ (onWest_attach _).radial _) (hm _ ▸ (onWest_attach _).radial _)
  exact he

theorem discPair_assoc (τ : I) :
    tripleMap (𝟙 (unmarked S')) (unmarkedFunctor.map westAttach) (unmarkedFunctor.map westAttach)
        (hits_id _) (hits_unmarked _) (hits_unmarked _) ≫ assocOutPath hr τ =
      outWest hr (assocLayers τ) := by
  obtain ⟨_, _, _, he⟩ := exists_outDiscs_eq_outWest hr (assocLayers τ)
    (d := RadialDepth.ofRadial (IncreasingMap.mix τ
      (IncreasingMap.squeeze.comp IncreasingMap.squeeze) IncreasingMap.squeeze)
      ((fixesNonpos_squeeze.comp fixesNonpos_squeeze).mix fixesNonpos_squeeze τ))
    (ga := westAttach ≫ radialPunctured (IncreasingMap.mix τ
      (innerRadial.comp IncreasingMap.squeeze) (IncreasingMap.squeeze.comp innerRadial)))
    (gb := westAttach ≫ radialPunctured
      (IncreasingMap.mix τ innerRadial (innerRadial.comp innerRadial)))
    (fun _ _ => rfl) (onWest_westAttach.radial _) (onWest_westAttach.radial _)
  exact (discPair_layersOut hr _
    (mix_lt_mix squeeze_comp_lt_inner_comp squeeze_lt_squeeze_comp_inner τ)
    (mix_lt_mix inner_comp_squeeze_lt_innerRadial squeeze_comp_inner_lt_inner_comp τ)
    rfl rfl _ _ _).trans he

theorem insPath_twice (t : I) :
    joinBefore MarkedPointSurface.plane (insPath hr t) ≫ insPath hr t =
      outWest hr (twiceLayers.{w} t) := by
  obtain ⟨_, _, _, he⟩ := exists_outDiscs_eq_outWest hr (twiceLayers.{w} t)
    (d := (insDepth.{w} t).comp (insDepth.{w} t))
    (ga := (westAttach ≫ radialPunctured (IncreasingMap.mix t innerRadial IncreasingMap.id)) ≫
      (insDepth.{w} t).hom)
    (gb := westAttach ≫ radialPunctured (IncreasingMap.mix t innerRadial IncreasingMap.id))
    (fun _ _ => rfl)
    (((onWest_westAttach.radial _).depthHom _).congr fun z => insDepth_westPoint.{w} t _ _)
    (onWest_westAttach.radial _)
  exact (joinBefore_outHom hr (outSeparated_insPath t) (outSeparated_insPath t) rfl _ _ _).trans he

theorem crossedPlanes_attached (t : I) :
    joinAfter (unmarked S') (crossedPlanes (-π) 0) ≫ insPath hr t =
      outWest hr (layersAttached.{w} t) := by
  obtain ⟨_, _, _, he⟩ := exists_outDiscs_eq_outWest hr (layersAttached.{w} t)
    (d := insDepth.{w} t)
    (ga := (planeProd IncreasingMap.squeeze IncreasingMap.id ≫ westAttach) ≫
      radialPunctured (IncreasingMap.mix t innerRadial IncreasingMap.id))
    (gb := (planeProd innerRadial IncreasingMap.id ≫ westAttach) ≫
      radialPunctured (IncreasingMap.mix t innerRadial IncreasingMap.id))
    (fun _ _ => rfl) ((onWest_attach _).radial _) ((onWest_attach _).radial _)
  refine Eq.trans ?_ he
  exact joinAfter_outHom hr (outSeparated_insPath t)
    (by rw [mix_zero, planeTurned_neg_pi_planeProd, negConj_negConj, Category.assoc])
    (by rw [mix_zero, planeTurned_neg_pi_planeProd, negConj_negConj, Category.assoc]) _ _ _ _ _

theorem crossedPlanes_merged (s : I) :
    joinAfter (unmarked S') (crossedPlanes (-π) s) ≫ insHom hr =
      outWest hr (layersMerged.{w} s) := by
  have ha : negConj (IncreasingMap.mix s (negConj IncreasingMap.squeeze) IncreasingMap.exp) =
      IncreasingMap.mix s IncreasingMap.squeeze negExp :=
    IncreasingMap.ext fun x => by simp [negConj_apply]; ring
  have hb : negConj (IncreasingMap.mix s (negConj innerRadial) negExp) =
      IncreasingMap.mix s innerRadial IncreasingMap.exp :=
    IncreasingMap.ext fun x => by simp [negConj_apply]; ring
  obtain ⟨_, _, _, he⟩ := exists_outDiscs_eq_outWest hr (layersMerged.{w} s)
    (d := collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze)
    (ga := planeProd (IncreasingMap.mix s IncreasingMap.squeeze negExp) IncreasingMap.id ≫
      westAttach)
    (gb := planeProd (IncreasingMap.mix s innerRadial IncreasingMap.exp) IncreasingMap.id ≫
      westAttach)
    (fun _ _ => rfl) (onWest_attach _) (onWest_attach _)
  refine Eq.trans ?_ he
  exact joinAfter_outHom hr _ (by rw [planeTurned_neg_pi_planeProd, ha])
    (by rw [planeTurned_neg_pi_planeProd, hb]) _ _ _ _ _

theorem insAssocPath_west (τ : I) : insAssocPath hr τ = outWest hr (stripLayers.{w} τ) := by
  obtain ⟨_, _, _, he⟩ := exists_outDiscs_eq_outWest hr (stripLayers.{w} τ)
    (d := collarDepth.{w + 1} (IncreasingMap.mix τ
        (IncreasingMap.squeeze.comp IncreasingMap.squeeze) IncreasingMap.squeeze)
      ((fixesNonpos_squeeze.comp fixesNonpos_squeeze).mix fixesNonpos_squeeze τ))
    (ga := planeProd (IncreasingMap.mix τ (beyond.comp IncreasingMap.squeeze)
      (negExp.comp beyond)) IncreasingMap.id ≫ punctureCollar)
    (gb := planeProd (IncreasingMap.mix τ beyond (IncreasingMap.exp.comp beyond))
      IncreasingMap.id ≫ punctureCollar)
    (fun _ _ => rfl) (onWest_collar _) (onWest_collar _)
  exact (insStrips_eq_outDiscs hr _ _ _ _ (fun x y => (assocOrder_lt τ x y).1)
    (fun x y => (assocOrder_lt τ x y).2) _ _ _).trans he

/-! ### The turn of the gluing -/

theorem squareDisc_rings (m : IncreasingMap) (t : I) :
    squareDisc.{w} m (0, t) = slitWest t ≫ radialPunctured (m.comp innerRadial) := by
  rw [squareDisc, (layer_zero m).1, (layer_zero m).2, slitLayer, negConj_id,
    planeTurned_planeProd_id, Category.id_comp]

theorem slitSquare_rings (t : I) :
    slitSquare hr (0, t) = tripleMap (𝟙 (unmarked S')) (unmarkedFunctor.map (slitWest t))
        (unmarkedFunctor.map (slitWest t)) (hits_id _) (hits_unmarked _) (hits_unmarked _) ≫
      glueRBeside S' ≫ glueOut hr := by
  exact ((congrArg (_ ≫ ·) (glueR_glueOut hr)).trans (discPair_layersOut hr _ _ _
    (squareDisc_rings _ t).symm (squareDisc_rings _ t).symm _ _ _)).symm

theorem discPair_glued (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) :
    tripleMap (𝟙 (unmarked S')) (unmarkedFunctor.map g) (unmarkedFunctor.map g) (hits_id _)
        (hits_unmarked _) (hits_unmarked _) ≫ glueOutBeside hr ≫ glueOut hr =
      joinBefore MarkedPointSurface.plane (besideArrow (unmarked S') g ≫ glueOut hr) ≫
        besideArrow (unmarked S') g ≫ glueOut hr := by
  have h₁ := outSeparated_radial (fixesNonpos_squeeze.comp fixesNonpos_squeeze)
    squeeze_comp_lt_inner_comp g
  have h₂ := outSeparated_radial (fixesNonpos_squeeze.comp fixesNonpos_squeeze)
    squeeze_comp_squeeze_lt_innerRadial g
  have h₃ := discsApart_radial (ga := g) (gb := g) fun x y =>
    inner_comp_squeeze_lt_innerRadial x y
  have hd : ∀ z : ℂ, z ≠ 0 →
      ((RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze).comp
        (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)).depth z =
      (RadialDepth.ofRadial (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze)).depth z := fun z hz =>
    (comp_ofRadial_depth _ _ _ hz).trans
      (IncreasingMap.comp_apply IncreasingMap.squeeze IncreasingMap.squeeze (-Real.log ‖z‖)).symm
  refine ((congrArg (_ ≫ ·) (glueOut_glueOut hr)).trans
    (discPair_layersOut hr _ _ _ rfl rfl h₁ h₂ h₃)).trans (Eq.symm ?_)
  rw [besideArrow_glueOut]
  refine (joinBefore_outHom hr _ _ (ga := g ≫ radialPunctured (innerRadial.comp
    IncreasingMap.squeeze)) (by rw [RadialDepth.hom_ofRadial, Category.assoc,
      ← radialPunctured_comp]) ?_ ?_ h₃).trans (outDiscs_congr hr hd rfl rfl _ _ _ _ _ _)
  · intro z hz x
    rw [RadialDepth.map, RadialDepth.factor, hd z hz]
    exact h₁ z hz x
  · intro z hz x
    rw [RadialDepth.map, RadialDepth.factor, hd z hz]
    exact h₂ z hz x

/-- The rings of two glued discs made two glued one after the other, in the west. -/
def westTurn : Path (slitSquare hr (0, 1))
    (joinBefore MarkedPointSurface.plane (besideArrow (unmarked S') westAttach ≫ glueOut hr) ≫
      besideArrow (unmarked S') westAttach ≫ glueOut hr) :=
  pathPrecomp coveringClass.continuous_comp
    (tripleMap (𝟙 (unmarked S')) (unmarkedFunctor.map westAttach) (unmarkedFunctor.map westAttach)
      (hits_id _) (hits_unmarked _) (hits_unmarked _))
    (assocOutPath hr).symm (((slitSquare_rings hr 1).trans (by rw [Path.target]; rfl)).symm)
    (discPair_glued hr westAttach)

/-! ### The homotopy -/

/-- The product of two composites is the composite of the products. -/
theorem prod_trans_homotopic {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {a b c : Y}
    {x y z : Z} (p : Path a b) (p' : Path b c) (q : Path x y) (q' : Path y z) :
    ((p.trans p').prod (q.trans q')).Homotopic ((p.prod q).trans (p'.prod q')) := by
  rw [Path.trans_prod_eq_prod_trans]

/-- Attaching a second disc after a first is continuous in both. -/
theorem continuous_attachTwice (X : MarkedPointSurface.{w + 1}) :
    Continuous fun q : (markedPair X MarkedPointSurface.plane ⟶ markedOne X) ×
        (markedPair X MarkedPointSurface.plane ⟶ markedOne X) =>
      joinBefore MarkedPointSurface.plane q.1 ≫ q.2 :=
  (coveringClass.continuous_comp _ _ _).comp
    (((continuous_joinBefore _).comp continuous_fst).prodMk continuous_snd)

/-- Attaching two planes in one is continuous in both. -/
theorem continuous_attachOne (X : MarkedPointSurface.{w + 1}) :
    Continuous fun q : (markedPair MarkedPointSurface.plane.{w + 1} MarkedPointSurface.plane ⟶
        markedOne MarkedPointSurface.plane) ×
        (markedPair X MarkedPointSurface.plane ⟶ markedOne X) =>
      joinAfter X q.1 ≫ q.2 :=
  (coveringClass.continuous_comp _ _ _).comp
    (((continuous_joinAfter X).comp continuous_fst).prodMk continuous_snd)

theorem turnTail_homotopic :
    ((((squareEnd hr).symm.trans (westTurn hr)).trans
        (((insPath hr).prod (insPath hr)).map (continuous_attachTwice _))) :
      Path (joinAfter (unmarked S') (crossedPlanes (-π) 0) ≫
          besideArrow (unmarked S') westAttach ≫ glueOut hr)
        (joinBefore MarkedPointSurface.plane (insHom hr) ≫ insHom hr)).Homotopic
    (((((Path.refl (crossedPlanes (-π) 0)).prod (insPath hr)).map (continuous_attachOne _)).trans
        ((layersWest.prod (Path.refl (insHom hr))).map (continuous_attachOne _))).trans
      (outRoutes hr).assoc.symm) := by
  refine homotopic_image_of_starConvex (convex_westOrdered.starConvex (endLayers 0).2)
    (continuous_outWest hr)
    (((outTimes endLayers).symm.trans ((outTimes assocLayers).symm.cast endLayers_zero rfl)).trans
      ((outTimes twiceLayers.{w}).cast assocLayers_zero rfl))
    ((((outTimes layersAttached.{w}).trans
      ((outTimes layersMerged.{w}).cast layersAttached_one rfl)).trans
        ((outTimes stripLayers.{w}).symm.cast layersMerged_one rfl)).cast
      endLayers_one twiceLayers_one)
    (trans_apply_image
      (trans_apply_image (fun t => slitSquare_west hr (unitInterval.symm t))
        fun t => discPair_assoc hr (unitInterval.symm t))
      fun t => insPath_twice hr t)
    (trans_apply_image
      (trans_apply_image (fun t => crossedPlanes_attached hr t)
        fun t => crossedPlanes_merged hr t)
      fun t => insAssocPath_west hr (unitInterval.symm t))

/-- **At the puncture, two discs attached in turn are their product attached.** -/
theorem outTurn_homotopic : (outRoutes hr).turnRoute.Homotopic (outRoutes hr).productRoute := by
  have hS := homotopic_prod_interchange (outSlitPath hr) (outSlitPath hr)
  have hM := homotopic_prod_interchange layerPlanesPath.{w} (outSlitPath hr)
  have hI := homotopic_prod_interchange layersWest.{w} (insPath hr)
  set L := slitWest.{w + 1}.map (continuous_besideGlue (unmarked S') (glueOut hr))
  have htail : ((outRoutes hr).laterPath.trans (outRoutes hr).firstPath).Homotopic
      (((L.prod L).map (continuous_attachTwice _)).trans
        (((insPath hr).prod (insPath hr)).map (continuous_attachTwice _))) := by
    let f := fun q : (markedPair (unmarked S') MarkedPointSurface.plane ⟶
        markedOne (unmarked S')) × (markedPair (unmarked S') MarkedPointSurface.plane ⟶
          markedOne (unmarked S')) => joinBefore MarkedPointSurface.plane q.1 ≫ q.2
    refine homotopic_of_image (f := f) (continuous_attachTwice _)
      (p := ((Path.refl _).prod (outSlitPath hr)).trans ((outSlitPath hr).prod (Path.refl _)))
      (q := (L.prod L).trans ((insPath hr).prod (insPath hr))) (hS.1.symm.trans (hS.2.trans ?_))
      (trans_apply_image (f := f) (fun _ => rfl) fun _ => rfl)
      (trans_apply_image (f := f) (fun _ => rfl) fun _ => rfl)
    exact prod_trans_homotopic L (insPath hr) L (insPath hr)
  have hturn : ((outRoutes hr).turn.trans ((L.prod L).map (continuous_attachTwice _))).Homotopic
      ((squareLow hr).trans (westTurn hr)) :=
    homotopic_image_interchange
      (φ := fun u g => tripleMap (𝟙 (unmarked S')) (unmarkedFunctor.map g)
        (unmarkedFunctor.map g) (hits_id _) (hits_unmarked _) (hits_unmarked _) ≫ u)
      ((coveringClass.continuous_comp _ _ _).comp ((continuous_tripleMap _ _ _ continuous_const
        ((continuous_unmarkedFunctor_map _ _).comp continuous_snd)
        ((continuous_unmarkedFunctor_map _ _).comp continuous_snd) (fun _ => hits_id _)
        (fun _ => hits_unmarked _) fun _ => hits_unmarked _).prodMk continuous_fst))
      (γ := (assocOutPath hr).symm) (Path.Homotopic.refl _) (δ := slitWest.{w + 1})
      (fun _ => rfl) (fun t => (discPair_glued hr (slitWest t)).symm)
      (slitSquare_rings hr) (fun _ => rfl)
  have hprod : ((outRoutes hr).layerPath.trans (outRoutes hr).mulPath).Homotopic
      ((squareHigh hr).trans
        ((((Path.refl (crossedPlanes (-π) 0)).prod (insPath hr)).map
            (continuous_attachOne _)).trans
          ((layersWest.prod (Path.refl (insHom hr))).map (continuous_attachOne _)))) := by
    let f := fun q : (markedPair MarkedPointSurface.plane.{w + 1} MarkedPointSurface.plane ⟶
        markedOne MarkedPointSurface.plane) ×
        (markedPair (unmarked S') MarkedPointSurface.plane ⟶ markedOne (unmarked S')) =>
      joinAfter (unmarked S') q.1 ≫ q.2
    refine homotopic_of_image (f := f) (continuous_attachOne _)
      (p := ((Path.refl _).prod (outSlitPath hr)).trans
        (layerPlanesPath.{w}.prod (Path.refl _)))
      (q := (layersTurn.{w}.prod L).trans (((Path.refl _).prod (insPath hr)).trans
        (layersWest.prod (Path.refl _))))
      (hM.1.symm.trans (hM.2.trans (Path.Homotopic.trans ⟨Path.Homotopic.prodHomotopy
        layerPlanesPath_homotopic.symm.some (Path.Homotopy.refl _)⟩ ?_)))
      (trans_apply_image (f := f) (fun _ => rfl) fun _ => rfl)
      (trans_apply_image (f := f) (fun _ => rfl)
        (trans_apply_image (f := f) (fun _ => rfl) fun _ => rfl))
    exact (prod_trans_homotopic layersTurn.{w} layersWest L (insPath hr)).trans
      ((Path.Homotopic.refl _).hcomp (hI.2.symm.trans hI.1))
  refine (Path.Homotopic.trans_assoc _ _ _).trans
    ((((Path.Homotopic.refl _).hcomp htail).trans (Path.Homotopic.trans_assoc _ _ _).symm).trans ?_)
  refine ((hturn.trans ((squareLow_homotopic hr).hcomp (Path.Homotopic.refl _))).hcomp
    (Path.Homotopic.refl _)).trans ?_
  refine ((Path.Homotopic.trans_assoc _ _ _).hcomp (Path.Homotopic.refl _)).trans
    ((Path.Homotopic.trans_assoc _ _ _).trans ?_)
  exact (((Path.Homotopic.refl _).hcomp (turnTail_homotopic hr)).trans
    (Path.Homotopic.trans_assoc _ _ _).symm).trans (hprod.symm.hcomp (Path.Homotopic.refl _))

end FactorizationHomology.Bridge

end
