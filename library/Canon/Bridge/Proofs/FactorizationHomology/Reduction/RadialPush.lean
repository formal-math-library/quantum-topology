/-
Radial embeddings of a punctured surface in itself, in the chart at the puncture.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RadialDepth
import Canon.FactorizationHomology.CollarShift
import Canon.FactorizationHomology.PunctureLoop
import Canon.Lemmas.FactorizationHomology.PunctureLift

/-!
# Pushing a punctured surface along the rays at the puncture

Let `j` embed a surface onto the complement of the centre of a chart `e`.  The embeddings of depths
extend by the identity to embeddings of that surface in itself, and the push along the plane beside
the puncture is one of them.  A point of the pushed surface that lies in the chart is at a distance
from the centre given by the depth.

* `FactorizationHomology.Bridge.punctureChart`: the chart of the punctured surface.
* `FactorizationHomology.Bridge.radialPush`: the embedding of a depth.
* `FactorizationHomology.Bridge.collarDepth`, `radialPush_collarDepth`: the push along the collar.
* `FactorizationHomology.Bridge.exists_eq_map_of_radialPush`: the pushed points of the chart.
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface IncreasingMap

theorem range_comp_puncturedIncl_subset {S S' : Surface.{u} false}
    {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
    (hr : range ((Surface.forget false).map j) =
      {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ) :
    range (Hom.toContinuousMap (puncturedIncl ≫ e)) ⊆ range (Hom.toContinuousMap j) := by
  rintro _ ⟨x, rfl⟩
  exact hr.symm.subset fun h => range_puncturedIncl.subset ⟨x, rfl⟩
    (Hom.injective e h :)

/-! ### The collar of the origin -/

/-- The collar of the origin, in the plane without it. -/
def punctureCollar : Surface.plane.{u} false ⟶ puncturedPlane :=
  liftPunctured punctureMap punctureMap_ne_zero

theorem punctureCollar_incl : punctureCollar.{u} ≫ puncturedIncl = punctureMap :=
  liftPunctured_incl _ _

theorem puncturedCoord_punctureCollar (p : Surface.plane.{u} false) :
    puncturedCoord (Hom.toContinuousMap punctureCollar p) =
      Real.exp (-(ModelDisk.toPlane p 0 + ModelDisk.toPlane p 1 ^ 2)) •
        ⟨-1, Real.arctan (ModelDisk.toPlane p 1)⟩ := by
  have h : Hom.toContinuousMap puncturedIncl (Hom.toContinuousMap punctureCollar p) =
      Hom.toContinuousMap punctureMap p := by
    rw [← ContinuousMap.comp_apply, ← Hom.toContinuousMap_comp, punctureCollar_incl]
  refine (congrArg (fun y => planeCoords.symm (ModelDisk.toPlane y)) h).trans ?_
  rw [toPlane_toContinuousMap_punctureMap]
  refine planeCoords.injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [planeCoords, -Complex.ofReal_exp]

theorem isProperAtEnd_punctureCollar : IsProperAtEnd punctureCollar.{u} :=
  isProperAtEnd_of_comp_eq (e := 𝟙 (Surface.plane.{u} false)) (j := puncturedIncl)
    range_puncturedIncl (punctureCollar_incl.trans (Category.comp_id _).symm)

/-- The collar meets the complement of the open unit disc only where its height is not positive. -/
theorem norm_puncturedCoord_punctureCollar_lt_one {p : Surface.plane.{u} false}
    (hp : 0 < ModelDisk.toPlane p 0) :
    ‖puncturedCoord (Hom.toContinuousMap punctureCollar p)‖ < 1 := by
  rw [puncturedCoord_punctureCollar, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  set x := ModelDisk.toPlane p 0
  set y := ModelDisk.toPlane p 1
  have hn : ‖(⟨-1, Real.arctan y⟩ : ℂ)‖ ≤ Real.exp (y ^ 2) := by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).1 ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    have key : ∀ u : ℝ, 0 ≤ u → Real.arctan u ≤ u := fun u hu => by
      simpa using Real.le_tan (Real.arctan_nonneg.2 hu) (Real.arctan_lt_pi_div_two u)
    have h1 : Real.arctan y ^ 2 ≤ y ^ 2 := sq_le_sq.2 (by
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy, abs_of_nonneg (Real.arctan_nonneg.2 hy)]
        exact key y hy
      · rw [abs_of_neg hy, abs_of_neg (Real.arctan_lt_zero.2 hy), ← Real.arctan_neg]
        exact key _ (by linarith))
    nlinarith [Real.add_one_le_exp (y ^ 2), Real.exp_pos (y ^ 2), sq_nonneg y]
  calc Real.exp (-(x + y ^ 2)) * ‖(⟨-1, Real.arctan y⟩ : ℂ)‖
      ≤ Real.exp (-(x + y ^ 2)) * Real.exp (y ^ 2) :=
        mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ < 1 := by
        rw [← Real.exp_add]
        exact Real.exp_lt_one_iff.2 (by linarith)

/-- The push along the collar of the origin. -/
def collarPush (β : IncreasingMap) (hβ : β.FixesNonpos) : puncturedPlane.{u} ⟶ puncturedPlane :=
  push punctureCollar isProperAtEnd_punctureCollar β hβ

theorem collarPush_apply (β : IncreasingMap) (hβ : β.FixesNonpos) (p : Surface.plane.{u} false) :
    Hom.toContinuousMap (collarPush β hβ) (Hom.toContinuousMap punctureCollar p) =
      Hom.toContinuousMap punctureCollar
        (Hom.toContinuousMap (planeProd β IncreasingMap.id) p) := by
  rw [collarPush, push, extend_apply]

theorem collarPush_ray (β : IncreasingMap) (hβ : β.FixesNonpos) {z : ℂ} (hz : z ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ puncturedMap (collarPush.{u} β hβ) z = s • z := by
  rw [puncturedMap, dif_pos hz]
  by_cases h : puncturedPoint.{u} z hz ∈ range (Hom.toContinuousMap punctureCollar)
  · obtain ⟨p, hp⟩ := h
    rw [← hp, collarPush_apply, puncturedCoord_punctureCollar]
    have hq := toPlane_forget_map_planeProd.{u} β IncreasingMap.id p
    have e : ModelDisk.toPlane (Hom.toContinuousMap (planeProd β IncreasingMap.id) p) 1 =
        ModelDisk.toPlane p 1 :=
      (congrArg (fun v => v 1) hq).trans (PlaneMap.prod_apply_one _ _ _)
    rw [e, ← puncturedCoord_puncturedPoint.{u} z hz, ← hp, puncturedCoord_punctureCollar]
    refine ⟨_, div_pos
      (Real.exp_pos (-(ModelDisk.toPlane (Hom.toContinuousMap (planeProd β IncreasingMap.id) p) 0
        + ModelDisk.toPlane p 1 ^ 2)))
      (Real.exp_pos (-(ModelDisk.toPlane p 0 + ModelDisk.toPlane p 1 ^ 2))), ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ (Real.exp_ne_zero _)]
  · refine ⟨1, one_pos, ?_⟩
    rw [collarPush, push, extend_of_notMem _ _ _ _ _ (fun h' => h (image_subset_range _ _ h')),
      puncturedCoord_puncturedPoint, one_smul]

theorem collarPush_of_one_le (β : IncreasingMap) (hβ : β.FixesNonpos) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    puncturedMap (collarPush.{u} β hβ) z = z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  rw [puncturedMap, dif_pos hz0]
  by_cases h : puncturedPoint.{u} z hz0 ∈ range (Hom.toContinuousMap punctureCollar)
  · obtain ⟨p, hp⟩ := h
    have hx : ModelDisk.toPlane p 0 ≤ 0 := le_of_not_gt fun hx => absurd hz (not_le.2 (by
      rw [← puncturedCoord_puncturedPoint.{u} z hz0, ← hp]
      exact norm_puncturedCoord_punctureCollar_lt_one hx))
    have hfix : Hom.toContinuousMap (planeProd.{u} β IncreasingMap.id) p = p := by
      refine (ModelDisk.ofPlane_toPlane _).symm.trans ((congrArg ModelDisk.ofPlane
        ((toPlane_forget_map_planeProd β IncreasingMap.id p).trans (PiLp.ext fun i => ?_))).trans
          (ModelDisk.ofPlane_toPlane _))
      fin_cases i
      · exact (PlaneMap.prod_apply_zero _ _ _).trans (hβ _ hx)
      · exact PlaneMap.prod_apply_one _ _ _
    rw [← hp, collarPush_apply, hfix, hp, puncturedCoord_puncturedPoint]
  · rw [collarPush, push, extend_of_notMem _ _ _ _ _ (fun h' => h (image_subset_range _ _ h')),
      puncturedCoord_puncturedPoint]

/-- The depth of the push along the collar. -/
def collarDepth (β : IncreasingMap) (hβ : β.FixesNonpos) : RadialDepth :=
  RadialDepth.ofHom (collarPush.{u} β hβ) (fun _ hz => collarPush_ray β hβ hz)
    fun _ hz => collarPush_of_one_le β hβ hz

theorem hom_collarDepth (β : IncreasingMap) (hβ : β.FixesNonpos) :
    (collarDepth.{u} β hβ).hom = collarPush.{u} β hβ :=
  RadialDepth.hom_ofHom.{u} (collarPush.{u} β hβ) (fun _ hz => collarPush_ray β hβ hz)
    fun _ hz => collarPush_of_one_le β hβ hz

/-! ### The punctured surface -/

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The chart of the punctured surface without its centre. -/
def punctureChart : puncturedPlane ⟶ S' :=
  (exists_comp_eq_of_range_subset j (puncturedIncl ≫ e)
    (range_comp_puncturedIncl_subset hr)).choose

theorem punctureChart_comp : punctureChart hr ≫ j = puncturedIncl ≫ e :=
  (exists_comp_eq_of_range_subset j (puncturedIncl ≫ e)
    (range_comp_puncturedIncl_subset hr)).choose_spec

theorem punctureCollar_comp_chart {c : Surface.plane.{u} false ⟶ S'}
    (hc : c ≫ j = punctureMap ≫ e) : punctureCollar ≫ punctureChart hr = c :=
  hom_eq_of_comp_eq j (by
    rw [Category.assoc, punctureChart_comp, ← Category.assoc, punctureCollar_incl, hc])

theorem map_punctureChart (x : puncturedPlane.{u}) :
    Hom.toContinuousMap j (Hom.toContinuousMap (punctureChart hr) x) =
      Hom.toContinuousMap e (Hom.toContinuousMap puncturedIncl x) := by
  rw [← ContinuousMap.comp_apply, ← Hom.toContinuousMap_comp, punctureChart_comp,
    Hom.toContinuousMap_comp, ContinuousMap.comp_apply]

/-- The closed unit disc of the chart. -/
abbrev chartDiscSet : Set puncturedPlane.{u} :=
  {x | ‖puncturedCoord x‖ ≤ 1}

theorem isClosed_image_chartDiscSet :
    IsClosed (Hom.toContinuousMap (punctureChart hr) '' chartDiscSet) := by
  have hK : IsCompact (Hom.toContinuousMap e ''
      ((fun z => ModelDisk.ofPlane.{u} (planeCoords z)) '' Metric.closedBall (0 : ℂ) 1)) :=
    ((isCompact_closedBall _ _).image
      (ModelDisk.continuous_ofPlane.comp planeCoords.continuous)).image
      (Hom.toContinuousMap e).continuous
  convert hK.isClosed.preimage (Hom.toContinuousMap j).continuous using 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, ⟨puncturedCoord x, mem_closedBall_zero_iff.2 hx, rfl⟩, ?_⟩
    rw [map_punctureChart]
    exact congrArg (Hom.toContinuousMap e)
      ((congrArg ModelDisk.ofPlane (planeCoords.apply_symm_apply _)).trans
        (ModelDisk.ofPlane_toPlane _))
  · rintro q ⟨_, ⟨z, hz, rfl⟩, hq⟩
    have hz0 : z ≠ 0 := fun h => hr.subset ⟨q, rfl⟩ <| by
      subst h
      exact hq.symm.trans (congrArg (Hom.toContinuousMap e)
        (congrArg ModelDisk.ofPlane (map_zero planeCoords)))
    refine ⟨puncturedPoint z hz0, ?_, Hom.injective j ((map_punctureChart hr _).trans hq)⟩
    rw [chartDiscSet, mem_ofPred_eq, puncturedCoord_puncturedPoint]
    exact mem_closedBall_zero_iff.1 hz

theorem hom_fixes (d : RadialDepth) (x : puncturedPlane.{u}) (hx : x ∉ chartDiscSet) :
    Hom.toContinuousMap d.hom x = x :=
  d.hom_apply_of_one_le (not_le.1 hx).le

/-- The embedding of the punctured surface in itself given by a depth. -/
def radialPush (d : RadialDepth) : S' ⟶ S' :=
  extend (punctureChart hr) d.hom chartDiscSet (isClosed_image_chartDiscSet hr) (hom_fixes d)

theorem punctureChart_radialPush (d : RadialDepth) :
    punctureChart hr ≫ radialPush hr d = d.hom ≫ punctureChart hr :=
  comp_extend _ _ _ _ _

theorem radialPush_postcomp (d : RadialDepth) (β : IncreasingMap) (hβ : β.FixesNonpos) :
    radialPush hr (d.postcomp β hβ) =
      radialPush hr d ≫ radialPush hr (RadialDepth.ofRadial β hβ) := by
  refine Eq.symm ((extend_comp _ _ _ _ _ _ _ fun x hx => ?_).trans
    (extend_congr _ (d.hom_postcomp β hβ).symm _ _ _ _))
  rw [← d.hom_postcomp β hβ]
  exact hom_fixes _ x hx

/-- The push along a plane beside the puncture is radial. -/
theorem radialPush_collarDepth {c : Surface.plane.{u} false ⟶ S'}
    (hc : c ≫ j = punctureMap ≫ e) (hp : IsProperAtEnd c) (β : IncreasingMap)
    (hβ : β.FixesNonpos) : radialPush hr (collarDepth.{u} β hβ) = push c hp β hβ := by
  refine Subtype.ext (ContinuousMap.ext fun q => ?_)
  change Hom.toContinuousMap (radialPush hr (collarDepth.{u} β hβ)) q =
    Hom.toContinuousMap (push c hp β hβ) q
  have hcc : ∀ p, Hom.toContinuousMap (punctureChart hr) (Hom.toContinuousMap punctureCollar p) =
      Hom.toContinuousMap c p := fun p => by
    rw [← ContinuousMap.comp_apply, ← Hom.toContinuousMap_comp, punctureCollar_comp_chart hr hc]
  by_cases h : q ∈ range (Hom.toContinuousMap c)
  · obtain ⟨p, rfl⟩ := h
    rw [push, extend_apply, ← hcc p, radialPush, extend_apply, hom_collarDepth, collarPush_apply,
      hcc]
  · rw [push, extend_of_notMem _ _ _ _ _ (fun h' => h (image_subset_range _ _ h')), radialPush]
    by_cases h' : q ∈ range (Hom.toContinuousMap (punctureChart hr))
    · obtain ⟨x, rfl⟩ := h'
      rw [extend_apply, hom_collarDepth, collarPush, push, extend_of_notMem]
      rintro ⟨p, -, rfl⟩
      exact h ⟨p, (hcc p).symm⟩
    · exact extend_of_notMem _ _ _ _ _ fun h'' => h' (image_subset_range _ _ h'')

/-- Depths with continuous values give a continuous family of embeddings of the surface. -/
theorem continuous_radialPush {T : Type*} [TopologicalSpace T] (d : T → RadialDepth)
    (hd : ContinuousOn (fun q : T × ℂ => (d q.1).depth q.2) (univ ×ˢ {0}ᶜ)) :
    Continuous fun t => radialPush hr (d t) :=
  continuous_extend _ _ _ _ (fun t => hom_fixes (d t)) (RadialDepth.continuous_hom d hd)

/-- A point of the pushed surface in the chart is the image of a point of the chart. -/
theorem exists_eq_map_of_radialPush (d : RadialDepth) {q : S'} {p : Surface.plane.{u} false}
    (h : Hom.toContinuousMap j (Hom.toContinuousMap (radialPush hr d) q) =
      Hom.toContinuousMap e p) :
    ∃ z : ℂ, z ≠ 0 ∧ planeCoords.symm (ModelDisk.toPlane p) = d.map z := by
  by_cases hq : q ∈ range (Hom.toContinuousMap (punctureChart hr))
  · obtain ⟨x, rfl⟩ := hq
    rw [radialPush, extend_apply, map_punctureChart] at h
    exact ⟨_, puncturedCoord_ne_zero x,
      (congrArg (fun y => planeCoords.symm (ModelDisk.toPlane y)) (Hom.injective e h)).symm.trans
        (d.puncturedCoord_hom x)⟩
  · rw [radialPush, extend_of_notMem _ _ _ _ _ (fun h' => hq (image_subset_range _ _ h'))] at h
    have hp : p ≠ ModelDisk.ofPlane 0 := by
      rintro rfl
      exact hr.subset ⟨q, rfl⟩ h
    obtain ⟨x, hx⟩ := (range_puncturedIncl.symm.subset hp :
      p ∈ range (Hom.toContinuousMap puncturedIncl))
    exact absurd ⟨x, Hom.injective j
      ((map_punctureChart hr x).trans ((congrArg _ hx).trans h.symm))⟩ hq

/-- The pushed surface keeps a distance from the centre when the depth is bounded. -/
theorem norm_ge_of_radialPush (d : RadialDepth) {B : ℝ} (hB : ∀ z, z ≠ 0 → d.depth z ≤ B)
    {q : S'} {p : Surface.plane.{u} false}
    (h : Hom.toContinuousMap j (Hom.toContinuousMap (radialPush hr d) q) =
      Hom.toContinuousMap e p) :
    Real.exp (-B) ≤ ‖ModelDisk.toPlane p‖ := by
  obtain ⟨z, hz, e'⟩ := exists_eq_map_of_radialPush hr d h
  rw [← planeCoords.symm.norm_map, e', d.norm_map hz]
  exact Real.exp_le_exp.2 (neg_le_neg (hB z hz))

end FactorizationHomology.Bridge

end
