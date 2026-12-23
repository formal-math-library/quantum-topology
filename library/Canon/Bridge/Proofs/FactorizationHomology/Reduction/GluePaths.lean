/-
The loops round a marked point and round a puncture, as turns of a glued disc.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GlueMaps
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPath

/-!
# The loops in the glued punctured plane

A surface of the punctured plane gives a glued one continuously. Moved inwards with the layers, the
loop of the disc attached at a marked point becomes the glued disc carried once round clockwise,
and the loop of the nearer of two discs attached at a puncture becomes, beside the farther one, the
glued disc carried once round anticlockwise.

* `FactorizationHomology.Bridge.continuous_glueDiscOut`, `continuous_glueDiscIn`.
* `centreLoopHom`, `centreLoopHom_component`, `centreLoopHom_homotopic`: round the marked point.
* `farAttach`, `nearLoopHom`, `nearLoopHom_component`,
  `nearLoopHom_homotopic`: round the puncture.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap Mfld2Op

variable {D : Surface.{u} false}

/-! ### The marked point -/

theorem continuous_glueDiscIn :
    Continuous fun g : D ⟶ puncturedPlane.{u} => glueDiscIn g := by
  rw [show (fun g : D ⟶ puncturedPlane.{u} => glueDiscIn g) = fun g : D ⟶ puncturedPlane.{u} =>
      inHom (planeRadial innerRadial extendsToOrigin_innerRadial)
        (toContinuousMap_planeRadial_zero _) (g ≫ radialPunctured IncreasingMap.squeeze) _
    from funext fun g => pairMap_inHom g _ _ _ inSeparated_glueIn]
  exact continuous_inHom _ continuous_const _ _
    ((Surface.continuous_comp false _ _ _).comp (continuous_id.prodMk continuous_const)) _

theorem mix_shrink_squeeze_zero (t : ℝ) :
    IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.squeeze bounded 0 = 0 := by
  simp [squeeze_of_nonpos, bounded_zero]

theorem mix_shrink_id_zero (t : ℝ) :
    IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded 0 = 0 := by
  simp [bounded_zero]

/-- The end plane of the loop round the centre. -/
def centreEnd (t : ℝ) : Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  planeProd (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.squeeze bounded)
    (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded)

theorem toContinuousMap_centreEnd_zero (t : ℝ) :
    Hom.toContinuousMap (centreEnd.{u} t) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0 :=
  toContinuousMap_planeProd_zero (mix_shrink_squeeze_zero t) (mix_shrink_id_zero t)

theorem continuous_centreEnd : Continuous fun t : I => centreEnd.{u} t := by
  have hs : Continuous fun q : I × ℝ => LoopTime.shrink (q.1 : ℝ) :=
    LoopTime.continuous_shrink.comp (continuous_subtype_val.comp continuous_fst)
  exact continuous_planeProd _ _ ((continuous_mix _ _).comp (hs.prodMk continuous_snd))
    ((continuous_mix _ _).comp (hs.prodMk continuous_snd))

theorem inSeparated_centreEnd (t : ℝ) : InSeparated (centreEnd.{u} t) (centreDisc t) := by
  intro z x e
  rw [puncturedCoord_comp, centreEnd, planeComplexMap_planeProd, planeComplexMap_centreDisc] at e
  rcases separated_loop t with H | H
  · exact H _ _ (congrArg Complex.re e)
  · exact H _ _ (congrArg Complex.im e)

theorem centreEnd_of_shrink {t : ℝ} (h : LoopTime.shrink t = 0) :
    centreEnd.{u} t = planeProd IncreasingMap.squeeze IncreasingMap.id := by
  rw [centreEnd, h, mix_zero, mix_zero]

theorem centreEnd_zero :
    centreEnd.{u} 0 = planeProd IncreasingMap.squeeze IncreasingMap.id :=
  centreEnd_of_shrink (LoopTime.shrink_of_le le_rfl)

theorem centreEnd_one :
    centreEnd.{u} 1 = planeProd IncreasingMap.squeeze IncreasingMap.id :=
  centreEnd_of_shrink (LoopTime.shrink_of_ge le_rfl)

theorem centreDisc_zero : centreDisc.{u} 0 = attachSector :=
  centreLoopDisc.source

theorem centreDisc_one : centreDisc.{u} 1 = attachSector :=
  centreLoopDisc.target

/-- The loop round the centre of the marked plane. -/
def centreLoopHom : Path dotHom.{u} dotHom where
  toFun t := inHom (centreEnd t) (toContinuousMap_centreEnd_zero t) (centreDisc t)
    (inSeparated_centreEnd t)
  continuous_toFun := continuous_inHom _ continuous_centreEnd _ _
    centreLoopDisc.continuous _
  source' := inHom_congr centreEnd_zero centreDisc_zero _ _ _ _
  target' := inHom_congr centreEnd_one centreDisc_one _ _ _ _

/-- The components are those of the loop round the centre. -/
theorem centreLoopHom_component (t : ℝ) :
    (rectComponent (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.squeeze bounded)
        (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded)
        ((IncreasingMap.mix (LoopTime.shrink t) beyond (boxAround 4)).comp
          (translate (4 * Real.cos (LoopTime.angle t) - 4)))
        ((IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded).comp
          (translate (-(4 * Real.sin (LoopTime.angle t))))) (0 : Fin 2) :
      Surface.plane.{u} false ⟶ Surface.plane.{u} false) = centreEnd t ∧
    (rectComponent (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.squeeze bounded)
        (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded)
        ((IncreasingMap.mix (LoopTime.shrink t) beyond (boxAround 4)).comp
          (translate (4 * Real.cos (LoopTime.angle t) - 4)))
        ((IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded).comp
          (translate (-(4 * Real.sin (LoopTime.angle t))))) (1 : Fin 2) :
      Surface.plane.{u} false ⟶ Surface.plane.{u} false) = centreDisc t ≫ puncturedIncl :=
  ⟨rfl, rectComponent_one_eq t⟩

/-- The loop round the centre after the radial moves. -/
def centreLoopRadial : Path
    (inHom (planeProd.{u} IncreasingMap.squeeze IncreasingMap.id ≫
        planeRadial innerRadial extendsToOrigin_innerRadial)
      (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl)
        (toContinuousMap_planeRadial_zero _))
      (attachSector ≫ radialPunctured IncreasingMap.squeeze)
      (inSeparated_radial _ squeeze_lt_innerRadial _ _))
    (inHom (planeProd.{u} IncreasingMap.squeeze IncreasingMap.id ≫
        planeRadial innerRadial extendsToOrigin_innerRadial)
      (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl)
        (toContinuousMap_planeRadial_zero _))
      (attachSector ≫ radialPunctured IncreasingMap.squeeze)
      (inSeparated_radial _ squeeze_lt_innerRadial _ _)) where
  toFun t := inHom (centreEnd t ≫ planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_comp_zero (toContinuousMap_centreEnd_zero t)
      (toContinuousMap_planeRadial_zero _))
    (centreDisc t ≫ radialPunctured IncreasingMap.squeeze)
    (inSeparated_radial _ squeeze_lt_innerRadial _ _)
  continuous_toFun := continuous_inHom _ ((Surface.continuous_comp false _ _ _).comp
      (continuous_centreEnd.prodMk continuous_const)) _ _
    ((Surface.continuous_comp false _ _ _).comp
      (centreLoopDisc.continuous.prodMk continuous_const)) _
  source' := inHom_congr (by simp [centreEnd_zero]) (by simp [centreDisc_zero]) _ _ _ _
  target' := inHom_congr (by simp [centreEnd_one]) (by simp [centreDisc_one]) _ _ _ _

/-- The square of the radial moves on the loop round the centre. -/
def centrePushSquare :
    C(I × I, (markedPair markedPlane.{u} (unmarked (Surface.plane.{u} false)) ⟶
      markedOne markedPlane)) where
  toFun p := inHom (centreEnd p.1 ≫
      planeRadial (IncreasingMap.mix p.2 IncreasingMap.id innerRadial)
        (extendsToOrigin_id.mix extendsToOrigin_innerRadial p.2))
    (toContinuousMap_comp_zero (toContinuousMap_centreEnd_zero p.1)
      (toContinuousMap_planeRadial_zero _))
    (centreDisc p.1 ≫
      radialPunctured (IncreasingMap.mix p.2 IncreasingMap.id IncreasingMap.squeeze))
    ((inSeparated_centreEnd p.1).radial
      (isInward_range_planeProd (mix_shrink_squeeze_zero _) (mix_shrink_id_zero _)) _
      fun _ _ h => mix_id_lt p.2 squeeze_lt_innerRadial h)
  continuous_toFun := by
    have hf : Continuous fun p : I × I => centreEnd.{u} p.1 :=
      continuous_centreEnd.comp continuous_fst
    have hg : Continuous fun p : I × I => centreDisc.{u} p.1 :=
      centreLoopDisc.continuous.comp continuous_fst
    have hr : Continuous fun p : I × I =>
        planeRadial.{u} (IncreasingMap.mix p.2 IncreasingMap.id innerRadial)
          (extendsToOrigin_id.mix extendsToOrigin_innerRadial p.2) :=
      continuous_planeRadial_mix _ continuous_snd _ _ extendsToOrigin_id extendsToOrigin_innerRadial
    have hm : Continuous fun p : I × I =>
        radialPunctured.{u} (IncreasingMap.mix p.2 IncreasingMap.id IncreasingMap.squeeze) :=
      (continuous_radialPunctured (fun t : I => IncreasingMap.mix t IncreasingMap.id
        IncreasingMap.squeeze) (continuous_mix _ _)).comp continuous_snd
    exact continuous_inHom _ ((Surface.continuous_comp false _ _ _).comp (hf.prodMk hr)) _ _
      ((Surface.continuous_comp false _ _ _).comp (hg.prodMk hm)) _

theorem mix_self_id (t : I) :
    IncreasingMap.mix t IncreasingMap.id IncreasingMap.id = IncreasingMap.id :=
  IncreasingMap.ext fun x => by simp only [IncreasingMap.mix_apply, IncreasingMap.id_apply]; ring

/-- The square of the spreading on the loop round the centre. -/
def centreSpreadSquare :
    C(I × I, (markedPair markedPlane.{u} (unmarked (Surface.plane.{u} false)) ⟶
      markedOne markedPlane)) where
  toFun p := inHom
    (planeProd
        (IncreasingMap.mix p.2
          (IncreasingMap.mix (LoopTime.shrink p.1) IncreasingMap.squeeze bounded) IncreasingMap.id)
        (IncreasingMap.mix p.2
          (IncreasingMap.mix (LoopTime.shrink p.1) IncreasingMap.id bounded) IncreasingMap.id) ≫
      planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero
        (by simp [squeeze_of_nonpos, bounded_zero]) (by simp [bounded_zero]))
      (toContinuousMap_planeRadial_zero _))
    (centreDisc p.1 ≫ radialPunctured IncreasingMap.squeeze)
    (inSeparated_radial _ squeeze_lt_innerRadial _ _)
  continuous_toFun := by
    refine continuous_inHom _ ((Surface.continuous_comp false _ _ _).comp
      ((continuous_planeProd _ _ ?_ ?_).prodMk continuous_const)) _ _
      ((Surface.continuous_comp false _ _ _).comp ((centreLoopDisc.continuous.comp
        continuous_fst).prodMk continuous_const)) _ <;>
    · have := LoopTime.continuous_shrink
      have := bounded.contDiff.continuous
      have := IncreasingMap.squeeze.contDiff.continuous
      simp only [IncreasingMap.mix_apply, IncreasingMap.id_apply]
      fun_prop

theorem centreLoopHom_trans_push :
    (centreLoopHom.{u}.trans dotPushPath).Homotopic (dotPushPath.trans centreLoopRadial) :=
  Canon.trans_homotopic_trans_of_square centrePushSquare _ _ _ _
    (fun t => by
      simp only [centreLoopHom, centrePushSquare, DFunLike.coe]
      exact inHom_congr (by simp [mix_zero, planeRadial_id])
        (by simp [mix_zero, radialPunctured_id]) _ _ _ _)
    (fun t => by
      simp only [centreLoopRadial, centrePushSquare, DFunLike.coe]
      exact inHom_congr (by simp [mix_one]) (by simp [mix_one]) _ _ _ _)
    (fun s => by
      simp only [centrePushSquare, dotPushPath, DFunLike.coe]
      exact inHom_congr (by simp [centreEnd_zero]) (by simp [centreDisc_zero]) _ _ _ _)
    (fun s => by
      simp only [centrePushSquare, dotPushPath, DFunLike.coe]
      exact inHom_congr (by simp [centreEnd_one]) (by simp [centreDisc_one]) _ _ _ _)

theorem centreLoopRadial_trans_spread :
    (centreLoopRadial.{u}.trans dotSpreadPath).Homotopic
      (dotSpreadPath.trans (centreLoopDisc.map continuous_glueDiscIn)) :=
  Canon.trans_homotopic_trans_of_square centreSpreadSquare _ _ _ _
    (fun t => by
      simp only [centreLoopRadial, centreSpreadSquare, DFunLike.coe]
      exact inHom_congr (by simp [centreEnd, mix_zero]) rfl _ _ _ _)
    (fun t => by
      simp only [centreSpreadSquare, centreLoopDisc, DFunLike.coe]
      exact (pairMap_inHom _ _ _ _ inSeparated_glueIn).trans
        (inHom_congr (by simp [mix_one, planeProd_id]) rfl _ _ _ _))
    (fun s => by
      simp only [centreSpreadSquare, dotSpreadPath, DFunLike.coe]
      exact inHom_congr (by simp [LoopTime.shrink_of_le, mix_zero, mix_self_id])
        (by simp [centreDisc_zero]) _ _ _ _)
    (fun s => by
      simp only [centreSpreadSquare, dotSpreadPath, DFunLike.coe]
      exact inHom_congr (by simp [LoopTime.shrink_of_ge, mix_zero, mix_self_id])
        (by simp [centreDisc_one]) _ _ _ _)

/-- **The loop round the marked point is the glued disc carried once round clockwise.** -/
theorem centreLoopHom_homotopic :
    (centreLoopHom.{u}.trans dotPath.symm).Homotopic
      (dotPath.symm.trans ((turnLoopBack attachSector).map continuous_glueDiscIn)) := by
  have h : (centreLoopHom.{u}.trans (dotPushPath.trans dotSpreadPath)).Homotopic
      ((dotPushPath.trans dotSpreadPath).trans
        ((turnLoopBack attachSector).map continuous_glueDiscIn)) := by
    refine (Path.Homotopic.trans_assoc _ _ _).symm.trans ?_
    refine ((centreLoopHom_trans_push).hcomp (Path.Homotopic.refl _)).trans ?_
    refine (Path.Homotopic.trans_assoc _ _ _).trans ?_
    refine ((Path.Homotopic.refl _).hcomp (centreLoopRadial_trans_spread.trans
      ((Path.Homotopic.refl _).hcomp (centreLoopDisc_homotopic.map ⟨_, continuous_glueDiscIn⟩)))
      ).trans ?_
    exact (Path.Homotopic.trans_assoc _ _ _).symm
  rw [dotPath, Path.symm_symm]
  exact h

/-! ### The puncture -/

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem continuous_glueDiscOut :
    Continuous fun g : D ⟶ puncturedPlane.{u} => glueDiscOut hr g := by
  rw [show (fun g : D ⟶ puncturedPlane.{u} => glueDiscOut hr g) = fun g : D ⟶ puncturedPlane.{u} =>
      outHom hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
        (g ≫ radialPunctured innerRadial) _
    from funext fun g => pairMap_outHom hr g _ _ outSeparated_glueOut]
  exact continuous_outHom hr _
    (ContinuousOn.comp
      (g := (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze).depth)
      (fun z hz => (RadialDepth.contDiffAt _ z hz).continuousAt.continuousWithinAt)
      continuousOn_snd fun q hq => hq.2) _
    ((Surface.continuous_comp false _ _ _).comp (continuous_id.prodMk continuous_const)) _

/-- The farther disc at an extent of shrinking, before the push. -/
def farUnpushed (s : I) : Surface.plane.{u} false ⟶ puncturedPlane :=
  planeProd beyond (IncreasingMap.mix s IncreasingMap.id bounded) ≫ punctureCollar

theorem farUnpushed_zero : farUnpushed.{u} 0 = westAttach := by
  rw [farUnpushed, mix_zero]
  rfl

theorem continuous_farUnpushed : Continuous farUnpushed.{u} :=
  (Surface.continuous_comp false _ _ _).comp ((continuous_planeProd _ _
    (beyond.contDiff.continuous.comp continuous_snd) (continuous_mix _ _)).prodMk continuous_const)

theorem farUnpushed_collarPush (s : I) :
    farUnpushed.{u} s ≫ collarPush IncreasingMap.squeeze fixesNonpos_squeeze = farShrink s := by
  rw [farUnpushed, Category.assoc, collarPush, comp_push, ← Category.assoc, planeProd_comp,
    farShrink]
  rfl

/-- The farther disc not pushed, as a loop. -/
def farUnpushedLoop : Path westAttach.{u} westAttach where
  toFun t := farUnpushed (LoopTime.shrink t)
  continuous_toFun :=
    continuous_farUnpushed.comp (LoopTime.continuous_shrink.comp continuous_subtype_val)
  source' := by simp [LoopTime.shrink_of_le, farUnpushed_zero]
  target' := by simp [LoopTime.shrink_of_ge, farUnpushed_zero]

theorem farUnpushedLoop_homotopic : farUnpushedLoop.{u}.Homotopic (Path.refl _) :=
  ⟨{ toFun := fun p => farUnpushed (unitInterval.symm p.1 * LoopTime.shrink p.2)
     continuous_toFun := continuous_farUnpushed.comp (Continuous.subtype_mk (by
       have := LoopTime.continuous_shrink
       fun_prop) _)
     map_zero_left := fun t => by simp [farUnpushedLoop]
     map_one_left := fun t => by simp [farUnpushed_zero]
     prop' := by
       rintro s t (rfl | rfl) <;>
         simp [LoopTime.shrink_of_le, LoopTime.shrink_of_ge, farUnpushed_zero] }⟩

/-- In the collar of the origin, a point of less height on the same ray lies farther out. -/
theorem one_lt_of_punctureMap_eq_smul {v w : ℂ} (hre : v.re < w.re) {r : ℝ}
    (h : planeComplexMap punctureMap.{u} v = r • planeComplexMap punctureMap.{u} w) : 1 < r := by
  simp only [planeComplexMap_punctureMap] at h
  have h1 : Real.exp (-(v.re + v.im ^ 2)) = r * Real.exp (-(w.re + w.im ^ 2)) := by
    simpa [-Complex.ofReal_exp] using congrArg Complex.re h
  have h2 : Real.exp (-(v.re + v.im ^ 2)) * Real.arctan v.im =
      r * (Real.exp (-(w.re + w.im ^ 2)) * Real.arctan w.im) := by
    simpa [-Complex.ofReal_exp] using congrArg Complex.im h
  rw [← mul_assoc, ← h1] at h2
  have h3 : v.im = w.im :=
    Real.arctan_injective (mul_left_cancel₀ (Real.exp_ne_zero _) h2)
  have h4 : Real.exp (-(w.re + w.im ^ 2)) < Real.exp (-(v.re + v.im ^ 2)) :=
    Real.exp_lt_exp.2 (by rw [h3]; linarith)
  rw [h1] at h4
  exact (lt_mul_iff_one_lt_left (Real.exp_pos _)).1 h4

/-- The loop of the nearer disc stays nearer than the farther one. -/
theorem norm_punctureMap_lt {v w : ℂ} (hv : v.re < 2) (hv' : |v.im| < 1) (hw : 10 < w.re) :
    ‖planeComplexMap punctureMap.{u} w‖ < ‖planeComplexMap punctureMap.{u} v‖ := by
  have key : ∀ z : ℂ, Surface.sqDist ((Surface.forget false).map punctureMap.{u}
      (ModelDisk.ofPlane (planeCoords z))) = ‖planeComplexMap punctureMap.{u} z‖ ^ 2 := fun z => by
    refine (sqDist_punctureMap _).trans ?_
    rw [planeComplexMap_punctureMap, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    simp [planeCoords, -Complex.ofReal_exp]
    ring
  have h := sqDist_lt (q₁ := ModelDisk.ofPlane.{u} (planeCoords v))
    (q₂ := ModelDisk.ofPlane (planeCoords w)) (by simpa [planeCoords] using hv)
    (by simpa [planeCoords] using hv') (by simpa [planeCoords] using hw)
  rw [key, key] at h
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h

theorem puncturedCoord_collar (a b : IncreasingMap) (p : Surface.plane.{u} false) :
    puncturedCoord (Hom.toContinuousMap (planeProd a b ≫ punctureCollar) p) =
      planeComplexMap punctureMap.{u} ⟨a (planeCoords.symm (ModelDisk.toPlane p)).re,
        b (planeCoords.symm (ModelDisk.toPlane p)).im⟩ := by
  rw [puncturedCoord_comp, Category.assoc, punctureCollar_incl, planeComplexMap_comp,
    Function.comp_apply, planeComplexMap_planeProd]

/-- On a common ray the farther disc, pushed along the collar, is farther than the nearer. -/
theorem one_lt_of_nearLoop (t : I) (x y : Surface.plane.{u} false) {r : ℝ}
    (h : (collarDepth.{u} IncreasingMap.squeeze fixesNonpos_squeeze).map
        (puncturedCoord (Hom.toContinuousMap (farUnpushed (LoopTime.shrink t)) x)) =
      r • puncturedCoord (Hom.toContinuousMap (nearLoopDisc t) y)) (hr0 : 0 < r) : 1 < r := by
  rw [← RadialDepth.puncturedCoord_hom, hom_collarDepth, ← ContinuousMap.comp_apply,
    ← Hom.toContinuousMap_comp, farUnpushed_collarPush, farShrink, puncturedCoord_collar] at h
  rw [show nearLoopDisc t = turned (nearShrink (LoopTime.shrink t)) (LoopTime.angle t) from rfl,
    puncturedCoord_comp, planeComplexMap_turned, nearShrink, Category.assoc, punctureCollar_incl,
    planeComplexMap_comp, Function.comp_apply, planeComplexMap_planeProd] at h
  rcases LoopTime.shrink_eq_one_or (t : ℝ) with h₁ | ⟨hc, hs⟩
  · have hn := congrArg (fun z : ℂ => ‖z‖) h
    simp only [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Real.norm_eq_abs,
      abs_of_pos hr0] at hn
    set P := planeCoords.symm (ModelDisk.toPlane x)
    set Q := Complex.exp (-(((LoopTime.angle (t : ℝ) : ℝ) : ℂ) * Complex.I)) *
      planeCoords.symm (ModelDisk.toPlane y)
    have := norm_punctureMap_lt.{u}
      (v := ⟨farMap P.re, IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded P.im⟩)
      (w := ⟨IncreasingMap.mix (LoopTime.shrink t) beyond nearMap Q.re,
        IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded Q.im⟩)
      (farMap_lt _) (by rw [h₁, mix_one]; exact abs_bounded_lt _)
      (by rw [h₁, mix_one]; exact lt_nearMap _)
    rw [hn] at this
    rcases (norm_nonneg (planeComplexMap punctureMap.{u} _)).eq_or_lt with e0 | e0
    · rw [← e0] at this
      simp at this
    · exact (lt_mul_iff_one_lt_left e0).1 this
  · have he : Complex.exp ((LoopTime.angle t : ℝ) * Complex.I) = 1 :=
      Complex.ext (by simp [Complex.exp_re, hc]) (by simp [Complex.exp_im, hs])
    rw [he, one_mul] at h
    refine one_lt_of_punctureMap_eq_smul ?_ h
    have h' : ∀ q, 2 < IncreasingMap.mix (LoopTime.shrink t) beyond nearMap q := fun q => by
      have := lt_mix (t := LoopTime.shrink t) (a := beyond) (b := nearMap) (two_lt_beyond q)
        ((by norm_num : (2 : ℝ) < 10).trans (lt_nearMap q))
      linarith
    exact (farMap_lt _).trans (h' _)

/-- The farther disc of the loop round the puncture, moved with the layers. -/
def farMoved (t s : I) : Surface.plane.{u} false ⟶ S' :=
  farUnpushed (LoopTime.shrink t) ≫ (RadialDepth.mix s
    (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
    (collarDepth.{u} IncreasingMap.squeeze fixesNonpos_squeeze)).hom ≫ punctureChart hr

/-- The nearer disc of the loop round the puncture, moved with the layers. -/
def nearMoved (t s : I) : Surface.plane.{u} false ⟶ S' :=
  (nearLoopDisc t ≫ radialPunctured (IncreasingMap.mix s innerRadial IncreasingMap.id)) ≫
    punctureChart hr

theorem continuous_farMoved : Continuous fun p : I × I => farMoved hr p.1 p.2 := by
  have h₁ : Continuous fun p : I × I => farUnpushed.{u} (LoopTime.shrink p.1) :=
    continuous_farUnpushed.comp
      (LoopTime.continuous_shrink.comp (continuous_subtype_val.comp continuous_fst))
  have h₂ : Continuous fun s : I => (RadialDepth.mix s
      (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
      (collarDepth.{u} IncreasingMap.squeeze fixesNonpos_squeeze)).hom.{u} :=
    RadialDepth.continuous_hom _ (RadialDepth.continuousOn_mix _ _)
  have h₃ : Continuous fun p : I × I => (RadialDepth.mix p.2
      (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
      (collarDepth.{u} IncreasingMap.squeeze fixesNonpos_squeeze)).hom.{u} ≫ punctureChart hr :=
    (Surface.continuous_comp false _ _ _).comp
      ((h₂.comp continuous_snd).prodMk continuous_const)
  exact (Surface.continuous_comp false _ _ _).comp (h₁.prodMk h₃)

theorem continuous_nearMoved : Continuous fun p : I × I => nearMoved hr p.1 p.2 := by
  have h₁ : Continuous fun p : I × I => nearLoopDisc.{u} p.1 :=
    nearLoopDisc.continuous.comp continuous_fst
  have h₂ : Continuous fun s : I =>
      radialPunctured.{u} (IncreasingMap.mix s innerRadial IncreasingMap.id) :=
    continuous_radialPunctured _ (continuous_mix _ _)
  have h₃ : Continuous fun p : I × I => nearLoopDisc.{u} p.1 ≫
      radialPunctured (IncreasingMap.mix p.2 innerRadial IncreasingMap.id) :=
    (Surface.continuous_comp false _ _ _).comp (h₁.prodMk (h₂.comp continuous_snd))
  exact (Surface.continuous_comp false _ _ _).comp (h₃.prodMk continuous_const)

/-- The two discs of the loop round the puncture, moved inwards with the layers. -/
theorem disjoint_nearLoop (t s : I) :
    Disjoint (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (farMoved hr t s))))
      (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (nearMoved hr t s)))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  replace hy : Hom.toContinuousMap (punctureChart hr)
      (Hom.toContinuousMap (radialPunctured (IncreasingMap.mix s innerRadial IncreasingMap.id))
        (Hom.toContinuousMap (nearLoopDisc t) y)) =
      Hom.toContinuousMap (punctureChart hr) (Hom.toContinuousMap (RadialDepth.mix s
          (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
          (collarDepth.{u} IncreasingMap.squeeze fixesNonpos_squeeze)).hom
        (Hom.toContinuousMap (farUnpushed (LoopTime.shrink t)) x)) := hy
  have h := congrArg puncturedCoord (Hom.injective _ hy)
  rw [puncturedCoord_radialPunctured, RadialDepth.puncturedCoord_hom] at h
  exact mix_map_ne_radialScale s _ (puncturedCoord_ne_zero _) (puncturedCoord_ne_zero _)
    (fun r hr0 h' => one_lt_of_nearLoop t x y h' hr0) h.symm

/-- Two discs in the punctured surface, as one morphism. -/
def discPair (f g : Surface.plane.{u} false ⟶ S')
    (hd : Disjoint (range (MarkedPointSurface.forget.map (unmarkedFunctor.map f)))
      (range (MarkedPointSurface.forget.map (unmarkedFunctor.map g)))) :
    markedPair (unmarked (Surface.plane.{u} false)) (unmarked (Surface.plane false)) ⟶
      markedOne (unmarked S') :=
  pairTo (unmarkedFunctor.map f) (unmarkedFunctor.map g) hd
    fun _ hq => absurd hq (Finset.notMem_empty _)

theorem discPair_congr {f f' g g' : Surface.plane.{u} false ⟶ S'} (hf : f = f') (hg : g = g')
    (hd hd') : discPair f g hd = discPair f' g' hd' := by
  subst hf hg
  rfl

theorem continuous_discPair {T : Type*} [TopologicalSpace T]
    (f g : T → (Surface.plane.{u} false ⟶ S')) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, Disjoint (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (f t))))
      (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (g t))))) :
    Continuous fun t => discPair (f t) (g t) (hd t) :=
  continuous_pairTo _ _ ((continuous_unmarkedFunctor_map _ _).comp hf)
    ((continuous_unmarkedFunctor_map _ _).comp hg) _ _

/-- The square of the two discs of the loop round the puncture and the layers. -/
def nearSquare :
    C(I × I, (markedPair (unmarked (Surface.plane.{u} false)) (unmarked (Surface.plane false)) ⟶
      markedOne (unmarked S'))) :=
  ⟨fun p => discPair (farMoved hr p.1 p.2) (nearMoved hr p.1 p.2) (disjoint_nearLoop hr p.1 p.2),
    continuous_discPair _ _ (continuous_farMoved hr) (continuous_nearMoved hr) _⟩

/-- The farther of two discs attached to the punctured surface, beside the nearer. -/
def farAttach : markedPair (unmarked (Surface.plane.{u} false)) (unmarked (Surface.plane false)) ⟶
    markedPair (unmarked S') (unmarked (Surface.plane false)) :=
  pairMap (unmarkedFunctor.map (westAttach ≫ punctureChart hr)) (𝟙 _)
    (hits_unmarked _) (hits_unmarked _)

theorem farAttach_outHom (d : RadialDepth) (g : Surface.plane.{u} false ⟶ puncturedPlane.{u})
    (h : OutSeparated d g) :
    ∃ hd, farAttach hr ≫ outHom hr d g h =
      discPair (westAttach ≫ d.hom ≫ punctureChart hr) (g ≫ punctureChart hr) hd := by
  have e₁ : (westAttach ≫ punctureChart hr) ≫ radialPush hr d =
      westAttach ≫ d.hom ≫ punctureChart hr := by
    rw [Category.assoc, punctureChart_radialPush]
  have hd : Disjoint
      (range (MarkedPointSurface.forget.map
        (unmarkedFunctor.map (westAttach ≫ d.hom ≫ punctureChart hr))))
      (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (g ≫ punctureChart hr)))) :=
    (disjoint_radialPush_chart hr h).mono_left (by
      rw [← e₁]
      rintro _ ⟨x, rfl⟩
      exact ⟨Hom.toContinuousMap (westAttach ≫ punctureChart hr) x, Eq.symm
        ((forget_map_comp_apply (westAttach ≫ punctureChart hr) (radialPush hr d) x : _) :)⟩)
  refine ⟨hd, ?_⟩
  unfold farAttach outHom
  exact (pairMap_pairTo _ _ _ _ _ _ _ _
    (disjoint_comp _ _ (disjoint_radialPush_chart hr h))
    (hits_comp (hits_unmarked _) (hits_unmarked _) fun _ hq =>
      absurd hq (Finset.notMem_empty _))).trans
    (pairTo_congr (((unmarkedFunctor).map_comp _ _).symm.trans (congrArg _ e₁))
      (Category.id_comp _) _ _ _ _)

/-- Two discs in the two layers. -/
def layerPair (p : (Surface.plane.{u} false ⟶ puncturedPlane.{u}) ×
    (Surface.plane.{u} false ⟶ puncturedPlane.{u})) :
    markedPair (unmarked (Surface.plane.{u} false)) (unmarked (Surface.plane false)) ⟶
      markedOne (unmarked S') :=
  discPair
    (p.1 ≫ (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze).hom ≫ punctureChart hr)
    ((p.2 ≫ radialPunctured innerRadial) ≫ punctureChart hr)
    (by
      rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      replace hy : Hom.toContinuousMap (punctureChart hr) (Hom.toContinuousMap
            (radialPunctured innerRadial) (Hom.toContinuousMap p.2 y)) =
          Hom.toContinuousMap (punctureChart hr) (Hom.toContinuousMap (RadialDepth.ofRadial
            IncreasingMap.squeeze fixesNonpos_squeeze).hom (Hom.toContinuousMap p.1 x)) := hy
      have h := congrArg puncturedCoord (Hom.injective _ hy)
      rw [RadialDepth.puncturedCoord_hom] at h
      exact outSeparated_glueOut _ (puncturedCoord_ne_zero _) (Hom.toContinuousMap p.2 y) h.symm)

theorem continuous_layerPair : Continuous (layerPair.{u} hr) := by
  have h₁ : Continuous fun p : (Surface.plane.{u} false ⟶ puncturedPlane.{u}) ×
      (Surface.plane.{u} false ⟶ puncturedPlane.{u}) => p.2 ≫ radialPunctured innerRadial :=
    (Surface.continuous_comp false _ _ _).comp (continuous_snd.prodMk continuous_const)
  exact continuous_discPair _ _
    ((Surface.continuous_comp false _ _ _).comp (continuous_fst.prodMk continuous_const))
    ((Surface.continuous_comp false _ _ _).comp (h₁.prodMk continuous_const)) _

theorem layerPair_west (g : Surface.plane.{u} false ⟶ puncturedPlane.{u}) :
    layerPair hr (westAttach, g) = farAttach hr ≫ glueDiscOut hr g := by
  obtain ⟨hd, h⟩ := farAttach_outHom hr
    (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
    (g ≫ radialPunctured innerRadial) (outSeparated_radial _ squeeze_lt_innerRadial g)
  exact (h.symm.trans (congrArg (farAttach hr ≫ ·)
    (pairMap_outHom hr g _ _ outSeparated_glueOut).symm))

theorem continuous_farAttach_comp :
    Continuous fun f : markedPair (unmarked S') (unmarked (Surface.plane false)) ⟶
      markedOne (unmarked S') => farAttach hr ≫ f :=
  (coveringClass.continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id)

/-- The loop of the nearer of two attached discs round the puncture. -/
def nearLoopHom : Path (farAttach hr ≫ insHom hr) (farAttach hr ≫ insHom hr) where
  toFun t := nearSquare hr (t, 1)
  continuous_toFun := (nearSquare hr).continuous.comp (continuous_id.prodMk continuous_const)
  source' := by
    obtain ⟨hd, h⟩ := farAttach_outHom hr
      (collarDepth.{u} IncreasingMap.squeeze fixesNonpos_squeeze) westAttach (by
        have h := outSeparated_insPath.{u} 1
        simp only [RadialDepth.mix_one, IncreasingMap.mix_one, radialPunctured_id,
          Category.comp_id] at h
        exact h)
    refine Eq.trans ?_ h.symm
    exact discPair_congr
      (by simp [farMoved, LoopTime.shrink_of_le, farUnpushed_zero, RadialDepth.mix_one])
      (by simp [nearMoved, mix_one, radialPunctured_id]) _ _
  target' := by
    obtain ⟨hd, h⟩ := farAttach_outHom hr
      (collarDepth.{u} IncreasingMap.squeeze fixesNonpos_squeeze) westAttach (by
        have h := outSeparated_insPath.{u} 1
        simp only [RadialDepth.mix_one, IncreasingMap.mix_one, radialPunctured_id,
          Category.comp_id] at h
        exact h)
    refine Eq.trans ?_ h.symm
    exact discPair_congr
      (by simp [farMoved, LoopTime.shrink_of_ge, farUnpushed_zero, RadialDepth.mix_one])
      (by simp [nearMoved, mix_one, radialPunctured_id]) _ _

/-- The components, in the surface, are those of the loop of two discs near the point. -/
theorem nearLoopHom_component (t : I) :
    farMoved hr t 1 ≫ j =
      nearComponent e farMap (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded)
        (IncreasingMap.mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) 0 ∧
    nearMoved hr t 1 ≫ j =
      nearComponent e farMap (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded)
        (IncreasingMap.mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) 1 := by
  refine ⟨?_, ?_⟩
  · rw [(nearComponent_eq e t).1, farMoved, RadialDepth.mix_one, hom_collarDepth,
      ← Category.assoc (farUnpushed _), farUnpushed_collarPush, Category.assoc, punctureChart_comp]
    rfl
  · rw [(nearComponent_eq e t).2, nearMoved, mix_one, radialPunctured_id, Category.comp_id,
      Category.assoc, punctureChart_comp]

theorem nearLoopHom_trans :
    (((farUnpushedLoop.{u}.prod nearLoopDisc).map (continuous_layerPair hr)).cast
        (layerPair_west hr westAttach).symm (layerPair_west hr westAttach).symm |>.trans
      ((insPath hr).map (continuous_farAttach_comp hr))).Homotopic
    (((insPath hr).map (continuous_farAttach_comp hr)).trans (nearLoopHom hr)) := by
  refine Canon.trans_homotopic_trans_of_square (nearSquare hr) _ _ _ _
    (fun t => discPair_congr (by simp [farMoved, farUnpushedLoop, RadialDepth.mix_zero])
      (by simp [nearMoved, mix_zero]) _ _)
    (fun t => rfl) (fun s => ?_) (fun s => ?_)
  all_goals
    obtain ⟨hd, h⟩ := farAttach_outHom hr _ _ (outSeparated_insPath.{u} s)
    exact h.trans (discPair_congr
      (by simp [farMoved, LoopTime.shrink_of_le, LoopTime.shrink_of_ge, farUnpushed_zero])
      (by simp [nearMoved, Category.assoc]) _ _)

/-- **The loop of the nearer attached disc round the puncture is, beside the farther one, the glued
disc carried once round anticlockwise.** -/
theorem nearLoopHom_homotopic :
    ((((turnLoop westAttach).map (continuous_glueDiscOut hr)).map
        (continuous_farAttach_comp hr)).trans
      ((insPath hr).map (continuous_farAttach_comp hr))).Homotopic
    (((insPath hr).map (continuous_farAttach_comp hr)).trans (nearLoopHom hr)) := by
  refine Path.Homotopic.trans (Path.Homotopic.hcomp ?_ (Path.Homotopic.refl _))
    (nearLoopHom_trans hr)
  have h : (farUnpushedLoop.{u}.prod nearLoopDisc).Homotopic
      ((Path.refl westAttach).prod (turnLoop westAttach)) :=
    Nonempty.map2 Path.Homotopic.prodHomotopy farUnpushedLoop_homotopic nearLoopDisc_homotopic
  obtain ⟨H⟩ := (h.map ⟨_, continuous_layerPair hr⟩).symm.pathCast
    (layerPair_west hr westAttach).symm (layerPair_west hr westAttach).symm
  refine ⟨{
    toFun := H
    map_zero_left := fun t => (H.apply_zero t).trans (layerPair_west hr _)
    map_one_left := fun t => H.apply_one t
    prop' := fun s t ht => (H.prop' s t ht).trans (layerPair_west hr _) }⟩

end FactorizationHomology.Bridge

end
