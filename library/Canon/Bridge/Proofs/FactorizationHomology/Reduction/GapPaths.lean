/-
The isotopies of the overlaps of gap models to the standard layers.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LayerParameters

/-!
# Isotopies to the standard layers

The gluings at the gaps are joined straight to the standard ones.  On the common part of three
models the isotopies agree with those between the standard three layers: at the marked point and at
the puncture all of them are images of paths in a convex set with the same ends, and the isotopies
on the two sides commute.

* `FactorizationHomology.Bridge.gapFstPath`, `gapSndPath`, `gapFirstPath`, `gapSecondPath`,
  `gapMiddlePath`: the isotopies.
* `gapPaths_left`, `gapPaths_cross`, `gapPaths_right`: their agreement.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The two standard layers at a marked point. -/
def standardLeft : leftSteps :=
  leftStep innerRadial IncreasingMap.squeeze extendsToOrigin_innerRadial squeeze_lt_innerRadial

/-- The two standard layers at a puncture. -/
def standardRight : rightSteps :=
  rightStep IncreasingMap.squeeze innerRadial fixesNonpos_squeeze squeeze_lt_innerRadial

/-- The two standard layers of the punctured plane. -/
def standardMiddle : middleSteps :=
  middleStep IncreasingMap.squeeze innerRadial squeeze_lt_innerRadial

section Steps

variable {i l : ℕ} (h : i < l)

/-- The two layers above a gap, seen above a smaller one. -/
def gapLeftStep : leftSteps :=
  leftStep (innerStep h) (ringInStep h) (extendsToOrigin_innerStep h) (ringInStep_lt_innerStep h)

/-- The two layers below a gap, seen below a greater one. -/
def gapRightStep : rightSteps :=
  rightStep (outerStep h) (ringOutStep h) (fixesNonpos_outerStep h) (outerStep_lt_ringOutStep h)

/-- The map to the first model, moved to the standard gluing at the marked point. -/
def gapFstPath (S' : Surface.{u} false) : Path (gapFst S' h) (glueInBesideSurface S') :=
  ((straightPath convex_leftSteps (gapLeftStep h) standardLeft).map
    (continuous_leftHom (S' := S'))).cast rfl rfl

/-- The map to the second model, moved to the standard gluing at the puncture. -/
def gapSndPath : Path (gapSnd hr h) (glueOutBesideMarked hr) :=
  ((straightPath convex_rightSteps (gapRightStep h) standardRight).map
    (continuous_rightHom hr)).cast rfl rfl

/-- The inner two of three layers, moved to the standard ones. -/
def gapFirstPath (S' : Surface.{u} false) : Path (gapQuadFirst h S') (quadFirst S') :=
  ((straightPath convex_leftSteps (gapLeftStep h) standardLeft).map
    (continuous_firstHom (S' := S'))).cast rfl rfl

/-- The outer two of three layers, moved to the standard ones. -/
def gapSecondPath : Path (gapQuadSecond hr h) (quadSecond hr) :=
  ((straightPath convex_rightSteps (gapRightStep h) standardRight).map
    (continuous_secondHom hr)).cast rfl rfl

end Steps

variable {i l k : ℕ} (h : i < l) (h' : l < k)

/-- The two rings inside the wider one. -/
def gapMiddleStep : middleSteps :=
  middleStep (ringStep h (h.trans h') le_rfl h'.le) (ringStep h' (h.trans h') h.le le_rfl)
    (ringStep_lt_ringStep h h')

/-- The middle two of three layers, moved to the standard ones. -/
def gapMiddlePath (S' : Surface.{u} false) : Path (gapQuadMiddle h h' S') (quadMiddle S') :=
  ((straightPath convex_middleSteps (gapMiddleStep h h') standardMiddle).map
    (continuous_middleHom (S' := S'))).cast rfl rfl

theorem middleLeft_gap :
    middleLeft (gapMiddleStep h h', gapLeftStep (h.trans h')) =
      firstLeft (gapLeftStep h', gapLeftStep h) := by
  refine leftTriples_ext (ContinuousMap.ext fun x => ?_)
    (Prod.ext (ContinuousMap.ext fun x => ?_) (ContinuousMap.ext fun x => ?_))
  · exact (congrArg (fun m : IncreasingMap => m x) (innerStep_trans h h')).symm
  · exact congrArg (fun m : IncreasingMap => m x) (ringStep_ringInStep_left h h')
  · exact congrArg (fun m : IncreasingMap => m x) (ringStep_ringInStep_right h h')

theorem middleRight_gap :
    middleRight (gapMiddleStep h h', gapRightStep (h.trans h')) =
      secondRight (gapRightStep h, gapRightStep h') := by
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun x => ?_)
    (Prod.ext (ContinuousMap.ext fun x => ?_) (ContinuousMap.ext fun x => ?_)))
  · exact (congrArg (fun m : IncreasingMap => m x) (outerStep_trans h h')).symm
  · exact congrArg (fun m : IncreasingMap => m x) (ringStep_ringOutStep_left h h')
  · exact congrArg (fun m : IncreasingMap => m x) (ringStep_ringOutStep_right h h')

/-- The standard isotopy of three layers at the marked point comes from radial maps. -/
theorem quadLeftPath_eq (t : I) :
    quadLeftPath S' (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
        squeeze_comp_inner_lt_inner_comp squeeze_lt_squeeze_comp_inner extendsToOrigin_innerRadial
        inner_comp_squeeze_lt_innerRadial squeeze_comp_lt_inner_comp t =
      leftTripleHom S' (straightPath convex_leftTriples (firstLeft (standardLeft, standardLeft))
        (middleLeft (standardMiddle, standardLeft)) t) := by
  simp only [quadLeftPath, leftTripleHom, DFunLike.coe]
  exact quadLeft_congr (IncreasingMap.ext fun _ => rfl) (IncreasingMap.ext fun _ => rfl)
    (IncreasingMap.ext fun _ => rfl) _ _ _ _ _ _

/-- The standard isotopy of three layers at the puncture comes from radial maps. -/
theorem quadRightPath_eq (t : I) :
    quadRightPath hr (fixesNonpos_squeeze.comp fixesNonpos_squeeze) squeeze_comp_lt_inner_comp
        inner_comp_squeeze_lt_innerRadial fixesNonpos_squeeze squeeze_lt_squeeze_comp_inner
        squeeze_comp_inner_lt_inner_comp t =
      rightTripleHom hr (straightPath convex_rightTriples
        (secondRight (standardRight, standardRight)) (middleRight (standardMiddle, standardRight))
        t) := by
  simp only [quadRightPath, rightTripleHom, DFunLike.coe]
  exact quadRight_congr hr (IncreasingMap.ext fun _ => rfl) (IncreasingMap.ext fun _ => rfl)
    (IncreasingMap.ext fun _ => rfl) _ _ _ _ _ _

/-- **The isotopies agree at the marked point.** -/
theorem gapPaths_left :
    ((classPrecomp coveringClass.continuous_comp (gapQuadFirst h' S')
          (Path.Homotopic.Quotient.mk (gapFstPath h S')) rfl rfl).trans
        (classPostcomp coveringClass.continuous_comp
          (Path.Homotopic.Quotient.mk (gapFirstPath h' S')) (markedLayers hr).left rfl rfl)).trans
        (markedLayers hr).leftPath =
      (classPrecomp coveringClass.continuous_comp (gapQuadMiddle h h' S')
          (Path.Homotopic.Quotient.mk (gapFstPath (h.trans h') S')) (gapQuad_fst h h') rfl).trans
        (classPostcomp coveringClass.continuous_comp
          (Path.Homotopic.Quotient.mk (gapMiddlePath h h' S')) (markedLayers hr).left rfl rfl) := by
  let δ := straightPath convex_leftSteps (gapLeftStep h) standardLeft
  let δ' := straightPath convex_leftSteps (gapLeftStep (h.trans h')) standardLeft
  let γ := straightPath convex_leftSteps (gapLeftStep h') standardLeft
  let μ := straightPath convex_middleSteps (gapMiddleStep h h') standardMiddle
  refine Quotient.sound (homotopic_image_of_convex convex_leftTriples
    (continuous_leftTripleHom (S' := S'))
    ((((Path.refl (gapLeftStep h')).prod δ).map continuous_firstLeft).trans
      ((γ.prod (Path.refl standardLeft)).map continuous_firstLeft) |>.trans
        (straightPath convex_leftTriples (firstLeft (standardLeft, standardLeft))
          (middleLeft (standardMiddle, standardLeft))))
    (((((Path.refl (gapMiddleStep h h')).prod δ').map continuous_middleLeft).trans
      ((μ.prod (Path.refl standardLeft)).map continuous_middleLeft)).cast
        (middleLeft_gap h h').symm rfl) ?_ ?_)
  · exact trans_apply_image
      (trans_apply_image (fun t => firstHom_leftHom (gapLeftStep h') (δ t))
        fun t => firstHom_leftHom (γ t) standardLeft)
      fun t => quadLeftPath_eq t
  · exact fun t => trans_apply_image (f := leftTripleHom S')
      (fun t => middleHom_leftHom (gapMiddleStep h h') (δ' t))
      (fun t => middleHom_leftHom (μ t) standardLeft) t

/-- **The isotopies agree at the puncture.** -/
theorem gapPaths_right :
    ((classPrecomp coveringClass.continuous_comp (gapQuadSecond hr h)
          (Path.Homotopic.Quotient.mk (gapSndPath hr h')) rfl rfl).trans
        (classPostcomp coveringClass.continuous_comp
          (Path.Homotopic.Quotient.mk (gapSecondPath hr h)) (markedLayers hr).right rfl rfl)).trans
        (markedLayers hr).rightPath =
      (classPrecomp coveringClass.continuous_comp (gapQuadMiddle h h' S')
          (Path.Homotopic.Quotient.mk (gapSndPath hr (h.trans h'))) (gapQuad_snd hr h h') rfl).trans
        (classPostcomp coveringClass.continuous_comp
          (Path.Homotopic.Quotient.mk (gapMiddlePath h h' S')) (markedLayers hr).right rfl rfl) := by
  let δ := straightPath convex_rightSteps (gapRightStep h') standardRight
  let δ' := straightPath convex_rightSteps (gapRightStep (h.trans h')) standardRight
  let γ := straightPath convex_rightSteps (gapRightStep h) standardRight
  let μ := straightPath convex_middleSteps (gapMiddleStep h h') standardMiddle
  refine Quotient.sound (homotopic_image_of_convex convex_rightTriples
    (continuous_rightTripleHom hr)
    ((((Path.refl (gapRightStep h)).prod δ).map continuous_secondRight).trans
      ((γ.prod (Path.refl standardRight)).map continuous_secondRight) |>.trans
        (straightPath convex_rightTriples (secondRight (standardRight, standardRight))
          (middleRight (standardMiddle, standardRight))))
    (((((Path.refl (gapMiddleStep h h')).prod δ').map continuous_middleRight).trans
      ((μ.prod (Path.refl standardRight)).map continuous_middleRight)).cast
        (middleRight_gap h h').symm rfl) ?_ ?_)
  · exact trans_apply_image
      (trans_apply_image (fun t => secondHom_rightHom hr (gapRightStep h) (δ t))
        fun t => secondHom_rightHom hr (γ t) standardRight)
      fun t => quadRightPath_eq hr t
  · exact fun t => trans_apply_image (f := rightTripleHom hr)
      (fun t => middleHom_rightHom hr (gapMiddleStep h h') (δ' t))
      (fun t => middleHom_rightHom hr (μ t) standardRight) t

/-- **The isotopies on the two sides commute.** -/
theorem gapPaths_cross :
    (classPrecomp coveringClass.continuous_comp (gapQuadFirst h' S')
        (Path.Homotopic.Quotient.mk (gapSndPath hr h)) rfl rfl).trans
        (classPostcomp coveringClass.continuous_comp
          (Path.Homotopic.Quotient.mk (gapFirstPath h' S')) (markedLayers hr).right rfl rfl) =
      (classPrecomp coveringClass.continuous_comp (gapQuadSecond hr h)
          (Path.Homotopic.Quotient.mk (gapFstPath h' S')) (gapQuad_cross hr h h') rfl).trans
        (classPostcomp coveringClass.continuous_comp
          (Path.Homotopic.Quotient.mk (gapSecondPath hr h)) (markedLayers hr).left rfl
            (markedLayers hr).first_right.symm) :=
  Quotient.sound (homotopic_image_interchange
    (φ := fun (y : rightSteps) (z : leftSteps) => firstHom S' z ≫ rightHom hr y)
    ((coveringClass.continuous_comp _ _ _).comp
      (((continuous_firstHom (S' := S')).comp continuous_snd).prodMk
        ((continuous_rightHom hr).comp continuous_fst)))
    (γ := straightPath convex_rightSteps (gapRightStep h) standardRight)
    (η := straightPath convex_rightSteps (gapRightStep h) standardRight)
    (Path.Homotopic.refl _) (straightPath convex_leftSteps (gapLeftStep h') standardLeft)
    (fun _ => rfl) (fun _ => rfl)
    (fun t => (firstHom_rightHom hr
      (straightPath convex_leftSteps (gapLeftStep h') standardLeft t) (gapRightStep h)).symm)
    fun t => (firstHom_rightHom hr standardLeft
      (straightPath convex_rightSteps (gapRightStep h) standardRight t)).symm)

end FactorizationHomology.Bridge

end
