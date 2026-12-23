/-
The isotopies of the standard gluing to the models of the gaps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AddMiddle
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedGaps
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRound

/-!
# The gap models and the interchange of the two gluings

The model of a gap is joined straight to the standard gluing.  At the overlap of two models these
isotopies, with those of the overlap to the standard layers, give the interchange of the two
standard gluings.  The gluing at the marked point is, up to isotopy, split by putting nothing in the
middle.

* `FactorizationHomology.Bridge.gapMuPath`: the isotopies; `gapMuPaths_interchange`: their
  agreement with the interchange.
* `FactorizationHomology.Bridge.nonempty_path_addMiddle`: the splitting.
-/

universe w u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

/-! ### The radial maps -/

/-- The radial maps of a punctured surface and a marked plane, with an extension. -/
def pairSteps : Set ((C(ℝ, ℝ) × C(ℂ, ℝ)) × C(ℝ, ℝ)) :=
  {p | (IsIncreasing p.1.1 ∧ IsExtension p.1.1 p.1.2) ∧ (IsIncreasing p.2 ∧ IsIdentityBelow p.2) ∧
    IsBelow p.2 p.1.1}

theorem convex_pairSteps : Convex ℝ pairSteps := fun _ hp _ hq _ _ ha hb hab =>
  ⟨⟨hp.1.1.combo hq.1.1 ha hb hab, hp.1.2.combo hq.1.2 hab⟩,
    ⟨hp.2.1.1.combo hq.2.1.1 ha hb hab, hp.2.1.2.combo hq.2.1.2 hab⟩,
    hp.2.2.combo hq.2.2 ha hb hab⟩

/-- The radial maps of a punctured surface, a ring and a marked plane, with an extension. -/
def muTriples : Set ((C(ℝ, ℝ) × C(ℂ, ℝ)) × (C(ℝ, ℝ) × C(ℝ, ℝ))) :=
  {p | (IsIncreasing p.1.1 ∧ IsExtension p.1.1 p.1.2) ∧ (p.2 ∈ middleSteps ∧
    IsIdentityBelow p.2.1) ∧ IsBelow p.2.2 p.1.1}

theorem convex_muTriples : Convex ℝ muTriples := fun _ hp _ hq _ _ ha hb hab =>
  ⟨⟨hp.1.1.combo hq.1.1 ha hb hab, hp.1.2.combo hq.1.2 hab⟩,
    ⟨convex_middleSteps hp.2.1.1 hq.2.1.1 ha hb hab, hp.2.1.2.combo hq.2.1.2 hab⟩,
    hp.2.2.combo hq.2.2 ha hb hab⟩

theorem muTriples_ext {p q : muTriples} (h : p.1.1.1 = q.1.1.1) (h' : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext (Prod.ext h (p.2.1.2.eq (h ▸ q.2.1.2))) h')

/-- A punctured surface and a marked plane given by increasing maps. -/
def pairStep (β b : IncreasingMap) (hβ : β.FixesNonpos) (hb : ExtendsToOrigin b)
    (h : ∀ x y, β y < b x) : pairSteps :=
  ⟨((⟨b, b.differentiable.continuous⟩, (exists_isExtension hb).choose),
      ⟨β, β.differentiable.continuous⟩),
    ⟨isIncreasing_continuousMap b, (exists_isExtension hb).choose_spec⟩,
    ⟨isIncreasing_continuousMap β, hβ⟩, h⟩

/-- Three layers given by increasing maps. -/
def muTriple (β a b : IncreasingMap) (hβ : β.FixesNonpos) (hb : ExtendsToOrigin b)
    (h₁ : ∀ x y, β y < a x) (h₂ : ∀ x y, a y < b x) : muTriples :=
  ⟨((⟨b, b.differentiable.continuous⟩, (exists_isExtension hb).choose),
      (⟨β, β.differentiable.continuous⟩, ⟨a, a.differentiable.continuous⟩)),
    ⟨isIncreasing_continuousMap b, (exists_isExtension hb).choose_spec⟩,
    ⟨⟨isIncreasing_continuousMap β, isIncreasing_continuousMap a, h₁⟩, hβ⟩, h₂⟩

/-- Two layers at the marked point, then in a model. -/
def pairLeft (p : leftSteps × pairSteps) : muTriples :=
  ⟨((p.2.1.1.1.comp p.1.1.1.1, extensionComp p.1.1.1.2 p.2.1.1.2),
      (p.2.1.2, p.2.1.1.1.comp p.1.1.2)),
    ⟨p.1.2.1.1.comp p.2.2.1.1, p.1.2.1.2.comp p.1.2.1.1 p.2.2.1.2⟩,
    ⟨⟨p.2.2.2.1.1, p.1.2.2.1.comp p.2.2.1.1, fun x y => p.2.2.2.2 (p.1.1.2 x) y⟩, p.2.2.2.1.2⟩,
    p.1.2.2.2.comp_right p.2.2.1.1⟩

/-- Two layers at the puncture, then in a model. -/
def pairRight (p : rightSteps × pairSteps) : muTriples :=
  ⟨(p.2.1.1, (p.2.1.2.comp p.1.1.1, p.2.1.2.comp p.1.1.2)),
    p.2.2.1,
    ⟨⟨p.1.2.1.1.comp p.2.2.2.1.1, p.1.2.2.1.comp p.2.2.2.1.1,
        p.1.2.2.2.comp_right p.2.2.2.1.1⟩,
      fun x hx => (congrArg p.2.1.2 (p.1.2.1.2 x hx)).trans (p.2.2.2.1.2 x hx)⟩,
    fun x y => p.2.2.2.2 x (p.1.1.2 y)⟩

theorem continuous_pairLeft : Continuous pairLeft := by
  have hv : Continuous fun p : leftSteps × pairSteps => (p.1.1, p.2.1) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hl := continuous_fst.comp hv
  have hp := continuous_snd.comp hv
  have hb := continuous_fst.comp (continuous_fst.comp hp)
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ ?_)
    (Continuous.prodMk (continuous_snd.comp hp) ?_)) _
  · exact ContinuousMap.continuous_comp'.comp
      ((continuous_fst.comp (continuous_fst.comp hl)).prodMk hb)
  · exact continuous_extensionComp.comp ((continuous_snd.comp (continuous_fst.comp hl)).prodMk
      (continuous_snd.comp (continuous_fst.comp hp)))
  · exact ContinuousMap.continuous_comp'.comp ((continuous_snd.comp hl).prodMk hb)

theorem continuous_pairRight : Continuous pairRight := by
  have hv : Continuous fun p : rightSteps × pairSteps => (p.1.1, p.2.1) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hl := continuous_fst.comp hv
  have hβ := continuous_snd.comp (continuous_snd.comp hv)
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp hv))
    (Continuous.prodMk ?_ ?_)) _
  · exact ContinuousMap.continuous_comp'.comp ((continuous_fst.comp hl).prodMk hβ)
  · exact ContinuousMap.continuous_comp'.comp ((continuous_snd.comp hl).prodMk hβ)

/-- The model of a gap, as radial maps. -/
def gapPairStep (n : ℕ) : pairSteps :=
  pairStep (outerAt n) (innerAt n) (fixesNonpos_outerAt n) (extendsToOrigin_innerAt n)
    (outerAt_lt_innerAt n)

/-- The standard gluing, as radial maps. -/
def standardPair : pairSteps :=
  pairStep IncreasingMap.squeeze innerRadial fixesNonpos_squeeze extendsToOrigin_innerRadial
    squeeze_lt_innerRadial

/-- The two layers of an overlap agree in the two models. -/
theorem pairLeft_gap {i l : ℕ} (h : i < l) :
    pairLeft (gapLeftStep h, gapPairStep i) = pairRight (gapRightStep h, gapPairStep l) := by
  refine muTriples_ext (ContinuousMap.ext fun x => ?_)
    (Prod.ext (ContinuousMap.ext fun x => ?_) (ContinuousMap.ext fun x => ?_))
  · exact congrArg (fun m : IncreasingMap => m x) (innerStep_comp h)
  · exact (congrArg (fun m : IncreasingMap => m x) (outerStep_comp h)).symm
  · exact congrArg (fun m : IncreasingMap => m x)
      ((ringInStep_comp h).trans (ringOutStep_comp h).symm)

/-! ### The gluings -/

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- A punctured surface and a marked plane in the marked surface. -/
def muPairHom (p : pairSteps) :
    markedPair (unmarked S') markedPlane ⟶ markedOne (ofChart e) :=
  pairMu hr p.2.2.1.1.map p.2.1.1.map p.2.2.1.2 (p.2.1.2.extendsToOrigin p.2.1.1) p.2.2.2

theorem continuous_muPairHom : Continuous (muPairHom hr) := by
  unfold muPairHom pairMu
  exact continuous_pairTo _ _
    (((Surface.continuous_comp false _ _ _).comp ((continuous_radialPush hr _
      (continuousOn_depth (f := fun p : pairSteps => p.1.2)
        (continuous_snd.comp continuous_subtype_val) (fun p => p.2.2.1.1)
          fun p => p.2.2.1.2)).prodMk continuous_const)).subtype_mk _)
    (((Surface.continuous_comp false _ _ _).comp
      ((continuous_extensionHom (f := fun p : pairSteps => p.1.1)
        (continuous_fst.comp continuous_subtype_val) _ fun p => p.2.1.2).prodMk
          continuous_const)).subtype_mk _) _ _

/-- Three layers in the marked surface. -/
def muTripleHom (p : muTriples) :
    markedTriple (unmarked S') (unmarked puncturedPlane.{u}) markedPlane ⟶
      markedOne (ofChart e) :=
  layersMu hr p.2.2.1.1.1.map p.2.2.1.1.2.1.map p.2.1.1.map p.2.2.1.2
    (p.2.1.2.extendsToOrigin p.2.1.1) p.2.2.1.1.2.2 p.2.2.2

theorem continuous_muTripleHom : Continuous (muTripleHom hr) := by
  unfold muTripleHom layersMu
  exact continuous_tripleTo _ _ _
    (((Surface.continuous_comp false _ _ _).comp ((continuous_radialPush hr _
      (continuousOn_depth (f := fun p : muTriples => p.1.2.1)
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
          (fun p => p.2.2.1.1.1) fun p => p.2.2.1.2)).prodMk continuous_const)).subtype_mk _)
    (((Surface.continuous_comp false _ _ _).comp (((Surface.continuous_comp false _ _ _).comp
      ((continuous_radialPunctured _ (continuous_eval_map (f := fun p : muTriples => p.1.2.2)
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
          continuous_const)).prodMk continuous_const)).subtype_mk _)
    (((Surface.continuous_comp false _ _ _).comp
      ((continuous_extensionHom (f := fun p : muTriples => p.1.1)
        (continuous_fst.comp continuous_subtype_val) _ fun p => p.2.1.2).prodMk
          continuous_const)).subtype_mk _) _ _ _ _

theorem leftHom_muPairHom (p : leftSteps) (q : pairSteps) :
    leftHom S' p ≫ muPairHom hr q = muTripleHom hr (pairLeft (p, q)) :=
  gapBesideLeft_pairMu hr _ _ _ _ _

theorem rightHom_muPairHom (p : rightSteps) (q : pairSteps) :
    rightHom hr p ≫ muPairHom hr q = muTripleHom hr (pairRight (p, q)) :=
  gapBesideRight_pairMu hr _ _ _ _ _

/-- **The isotopy of the standard gluing to a model.** -/
def gapMuPath (n : ℕ) : Path (glueMu hr) ((markedGaps hr).incl n) :=
  ((straightPath convex_pairSteps standardPair (gapPairStep n)).map
    (continuous_muPairHom hr)).cast rfl rfl

/-- The straight interchange comes from radial maps. -/
theorem interchangePath_eq (t : I) :
    interchangePath hr t = muTripleHom hr (straightPath convex_muTriples
      (pairRight (standardRight, standardPair)) (pairLeft (standardLeft, standardPair)) t) := by
  unfold muTripleHom
  exact layersMu_congr hr (IncreasingMap.ext fun _ => rfl) (IncreasingMap.ext fun _ => rfl)
    (IncreasingMap.ext fun _ => rfl)
    ((fixesNonpos_squeeze.comp fixesNonpos_squeeze).mix fixesNonpos_squeeze t)
    (extendsToOrigin_innerRadial.mix
      (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial) t)
    (mix_lt_mix squeeze_comp_lt_inner_comp squeeze_lt_squeeze_comp_inner t)
    (mix_lt_mix inner_comp_squeeze_lt_innerRadial squeeze_comp_inner_lt_inner_comp t) _ _ _ _

/-- **The isotopies give the interchange at the overlap of two models.** -/
theorem gapMuPaths_interchange {i l : ℕ} (h : i < l) :
    ((classPrecomp coveringClass.continuous_comp (markedLayers hr).left
          (Path.Homotopic.Quotient.mk (gapMuPath hr i)) rfl rfl).trans
        (classPostcomp coveringClass.continuous_comp ((markedGaps hr).fstPath i l h).symm
          ((markedGaps hr).incl i) rfl rfl)).trans
        (classPostcomp coveringClass.continuous_comp ((markedGaps hr).sndPath i l h)
          ((markedGaps hr).incl l) ((markedGaps hr).square i l h).symm rfl) =
      (Path.Homotopic.Quotient.mk (interchangePath hr)).symm.trans
        (classPrecomp coveringClass.continuous_comp (markedLayers hr).right
          (Path.Homotopic.Quotient.mk (gapMuPath hr l)) rfl rfl) := by
  let γ := straightPath convex_pairSteps standardPair (gapPairStep i)
  let γ' := straightPath convex_pairSteps standardPair (gapPairStep l)
  let δ := straightPath convex_leftSteps (gapLeftStep h) standardLeft
  let δ' := straightPath convex_rightSteps (gapRightStep h) standardRight
  refine Quotient.sound (homotopic_image_of_convex convex_muTriples
    (continuous_muTripleHom hr)
    ((((Path.refl standardLeft).prod γ).map continuous_pairLeft).trans
      ((δ.symm.prod (Path.refl (gapPairStep i))).map continuous_pairLeft) |>.trans
        (((δ'.prod (Path.refl (gapPairStep l))).map continuous_pairRight).cast
          (pairLeft_gap h) rfl))
    ((straightPath convex_muTriples (pairRight (standardRight, standardPair))
        (pairLeft (standardLeft, standardPair))).symm.trans
      (((Path.refl standardRight).prod γ').map continuous_pairRight)) ?_ ?_)
  · exact trans_apply_image
      (trans_apply_image (fun t => leftHom_muPairHom hr standardLeft (γ t))
        fun t => leftHom_muPairHom hr (δ.symm t) (gapPairStep i))
      fun t => rightHom_muPairHom hr (δ' t) (gapPairStep l)
  · exact fun t => trans_apply_image (f := muTripleHom hr)
      (fun t => interchangePath_eq hr (σ t))
      (fun t => rightHom_muPairHom hr standardRight (γ' t)) t

end FactorizationHomology.Bridge

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- **Nothing in the middle, then glued at the marked point, is isotopic to the identity.** -/
theorem nonempty_path_addMiddle :
    Nonempty (Path (addMiddle (unmarked S') markedPlane puncturedPlane ≫ (markedLayers hr).left)
      (𝟙 (markedPair (unmarked S') markedPlane))) := by
  let Q : Set (C(ℝ, ℝ) × C(ℂ, ℝ)) := {p | IsIncreasing p.1 ∧ IsExtension p.1 p.2}
  have hQ : Convex ℝ Q := fun _ hp _ hq _ _ ha hb hab =>
    ⟨hp.1.combo hq.1 ha hb hab, hp.2.combo hq.2 hab⟩
  let a : Q := ⟨standardLeft.1.1, standardLeft.2.1⟩
  let b : Q := ⟨(⟨IncreasingMap.id, IncreasingMap.id.differentiable.continuous⟩,
    (exists_isExtension extendsToOrigin_id).choose),
    isIncreasing_continuousMap _, (exists_isExtension extendsToOrigin_id).choose_spec⟩
  let f : Q → (markedPair (unmarked S') markedPlane.{w + 1} ⟶
      markedPair (unmarked S') markedPlane) := fun p =>
    pairMap (𝟙 (unmarked S'))
      (markedEnd (planeRadial p.2.1.map (p.2.2.extendsToOrigin p.2.1))
        (toContinuousMap_planeRadial_zero _)) (hits_id _)
      fun _ hq => ⟨ModelDisk.ofPlane 0,
        (toContinuousMap_planeRadial_zero (p.2.2.extendsToOrigin p.2.1)).trans
          (Finset.mem_singleton.1 hq).symm⟩
  have hf : Continuous f :=
    continuous_pairMap _ _ continuous_const ((continuous_extensionHom (f := fun p : Q => p.1)
      continuous_subtype_val (fun p => p.2.1) fun p => p.2.2).subtype_mk _) _ _
  refine ⟨((straightPath hQ a b).map hf).cast ?_ ?_⟩
  · exact addMiddle_joinLast (𝟙 _) (ringIn IncreasingMap.squeeze)
      (markedEnd (planeRadial innerRadial extendsToOrigin_innerRadial)
        (toContinuousMap_planeRadial_zero _))
      (disjoint_markedEnd_ringIn _ squeeze_lt_innerRadial).symm (hits_id _)
      (fun _ hq => Or.inr ⟨ModelDisk.ofPlane 0,
        (toContinuousMap_planeRadial_zero extendsToOrigin_innerRadial).trans
          (Finset.mem_singleton.1 hq).symm⟩) _ _
  · exact (pairMap_id _ _).symm.trans (pairMap_congr rfl
      (Subtype.ext planeRadial_id.symm) _ _ _ _)

end FactorizationHomology.Bridge

end
