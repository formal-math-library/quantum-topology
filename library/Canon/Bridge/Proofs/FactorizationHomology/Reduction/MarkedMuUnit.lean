/-
The shift of no disc in the marked surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AddMiddle
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarDepthLines
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMuShift

/-!
# The shift respects no disc

With no disc, the isotopy of the shift and the two isotopies of units push the punctured surface
and the marked plane straight; three squares of straight pushes join them.

* `FactorizationHomology.Bridge.markedMuUnitPaths`.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

/-- A side of a square, from its corners. -/
def squareRow {X : Type*} [TopologicalSpace X] (H : C(I × I, X)) (t : I) :
    Path (H (0, t)) (H (1, t)) where
  toFun s := H (s, t)
  source' := rfl
  target' := rfl

/-- A side of a square, from its corners. -/
def squareColumn {X : Type*} [TopologicalSpace X] (H : C(I × I, X)) (s : I) :
    Path (H (s, 0)) (H (s, 1)) where
  toFun t := H (s, t)
  source' := rfl
  target' := rfl

theorem mix_self_eq (t : I) (a : IncreasingMap) : IncreasingMap.mix t a a = a :=
  IncreasingMap.ext fun x => by simp only [IncreasingMap.mix_apply]; ring

theorem mix_symm_swap (t : I) (a b : IncreasingMap) :
    IncreasingMap.mix (unitInterval.symm t) a b = IncreasingMap.mix t b a :=
  IncreasingMap.ext fun x => by
    simp only [IncreasingMap.mix_apply, unitInterval.coe_symm_eq]; ring

theorem planeRadial_congr {a a' : IncreasingMap} (h : a = a') (ha : ExtendsToOrigin a) :
    planeRadial.{w + 1} a ha = planeRadial a' (h ▸ ha) := by
  subst h
  rfl

theorem hits_markedEndHom {f : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false}
    (hf0 : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0) :
    ∀ q ∈ markedPlane.{w + 1}.marks,
      q ∈ range (MarkedPointSurface.forget.map (markedEnd f hf0)) :=
  fun _ hq => ⟨ModelDisk.ofPlane 0, hf0.trans (Finset.mem_singleton.1 hq).symm⟩

theorem norm_comp_innerRadial_lt (f : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false)
    (p : Surface.plane.{w + 1} false) :
    ‖ModelDisk.toPlane (Hom.toContinuousMap
      (f ≫ planeRadial innerRadial extendsToOrigin_innerRadial) p)‖ < Real.exp (-2) := by
  rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
  exact norm_planeRadial_innerRadial_lt _

theorem norm_planeRadial_lt {b : IncreasingMap} (hb : ExtendsToOrigin b) (h : ∀ x, 2 < b x)
    (p : Surface.plane.{w + 1} false) :
    ‖ModelDisk.toPlane (Hom.toContinuousMap (planeRadial b hb) p)‖ < Real.exp (-2) := by
  rw [← planeCoords.symm.norm_map, ← planeComplexMap_apply_coord, planeComplexMap_planeRadial]
  rcases eq_or_ne (planeCoords.symm (ModelDisk.toPlane p)) 0 with e | e
  · rw [e, radialScale_zero, norm_zero]
    exact Real.exp_pos _
  · rw [norm_radialScale _ e]
    exact Real.exp_lt_exp.2 (by linarith [h (-Real.log ‖planeCoords.symm (ModelDisk.toPlane p)‖)])

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem muHom_congr {d d' : RadialDepth}
    {g g' : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false} (hd : d = d') (hg' : g = g')
    (hB : ∀ z, z ≠ 0 → d.depth z ≤ 2) (hg0) (hg) (hB' : ∀ z, z ≠ 0 → d'.depth z ≤ 2) (hg0') (hg'') :
    muHom hr d hB g hg0 hg = muHom hr d' hB' g' hg0' hg'' := by
  subst hd hg'
  rfl

/-- Two pushes glued in the marked surface. -/
theorem pairMap_glueMu (d : RadialDepth)
    (f : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false) (hf0) :
    pairMap (unmarkedFunctor.map (radialPush hr d)) (markedEnd f hf0) (hits_unmarked _)
        (hits_markedEndHom hf0) ≫ glueMu hr =
      muHom hr (d.postcomp IncreasingMap.squeeze fixesNonpos_squeeze) (B := 2)
        (fun _ _ => (squeeze_lt _).le) (f ≫ planeRadial innerRadial extendsToOrigin_innerRadial)
        (toContinuousMap_comp_zero hf0 (toContinuousMap_planeRadial_zero _))
        (norm_comp_innerRadial_lt f) := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · refine congrArg (fun g => (Sum.inr ⟨(0 : Fin 1), g⟩ :
      Fam.Component (markedPair (unmarked S') markedPlane).fam (markedOne (ofChart e)).fam
        (0 : Fin 2))) (Subtype.ext ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (radialPush_postcomp hr d _ _).symm)
  · refine congrArg (fun g => (Sum.inr ⟨(0 : Fin 1), g⟩ :
      Fam.Component (markedPair (unmarked S') markedPlane).fam (markedOne (ofChart e)).fam
        (1 : Fin 2))) (Subtype.ext ?_)
    exact (Category.assoc _ _ _).symm

theorem radialPush_ofRadial_id :
    radialPush hr (RadialDepth.ofRadial IncreasingMap.id fixesNonpos_id) = 𝟙 S' := by
  rw [← collarDepth_id.{w + 1}, radialPush_collarDepth hr (chartCollar_comp hr)
    (isProperAtEnd_chartCollar hr)]
  exact Surface.push_id _ _

/-- A pushed marked plane glued beside the punctured surface. -/
theorem pairMap_id_glueMu (f : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false) (hf0)
    (h₁ h₂) :
    pairMap (𝟙 (unmarked S')) (markedEnd f hf0) h₁ h₂ ≫ glueMu hr =
      muHom hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) (B := 2)
        (fun _ _ => (squeeze_lt _).le) (f ≫ planeRadial innerRadial extendsToOrigin_innerRadial)
        (toContinuousMap_comp_zero hf0 (toContinuousMap_planeRadial_zero _))
        (norm_comp_innerRadial_lt f) :=
  ((congrArg (· ≫ glueMu hr) (pairMap_congr ((congrArg unmarkedFunctor.map
    (radialPush_ofRadial_id hr)).trans (unmarkedFunctor.map_id S')).symm rfl _ _ _ _)).trans
      (pairMap_glueMu hr _ f hf0)).trans (muHom_congr hr (RadialDepth.ext rfl) rfl _ _ _ _ _ _)

/-- A pushed punctured surface glued beside the marked plane. -/
theorem pairMap_glueMu_id (d : RadialDepth) (h₁ h₂) :
    pairMap (unmarkedFunctor.map (radialPush hr d)) (𝟙 markedPlane) h₁ h₂ ≫ glueMu hr =
      muHom hr (d.postcomp IncreasingMap.squeeze fixesNonpos_squeeze) (B := 2)
        (fun _ _ => (squeeze_lt _).le) (planeRadial innerRadial extendsToOrigin_innerRadial)
        (toContinuousMap_planeRadial_zero _) norm_planeRadial_innerRadial_lt :=
  ((congrArg (· ≫ glueMu hr) (pairMap_congr rfl
    (Subtype.ext (a2 := markedEnd (𝟙 (Surface.plane.{w + 1} false))
      (by rw [Hom.toContinuousMap_id]; rfl)) rfl) _ _ _ _)).trans (pairMap_glueMu hr d _ _)).trans
    (muHom_congr hr rfl (Category.id_comp _) _ _ _ _ _ _)

theorem addMiddle_inBeside (f : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false) (hf0)
    (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) (h : InSeparated f g) :
    addMiddle (unmarked S') markedPlane (Surface.plane false) ≫ inBeside (unmarked S') f hf0 g h =
      pairMap (𝟙 _) (markedEnd f hf0) (hits_id _) (hits_markedEndHom hf0) :=
  addMiddle_joinLast _ _ _ _ _ _ _ _

theorem addMiddle_outBeside (d : RadialDepth) (g : Surface.plane.{w + 1} false ⟶ puncturedPlane)
    (h : OutSeparated d g) :
    addMiddle (unmarked S') markedPlane (Surface.plane false) ≫ outBeside hr markedPlane d g h =
      pairMap (unmarkedFunctor.map (radialPush hr d)) (𝟙 _) (hits_unmarked _) (hits_id _) :=
  addMiddle_joinFirst _ _ _ _ _ _ _ _

theorem addMiddle_inBeside_glueMu
    (f : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false) (hf0)
    (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) (h : InSeparated f g) :
    addMiddle (unmarked S') markedPlane (Surface.plane false) ≫
        (inBeside (unmarked S') f hf0 g h ≫ glueMu hr) =
      muHom hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) (B := 2)
        (fun _ _ => (squeeze_lt _).le) (f ≫ planeRadial innerRadial extendsToOrigin_innerRadial)
        (toContinuousMap_comp_zero hf0 (toContinuousMap_planeRadial_zero _))
        (norm_comp_innerRadial_lt f) :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ glueMu hr)
    (addMiddle_inBeside f hf0 g h))).trans
      (pairMap_id_glueMu hr f hf0 _ _)

theorem addMiddle_outBeside_glueMu (d : RadialDepth)
    (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) (h : OutSeparated d g) :
    addMiddle (unmarked S') markedPlane (Surface.plane false) ≫
        (outBeside hr markedPlane d g h ≫ glueMu hr) =
      muHom hr (d.postcomp IncreasingMap.squeeze fixesNonpos_squeeze) (B := 2)
        (fun _ _ => (squeeze_lt _).le) (planeRadial innerRadial extendsToOrigin_innerRadial)
        (toContinuousMap_planeRadial_zero _) norm_planeRadial_innerRadial_lt :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ glueMu hr)
    (addMiddle_outBeside hr d g h))).trans
      (pairMap_glueMu_id hr d _ _)

theorem addMiddle_layersMu {β a b : IncreasingMap} (hβ : β.FixesNonpos) (hb : ExtendsToOrigin b)
    (h₁ : ∀ x y, β y < a x) (h₂ : ∀ x y, a y < b x) (hβ₂ : ∀ x, β x < 2) (hb₂ : ∀ x, 2 < b x)
    (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) :
    addMiddle (unmarked S') markedPlane (Surface.plane false) ≫
        (discBeside (unmarked S') markedPlane g ≫ layersMu hr β a b hβ hb h₁ h₂) =
      muHom hr (RadialDepth.ofRadial β hβ) (B := 2) (fun _ _ => (hβ₂ _).le) (planeRadial b hb)
        (toContinuousMap_planeRadial_zero hb) (norm_planeRadial_lt hb hb₂) := by
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (addMiddle_discBeside g)).trans
    (addMiddle_tripleTo (muOuter hr (RadialDepth.ofRadial β hβ)) (ringMu e a)
      (muInner e (planeRadial b hb) (toContinuousMap_planeRadial_zero hb)) _ _ _ _
      fun q hq => Or.inr ⟨ModelDisk.ofPlane 0,
      ((forget_map_comp_apply _ e _).trans
        (congrArg ((Surface.forget false).map e) (toContinuousMap_planeRadial_zero hb))).trans
          (Finset.mem_singleton.1 hq).symm⟩))).trans ?_
  refine markedHom_ext fun i => ?_
  fin_cases i <;> rfl

theorem mix_squeeze_lt_two (s t : I) (x : ℝ) :
    IncreasingMap.mix s IncreasingMap.squeeze
      ((IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id).comp IncreasingMap.squeeze) x <
        2 := by
  have h := mix_lt (t := s) (a := IncreasingMap.squeeze) (b := (IncreasingMap.mix t
    IncreasingMap.squeeze IncreasingMap.id).comp IncreasingMap.squeeze) (x := x) (A := (2 : ℝ))
    (B := (2 : ℝ)) (squeeze_lt _) (squeeze_lt _)
  linarith

theorem two_lt_mix_innerRadial (s t : I) (x : ℝ) :
    2 < IncreasingMap.mix s ((IncreasingMap.mix t innerRadial IncreasingMap.id).comp innerRadial)
      innerRadial x := by
  have h := lt_mix (t := s) (a := (IncreasingMap.mix t innerRadial IncreasingMap.id).comp
    innerRadial) (b := innerRadial) (x := x) (A := (3 : ℝ)) (B := (3 : ℝ))
    (three_lt_innerRadial _) (three_lt_innerRadial _)
  linarith

/-- The square of pushes of the marked plane. -/
def endSquare : C(I × I, markedPair (unmarked S') markedPlane ⟶ markedOne (ofChart e)) :=
  ⟨fun p => muHom hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) (B := 2)
      (fun _ _ => (squeeze_lt _).le)
      ((planeProd (IncreasingMap.mix p.1 IncreasingMap.squeeze IncreasingMap.id) IncreasingMap.id ≫
        planeRadial (IncreasingMap.mix p.2 IncreasingMap.id innerRadial)
          (extendsToOrigin_id.mix extendsToOrigin_innerRadial p.2)) ≫
        planeRadial innerRadial extendsToOrigin_innerRadial)
      (toContinuousMap_comp_zero (toContinuousMap_comp_zero
        (toContinuousMap_planeProd_zero (mix_squeeze_id_zero p.1) rfl)
        (toContinuousMap_planeRadial_zero _)) (toContinuousMap_planeRadial_zero _))
      (norm_comp_innerRadial_lt _),
    continuous_muHom hr _ (ContinuousOn.comp
        (g := (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze).depth)
        (fun z hz => ((RadialDepth.ofRadial _ _).contDiffAt z hz).continuousAt.continuousWithinAt)
        continuousOn_snd fun _ hq => hq.2) _ _
      ((Surface.continuous_comp false _ _ _).comp (((Surface.continuous_comp false _ _ _).comp
        ((continuous_planeProd _ _ ((continuous_mix _ _).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd).prodMk
          (continuous_planeRadial_mix _ continuous_snd _ _ extendsToOrigin_id
            extendsToOrigin_innerRadial))).prodMk continuous_const)) _ _⟩

theorem continuous_outerInnerSquare :
    Continuous fun p : I × I => planeRadial.{w + 1}
      (IncreasingMap.mix p.1 ((IncreasingMap.mix p.2 innerRadial IncreasingMap.id).comp innerRadial)
        innerRadial)
      (((extendsToOrigin_innerRadial.mix extendsToOrigin_id p.2).comp
        extendsToOrigin_innerRadial).mix extendsToOrigin_innerRadial p.1) := by
  obtain ⟨h, hc, hh⟩ := id extendsToOrigin_innerRadial
  have := hc.continuous
  refine continuous_planeRadial _ _ (fun p z => (1 - (p.1 : ℝ)) *
    (h (Real.exp (-((1 - (p.2 : ℝ)) * h z)) • z) + (1 - (p.2 : ℝ)) * h z) + (p.1 : ℝ) * h z)
    (by fun_prop) fun p z hz => ?_
  have hne : Real.exp (-((1 - (p.2 : ℝ)) * h z)) • z ≠ 0 :=
    smul_ne_zero (Real.exp_ne_zero _) hz
  have hl : -Real.log ‖Real.exp (-((1 - (p.2 : ℝ)) * h z)) • z‖ =
      IncreasingMap.mix p.2 innerRadial IncreasingMap.id (-Real.log ‖z‖) := by
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp,
      Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 hz), Real.log_exp, hh z hz,
      IncreasingMap.mix_apply, IncreasingMap.id_apply]
    ring
  have hl' : Real.log ‖Real.exp (-((1 - (p.2 : ℝ)) * h z)) • z‖ =
      -IncreasingMap.mix p.2 innerRadial IncreasingMap.id (-Real.log ‖z‖) := by linarith
  rw [hh _ hne, hl, hl']
  simp only [hh z hz, IncreasingMap.mix_apply, IncreasingMap.comp_apply, IncreasingMap.id_apply]
  ring

/-- The square between the two layerings of the punctured surface and the marked plane. -/
def layerSquare : C(I × I, markedPair (unmarked S') markedPlane ⟶ markedOne (ofChart e)) :=
  ⟨fun p => muHom hr (RadialDepth.ofRadial (IncreasingMap.mix p.1 IncreasingMap.squeeze
        ((IncreasingMap.mix p.2 IncreasingMap.squeeze IncreasingMap.id).comp
          IncreasingMap.squeeze))
        (fixesNonpos_squeeze.mix ((fixesNonpos_squeeze.mix fixesNonpos_id p.2).comp
          fixesNonpos_squeeze) p.1)) (B := 2) (fun _ _ => (mix_squeeze_lt_two _ _ _).le)
      (planeRadial (IncreasingMap.mix p.1
        ((IncreasingMap.mix p.2 innerRadial IncreasingMap.id).comp innerRadial) innerRadial)
        (((extendsToOrigin_innerRadial.mix extendsToOrigin_id p.2).comp
          extendsToOrigin_innerRadial).mix extendsToOrigin_innerRadial p.1))
      (toContinuousMap_planeRadial_zero _) (norm_planeRadial_lt _ (two_lt_mix_innerRadial _ _)),
    continuous_muHom hr _ (by
        simp only [RadialDepth.ofRadial, IncreasingMap.mix_apply, IncreasingMap.comp_apply,
          IncreasingMap.id_apply]
        have := IncreasingMap.squeeze.contDiff.continuous
        have hl : ContinuousOn (fun q : (I × I) × ℂ => -Real.log ‖q.2‖)
            (univ ×ˢ ({0} : Set ℂ)ᶜ) :=
          ((continuous_norm.comp continuous_snd).continuousOn.log
            fun q hq => norm_ne_zero_iff.2 hq.2).neg
        fun_prop) _ _ continuous_outerInnerSquare _ _⟩

/-- The depths between radial and collar pushes. -/
abbrev collarSquareDepth (p : I × I) : RadialDepth :=
  RadialDepth.mix p.2 (RadialDepth.mix p.1
      (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
      (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze))
    (RadialDepth.ofRadial IncreasingMap.id fixesNonpos_id)

/-- The square between radial and collar pushes of the punctured surface. -/
def collarSquare : C(I × I, markedPair (unmarked S') markedPlane ⟶ markedOne (ofChart e)) :=
  ⟨fun p => muHom hr ((collarSquareDepth.{w} p).postcomp IncreasingMap.squeeze fixesNonpos_squeeze)
      (B := 2) (fun _ _ => (squeeze_lt _).le) (planeRadial innerRadial extendsToOrigin_innerRadial)
      (toContinuousMap_planeRadial_zero _) norm_planeRadial_innerRadial_lt,
    continuous_muHom hr _ (by
        simp only [RadialDepth.postcomp, RadialDepth.mix_depth]
        have := IncreasingMap.squeeze.contDiff.continuous
        have hc : ∀ d : RadialDepth, ContinuousOn (fun q : (I × I) × ℂ => d.depth q.2)
            (univ ×ˢ ({0} : Set ℂ)ᶜ) := fun d => ContinuousOn.comp (g := d.depth)
          (fun z hz => (d.contDiffAt z hz).continuousAt.continuousWithinAt)
          continuousOn_snd fun q hq => hq.2
        have := hc (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
        have := hc (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze)
        have := hc (RadialDepth.ofRadial IncreasingMap.id fixesNonpos_id)
        fun_prop) _ _ continuous_const _ _⟩

/-- The punctured surface alone, pushed to the identity, beside the marked plane. -/
def outUnitBeside :
    Path (addMiddle (unmarked S') markedPlane (Surface.plane false) ≫ insBeside hr markedPlane)
      (𝟙 (markedPair (unmarked S') markedPlane)) where
  toFun t := pairMap (stripPush hr (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id)
    (fixesNonpos_squeeze.mix fixesNonpos_id t)) (𝟙 _) (hits_unmarked _) (hits_id _)
  continuous_toFun := continuous_pairMap _ _ ((continuous_unmarkedFunctor_map _ _).comp
    (continuous_push _ _ _ _ (continuous_mix _ _))) continuous_const _ _
  source' := ((addMiddle_outBeside hr _ _ _).trans
    (pairMap_congr (congrArg unmarkedFunctor.map ((insHom_components hr).1.trans (by
      simp [IncreasingMap.mix_zero]))) rfl _ _ _ _)).symm
  target' := (pairMap_congr ((congrArg unmarkedFunctor.map ((by simp [IncreasingMap.mix_one] :
      Surface.push (chartCollar hr) (isProperAtEnd_chartCollar hr)
          (IncreasingMap.mix 1 IncreasingMap.squeeze IncreasingMap.id)
          (fixesNonpos_squeeze.mix fixesNonpos_id 1) =
        Surface.push (chartCollar hr) (isProperAtEnd_chartCollar hr) IncreasingMap.id
          fixesNonpos_id).trans (Surface.push_id _ _))).trans (unmarkedFunctor.map_id S')) rfl
      _ _ _ _).trans (pairMap_id _ _)

/-- The marked plane alone, pushed to the identity, beside the punctured surface. -/
def inUnitBeside (S' : Surface.{w + 1} false) :
    Path (addMiddle (unmarked S') markedPlane (Surface.plane false) ≫ dotBeside (unmarked S'))
      (𝟙 (markedPair (unmarked S') markedPlane)) where
  toFun t := pairMap (𝟙 _) (stripEnd (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id)
    (mix_squeeze_id_zero t)) (hits_id _) (hits_stripEnd _ _)
  continuous_toFun := continuous_pairMap _ _ continuous_const
    ((continuous_planeProd _ _ (continuous_mix _ _) continuous_snd).subtype_mk _) _ _
  source' := ((addMiddle_inBeside _ _ _ _).trans
    (pairMap_congr rfl (Subtype.ext (by simp [stripEnd, IncreasingMap.mix_zero, markedEnd]; rfl))
      _ _ _ _)).symm
  target' := (pairMap_congr rfl
    (Subtype.ext (by simp [stripEnd, IncreasingMap.mix_one, markedEnd, planeProd_id]; rfl))
    _ _ _ _).trans (pairMap_id _ _)

theorem layerSquare_zero_zero : layerSquare hr (0, 0) = endSquare hr (1, 1) := by
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · exact RadialDepth.ext (funext fun z => by simp [RadialDepth.ofRadial])
  · simp [IncreasingMap.mix_zero, IncreasingMap.mix_one, planeProd_id]
    exact planeRadial_comp _ _

theorem collarSquare_zero_zero : collarSquare hr (0, 0) = layerSquare hr (1, 0) := by
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · exact RadialDepth.ext (funext fun z => by simp [RadialDepth.postcomp, RadialDepth.ofRadial])
  · simp [IncreasingMap.mix_one]

theorem layerSquare_top (t : I) : layerSquare hr (t, 1) = endSquare hr (1, 0) := by
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · exact RadialDepth.ext (funext fun z => by simp [RadialDepth.ofRadial]; ring)
  · simp [IncreasingMap.mix_one, IncreasingMap.mix_zero, planeProd_id, planeRadial_id,
      IncreasingMap.id_comp, mix_self_eq]

theorem collarSquare_top (t : I) : collarSquare hr (t, 1) = endSquare hr (1, 0) := by
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · exact RadialDepth.ext (funext fun z => by simp [RadialDepth.postcomp, RadialDepth.ofRadial])
  · simp [IncreasingMap.mix_one, IncreasingMap.mix_zero, planeProd_id, planeRadial_id]

theorem endSquare_right (s : I) :
    endSquare hr (1, unitInterval.symm s) = layerSquare hr (0, s) := by
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · exact RadialDepth.ext (funext fun z => by simp [RadialDepth.ofRadial])
  · simp [IncreasingMap.mix_zero, IncreasingMap.mix_one, planeProd_id, mix_symm_swap]
    exact (planeRadial_comp _ _).symm

theorem layerSquare_right (s : I) : layerSquare hr (1, s) = collarSquare hr (0, s) := by
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · exact RadialDepth.ext (funext fun z => by simp [RadialDepth.postcomp, RadialDepth.ofRadial])
  · simp [IncreasingMap.mix_one]

theorem addMiddle_dotPushBeside (t : I) :
    addMiddle (unmarked S') markedPlane (Surface.plane false) ≫
      muGlue hr (dotPushBeside (unmarked S') t) = endSquare hr (0, t) := by
  refine (addMiddle_inBeside_glueMu hr _ _ _ (inSeparated_attachSector.radial
    (isInward_range_planeProd (squeeze_of_nonpos le_rfl) rfl) _
    fun _ _ h => mix_id_lt t squeeze_lt_innerRadial h)).trans ?_
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · rfl
  · simp [IncreasingMap.mix_zero]

theorem addMiddle_dotSpreadBeside (t : I) :
    addMiddle (unmarked S') markedPlane (Surface.plane false) ≫
      muGlue hr (dotSpreadBeside (unmarked S') t) = endSquare hr (t, 1) := by
  refine (addMiddle_inBeside_glueMu hr _ _ _
    (inSeparated_radial _ squeeze_lt_innerRadial _ _)).trans ?_
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · rfl
  · simp [IncreasingMap.mix_one]

theorem addMiddle_interchangeAt (t : I) :
    addMiddle (unmarked S') markedPlane (Surface.plane false) ≫
      interchangeAt hr attachSector t = layerSquare hr (t, 0) := by
  refine (addMiddle_layersMu hr (g := attachSector) _ _
    (mix_lt_mix squeeze_comp_lt_inner_comp squeeze_lt_squeeze_comp_inner _)
    (mix_lt_mix inner_comp_squeeze_lt_innerRadial squeeze_comp_inner_lt_inner_comp _)
    (fun x => ?_) fun x => ?_).trans ?_
  · have h := mix_lt (t := unitInterval.symm t) (x := x) (A := (2 : ℝ)) (B := (2 : ℝ))
      (a := IncreasingMap.squeeze.comp IncreasingMap.squeeze) (b := IncreasingMap.squeeze)
      (squeeze_lt _) (squeeze_lt _)
    linarith
  · have h := lt_mix (t := unitInterval.symm t) (x := x) (A := (3 : ℝ)) (B := (3 : ℝ))
      (a := innerRadial) (b := innerRadial.comp innerRadial)
      (three_lt_innerRadial _) (three_lt_innerRadial _)
    linarith
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · exact RadialDepth.ext (funext fun z => by simp [RadialDepth.ofRadial]; ring)
  · exact planeRadial_congr (IncreasingMap.ext fun x => by simp; ring) _

theorem addMiddle_southShift (t : I) :
    addMiddle (unmarked S') markedPlane (Surface.plane false) ≫
      muGlue hr (((southShift.symm.map (continuous_discGlue (glueOutBesideMarked hr)))) t) =
      layerSquare hr (1, 0) := by
  refine ((congrArg (fun F => _ ≫ muGlue hr F) (discBeside_glueOutBesideMarked hr _)).trans
    (addMiddle_outBeside_glueMu hr _ _ _)).trans ?_
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · exact RadialDepth.ext (funext fun z => by simp [RadialDepth.postcomp, RadialDepth.ofRadial])
  · simp [IncreasingMap.mix_one]

theorem addMiddle_insBesidePath (t : I) :
    addMiddle (unmarked S') markedPlane (Surface.plane false) ≫
      muGlue hr (insBesidePath hr t) = collarSquare hr (t, 0) := by
  refine (addMiddle_outBeside_glueMu hr _ _ (outSeparated_insPath t)).trans ?_
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · simp [RadialDepth.mix_zero]
  · rfl

theorem outUnitBeside_glueMu (t : I) :
    outUnitBeside hr t ≫ glueMu hr = collarSquare hr (1, t) := by
  refine ((congrArg (· ≫ glueMu hr) (pairMap_congr (congrArg unmarkedFunctor.map
    (radialPush_collarDepth hr (chartCollar_comp hr) (isProperAtEnd_chartCollar hr)
      (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id)
      (fixesNonpos_squeeze.mix fixesNonpos_id t))).symm rfl (hits_unmarked _) (hits_id _)
        (hits_unmarked _) (hits_id _))).trans
        (pairMap_glueMu_id hr _ _ _)).trans ?_
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · rw [collarDepth_mix _ _ _ fixesNonpos_squeeze fixesNonpos_id, collarDepth_id,
      RadialDepth.mix_one]
  · rfl

theorem inUnitBeside_glueMu (t : I) :
    inUnitBeside S' t ≫ glueMu hr = endSquare hr (t, 0) := by
  refine (pairMap_id_glueMu hr (planeProd
    (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id) IncreasingMap.id)
    (toContinuousMap_planeProd_zero (mix_squeeze_id_zero t) rfl) (hits_id _)
    (hits_markedEndHom _)).trans ?_
  dsimp only [endSquare, layerSquare, collarSquare, collarSquareDepth, ContinuousMap.coe_mk,
    DFunLike.coe]
  refine muHom_congr hr ?_ ?_ _ _ _ _ _ _
  · rfl
  · simp [IncreasingMap.mix_zero, planeRadial_id]

/-- The composite side of the unit square. -/
theorem addMiddle_shift_homotopic :
    ((pathPrecomp coveringClass.continuous_comp
          (addMiddle (unmarked S') markedPlane (Surface.plane false)) (muShiftPath hr)
          (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm).trans
        (pathPostcomp coveringClass.continuous_comp (outUnitBeside hr) (glueMu hr)
          rfl rfl)).Homotopic
      (pathPostcomp coveringClass.continuous_comp (inUnitBeside S') (glueMu hr) rfl rfl) := by
  let G := endSquare hr
  let H := layerSquare hr
  let K := collarSquare hr
  have hGH₀ := layerSquare_zero_zero hr
  have hHK := collarSquare_zero_zero hr
  have hHG := layerSquare_top hr
  have hKG := collarSquare_top hr
  let v := squareColumn G 1
  let a := (squareColumn G 0).trans (squareRow G 1)
  let m := (squareRow H 0).cast hGH₀.symm rfl
  let q₂ := (squareColumn H 1).cast rfl (hHG 1).symm
  let d := (squareRow K 0).cast hHK.symm rfl
  let q := (squareColumn K 1).cast rfl (hKG 1).symm
  have h₁ : ((squareRow G 0).trans v).Homotopic a :=
    Canon.trans_homotopic_trans_of_square G _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      fun _ => rfl
  have h₂ : (m.trans q₂).Homotopic (v.symm.trans (Path.refl _)) :=
    Canon.trans_homotopic_trans_of_square H _ _ _ _ (fun _ => rfl) (fun t => (hHG t).symm)
      (fun s => endSquare_right hr s) fun _ => rfl
  have h₃ : (d.trans q).Homotopic (q₂.trans (Path.refl _)) :=
    Canon.trans_homotopic_trans_of_square K _ _ _ _ (fun _ => rfl) (fun t => (hKG t).symm)
      (fun s => layerSquare_right hr s) fun _ => rfl
  have hL : (((a.trans (m.trans (Path.refl _))).trans d).trans q).Homotopic (squareRow G 0) := by
    refine Path.Homotopic.Quotient.exact ?_
    have e₁ := Path.Homotopic.Quotient.eq.2 h₁
    have e₂ := Path.Homotopic.Quotient.eq.2 h₂
    have e₃ := Path.Homotopic.Quotient.eq.2 h₃
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at e₁ e₂ e₃ ⊢
    rw [Path.Homotopic.Quotient.trans_assoc, e₃, Path.Homotopic.Quotient.trans_assoc, e₂, ← e₁,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  let R := fun (F : markedTriple (unmarked S') MarkedPointSurface.plane markedPlane ⟶
      markedOne (ofChart e))
      (y : markedPair (unmarked S') markedPlane ⟶ markedOne (ofChart e)) =>
    addMiddle (unmarked S') markedPlane (Surface.plane false) ≫ F = y
  have hA : ∀ t, R (muGlue hr (((dotPushBeside (unmarked S')).trans (dotSpreadBeside _)) t))
      (a t) :=
    trans_rel (fun F y => R (muGlue hr F) y) (addMiddle_dotPushBeside hr)
      (addMiddle_dotSpreadBeside hr)
  have hA' : ∀ t, R (((dotBesidePath S').symm.map (muGlue hr).continuous) t) (a t) := fun t =>
    (hA (unitInterval.symm (unitInterval.symm t))).trans
      (congrArg a (unitInterval.symm_symm t))
  have hshift : ∀ t, R (muShiftPath hr t) (((a.trans (m.trans (Path.refl _))).trans d) t) :=
    trans_rel R (trans_rel R hA' (trans_rel R (addMiddle_interchangeAt hr) fun t =>
      addMiddle_southShift hr t)) (addMiddle_insBesidePath hr)
  have hl : ∀ t, (pathPrecomp coveringClass.continuous_comp
      (addMiddle (unmarked S') markedPlane (Surface.plane false)) (muShiftPath hr)
      (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm) t =
        ((a.trans (m.trans (Path.refl _))).trans d) t :=
    fun t => (pathPrecomp_apply _ _ _ _ _ t).trans (hshift t)
  have e₀ := (pathPrecomp coveringClass.continuous_comp
      (addMiddle (unmarked S') markedPlane (Surface.plane false)) (muShiftPath hr)
      (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm).source.symm.trans
        ((hl 0).trans (Path.source _))
  have e₁ : 𝟙 (markedPair (unmarked S') markedPlane) ≫ glueMu hr = G (1, 0) :=
    (congrArg (· ≫ glueMu hr) (inUnitBeside S').target.symm).trans (inUnitBeside_glueMu hr 1)
  refine ((homotopic_of_forall_eq (q := (((a.trans (m.trans (Path.refl _))).trans d).trans q).cast
    e₀ e₁) (trans_rel (fun x y => x = y) hl (outUnitBeside_glueMu hr))).trans
      (hL.pathCast e₀ e₁)).trans (homotopic_of_forall_eq fun t => (inUnitBeside_glueMu hr t).symm)

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  (β : Path planesMulHom.{w + 1}
    (crossHom MarkedPointSurface.plane MarkedPointSurface.plane ≫ planesMulHom))

/-- **The shift respects no disc.** -/
def markedMuUnitPaths : (markedMuSite hr h hG β).UnitPaths where
  add := addMiddle (unmarked S') markedPlane (Surface.plane false)
  add_fst := addMiddle_keepFirstTwo _ _ _
  add_snd := addMiddle_inertTo_two _ _ _
  outUnit := outUnitBeside hr
  outUnit_fst _ := (comp_inertTo_pairMap _ _ (hits_unmarked _) (hits_id _)).1
  outUnit_snd _ := (comp_inertTo_pairMap _ _ (hits_unmarked _) (hits_id _)).2.trans
    ((congrArg (_ ≫ ·) (coveredSingle.map_id ⟨markedPlane⟩)).trans (Category.comp_id _))
  inUnit := inUnitBeside S'
  inUnit_fst _ := (comp_inertTo_pairMap _ _ (hits_id _) (hits_stripEnd _ _)).1.trans
    ((congrArg (_ ≫ ·) (coveredSingle.map_id ⟨unmarked S'⟩)).trans (Category.comp_id _))
  inUnit_snd _ := (comp_inertTo_pairMap _ _ (hits_id _) (hits_stripEnd _ _)).2
  homotopic := addMiddle_shift_homotopic hr

end FactorizationHomology.Bridge

end
