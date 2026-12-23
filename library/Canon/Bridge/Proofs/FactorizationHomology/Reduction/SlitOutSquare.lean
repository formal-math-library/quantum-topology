/-
Two layers carried with the slit to the puncture, and the slit carried in two layers.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitProductPaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTensorMiddle

/-!
# Layers carried from the slit to the west

Two discs carried along the isotopy of the slit and glued in two rings, and two layers turned with
the same isotopy, carried by it and glued as one, differ by a move at the end: along the way the
discs stay apart by their rings, or by their order along rays.

* `FactorizationHomology.Bridge.outDiscs`: two discs in the pushed punctured surface.
* `slitAngle`, `orderedAt_slitWest`: the angle of the order along the isotopy of the slit.
* `slitSquare`, `squareLow_homotopic`: the square between the two families.
* `layerPlanesPath_homotopic`: the layers turned to the west, then joined to the product.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-! ### Two discs in the pushed punctured surface -/

/-- The pushed punctured surface and two separated discs of the plane without its origin in it. -/
def outDiscs (d : RadialDepth) (ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane)
    (h : OutSeparated d ga) (h' : OutSeparated d gb) (hab : DiscsApart ga gb) :
    markedTriple (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane ⟶
      markedOne (unmarked S') :=
  tripleTo (unmarkedFunctor.map (radialPush hr d)) (unmarkedFunctor.map (ga ≫ punctureChart hr))
    (unmarkedFunctor.map (gb ≫ punctureChart hr)) (disjoint_radialPush_chart hr h)
    (disjoint_radialPush_chart hr h') (disjoint_range_comp_of_apart (punctureChart hr) hab)
    fun _ hq => absurd hq (Finset.notMem_empty _)

theorem outDiscs_congr {d d' : RadialDepth}
    {ga ga' gb gb' : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    (hd : ∀ z, z ≠ 0 → d.depth z = d'.depth z) (ha : ga = ga') (hb : gb = gb')
    (h₁ h₂ h₃ k₁ k₂ k₃) :
    outDiscs hr d ga gb h₁ h₂ h₃ = outDiscs hr d' ga' gb' k₁ k₂ k₃ := by
  subst ha hb
  exact tripleTo_congr (congrArg unmarkedFunctor.map (radialPush_congr hr hd)) rfl rfl
    _ _ _ _ _ _ _ _

theorem continuous_outDiscs {T : Type*} [TopologicalSpace T] (d : T → RadialDepth)
    (hd : ContinuousOn (fun q : T × ℂ => (d q.1).depth q.2) (univ ×ˢ {0}ᶜ))
    (ga gb : T → (Surface.plane.{w + 1} false ⟶ puncturedPlane)) (ha : Continuous ga)
    (hb : Continuous gb) (h₁ : ∀ t, OutSeparated (d t) (ga t))
    (h₂ : ∀ t, OutSeparated (d t) (gb t)) (h₃ : ∀ t, DiscsApart (ga t) (gb t)) :
    Continuous fun t => outDiscs hr (d t) (ga t) (gb t) (h₁ t) (h₂ t) (h₃ t) :=
  continuous_tripleTo _ _ _
    ((continuous_unmarkedFunctor_map _ _).comp (continuous_radialPush hr d hd))
    ((continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
      (ha.prodMk continuous_const)))
    ((continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
      (hb.prodMk continuous_const))) _ _ _ _

/-- A disc glued, then a second one, are two discs in the pushed surface. -/
theorem joinBefore_outHom {d d' : RadialDepth}
    {g g' ga : Surface.plane.{w + 1} false ⟶ puncturedPlane} (h : OutSeparated d g)
    (h' : OutSeparated d' g') (ha : g ≫ d'.hom = ga) (k₁ k₂ k₃) :
    joinBefore MarkedPointSurface.plane (outHom hr d g h) ≫ outHom hr d' g' h' =
      outDiscs hr (d.comp d') ga g' k₁ k₂ k₃ := by
  subst ha
  refine (congrArg (· ≫ outHom hr d' g' h') (joinBefore_pairTo _ _ _ _)).trans ?_
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact tripleInr_congr (radialPush_depthComp hr d d').symm
  · exact tripleInr_congr (((Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) (punctureChart_radialPush hr d'))).trans (Category.assoc _ _ _).symm)
  · exact tripleInr_congr (Category.id_comp _)

/-- Two planes in one glued disc are two discs in the pushed surface. -/
theorem joinAfter_outHom {d : RadialDepth} {g : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    (h : OutSeparated d g) {a b : Surface.plane.{w + 1} false ⟶ Surface.plane false}
    {ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane} (ha : a ≫ g = ga) (hb : b ≫ g = gb)
    (hd hc) (k₁ k₂ k₃) :
    joinAfter (unmarked S') (pairTo (unmarkedFunctor.map a) (unmarkedFunctor.map b) hd hc) ≫
        outHom hr d g h =
      outDiscs hr d ga gb k₁ k₂ k₃ := by
  subst ha hb
  refine (congrArg (· ≫ outHom hr d g h) (joinAfter_pairTo _ _ _ _)).trans ?_
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact tripleInr_congr (Category.id_comp _)
  · exact tripleInr_congr (Category.assoc _ _ _).symm
  · exact tripleInr_congr (Category.assoc _ _ _).symm

/-- Two copies of a disc in two rings are two discs in the pushed surface. -/
theorem discPair_layersOut {g ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    {β a₁ a₂ : IncreasingMap} (hβ : β.FixesNonpos) (h₁ h₂) (ha : g ≫ radialPunctured a₁ = ga)
    (hb : g ≫ radialPunctured a₂ = gb) (k₁ k₂ k₃) :
    tripleMap (𝟙 (unmarked S')) (unmarkedFunctor.map g) (unmarkedFunctor.map g) (hits_id _)
        (hits_unmarked _) (hits_unmarked _) ≫ layersOut hr β a₁ a₂ hβ h₁ h₂ =
      outDiscs hr (RadialDepth.ofRadial β hβ) ga gb k₁ k₂ k₃ := by
  subst ha hb
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact tripleInr_congr (Category.id_comp _)
  · exact tripleInr_congr (Category.assoc _ _ _).symm
  · exact tripleInr_congr (Category.assoc _ _ _).symm

/-- Two strips of the collar are two discs in the pushed surface. -/
theorem insStrips_eq_outDiscs (β a₁ a₂ : IncreasingMap) (hβ : β.FixesNonpos) (h h')
    (k₁ k₂ k₃) :
    insStrips hr β a₁ a₂ hβ h h' = outDiscs hr (collarDepth.{w + 1} β hβ)
      (planeProd a₁ IncreasingMap.id ≫ punctureCollar)
      (planeProd a₂ IncreasingMap.id ≫ punctureCollar) k₁ k₂ k₃ :=
  tripleTo_congr (congrArg unmarkedFunctor.map (radialPush_collarDepth hr (chartCollar_comp hr)
      (isProperAtEnd_chartCollar hr) β hβ).symm)
    (congrArg unmarkedFunctor.map (Category.assoc _ _ _).symm)
    (congrArg unmarkedFunctor.map (Category.assoc _ _ _).symm) _ _ _ _ _ _ _ _

theorem outSeparated_glueDisc (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) :
    OutSeparated (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
      (g ≫ radialPunctured innerRadial) :=
  outSeparated_radial fixesNonpos_squeeze squeeze_lt_innerRadial g

/-- A glued disc is the disc in the inner ring. -/
theorem besideArrow_glueOut (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) :
    besideArrow (unmarked S') g ≫ glueOut hr =
      outHom hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
        (g ≫ radialPunctured innerRadial) (outSeparated_glueDisc g) :=
  pairMap_outHom hr g _ _ _

/-! ### Layers on the way -/

theorem negConj_id : negConj IncreasingMap.id = IncreasingMap.id :=
  IncreasingMap.ext fun x => neg_neg x

theorem planeTurned_neg_pi_planeProd (a : IncreasingMap) :
    planeTurned.{w} (planeProd a IncreasingMap.id) (-π) =
      planeProd (negConj a) IncreasingMap.id := by
  refine planeComplexMap_injective (funext fun z => ?_)
  simp only [planeTurned, planeComplexMap_comp, planeComplexMap_planeRot,
    planeComplexMap_planeProd, Function.comp_apply]
  push_cast
  simp only [neg_mul, Complex.exp_neg, neg_neg, Complex.exp_pi_mul_I]
  refine Complex.ext ?_ ?_ <;> simp [negConj_apply]

theorem planeTurned_neg_pi_slitLayer (a : IncreasingMap) :
    planeTurned.{w} (slitLayer a) (-π) = planeProd a IncreasingMap.id :=
  (planeTurned_neg_pi_planeProd _).trans (congrArg (planeProd · IncreasingMap.id)
    (IncreasingMap.ext fun x => by simp [negConj_apply]))

theorem continuous_planeTurned_planeProd {T : Type*} [TopologicalSpace T] (a : T → IncreasingMap)
    (ha : Continuous fun q : T × ℝ => a q.1 q.2) {θ : T → ℝ} (hθ : Continuous θ) :
    Continuous fun t => planeTurned.{w} (planeProd (a t) IncreasingMap.id) (θ t) :=
  (Surface.continuous_comp false _ _ _).comp ((continuous_planeRot.comp hθ.neg).prodMk
    ((Surface.continuous_comp false _ _ _).comp
      ((continuous_planeProd _ _ ha continuous_snd).prodMk (continuous_planeRot.comp hθ))))

/-- The angle of the order along the isotopy of the slit. -/
def slitAngle : Path (0 : ℝ) (-π) :=
  (Path.refl 0).trans southAngle

theorem orderedAt_slitWest (t : I) : OrderedAt (slitAngle t) (slitWest.{w + 1} t) := by
  refine orderedAt_trans (fun s => ?_) orderedAt_southShift t
  have h := orderedAt_trans.{w + 1}
    (p := SectorData.straight (sectorData 0 (0 + 2 * π) (by linarith [Real.pi_pos]) (by linarith))
      eastRound)
    (q := eastPath.symm) (p' := Path.refl (0 : ℝ)) (q' := Path.refl 0)
    (fun v => orderedAt_sectorHom _) (fun v => orderedAt_eastPath (unitInterval.symm v)) s
  rw [Path.refl_trans_refl] at h
  exact h

/-- The first half of a time, stretched. -/
def squareFirst (μ : I) : I :=
  projIcc 0 1 zero_le_one (2 * μ)

/-- The second half of a time, stretched. -/
def squareLast (μ : I) : I :=
  projIcc 0 1 zero_le_one (2 * μ - 1)

theorem continuous_squareFirst : Continuous squareFirst :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)

theorem continuous_squareLast : Continuous squareLast :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

/-- The layer that a disc takes up in the first half. -/
def layerShape (m : IncreasingMap) (μ : I) : IncreasingMap :=
  IncreasingMap.mix (squareFirst μ) IncreasingMap.id m

/-- The ring that a disc gives up in the second half. -/
def layerRadius (m : IncreasingMap) (μ : I) : IncreasingMap :=
  IncreasingMap.mix (squareLast μ) m IncreasingMap.id

theorem layer_zero (m : IncreasingMap) :
    layerShape m 0 = IncreasingMap.id ∧ layerRadius m 0 = m := by
  simp [layerShape, layerRadius, squareFirst, squareLast, projIcc_of_le_left, mix_zero]

theorem layer_one (m : IncreasingMap) :
    layerShape m 1 = m ∧ layerRadius m 1 = IncreasingMap.id := by
  have h : (2 : ℝ) - 1 = 1 := by norm_num
  simp [layerShape, layerRadius, squareFirst, squareLast, h, projIcc_of_right_le, mix_one]

/-- At every time the rings are nested strictly, or the layers are and the rings weakly. -/
theorem layer_order (μ : I) :
    (∀ x y, layerRadius IncreasingMap.squeeze μ y < layerRadius innerRadial μ x) ∨
      (∀ x y, layerShape IncreasingMap.squeeze μ y < layerShape innerRadial μ x) ∧
        ∀ x, layerRadius IncreasingMap.squeeze μ x ≤ layerRadius innerRadial μ x := by
  rcases le_total (2 * (μ : ℝ)) 1 with h | h
  · refine Or.inl fun x y => ?_
    simp only [layerRadius, squareLast, projIcc_of_le_left _ (sub_nonpos.2 h)]
    simpa using squeeze_lt_innerRadial x y
  · refine Or.inr ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [layerShape, squareFirst, projIcc_of_right_le _ h]
      simpa using squeeze_lt_innerRadial x y
    · simp only [layerRadius, IncreasingMap.mix_apply]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (squeeze_lt_innerRadial x x).le
        (sub_nonneg.2 (squareLast μ).2.2)) _

/-- A disc in either layer, moved radially, keeps below one in the other. -/
theorem layer_lt (μ : I) {f : ℝ → ℝ} (hf : StrictMono f) (x y : ℝ) :
    layerRadius IncreasingMap.squeeze μ (f (layerShape IncreasingMap.squeeze μ x)) <
      layerRadius innerRadial μ (f (layerShape innerRadial μ y)) := by
  rcases layer_order μ with h | ⟨h, hle⟩
  · exact h _ _
  · exact ((layerRadius _ μ).strictMono (hf (h y x))).trans_le (hle _)

theorem continuous_layerShape (m : IncreasingMap) :
    Continuous fun q : I × ℝ => layerShape m q.1 q.2 :=
  (IncreasingMap.continuous_mix _ _).comp
    ((continuous_squareFirst.comp continuous_fst).prodMk continuous_snd)

theorem continuous_layerRadius (m : IncreasingMap) :
    Continuous fun q : I × ℝ => layerRadius m q.1 q.2 :=
  (IncreasingMap.continuous_mix _ _).comp
    ((continuous_squareLast.comp continuous_fst).prodMk continuous_snd)

/-- A disc of the square: a layer turned, carried and moved to its ring. -/
def squareDisc (m : IncreasingMap) (q : I × I) :
    Surface.plane.{w + 1} false ⟶ puncturedPlane :=
  (planeTurned (slitLayer (layerShape m q.1)) (slitAngle q.2) ≫ slitWest q.2) ≫
    radialPunctured ((layerRadius m q.1).comp innerRadial)

theorem discsApart_squareDisc (q : I × I) :
    DiscsApart (squareDisc.{w} IncreasingMap.squeeze q) (squareDisc innerRadial q) := by
  unfold squareDisc
  rcases layer_order q.1 with h | ⟨h, hle⟩
  · exact discsApart_radial fun x y => innerRadial.strictMono (h x y)
  · exact discsApart_radial_of_rayBelow
      ((orderedAt_slitWest q.2).rayBelow_planeTurned
        (negConj_lt (a := layerShape IncreasingMap.squeeze q.1) (b := layerShape innerRadial q.1)
          fun x y => h x y))
      fun x => innerRadial.strictMono.monotone (hle x)

theorem outSeparated_squareDisc (m : IncreasingMap) (q : I × I) :
    OutSeparated (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
      (squareDisc.{w} m q) :=
  outSeparated_radial (a := (layerRadius m q.1).comp innerRadial) fixesNonpos_squeeze
    (fun x y => (squeeze_lt_innerRadial (layerRadius m q.1 x) y).trans_eq
      (IncreasingMap.comp_apply _ _ _).symm)
    (planeTurned (slitLayer (layerShape m q.1)) (slitAngle q.2) ≫ slitWest q.2)

theorem continuous_squareDisc (m : IncreasingMap) : Continuous (squareDisc.{w} m) := by
  have h₁ : Continuous fun q : (I × I) × ℝ => negConj (layerShape m q.1.1) q.2 :=
    ((continuous_layerShape m).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd.neg)).neg
  have hr' : Continuous fun q : (I × I) × ℝ => layerRadius m q.1.1 q.2 :=
    Continuous.comp (g := fun p : I × ℝ => layerRadius m p.1 p.2)
      (f := fun q : (I × I) × ℝ => (q.1.1, q.2)) (continuous_layerRadius m) (by fun_prop)
  have h₂ : Continuous fun q : (I × I) × ℝ => (layerRadius m q.1.1).comp innerRadial q.2 := by
    simp only [IncreasingMap.comp_apply]
    exact innerRadial.differentiable.continuous.comp hr'
  have h₃ := continuous_planeTurned_planeProd.{w} (fun q : I × I => negConj (layerShape m q.1)) h₁
    (slitAngle.continuous.comp continuous_snd)
  have h₄ : Continuous fun q : I × I => slitWest.{w + 1} q.2 :=
    slitWest.continuous.comp continuous_snd
  have h₅ := continuous_radialPunctured.{w + 1}
    (fun q : I × I => (layerRadius m q.1).comp innerRadial) h₂
  exact (Surface.continuous_comp false _ _ _).comp
    (((Surface.continuous_comp false _ _ _).comp (h₃.prodMk h₄)).prodMk h₅)

/-- The square: two discs in rings becoming two layers, along the isotopy of the slit. -/
def slitSquare (q : I × I) :
    markedTriple (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane ⟶
      markedOne (unmarked S') :=
  outDiscs hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
    (squareDisc IncreasingMap.squeeze q) (squareDisc innerRadial q)
    (outSeparated_squareDisc _ q) (outSeparated_squareDisc _ q) (discsApart_squareDisc q)

theorem continuous_slitSquare : Continuous (slitSquare hr) :=
  continuous_outDiscs hr _ (continuousOn_depth_const _) _ _
    (continuous_squareDisc _) (continuous_squareDisc _) _ _ _

/-! ### The planes -/

/-- The two layers moved to the product, crossed, and turned. -/
def crossedPlanes (θ : ℝ) (s : I) :
    markedPair MarkedPointSurface.plane.{w + 1} MarkedPointSurface.plane ⟶
      markedOne MarkedPointSurface.plane :=
  pairTo
    (unmarkedFunctor.map (planeTurned (planeProd
      (IncreasingMap.mix s (negConj IncreasingMap.squeeze) IncreasingMap.exp) IncreasingMap.id) θ))
    (unmarkedFunctor.map (planeTurned (planeProd
      (IncreasingMap.mix s (negConj innerRadial) negExp) IncreasingMap.id) θ))
    (disjoint_planeTurned (disjoint_unmarked_planeProd fun x y =>
      (mix_lt_mix (negConj_lt squeeze_lt_innerRadial)
        (fun x y => (negExp_neg y).trans (IncreasingMap.exp_pos x)) s x y).ne') θ)
    fun _ hq => absurd hq (Finset.notMem_empty _)

theorem continuous_crossedPlanes :
    Continuous fun q : ℝ × I => crossedPlanes.{w} q.1 q.2 :=
  continuous_pairTo _ _
    ((continuous_unmarkedFunctor_map _ _).comp (continuous_planeTurned_planeProd _
      ((IncreasingMap.continuous_mix _ _).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) continuous_fst))
    ((continuous_unmarkedFunctor_map _ _).comp (continuous_planeTurned_planeProd _
      ((IncreasingMap.continuous_mix _ _).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) continuous_fst)) _ _

/-- The layers turned to the west. -/
def layersTurn : Path layerPlanes.{w + 1} (crossedPlanes.{w} (-π) 0) where
  toFun t := crossedPlanes (slitAngle t) 0
  continuous_toFun := Continuous.comp (g := fun q : ℝ × I => crossedPlanes.{w} q.1 q.2)
    (f := fun t : I => (slitAngle t, (0 : I))) continuous_crossedPlanes (by fun_prop)
  source' := by
    rw [Path.source]
    unfold crossedPlanes layerPlanes
    exact pairTo_congr (by rw [mix_zero, planeTurned_zero_angle]; rfl)
      (by rw [mix_zero, planeTurned_zero_angle]; rfl) _ _ _ _
  target' := by rw [Path.target]

/-- The layers in the west joined to the product. -/
def layersWest : Path (crossedPlanes.{w} (-π) 0) planesMulHom where
  toFun s := crossedPlanes (-π) s
  continuous_toFun := Continuous.comp (g := fun q : ℝ × I => crossedPlanes.{w} q.1 q.2)
    (f := fun s : I => ((-π : ℝ), s)) continuous_crossedPlanes (by fun_prop)
  source' := rfl
  target' := by
    unfold crossedPlanes planesMulHom
    exact pairTo_congr (by rw [mix_one, planeTurned_neg_pi_exp])
      (by rw [mix_one, planeTurned_neg_pi_negExp]) _ _ _ _

theorem layerPlanesPath_homotopic :
    (layersTurn.{w}.trans layersWest).Homotopic layerPlanesPath.{w} := by
  refine homotopic_image_interchange continuous_crossedPlanes
    (γ := slitAngle) (η := ⟨⟨fun t : I => -(π * t), by fun_prop⟩, by simp, by simp⟩)
    (SimplyConnectedSpace.paths_homotopic _ _) (δ := ⟨⟨id, continuous_id⟩, rfl, rfl⟩)
    (fun _ => rfl) (fun _ => rfl) (fun t => ?_) fun t => ?_
  · change crossHom _ _ ≫ innerFirstPath t = crossedPlanes 0 t
    have hc : ∀ q ∈ MarkedPointSurface.plane.{w + 1}.marks, ∀ p : Prop, p :=
      fun _ hq => absurd hq (Finset.notMem_empty _)
    refine (crossHom_comp_pairTo
      (unmarkedFunctor.map (planeProd (IncreasingMap.mix t (negConj innerRadial) negExp)
        IncreasingMap.id))
      (unmarkedFunctor.map (planeProd
        (IncreasingMap.mix t (negConj IncreasingMap.squeeze) IncreasingMap.exp) IncreasingMap.id))
      _ (fun q hq => hc q hq _)
      (disjoint_unmarked_planeProd fun x y =>
        (mix_lt_mix (negConj_lt squeeze_lt_innerRadial)
          (fun x y => (negExp_neg y).trans (IncreasingMap.exp_pos x)) t x y).ne')
      fun q hq => hc q hq _).trans ?_
    exact pairTo_congr (by rw [planeTurned_zero_angle]) (by rw [planeTurned_zero_angle]) _ _ _ _
  · change planesTurned (π * (unitInterval.symm t : I)) = crossedPlanes (-(π * t)) 1
    refine pairTo_congr ?_ ?_ _ _ _ _
    · rw [mix_one, ← planeTurned_negExp, planeTurned_planeTurned, unitInterval.coe_symm_eq,
        show π + -(π * (t : ℝ)) = π * (1 - (t : ℝ)) by ring]
    · rw [mix_one, ← planeTurned_exp, planeTurned_planeTurned, unitInterval.coe_symm_eq,
        show π + -(π * (t : ℝ)) = π * (1 - (t : ℝ)) by ring]

/-! ### The sides of the square -/

/-- The radial map of a disc at the start of the square. -/
def startRadius (m : IncreasingMap) (μ : I) : IncreasingMap :=
  ((layerShape m μ).comp (layerRadius m μ)).comp innerRadial

theorem squareDisc_start (m : IncreasingMap) (μ : I) :
    squareDisc.{w} m (μ, 0) = slitHom 0 ≫ radialPunctured (startRadius m μ) := by
  rw [squareDisc, Path.source, Path.source, planeTurned_zero_angle, slitLayer_slit,
    Category.assoc, ← radialPunctured_comp]
  rfl

theorem startRadius_ends (m : IncreasingMap) :
    startRadius m 0 = m.comp innerRadial ∧ startRadius m 1 = m.comp innerRadial := by
  simp [startRadius, layer_zero, layer_one, IncreasingMap.id_comp, IncreasingMap.comp_id]

theorem layerPlanes_attached :
    joinAfter (unmarked S') layerPlanes ≫ besideArrow (unmarked S') (slitHom.{w + 1} 0) ≫
      glueOut hr = slitSquare hr (0, 0) := by
  have hs : ∀ m, slitLayer m ≫ slitHom.{w + 1} 0 ≫ radialPunctured innerRadial =
      squareDisc m (0, 0) := fun m => by
    rw [squareDisc_start, (startRadius_ends m).1, ← Category.assoc, slitLayer_slit,
      Category.assoc, radialPunctured_comp]
  rw [besideArrow_glueOut]
  unfold layerPlanes slitSquare
  exact joinAfter_outHom hr _ (hs _) (hs _) _ _ _ _ _

/-- The two discs in rings carried along the isotopy of the slit. -/
def squareLow : Path
    (joinAfter (unmarked S') layerPlanes ≫ besideArrow (unmarked S') (slitHom.{w + 1} 0) ≫
      glueOut hr) (slitSquare hr (0, 1)) where
  toFun t := slitSquare hr (0, t)
  continuous_toFun := (continuous_slitSquare hr).comp (continuous_const.prodMk continuous_id)
  source' := (layerPlanes_attached hr).symm
  target' := rfl

/-- The two layers turned and carried along the isotopy of the slit. -/
def squareHigh : Path
    (joinAfter (unmarked S') layerPlanes ≫ besideArrow (unmarked S') (slitHom.{w + 1} 0) ≫
      glueOut hr)
    (joinAfter (unmarked S') (crossedPlanes (-π) 0) ≫ besideArrow (unmarked S') westAttach ≫
      glueOut hr) :=
  ((layersTurn.prod (slitWest.map (continuous_besideGlue (unmarked S') (glueOut hr)))).map
    ((coveringClass.continuous_comp _ _ _).comp
      (((continuous_joinAfter (unmarked S')).comp continuous_fst).prodMk continuous_snd)))

theorem squareHigh_apply (t : I) : squareHigh hr t = slitSquare hr (1, t) := by
  have hs : ∀ m : IncreasingMap,
      planeTurned (planeProd (negConj m) IncreasingMap.id) (slitAngle t) ≫ slitWest.{w + 1} t ≫
        radialPunctured innerRadial = squareDisc m (1, t) := fun m => by
    rw [squareDisc, (layer_one m).1, (layer_one m).2, IncreasingMap.id_comp, Category.assoc,
      slitLayer]
  simp only [squareHigh, Path.map_coe, Function.comp_apply, Path.prod_coe]
  change joinAfter _ (crossedPlanes (slitAngle t) 0) ≫ besideArrow _ (slitWest t) ≫ glueOut hr = _
  rw [besideArrow_glueOut]
  unfold crossedPlanes slitSquare
  exact joinAfter_outHom hr _ (by rw [mix_zero, hs]) (by rw [mix_zero, hs]) _ _ _ _ _

/-- The move at the end of the square. -/
def squareEnd : Path (slitSquare hr (0, 1))
    (joinAfter (unmarked S') (crossedPlanes (-π) 0) ≫ besideArrow (unmarked S') westAttach ≫
      glueOut hr) where
  toFun μ := slitSquare hr (μ, 1)
  continuous_toFun := (continuous_slitSquare hr).comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := (squareHigh_apply hr 1).symm.trans (squareHigh hr).target

/-- The move at the start of the square. -/
def squareStart : Path
    (joinAfter (unmarked S') layerPlanes ≫ besideArrow (unmarked S') (slitHom.{w + 1} 0) ≫
      glueOut hr)
    (joinAfter (unmarked S') layerPlanes ≫ besideArrow (unmarked S') (slitHom.{w + 1} 0) ≫
      glueOut hr) where
  toFun μ := slitSquare hr (μ, 0)
  continuous_toFun := (continuous_slitSquare hr).comp (continuous_id.prodMk continuous_const)
  source' := (layerPlanes_attached hr).symm
  target' := (squareHigh_apply hr 0).symm.trans (squareHigh hr).source

theorem mix_same (ν : I) (a : IncreasingMap) : IncreasingMap.mix ν a a = a :=
  IncreasingMap.ext fun x => by simp only [IncreasingMap.mix_apply]; ring

/-- The radial map at the start, straightened. -/
def startMix (m : IncreasingMap) (q : I × I) : IncreasingMap :=
  IncreasingMap.mix q.1 (startRadius m q.2) (m.comp innerRadial)

theorem startMix_lt (q : I × I) (x y : ℝ) :
    startMix IncreasingMap.squeeze q y < startMix innerRadial q x := by
  refine mix_lt_mix (a := startRadius innerRadial q.2) (b := startRadius IncreasingMap.squeeze q.2)
    (a' := innerRadial.comp innerRadial) (b' := IncreasingMap.squeeze.comp innerRadial)
    (fun x y => ?_) squeeze_comp_inner_lt_inner_comp q.1 x y
  exact innerRadial.strictMono (layer_lt q.2 strictMono_id y x)

theorem squeeze_lt_startMix (m : IncreasingMap) (q : I × I) (x y : ℝ) :
    IncreasingMap.squeeze y < startMix m q x := by
  have h := mix_lt_mix (a := startRadius m q.2) (b := IncreasingMap.squeeze)
    (a' := m.comp innerRadial) (b' := IncreasingMap.squeeze)
    (fun _ _ => squeeze_lt_innerRadial _ _) (fun _ _ => squeeze_lt_innerRadial _ _) q.1 x y
  rwa [mix_same] at h

theorem continuous_startMix (m : IncreasingMap) :
    Continuous fun q : (I × I) × ℝ => startMix m q.1 q.2 := by
  have hμ : Continuous fun q : (I × I) × ℝ => q.1.2 := continuous_snd.comp continuous_fst
  have hs : Continuous fun q : (I × I) × ℝ => layerShape m q.1.2 q.2 :=
    Continuous.comp (g := fun p : I × ℝ => layerShape m p.1 p.2)
      (f := fun q : (I × I) × ℝ => (q.1.2, q.2)) (continuous_layerShape m) (by fun_prop)
  have hr' : Continuous fun q : (I × I) × ℝ => layerRadius m q.1.2 (layerShape m q.1.2 q.2) :=
    Continuous.comp (g := fun p : I × ℝ => layerRadius m p.1 p.2)
      (f := fun q : (I × I) × ℝ => (q.1.2, layerShape m q.1.2 q.2)) (continuous_layerRadius m)
      (hμ.prodMk hs)
  have h : Continuous fun q : (I × I) × ℝ => startRadius m q.1.2 q.2 := by
    simp only [startRadius, IncreasingMap.comp_apply]
    exact innerRadial.differentiable.continuous.comp hr'
  have ht : Continuous fun q : (I × I) × ℝ => ((q.1.1 : I) : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  exact ((continuous_const.sub ht).mul h).add
    (ht.mul ((m.comp innerRadial).differentiable.continuous.comp continuous_snd))

/-- A disc in the slit with a straightened radial map. -/
def startDisc (m : IncreasingMap) (q : I × I) : Surface.plane.{w + 1} false ⟶ puncturedPlane :=
  slitHom 0 ≫ radialPunctured (startMix m q)

theorem continuous_startDisc (m : IncreasingMap) : Continuous (startDisc.{w} m) :=
  (Surface.continuous_comp false _ _ _).comp
    (continuous_const.prodMk (continuous_radialPunctured _ (continuous_startMix m)))

/-- The start of the square, straightened. -/
def startDiscs : C(I × I, markedTriple (unmarked S') MarkedPointSurface.plane
    MarkedPointSurface.plane ⟶ markedOne (unmarked S')) where
  toFun q := outDiscs hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
    (startDisc IncreasingMap.squeeze q) (startDisc innerRadial q)
    (outSeparated_radial (a := startMix IncreasingMap.squeeze q) fixesNonpos_squeeze
      (squeeze_lt_startMix _ q) (slitHom 0))
    (outSeparated_radial (a := startMix innerRadial q) fixesNonpos_squeeze
      (squeeze_lt_startMix _ q) (slitHom 0))
    (discsApart_radial (a := startMix IncreasingMap.squeeze q) (b := startMix innerRadial q)
      fun x y => startMix_lt q x y)
  continuous_toFun := continuous_outDiscs hr _ (continuousOn_depth_const _) _ _
    (continuous_startDisc _) (continuous_startDisc _) _ _ _

theorem squareStart_homotopic : (squareStart hr).Homotopic (Path.refl _) := by
  have hF : ∀ μ, slitSquare hr (μ, 0) = startDiscs hr (0, μ) := fun μ => by
      unfold slitSquare startDiscs
      simp only [ContinuousMap.coe_mk]
      exact outDiscs_congr hr (fun _ _ => rfl)
        (by rw [squareDisc_start, startDisc, startMix, mix_zero])
        (by rw [squareDisc_start, startDisc, startMix, mix_zero]) _ _ _ _ _ _
  have hFc : ∀ ν μ, ν = 1 ∨ μ = 0 ∨ μ = 1 → startDiscs hr (ν, μ) = startDiscs hr (0, 0) := by
    intro ν μ hμ
    have hm : ∀ m, startMix m (ν, μ) = startMix m (0, 0) := fun m => by
      rcases hμ with rfl | rfl | rfl <;>
        simp only [startMix, mix_one, startRadius_ends, mix_same]
    unfold startDiscs
    simp only [ContinuousMap.coe_mk]
    exact outDiscs_congr hr (fun _ _ => rfl) (by rw [startDisc, startDisc, hm])
      (by rw [startDisc, startDisc, hm]) _ _ _ _ _ _
  have hx := (hF 0).symm.trans (layerPlanes_attached hr).symm
  refine ⟨⟨⟨startDiscs hr, fun μ => (hF μ).symm, fun μ => (hFc 1 μ (Or.inl rfl)).trans hx⟩,
    fun ν μ hμ => ?_⟩⟩
  have h : μ = 0 ∨ μ = 1 := by simpa using hμ
  exact (hFc ν μ (Or.inr h)).trans ((hFc 0 μ (Or.inr h)).symm.trans (hF μ).symm)

theorem squareLow_homotopic :
    (squareLow hr).Homotopic ((squareHigh hr).trans (squareEnd hr).symm) := by
  have h : ((squareLow hr).trans (squareEnd hr)).Homotopic
      ((squareStart hr).trans (squareHigh hr)) :=
    homotopic_image_interchange (φ := fun t μ => slitSquare hr (μ, t))
      ((continuous_slitSquare hr).comp continuous_swap)
      (γ := ⟨⟨id, continuous_id⟩, rfl, rfl⟩) (Path.Homotopic.refl _)
      (δ := ⟨⟨id, continuous_id⟩, rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (squareHigh_apply hr)
  refine Path.Homotopic.Quotient.exact ?_
  have hq := Path.Homotopic.Quotient.eq.2 h
  have hs := Path.Homotopic.Quotient.eq.2 (squareStart_homotopic hr)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hq ⊢
  rw [hs, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans] at hq
  rw [← hq, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

end FactorizationHomology.Bridge

end
