/-
The networks of a picture as fillings of pushed slabs.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carried
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureEnds
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.SheetNetwork
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.SheetSlab

/-!
# The networks of a picture in pushed slabs

In a picture of a wall model every network runs straight along the rims near the ends.  So it is
fitted to the connecting manifold of every double whose collar follows the push along the rims, and
the filling it gives, placed in the bordism by the pushed bicollar, is the part of the picture on
the sheet beyond the depth of the push.

## Main definitions

* `FieldTheoryResults.RTDefect.rimLine`: the line of a rim over its middle point.
* `FieldTheoryResults.RTDefect.IsPictureBy`: a picture with its doubles and networks.

## Main results

* `FieldTheoryResults.RTDefect.exists_slabGraph`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open RibbonGraphB (level)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}
  (M : WallModel k P P' V)

/-- The line of a rim over its middle point, in the slice of the bicollar. -/
def rimLine (a : Fin M.count) (b : {b // M.owner b = a}) (v : ℝ) : (M.sheet a).carrier × ℝ :=
  (sheetRim M a b (halfLineMk v, 1), 0)

/-- The points of a sheet within the depth `c` of its rims. -/
def rimZone (a : Fin M.count) (c : ℝ) : Set (M.sheet a).carrier :=
  ⋃ b, sheetRim M a b '' {q | halfLineCoord q.1 < c}

/-- The figure is the picture made of the networks `N` in the doubles `D`, which follow the
prescription nearly. -/
structure IsPictureBy (G : BordismFigure C V.carrier)
    (D : ∀ a, Double (M.sheet a)) (N : ∀ a, Network (M.sheet a)) : Prop where
  isNearlyFRS : ∀ a, IsNearlyFRS (N a)
  figure_eq : G = ⨆ a, placedFigure (M.band a) (D a).height (N a)

variable {M} {G : BordismFigure C V.carrier}
  {D : ∀ a, Double (M.sheet a)} {N : ∀ a, Network (M.sheet a)} {c₀ : ℝ}

/-- A point of a sheet within a depth of its rims lies in the collars below that depth. -/
theorem band_mem_endZone (hG : IsStraightAtEnds M G c₀) {a : Fin M.count}
    {x : (M.sheet a).carrier} (hx : x ∈ rimZone M a c₀) (t : ℝ) :
    M.band a (x, t) ∈ endZone V (Iio c₀) := by
  obtain ⟨b, ⟨u, z⟩, hu, rfl⟩ := mem_iUnion.1 hx
  rw [band_sheetRim, hG.band_eq b.1 u hu]
  rcases b.1 with i | i
  exacts [Or.inl ⟨_, hu, rfl⟩, Or.inr ⟨_, hu, rfl⟩]

/-- The part of a picture on one bicollar is that of its sheet. -/
theorem IsPictureBy.sep_range (hP : IsPictureBy M G D N) (a : Fin M.count) :
    {z ∈ G.1 | z.1 ∈ range (M.band a)} =
      pushFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (M.band a)
        ((N a).strandFigure (D a).height) := by
  rw [hP.figure_eq, Prod.fst_iSup]
  ext z
  constructor
  · rintro ⟨hz, q, hq⟩
    obtain ⟨a', p, hp, rfl⟩ := mem_iUnion.1 hz
    cases congrArg Sigma.fst (M.injective_band (a₁ := ⟨a', p.1⟩) (a₂ := ⟨a, q⟩) hq.symm)
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_iUnion.2 ⟨a, p, hp, rfl⟩, p.1, rfl⟩

/-- A bicollar of a sheet embeds figures. -/
theorem injective_pushFigure_band (a : Fin M.count) :
    Function.Injective (pushFigure (C := C) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (M.band a)) := by
  refine Set.image_injective.2 ?_
  rintro ⟨x, v, w, col⟩ ⟨y, v', w', col'⟩ h
  obtain ⟨hxy, hd⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl : x = y := eq_of_heq (Sigma.mk.inj_iff.1 (M.injective_band (a₁ := ⟨a, x⟩)
    (a₂ := ⟨a, y⟩) hxy)).2
  have hinj := ((M.isLocalDiffeomorph_band a x).mfderivToContinuousLinearEquiv (by simp)).injective
  have e := eq_of_heq hd
  obtain rfl : v = v' := hinj (congrArg Prod.fst e)
  obtain rfl : w = w' := hinj (congrArg (fun q => q.2.1) e)
  obtain rfl : col = col' := congrArg (fun q => q.2.2) e
  rfl

/-- The line of a rim is differentiable. -/
theorem mdifferentiableAt_rimLine (a : Fin M.count) (b : {b // M.owner b = a}) {v : ℝ}
    (hv : 0 < v) : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (rimLine M a b) v := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ halfLineMk v := by
    rw [contMDiffAt_iff_halfLineCoord_comp]
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hv] with t ht
    exact halfLineCoord_mk_of_nonneg ht.le
  exact ((((isLocalDiffeomorph_sheetRim M a b).contMDiff.contMDiffAt.comp v
    (h1.prodMk contMDiffAt_const))).prodMk contMDiffAt_const).mdifferentiableAt (by simp)

/-- The bicollar carries the lines of the rims to the lines over the marks. -/
theorem pushFigure_band_rimLine (hG : IsStraightAtEnds M G c₀) (a : Fin M.count)
    (b : {b // M.owner b = a}) (col : C) {J : Set ℝ} (hJ : J ⊆ Ioo 0 c₀) :
    pushFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (M.band a)
        (curveFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (rimLine M a b)
          (fun _ => ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) col J) =
      curveFigure (𝓡∂ (2 + 1)) (endLine P P' V b.1) (endFrame P P' V b.1) col J := by
  have hband : ∀ {v : ℝ}, v ∈ Ioo 0 c₀ → ∀ z t,
      M.band a (sheetRim M a b (halfLineMk v, z), t) =
        endCollar P P' V b.1 (halfLineMk v) (z, t) := fun {v} hv z t => by
    rw [band_sheetRim, hG.band_eq b.1 (halfLineMk v)
      (by rw [halfLineCoord_mk_of_nonneg hv.1.le]; exact hv.2)]
  have hev : ∀ v ∈ J, M.band a ∘ rimLine M a b =ᶠ[𝓝 v] endLine P P' V b.1 := fun v hv => by
    filter_upwards [isOpen_Ioo.mem_nhds (hJ hv)] with t ht
    exact hband ht 1 0
  refine (pushFigure_curveFigure (φ := id) (γ' := endLine P P' V b.1) (w' := endFrame P P' V b.1)
    (fun v _ => (M.isLocalDiffeomorph_band a).contMDiff.mdifferentiableAt (by simp))
    (fun v hv => mdifferentiableAt_rimLine a b (hJ hv).1) (fun v hv => ?_)
    (fun v _ => ⟨1, one_pos, hasDerivAt_id v⟩) hev fun v hv => ⟨1, one_pos, 0, ?_⟩).trans
    (by rw [image_id])
  · exact (((M.isLocalDiffeomorph_band a).contMDiff.mdifferentiableAt (by simp)).comp v
      (mdifferentiableAt_rimLine a b (hJ hv).1)).congr_of_eventuallyEq (hev v hv).symm
  · have hr : MDifferentiableAt (𝓡 1) (𝓡∂ 2) (fun z => sheetRim M a b (halfLineMk v, z)) 1 :=
      ((isLocalDiffeomorph_sheetRim M a b).contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have h := mfderiv_comp_apply ((1 : Circle), (0 : ℝ)) (g := M.band a)
      (f := Prod.map (fun z => sheetRim M a b (halfLineMk v, z)) id)
      ((M.isLocalDiffeomorph_band a).contMDiff.mdifferentiableAt (by simp))
      (hr.prodMap mdifferentiableAt_id) ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))
    rw [show M.band a ∘ Prod.map (fun z => sheetRim M a b (halfLineMk v, z)) id =
      endCollar P P' V b.1 (halfLineMk v) from funext fun q => hband (hJ hv) q.1 q.2,
      mfderiv_prodMap hr mdifferentiableAt_id, mfderiv_id] at h
    rw [one_smul, zero_smul, add_zero]
    refine Eq.trans ?_ h.symm
    refine congrArg _ (Prod.ext (ContinuousLinearMap.map_zero _).symm rfl)

/-- **The sheets of a picture are straight near their rims.** -/
theorem IsPictureBy.sep_rimZone (hP : IsPictureBy M G D N) (hG : IsStraightAtEnds M G c₀)
    (a : Fin M.count) :
    {z ∈ (N a).strandFigure (D a).height | z.1.1 ∈ rimZone M a c₀} =
      ⋃ b, curveFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (rimLine M a b)
        (fun _ => ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) (M.algebra a).obj (Ioo 0 c₀) := by
  refine injective_pushFigure_band a ?_
  have hR := hP.sep_range a
  have hpush : pushFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (M.band a)
      (⋃ b, curveFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (rimLine M a b)
        (fun _ => ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) (M.algebra a).obj (Ioo 0 c₀)) =
      ⋃ b : {b // M.owner b = a}, curveFigure (𝓡∂ (2 + 1)) (endLine P P' V b.1)
        (endFrame P P' V b.1) (M.algebra a).obj (Ioo 0 c₀) := by
    rw [pushFigure, image_iUnion]
    exact iUnion_congr fun b => pushFigure_band_rimLine hG a b _ subset_rfl
  rw [hpush]
  ext z
  constructor
  · rintro ⟨p, ⟨hp, hx⟩, rfl⟩
    have hz := hR.symm.subset ⟨p, hp, rfl⟩
    have hzone := band_mem_endZone hG hx p.1.2
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hG.figure_eq.subset ⟨hz.1, hzone⟩)
    obtain ⟨v, hv, e⟩ := fst_mem_of_mem_curveFigure hb
    obtain ⟨h1, -⟩ := Sigma.mk.inj_iff.1 (M.injective_band (a₁ := ⟨M.owner b,
      (M.rim b (halfLineMk v, 1), (0 : ℝ))⟩) (a₂ := ⟨a, p.1⟩) ((hG.band_eq b _
        (by rw [halfLineCoord_mk_of_nonneg hv.1.le]; exact hv.2) 1 0).trans e.symm))
    obtain rfl := h1
    exact mem_iUnion.2 ⟨⟨b, rfl⟩, hb⟩
  · intro hz
    obtain ⟨⟨b, rfl⟩, hb⟩ := mem_iUnion.1 hz
    have hz' := (hG.figure_eq.symm.subset (mem_iUnion.2 ⟨b, hb⟩)).1
    obtain ⟨v, hv, e⟩ := fst_mem_of_mem_curveFigure hb
    have hu : halfLineCoord (halfLineMk v) < c₀ := by
      rw [halfLineCoord_mk_of_nonneg hv.1.le]; exact hv.2
    have hband := hG.band_eq b _ hu 1 0
    obtain ⟨p, hp, rfl⟩ := hR.subset ⟨hz', _, hband.trans e.symm⟩
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    have heq := eq_of_heq (Sigma.mk.inj_iff.1 (M.injective_band (a₁ := ⟨M.owner b,
      (M.rim b (halfLineMk v, 1), (0 : ℝ))⟩) (a₂ := ⟨M.owner b, p.1⟩)
        (hband.trans e.symm))).2
    rw [← heq]
    exact mem_iUnion.2 ⟨⟨b, rfl⟩, (halfLineMk v, 1), hu, rfl⟩

/-- The coupons of a picture keep away from the rims. -/
theorem IsPictureBy.plaque_notMem (hP : IsPictureBy M G D N) (hG : IsStraightAtEnds M G c₀)
    (a : Fin M.count) (c : Fin (N a).graph.coupons) (q : RibbonGraphB.unitSquare) :
    (N a).plaque c q ∉ rimZone M a c₀ := fun hq => by
  have hw : (M.band a ∘ fun q : RibbonGraphB.unitSquare => ((N a).plaque c (q : ℝ × ℝ), (0 : ℝ)),
      Arrow.mk ((N a).colouring.coupon c)) ∈ G.2 := by
    rw [hP.figure_eq, Prod.snd_iSup]
    exact mem_iUnion.2 ⟨a, (_, _), ⟨c, rfl, Homeomorph.refl _, fun _ => rfl,
      fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩, rfl⟩
  exact disjoint_left.1 (hG.coupon_disjoint _ hw) ⟨q, rfl⟩ (band_mem_endZone hG hq 0)

/-- The points of a sheet at depth at most `ε` along its rims. -/
def rimLow (M : WallModel k P P' V) (a : Fin M.count) (ε : ℝ) : Set (M.sheet a).carrier :=
  ⋃ b, sheetRim M a b '' {q | halfLineCoord q.1 ≤ ε}

/-- A point of a rim is in the part of depth at most `ε` exactly when its depth is. -/
theorem sheetRim_mem_rimLow_iff {a : Fin M.count} {b : {b // M.owner b = a}}
    {q : EuclideanHalfSpace 1 × Circle} {ε : ℝ} :
    sheetRim M a b q ∈ rimLow M a ε ↔ halfLineCoord q.1 ≤ ε := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨b, q, h, rfl⟩⟩
  obtain ⟨b', q', hq', e⟩ := mem_iUnion.1 h
  cases injective_sheetRim M a (a₁ := (b', q')) (a₂ := (b, q)) e
  exact hq'

/-- The points of small depth lie within every greater depth. -/
theorem rimLow_subset {a : Fin M.count} {ε c : ℝ} (h : ε < c) :
    rimLow M a ε ⊆ rimZone M a c :=
  iUnion_mono fun _ => image_mono fun _ hq => (show halfLineCoord _ ≤ ε from hq).trans_lt h

/-- The figure of a sheet of a picture pushed by the shift is its part beyond the depth of the
shift. -/
theorem IsPictureBy.pushFigure_shift (hP : IsPictureBy M G D N) (hG : IsStraightAtEnds M G c₀)
    (a : Fin M.count) {c ε : ℝ} (hc : 0 < c) (hcc : c < c₀) (hε : 0 < ε) (hεc : ε < c₀)
    (hder : ∀ t, 0 < deriv (fun t => t + ε * rimProfile c t) t) :
    pushFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map (rimShift c ε (sheetRim M a) 0) id) ((N a).strandFigure (D a).height) =
      {z ∈ (N a).strandFigure (D a).height | z.1.1 ∉ rimLow M a ε} := by
  set F := (N a).strandFigure (D a).height
  set KK : (M.sheet a).carrier × ℝ → (M.sheet a).carrier × ℝ :=
    Prod.map (rimShift c ε (sheetRim M a) 0) id
  set φ : ℝ → ℝ := fun t => t + ε * rimProfile c t with hφ
  have hinj := injective_sheetRim M a
  have hmono : StrictMono φ := strictMono_of_deriv_pos hder
  have hφc : ContDiff ℝ ∞ φ := contDiff_id.add (contDiff_const.mul (contDiff_rimProfile c))
  have hφ0 : φ 0 = ε := by simp [hφ, rimProfile_eq_one hc (by linarith : (0 : ℝ) ≤ c / 2)]
  have hφ1 : φ c₀ = c₀ := by simp [hφ, rimProfile_eq_zero hc hcc.le]
  have himg : φ '' Ioo 0 c₀ = Ioo ε c₀ := by
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨hφ0 ▸ hmono hv.1, hφ1 ▸ hmono hv.2⟩
    · exact intermediate_value_Ioo (hc.trans hcc).le hφc.continuous.continuousOn
        (by rwa [hφ0, hφ1])
  have hsplit : F = {z ∈ F | z.1.1 ∈ rimZone M a c₀} ∪ {z ∈ F | z.1.1 ∉ rimZone M a c₀} :=
    Set.ext fun z => ⟨fun h => (em _).imp (And.intro h) (And.intro h),
      fun h => h.elim And.left And.left⟩
  have hrest : pushFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) KK
      {z ∈ F | z.1.1 ∉ rimZone M a c₀} = {z ∈ F | z.1.1 ∉ rimZone M a c₀} := by
    refine pushFigure_eq_self fun z hz => ?_
    have hcl : IsClosed (rimLow M a c) := isClosed_iUnion_of_finite fun b =>
      isClosed_image_halfLineCoord_le (isLocalDiffeomorph_sheetRim M a b).contMDiff.continuous c
    filter_upwards [(hcl.isOpen_compl.preimage continuous_fst).mem_nhds
      (show z.1.1 ∉ rimLow M a c from fun h => hz.2 (rimLow_subset hcc h))] with p hp
    refine Prod.ext ?_ rfl
    show rimShift c ε (sheetRim M a) 0 p.1 = p.1
    exact rimMap_of_notMem hinj (fun u hu => by simp [rimProfile_eq_zero hc hu]) hp
  have hline : ∀ b v, 0 < v → KK ∘ rimLine M a b =ᶠ[𝓝 v] rimLine M a b ∘ φ := fun b v hv => by
    filter_upwards [eventually_gt_nhds hv] with t ht
    refine Prod.ext ?_ rfl
    show rimShift c ε (sheetRim M a) 0 (sheetRim M a b (halfLineMk t, 1)) = _
    simp [rimShift, rimMap_apply hinj, rimLine, hφ, halfLineCoord_mk_of_nonneg ht.le]
  have hKKd : ∀ p, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) KK p := fun p =>
    ((((contMDiffAt_rimShift (isLocalDiffeomorph_sheetRim M a) hinj hc hε
      (w := (0, p.1)) (show -(ε / 2) < 0 by linarith)).comp p.1
        (contMDiffAt_const.prodMk contMDiffAt_id))).mdifferentiableAt (by simp)).prodMap
      mdifferentiableAt_id
  have hzone : pushFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) KK
      {z ∈ F | z.1.1 ∈ rimZone M a c₀} =
        {z ∈ F | z.1.1 ∈ rimZone M a c₀ ∧ z.1.1 ∉ rimLow M a ε} := by
    have hsep : {z ∈ F | z.1.1 ∈ rimZone M a c₀ ∧ z.1.1 ∉ rimLow M a ε} =
        {z ∈ {z ∈ F | z.1.1 ∈ rimZone M a c₀} | z.1 ∈ Prod.fst ⁻¹' (rimLow M a ε)ᶜ} :=
      Set.ext fun z => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [hsep, hP.sep_rimZone hG a, pushFigure, image_iUnion]
    ext z
    simp only [mem_iUnion, mem_ofPred_eq, exists_and_right.symm]
    refine exists_congr fun b => ?_
    have h1 := pushFigure_curveFigure (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (φ := φ) (f := KK)
      (γ' := rimLine M a b) (w' := fun _ => ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))
      (col := (M.algebra a).obj) (J := Ioo 0 c₀) (fun v _ => hKKd _)
      (fun v hv => mdifferentiableAt_rimLine a b hv.1)
      (fun v hv => mdifferentiableAt_rimLine a b
        ((himg.subset (mem_image_of_mem φ hv)).1.trans' hε))
      (fun v _ => ⟨deriv φ v, hder v, (hφc.differentiable (by simp) v).hasDerivAt⟩)
      (fun v hv => hline b v hv.1) (w := fun _ => ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))
      fun v _ => ⟨1, one_pos, 0, ?_⟩
    · have h2 : {z ∈ curveFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (rimLine M a b)
          (fun _ => ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) (M.algebra a).obj (Ioo 0 c₀) |
            z.1 ∈ Prod.fst ⁻¹' (rimLow M a ε)ᶜ} = _ :=
        sep_curveFigure (K := Ioi ε) fun v hv => by
          show sheetRim M a b (halfLineMk v, 1) ∉ rimLow M a ε ↔ _
          rw [sheetRim_mem_rimLow_iff, halfLineCoord_mk_of_nonneg hv.1.le, not_le]
          rfl
      rw [Ioo_inter_Ioi, max_eq_right hε.le, ← himg, ← h1] at h2
      exact (Set.ext_iff.1 h2 z).symm
    · have hK : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (rimShift c ε (sheetRim M a) 0)
          (rimLine M a b v).1 :=
        ((contMDiffAt_rimShift (isLocalDiffeomorph_sheetRim M a) hinj hc hε
          (w := (0, (rimLine M a b v).1)) (show -(ε / 2) < 0 by linarith)).comp _
            (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
      rw [one_smul, zero_smul, add_zero, show KK = Prod.map (rimShift c ε (sheetRim M a) 0) id
        from rfl, mfderiv_prodMap hK mdifferentiableAt_id, mfderiv_id]
      let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (rimShift c ε (sheetRim M a) 0) (rimLine M a b v).1
      show (A 0, (1 : ℝ)) = _
      rw [map_zero]
  conv_lhs => rw [hsplit]
  rw [pushFigure, image_union, show _ '' {z ∈ F | z.1.1 ∈ rimZone M a c₀} = _ from hzone,
    show _ '' {z ∈ F | z.1.1 ∉ rimZone M a c₀} = _ from hrest]
  ext z
  simp only [mem_union, mem_ofPred_eq]
  have hsub := rimLow_subset (M := M) (a := a) hεc
  constructor
  · rintro (h | h)
    exacts [⟨h.1, h.2.2⟩, ⟨h.1, fun hm => h.2 (hsub hm)⟩]
  · rintro ⟨h1, h2⟩
    exact (em _).imp (fun h => ⟨h1, h, h2⟩) (And.intro h1)

/-- **The slab graph of a picture**: every network of a picture is fitted to the pushed slabs of
every double of its sheet, and its filling placed by the slab is the part of the picture beyond
the depth of the push. -/
theorem exists_slabGraph (hP : IsPictureBy M G D N) (hG : IsStraightAtEnds M G c₀)
    (a : Fin M.count) (D₀ : Double (M.sheet a)) {c ε ρ δ : ℝ} (hc : 0 < c) (hcc : c < c₀)
    (hε : 0 < ε) (hεc : ε < c₀) (hder : ∀ t, 0 < deriv (fun t => t + ε * rimProfile c t) t)
    (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    {W : BordismB (DecoratedSurface.empty (C := C)).surface D₀.surface.surface}
    {e : W.carrier → (M.sheet a).carrier × ℝ} (he : D₀.IsConnectingManifold W e)
    (hform : ∀ σ ∈ Icc 0 δ, ∀ y, e (W.outCollar (halfLineMk σ, y)) =
      (rimPush c (sheetRim M a) (halfLineMk (ρ * σ)) (D₀.incl y).1, (1 - σ) * (D₀.incl y).2)) :
    ∃ T : CobordismGraph (S := DecoratedSurface.empty) (S' := D₀.surface) W,
      FRS.IsCarried D₀ (N a) ⟨W, T, 0⟩ ∧
      (T.figure.map (slabMap D₀ (M.band a) (sheetRim M a) c ε e)).1 =
        {z ∈ G.1 | z.1 ∈ range (M.band a) ∧
          z.1 ∉ M.band a '' (rimLow M a ε ×ˢ univ)} ∧
      (T.figure.map (slabMap D₀ (M.band a) (sheetRim M a) c ε e)).2 =
        (placedFigure (M.band a) (D a).height (N a)).2 := by
  have := (M.isWallSheet a).isEmpty_bulk
  have hinj := injective_sheetRim M a
  have hN := hP.isNearlyFRS a
  have hFeq : (N a).strandFigure D₀.height = (N a).strandFigure (D a).height :=
    strandFigure_eq_of_double hN D₀ (D a)
  have hrs := isLocalDiffeomorph_sheetRim M a
  have hline : ∀ i r, (N a).IsBoundaryLeg i r → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
      ∃ u ∈ Icc 0 (ρ * δ), (N a).strand r s =
        (rimPush c (sheetRim M a) (halfLineMk u) ((M.sheet a).bdryPt i), 0) := by
    intro i r hr
    obtain ⟨b, hb⟩ := exists_sheetRim_eq_bdryPt M a i
    set w : ℝ := min (ρ * δ) c₀
    have hw : 0 < w := lt_min (mul_pos hρ hδ0) hG.pos
    have h0 : (N a).strand r 0 = ((M.sheet a).bdryPt i, 0) := hN.leg_start i r hr
    have hcont := ((N a).strand_contMDiffOn r).continuousOn 0 (left_mem_Icc.2 zero_le_one)
    have hnhds : sheetRim M a b '' {q | halfLineCoord q.1 < w} ∈ 𝓝 ((M.sheet a).bdryPt i) := by
      rw [← hb]
      refine image_mem_nhds_of_isLocalDiffeomorphAt (hrs b _) ?_
      exact (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
        (show halfLineCoord (halfLineMk 0) < w by rwa [halfLineCoord_mk_of_nonneg le_rfl])
    filter_upwards [(continuous_fst.continuousAt.comp_continuousWithinAt hcont).eventually_mem
      (show sheetRim M a b '' {q | halfLineCoord q.1 < w} ∈ 𝓝 ((N a).strand r 0).1 by
        rw [h0]; exact hnhds), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with s ⟨q, hq, hqs⟩ hs hs1
    rcases hs.1.eq_or_lt with rfl | hpos
    · refine ⟨0, ⟨le_rfl, (mul_pos hρ hδ0).le⟩, h0.trans ?_⟩
      rw [rimPush_zero hinj]
    have ht0 := hN.slice r s hs
    have hmem : (⟨(N a).strand r s, ((1 : ℝ) • FRS.curveVelocity ((N a).strand r) s,
        (1 : ℝ) • (N a).framing r s + (0 : ℝ) • FRS.curveVelocity ((N a).strand r) s,
        (N a).colouring.ribbon r)⟩ : Σ x : (M.sheet a).carrier × ℝ,
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈
        {z ∈ (N a).strandFigure (D a).height | z.1.1 ∈ rimZone M a c₀} := by
      refine ⟨hFeq.subset ⟨r, s, hs, (hN.mem_region D₀ r hs).2 fun e _ he' => ?_, 1, one_pos, 1,
        one_pos, 0, rfl⟩, mem_iUnion.2 ⟨b, q, LT.lt.trans_le (show halfLineCoord q.1 < w from hq)
          (min_le_right _ _), hqs⟩⟩
      cases e <;> simp [RibbonGraphB.level] at he' <;> linarith [show s < 1 from hs1]
    rw [hP.sep_rimZone hG a] at hmem
    obtain ⟨b', hb'⟩ := mem_iUnion.1 hmem
    obtain ⟨v, hv, e'⟩ := fst_mem_of_mem_curveFigure hb'
    have e'' : sheetRim M a b q = sheetRim M a b' (halfLineMk v, 1) :=
      hqs.trans (congrArg Prod.fst e')
    cases hinj (a₁ := (b, q)) (a₂ := (b', (halfLineMk v, 1))) e''
    have hv' : v < w := by
      have := hq
      rwa [mem_ofPred_eq, halfLineCoord_mk_of_nonneg hv.1.le] at this
    refine ⟨v, ⟨hv.1.le, hv'.le.trans (min_le_left _ _)⟩, Prod.ext ?_ ht0⟩
    rw [← hb, rimPush_zero_line hc hinj]
    exact congrArg Prod.fst e'
  obtain ⟨T, hT1, hT2⟩ := (isFitted_of_push (Ψ := fun w => rimPush c (sheetRim M a) w.1 w.2) he hN
    (fun i => (M.isWallSheet a).positive i) (contMDiff_rimPush hrs hinj hc) hρ hδ hform
    hline).exists_graph he
  refine ⟨T, ⟨rfl, e, he, hT1, hT2⟩, ?_, ?_⟩
  · have hband : ∀ p, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (M.band a) p :=
      fun p => (M.isLocalDiffeomorph_band a).contMDiff.mdifferentiableAt (by simp)
    have hKKd : ∀ p : (M.sheet a).carrier × ℝ,
        MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map (rimShift c ε (sheetRim M a) 0) id) p := fun p =>
      ((((contMDiffAt_rimShift hrs hinj hc hε (w := (0, p.1))
        (show -(ε / 2) < 0 by linarith)).comp p.1
          (contMDiffAt_const.prodMk contMDiffAt_id))).mdifferentiableAt (by simp)).prodMap
        mdifferentiableAt_id
    have hed : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e x :=
      fun x => he.contMDiff.mdifferentiableAt (by simp)
    show pushFigure (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
      (M.band a ∘ Prod.map (rimShift c ε (sheetRim M a) 0) id ∘ e) T.figure.1 = _
    rw [← pushFigure_pushFigure (fun z _ => (hKKd _).comp z.1 (hed _)) (fun z _ => hband _),
      ← pushFigure_pushFigure (fun z _ => hed _) (fun z _ => hKKd _),
      show pushFigure (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e T.figure.1 = _ from hT1, hFeq,
      hP.pushFigure_shift hG a hc hcc hε hεc hder]
    ext z
    constructor
    · rintro ⟨p, ⟨hp, hn⟩, rfl⟩
      obtain ⟨hz, hr⟩ := (hP.sep_range a).symm.subset ⟨p, hp, rfl⟩
      refine ⟨hz, hr, ?_⟩
      rintro ⟨q, hq, heq⟩
      have := eq_of_heq (Sigma.mk.inj_iff.1
        (M.injective_band (a₁ := ⟨a, q⟩) (a₂ := ⟨a, p.1⟩) heq)).2
      exact hn (this ▸ hq.1)
    · rintro ⟨hz, hr, hn⟩
      obtain ⟨p, hp, rfl⟩ := (hP.sep_range a).subset ⟨hz, hr⟩
      exact ⟨p, ⟨hp, fun h => hn ⟨p.1, ⟨h, mem_univ _⟩, rfl⟩⟩, rfl⟩
  · show (fun w => (M.band a ∘ Prod.map (rimShift c ε (sheetRim M a) 0) id ∘ e ∘ w.1, w.2)) ''
      T.figure.2 = (fun w => (M.band a ∘ w.1, w.2)) '' (N a).couponFigure
    rw [← hT2, image_image]
    refine image_congr fun w hw => Prod.ext (funext fun q => congrArg (M.band a) ?_) rfl
    obtain ⟨c', -, ρ', hρ', -⟩ := hT2.subset (mem_image_of_mem _ hw)
    have hq : e (w.1 q) = ((N a).plaque c' (ρ' q : ℝ × ℝ), (0 : ℝ)) := hρ' q
    show (rimShift c ε (sheetRim M a) 0 (e (w.1 q)).1, (e (w.1 q)).2) = e (w.1 q)
    rw [hq]
    refine Prod.ext ?_ rfl
    show rimShift c ε (sheetRim M a) 0 ((N a).plaque c' (ρ' q : ℝ × ℝ)) = _
    exact rimMap_of_notMem hinj (fun u hu => by simp [rimProfile_eq_zero hc hu])
      fun h => hP.plaque_notMem hG a c' (ρ' q) (rimLow_subset hcc h)

end FieldTheoryResults.RTDefect

end
