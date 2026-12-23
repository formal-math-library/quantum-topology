/-
The rule for the colours of the sheets of a broken surface diagram, and weights of triple points.
-/
import Canon.Lemmas.Checks.SurfaceKnot.DoubleRule
import Canon.Lemmas.Checks.SurfaceKnot.SheetColours

/-!
# Colours of the sheets at double curves and triple points

Carter, Jelsovsky, Kamada, Langford and Saito ask of the colours of a broken surface diagram one
rule where exactly two sheets meet: when the normal of the over-sheet, of colour `y`, points from
the piece of colour `x` of the under-sheet to the other piece, this one has the colour `x * y`.
This implies the rule at the triple points.  The pieces are found here along arbitrary curves on the
surface.  A triple point is weighted by the colours of the three sheets that bound the octant from
which all normals point away.

## Main definitions

* `LeadsInto K a w r`: a curve with the initial velocity `w` leads from the point `a` into the sheet
  `r`.
* `ObeysDoubleRule K c`: the rule where exactly two sheets meet.

## Main results

* `isSheetColouring_iff`: the rule where exactly two sheets meet characterises the colourings.
* `weight_eq`: the weight of a triple point in terms of the colours of the sheets there.
-/

open Set Filter Topology Quandles
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Checks.SurfaceKnotRegions

open SurfaceKnot SheetColours

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
  [CompactSpace M] [T2Space M] (K : SurfaceKnot M)

/-- A short curve on the surface leads from the point `a` into the sheet `r`; its projection to `ℝ³`
starts with the velocity `w`. -/
def LeadsInto (a : M) (w : E3) (r : Sheets K) : Prop :=
  ∃ γ : ℝ → M, γ 0 = a ∧ ContinuousAt γ 0 ∧ HasDerivAt (fun s => K.shadow (γ s)) w 0 ∧
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ h, sheet K (γ s) h = r

/-- The colours `c` of the sheets obey the rule where exactly two sheets meet, with the point `a` on
the under-sheet and `b` on the over-sheet: when the normal of the over-sheet points from the piece
`r₁` of the under-sheet, of colour `x`, to the piece `r₂`, and the over-sheet has the colour `y`,
then `r₂` has the colour `x * y`, which is `y ◃ x`. -/
def ObeysDoubleRule {X : Type*} [Quandle X] (c : Sheets K → X) : Prop :=
  ∀ (a b : M) (hb : b ∈ K.underPointsᶜ), (∀ d, K.shadow d = K.shadow a ↔ d = a ∨ d = b) →
    K.height a < K.height b → ∀ r₁ r₂ w₁ w₂, LeadsInto K a w₁ r₁ → ⟪K.normal b, w₁⟫ < 0 →
      LeadsInto K a w₂ r₂ → 0 < ⟪K.normal b, w₂⟫ → c r₂ = c (sheet K b hb) ◃ c r₁

/-! ### The surface-knot as a constant family -/

/-- The constant family of a surface-knot. -/
abbrev constant : Family (atlas K.orientation) :=
  K.movingFamily (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd

variable {K}

/-- A surface-knot with generic projection is regular as a constant family. -/
theorem isRegularAt (hK : K.HasGenericProjection) : (constant K).IsRegularAt 0 :=
  K.isRegularAt_movingFamily (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd hK

/-- The normals of the constant family are those of the surface-knot. -/
theorem normal_constant (b : M) : (constant K).normal 0 b = K.normal b :=
  K.normal_movingFamily (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd 0 b

/-- A curve that leaves `a` towards one side of a sheet over `a` gets to that side. -/
theorem eventually_sideAt_curve {a b : M} (hb : (constant K).IsImmersedAt 0 b)
    (hab : K.shadow b = K.shadow a) {γ : ℝ → M} (hγ0 : γ 0 = a) {w : E3}
    (hγ : HasDerivAt (fun s => K.shadow (γ s)) w 0) (hw : ⟪K.normal b, w⟫ ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < ⟪K.normal b, w⟫ * (constant K).sideAt 0 b (K.shadow (γ s)) := by
  obtain ⟨k, hk, hside⟩ := Family.hasStrictFDerivAt_sideAt hb
  set c := ⟪K.normal b, w⟫ with hc
  set g := fun s => (constant K).sideAt 0 b (K.shadow (γ s)) with hg
  have h0 : K.shadow (γ 0) = (constant K).shadow 0 b := by
    rw [hγ0, ← hab]; rfl
  have hgd : HasDerivAt g (k * c) 0 := by
    have := hside.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ h0.symm
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul] at this
    rwa [normal_constant] at this
  have hg0 : g 0 = 0 := by
    show (constant K).sideAt 0 b _ = 0
    rw [h0]; exact Family.sideAt_self hb
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hgd).mono_left
    (nhdsWithin_mono (0 : ℝ) fun r (hr : r ∈ Ioi (0 : ℝ)) => (ne_of_gt hr : r ≠ 0))
  have hpos : 0 < c * (k * c) := by nlinarith [mul_self_pos.2 hw]
  filter_upwards [(hslope.const_mul c).eventually (eventually_gt_nhds hpos),
    self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  rw [slope_def_field, hg0, sub_zero, sub_zero, ← mul_div_assoc] at hr
  exact (div_pos_iff_of_pos_right hr0).1 hr

/-! ### From points to sheets -/

variable {X : Type*} [Quandle X]

/-- A point over which lies a single further point has a single sheet above it. -/
theorem sheetsAbove_eq (hK : K.HasGenericProjection) {a b : M} (hab : K.overPoints a = {b}) :
    (constant K).sheetsAbove 0 ((constant K).toFun 0 a) = [b] :=
  (overPoints_eq_singleton_iff K (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd
    (isRegularAt hK)).1 hab

/-- An under point is no branch point. -/
theorem isImmersedAt_of_mem (hK : K.HasGenericProjection) {a b : M} (hb : b ∈ K.overPoints a) :
    (constant K).IsImmersedAt 0 a ∧ (constant K).IsImmersedAt 0 b := by
  have h := isRegularAt hK
  have hb1 : (constant K).shadow 0 b = (constant K).shadow 0 a := hb.1
  have hb2 : (constant K).level 0 a < (constant K).level 0 b := hb.2
  constructor
  · by_contra ha
    exact hb2.ne' (congrArg _ (h.branch_alone a b ha hb1))
  · by_contra hb'
    exact hb2.ne (congrArg _ (h.branch_alone b a hb' hb1.symm))

/-- The colour of a sheet into which a curve leads from a point of a double curve. -/
theorem sheetColour_of_leadsInto (hK : K.HasGenericProjection) (C : K.Colouring X) {a b : M}
    (hab : K.overPoints a = {b}) {w : E3} {r : Sheets K} (hr : LeadsInto K a w r)
    (hw : ⟪K.normal b, w⟫ ≠ 0) :
    sheetColour C r = if 0 < ⟪K.normal b, w⟫ then C.colour b ◃ C.colour a else C.colour a := by
  have hb : b ∈ K.overPoints a := hab ▸ mem_singleton b
  obtain ⟨ha, hbi⟩ := isImmersedAt_of_mem hK hb
  have hev := (obeysRules_colour K (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd
    (isRegularAt hK) C).eventually_of_single (isRegularAt hK) ha (sheetsAbove_eq hK hab)
  obtain ⟨γ, hγ0, hγc, hγd, hγr⟩ := hr
  have hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have h := hγc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hγ0] at h
  obtain ⟨s, ⟨hs1, hs2⟩, hs3, rfl⟩ := (((hγ.eventually hev).and
    (eventually_sideAt_curve hbi hb.1 hγ0 hγd hw)).and hγr).exists
  change C.colour (γ s) = _
  rw [hs1]
  refine if_congr ?_ rfl rfl
  exact (pos_iff_pos_of_mul_pos hs2).symm

/-- The colours of the sheets in a colouring of the points obey the rule. -/
theorem obeysDoubleRule_sheetColour (hK : K.HasGenericProjection) (C : K.Colouring X) :
    ObeysDoubleRule K (sheetColour C) := by
  intro a b hb hab hlt r₁ r₂ w₁ w₂ h₁ hw₁ h₂ hw₂
  have hover : K.overPoints a = {b} := by
    ext d
    refine ⟨fun hd => ((hab d).1 hd.1).resolve_left fun h => ?_, fun hd => ?_⟩
    · exact lt_irrefl _ (h ▸ hd.2)
    · rw [mem_singleton_iff.1 hd]
      exact ⟨(hab b).2 (Or.inr rfl), hlt⟩
  rw [sheetColour_of_leadsInto hK C hover h₁ hw₁.ne, if_neg hw₁.not_gt,
    sheetColour_of_leadsInto hK C hover h₂ hw₂.ne', if_pos hw₂]
  rfl

/-! ### From sheets to points -/

/-- A curve that is continuous and free of under points on a short open interval runs in one sheet
there. -/
theorem exists_sheet {γ : ℝ → M} {ε : ℝ} (hε : 0 < ε) (hγ : ContinuousOn γ (Ioo 0 ε))
    (hu : ∀ s ∈ Ioo 0 ε, γ s ∈ K.underPointsᶜ) :
    ∃ r, ∀ s (hs : s ∈ Ioo 0 ε), sheet K (γ s) (hu s hs) = r :=
  ⟨_, fun _ hs => sheet_eq_sheet (isPreconnected_Ioo.image γ hγ) (image_subset_iff.2 hu)
    (mem_image_of_mem γ hs) (mem_image_of_mem γ ⟨half_pos hε, half_lt_self hε⟩)⟩

/-- A short segment that leaves `a` to a side of each sheet above it leads into a sheet. -/
theorem exists_leadsInto (hK : K.HasGenericProjection) {a : M}
    (ha : (constant K).IsImmersedAt 0 a) {v : E2}
    (hv : ∀ b ∈ K.overPoints a, ⟪K.normal b, K.shadowDeriv a v⟫ ≠ 0) :
    ∃ r, LeadsInto K a (K.shadowDeriv a v) r := by
  have h := isRegularAt hK
  have hd := hasDerivAt_shadow_nearby K a v
  have h0 : nearby a v 0 = a := by simp [nearby]
  have hunder : ∀ᶠ s in 𝓝[>] (0 : ℝ), nearby a v s ∉ K.underPoints := by
    have hside : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ∀ d ∈ {d | d ∈ (constant K).sheetsAbove 0 ((constant K).toFun 0 a)},
          (constant K).sideAt 0 d (K.shadow (nearby a v s)) ≠ 0 := by
      refine (List.finite_toSet _).eventually_all.2 fun d hd' => ?_
      have hmem : d ∈ K.overPoints a := (mem_overPoints_iff K
        (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd h).2 hd'
      exact (eventually_sideAt_curve (isImmersedAt_of_mem hK hmem).2 hmem.1 h0 hd
        (hv d hmem)).mono fun s hs => right_ne_zero_of_mul hs.ne'
    filter_upwards [hside, (tendsto_nearby a v).eventually
      (Family.eventually_sheetsAbove_shadow h ha)] with s hs hs'
    refine fun hu => (mem_underPoints_iff K
      (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd h).1 hu ?_
    rw [hs', List.map_eq_nil_iff, List.filter_eq_nil_iff]
    exact fun d hd' => by
      rw [decide_eq_true_eq]
      exact hs d hd'
  have htarget : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      extChartAt (𝓡 2) a a + s • v ∈ (extChartAt (𝓡 2) a).target := by
    have hc : ContinuousAt (fun s : ℝ => extChartAt (𝓡 2) a a + s • v) 0 := by fun_prop
    refine (hc.eventually ?_).filter_mono nhdsWithin_le_nhds
    beta_reduce
    rw [zero_smul, add_zero]
    exact (isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target a)
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hunder.and htarget)
  have hcont : ContinuousOn (nearby a v) (Ioo 0 ε) :=
    (continuousOn_extChartAt_symm a).comp (by fun_prop) fun s hs => (hsub hs).2
  obtain ⟨r, hr⟩ := exists_sheet (K := K) hε hcont fun s hs => (hsub hs).1
  have hc0 : ContinuousAt (nearby a v) 0 := by
    refine ContinuousAt.comp (g := (extChartAt (𝓡 2) a).symm) ?_ (by fun_prop)
    simpa using continuousAt_extChartAt_symm (I := 𝓡 2) a
  refine ⟨r, nearby a v, h0, hc0, hd, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  exact ⟨(hsub hs).1, hr s hs⟩

/-- The sheet of a point meets the negative sides of all sheets above it together. -/
theorem exists_negative (hK : K.HasGenericProjection) {a : M} (hu : a ∈ K.underPoints) :
    ∃ v, ∀ d ∈ K.overPoints a, ⟪K.normal d, K.shadowDeriv a v⟫ = -1 := by
  obtain ⟨v, hv⟩ := exists_forall_inner_shadowDeriv_eq K
    (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd (isRegularAt hK) hu
  exact ⟨v, fun d hd => hv d ((mem_overPoints_iff K
    (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd (isRegularAt hK)).1 hd)⟩

/-- The sheet of a point of a double curve meets the positive side of the sheet above it. -/
theorem exists_positive (hK : K.HasGenericProjection) {a b : M} (hab : K.overPoints a = {b}) :
    ∃ v, ⟪K.normal b, K.shadowDeriv a v⟫ = 1 := by
  have hu : a ∈ K.underPoints := ⟨b, hab ▸ mem_singleton b⟩
  obtain ⟨v, hv⟩ := exists_negative hK hu
  refine ⟨-v, ?_⟩
  rw [map_neg, inner_neg_right, hv b (hab ▸ mem_singleton b), neg_neg]

/-- From an under point curves lead into a sheet on the negative sides of all sheets above. -/
theorem exists_sheet_below (hK : K.HasGenericProjection) {a : M} (hu : a ∈ K.underPoints) :
    ∃ r w, LeadsInto K a w r ∧ ∀ b ∈ K.overPoints a, ⟪K.normal b, w⟫ < 0 := by
  obtain ⟨v, hv⟩ := exists_negative hK hu
  have hneg : ∀ b ∈ K.overPoints a, ⟪K.normal b, K.shadowDeriv a v⟫ < 0 := fun b hb => by
    rw [hv b hb]
    norm_num
  obtain ⟨r, hr⟩ := exists_leadsInto hK (isImmersedAt_of_mem hK hu.some_mem).1
    fun b hb => (hneg b hb).ne
  exact ⟨r, _, hr, hneg⟩

/-- The sheets below an under point have the colour of this point. -/
theorem sheetColour_of_negative (hK : K.HasGenericProjection) (C : K.Colouring X) {a : M} {w : E3}
    {r : Sheets K} (hr : LeadsInto K a w r) (hw : ∀ b ∈ K.overPoints a, ⟪K.normal b, w⟫ < 0) :
    sheetColour C r = C.colour a := by
  have h := isRegularAt hK
  have hgerm := (obeysRules_colour K (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd h
    C).isGermColouring h (K.finite_branch (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞)
      contDiff_snd hK)
  obtain ⟨γ, hγ0, hγc, hγd, hγr⟩ := hr
  have hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have h := hγc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hγ0] at h
  have hside : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ d ∈ {d | d ∈ (constant K).sheetsAbove 0 ((constant K).toFun 0 a)},
        (constant K).positiveSide 0 d ((constant K).shadow 0 (γ s)) = false := by
    refine (List.finite_toSet _).eventually_all.2 fun d hd => ?_
    have hmem : d ∈ K.overPoints a := (mem_overPoints_iff K
      (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd h).2 hd
    refine (eventually_sideAt_curve (isImmersedAt_of_mem hK hmem).2 hmem.1 hγ0 hγd
      (hw d hmem).ne).mono fun s hs => decide_eq_false fun hp => ?_
    exact hp.not_gt ((neg_iff_neg_of_mul_pos hs).1 (hw d hmem))
  obtain ⟨s, ⟨hs1, hs2⟩, hs3, rfl⟩ := (((hγ.eventually (hgerm a)).and hside).and hγr).exists
  change C.colour (γ s) = _
  rw [hs1, Family.sheetFlip, Quandle.flipProduct_eq_one hs2]
  rfl

open Classical in
/-- The colours of the points for given colours of the sheets. -/
def pointColour (hK : K.HasGenericProjection) (c : Sheets K → X) (a : M) : X :=
  if hu : a ∈ K.underPoints then c (exists_sheet_below hK hu).choose else c (sheet K a hu)

section Points

variable (hK : K.HasGenericProjection) {c : Sheets K → X}
include hK

omit [Quandle X] in
/-- A point that is not below another sheet has the colour of its own sheet. -/
theorem pointColour_sheet {a : M} (hu : a ∈ K.underPointsᶜ) :
    pointColour hK c a = c (sheet K a hu) := dif_neg hu

omit [Quandle X] in
/-- A point below other sheets has the colour of a piece into which some curve leads that leaves the
point on the negative side of all sheets above it. -/
theorem exists_pointColour {a : M} (hu : a ∈ K.underPoints) : ∃ r w, LeadsInto K a w r ∧
    (∀ b ∈ K.overPoints a, ⟪K.normal b, w⟫ < 0) ∧ pointColour hK c a = c r := by
  obtain ⟨w, hw, hneg⟩ := (exists_sheet_below hK hu).choose_spec
  exact ⟨_, w, hw, hneg, dif_pos hu⟩

omit [Quandle X] in
/-- Curves lead to points near their origin, on the sides of the sheets above to which they
leave. -/
theorem LeadsInto.exists_point {a : M} {w : E3} {r : Sheets K} (hr : LeadsInto K a w r)
    (hw : ∀ b ∈ K.overPoints a, ⟪K.normal b, w⟫ ≠ 0) {N : Set M} (hN : N ∈ 𝓝 a) :
    ∃ p ∈ N, (∀ d ∈ (constant K).sheetsAbove 0 ((constant K).toFun 0 a),
      0 < ⟪K.normal d, w⟫ * (constant K).sideAt 0 d (K.shadow p)) ∧
        pointColour hK c p = c r := by
  obtain ⟨γ, hγ0, hγc, hγd, hγr⟩ := hr
  have hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have h := hγc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hγ0] at h
  have hside : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ d ∈ {d | d ∈ (constant K).sheetsAbove 0 ((constant K).toFun 0 a)},
        0 < ⟪K.normal d, w⟫ * (constant K).sideAt 0 d (K.shadow (γ s)) := by
    refine (List.finite_toSet _).eventually_all.2 fun d hd => ?_
    have hmem : d ∈ K.overPoints a := (mem_overPoints_iff K
      (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd (isRegularAt hK)).2 hd
    exact eventually_sideAt_curve (isImmersedAt_of_mem hK hmem).2 hmem.1 hγ0 hγd (hw d hmem)
  obtain ⟨s, ⟨hs1, hs2⟩, hs3, hs4⟩ := (((hγ.eventually hN).and hside).and hγr).exists
  exact ⟨γ s, hs1, hs2, by rw [pointColour_sheet hK hs3, hs4]⟩

/-- A point is below another sheet exactly when the constant family has a sheet above it. -/
theorem mem_underPoints {a : M} : a ∈ K.underPoints ↔
    (constant K).sheetsAbove 0 ((constant K).toFun 0 a) ≠ [] :=
  mem_underPoints_iff K (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd (isRegularAt hK)

/-- The colours of the points obey the rules of the diagram. -/
theorem obeysRules_pointColour (hc : ObeysDoubleRule K c) :
    (constant K).ObeysRules 0 (pointColour hK c) := by
  have h := isRegularAt hK
  refine obeysRules_of_double h (fun S hS hnil p hp q hq => ?_) (fun a hne N hN => ?_)
    fun a b hl hexact N hN => ?_
  · have hsub : S ⊆ K.underPointsᶜ := fun d hd hu => (mem_underPoints hK).1 hu (hnil d hd)
    rw [pointColour_sheet hK (hsub hp), pointColour_sheet hK (hsub hq),
      sheet_eq_sheet hS hsub hp hq]
  · obtain ⟨r, w, hr, hw, hrc⟩ := exists_pointColour hK (c := c) ((mem_underPoints hK).2 hne)
    obtain ⟨p, hp, hside, hpc⟩ := hr.exists_point hK (c := c) (fun b hb => (hw b hb).ne) hN
    refine ⟨p, hp, fun d hd => ?_, hpc.trans hrc.symm⟩
    exact (neg_iff_neg_of_mul_pos (hside d hd)).1 (hw d ((mem_overPoints_iff K
      (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd h).2 hd))
  · have hab : K.overPoints a = {b} := (overPoints_eq_singleton_iff K
      (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd h).2 hl
    have hb : b ∈ K.overPoints a := hab ▸ mem_singleton b
    have hbu : b ∈ K.underPointsᶜ := fun hu =>
      (mem_underPoints hK).1 hu (h.sheetsAbove_of_eq_append (l₁ := []) hl)
    obtain ⟨r, w, hr, hw, hrc⟩ := exists_pointColour hK (c := c) ⟨b, hb⟩
    obtain ⟨v, hv⟩ := exists_positive hK hab
    have hv' : 0 < ⟪K.normal b, K.shadowDeriv a v⟫ := hv ▸ one_pos
    have hne : ∀ d ∈ K.overPoints a, ⟪K.normal d, K.shadowDeriv a v⟫ ≠ 0 := fun d hd => by
      rw [hab] at hd
      exact hd ▸ hv'.ne'
    obtain ⟨r', hr'⟩ := exists_leadsInto hK (isImmersedAt_of_mem hK hb).1 hne
    obtain ⟨p, hp, hside, hpc⟩ := hr'.exists_point hK (c := c) hne hN
    refine ⟨p, hp, (pos_iff_pos_of_mul_pos (hside b (by simp [hl]))).1 hv', ?_⟩
    rw [hpc, hrc, pointColour_sheet hK hbu]
    refine hc a b hbu (fun d => ⟨hexact d, ?_⟩) hb.2 r r' w _ hr (hw b hb) hr' hv'
    rintro (rfl | rfl)
    exacts [rfl, hb.1]

/-- **The rule where exactly two sheets meet** characterises the colours of the sheets in the
colourings of a generic diagram: it implies the rule at the triple points. -/
theorem isSheetColouring_iff : IsSheetColouring K c ↔ ObeysDoubleRule K c := by
  constructor
  · intro hc
    obtain ⟨C, hC⟩ := (bijective_sheetColour hK).2 ⟨c, hc⟩
    obtain rfl : sheetColour C = c := congrArg Subtype.val hC
    exact obeysDoubleRule_sheetColour hK C
  · intro hc
    let C : K.Colouring X := Colouring.ofGerm K (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞)
      contDiff_snd (isRegularAt hK) (pointColour hK c)
      ((obeysRules_pointColour hK hc).isGermColouring (isRegularAt hK)
        (K.finite_branch (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd hK))
    have hC : sheetColour C = c := by
      funext r
      obtain ⟨⟨p, hp⟩, rfl⟩ := ConnectedComponents.surjective_coe r
      exact pointColour_sheet hK hp
    exact hC ▸ isSheetColouring_sheetColour hK C

end Points

/-! ### Triple points -/

variable (K) in
/-- At the point `a` the sheet `r` bounds the part of `ℝ³` from which the normals of all other
sheets through the projection of `a` point away. -/
def BoundsSource (a : M) (r : Sheets K) : Prop :=
  ∃ w, LeadsInto K a w r ∧ ∀ d ≠ a, K.shadow d = K.shadow a → ⟪K.normal d, w⟫ < 0

/-- At each of three points over a triple point a sheet bounds the octant from which the normals
point away. -/
theorem exists_boundsSource_of_triple (hK : K.HasGenericProjection) {a b c : M} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) (hb : K.shadow b = K.shadow a) (hc : K.shadow c = K.shadow a)
    (hall : ∀ d, K.shadow d = K.shadow a → d = a ∨ d = b ∨ d = c) :
    ∃ r, BoundsSource K a r := by
  have ha : (constant K).IsImmersedAt 0 a := by
    by_contra ha
    exact hab ((isRegularAt hK).branch_alone a b ha hb).symm
  have hdet := (det₃_ne_zero_iff_linearIndependent _ _ _).2
    ((hK (K.shadow a)).triple a b c hab hbc hac rfl hb hc)
  obtain ⟨v, h1, h2⟩ := exists_inner_shadowDeriv_eq K
    (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) (s := 0) contDiff_snd ha (m₁ := K.normal b)
    (m₂ := K.normal c) ((normal_constant a).symm ▸ hdet) (-1) (-1)
  have hv : ∀ d ≠ a, K.shadow d = K.shadow a → ⟪K.normal d, K.shadowDeriv a v⟫ < 0 := by
    intro d hda hd
    rcases (hall d hd).resolve_left hda with rfl | rfl
    exacts [h1.trans_lt (by norm_num), h2.trans_lt (by norm_num)]
  obtain ⟨r, hr⟩ := exists_leadsInto hK ha (v := v) fun d hd =>
    (hv d (fun h => (h ▸ hd.2).false) hd.1).ne
  exact ⟨r, _, hr, hv⟩

/-- At each of the three points over a generic triple point a sheet bounds the octant from which all
three normals point away. -/
theorem exists_boundsSource (hK : K.HasGenericProjection) (τ : K.TriplePoint) :
    (∃ r, BoundsSource K τ.bottom r) ∧ (∃ r, BoundsSource K τ.middle r) ∧
      ∃ r, BoundsSource K τ.top r := by
  have hbm : τ.bottom ≠ τ.middle := fun h => (h ▸ τ.middle_mem.2).false
  have hmt : τ.middle ≠ τ.top := fun h => (h ▸ τ.top_mem.2).false
  have hbt : τ.bottom ≠ τ.top := fun h => (τ.middle_mem.2.trans (h ▸ τ.top_mem.2)).false
  have hm := τ.middle_mem.1
  have ht := τ.top_mem.1
  refine ⟨exists_boundsSource_of_triple hK hbm hmt hbt hm (ht.trans hm) τ.eq_or,
    exists_boundsSource_of_triple hK hbm.symm hbt hmt hm.symm ht fun d hd => ?_,
    exists_boundsSource_of_triple hK hbt.symm hbm hmt.symm (ht.trans hm).symm ht.symm
      fun d hd => ?_⟩
  · have := τ.eq_or d (hd.trans hm)
    tauto
  · have := τ.eq_or d (hd.trans (ht.trans hm))
    tauto

/-- **The weight of a triple point** is `θ` at the colours of the bottom, middle and top sheets that
bound the octant from which all three normals point away, raised to the sign of the triple point. -/
theorem weight_eq (hK : K.HasGenericProjection) {G : Type*} [CommGroup G] (θ : X → X → X → G)
    (C : K.Colouring X) (τ : K.TriplePoint) {r₁ r₂ r₃ : Sheets K}
    (h₁ : BoundsSource K τ.bottom r₁) (h₂ : BoundsSource K τ.middle r₂)
    (h₃ : BoundsSource K τ.top r₃) :
    C.weight θ τ = θ (sheetColour C r₁) (sheetColour C r₂) (sheetColour C r₃) ^ τ.sign := by
  have key : ∀ {a : M} {r : Sheets K}, BoundsSource K a r → sheetColour C r = C.colour a := by
    rintro a r ⟨w, hr, hw⟩
    exact sheetColour_of_negative hK C hr fun b hb => hw b (fun h => (h ▸ hb.2).false) hb.1
  rw [key h₁, key h₂, key h₃]
  rfl

end Checks.SurfaceKnotRegions
