/-
The half discs at a node with a band.
-/
import Canon.Lemmas.BareCurves.Neck.FlatParts
import Canon.Lemmas.BareCurves.Node.Gluing

/-!
# The half discs at a node with a band

## Main definitions

* `BareCurves.Band.parts B O`: the points of both half discs with parameters in `O`.
* `BareCurves.Band.coord B`: the parameter.
* `BareCurves.Band.glue B h h'`: functions of the parameter.

## Main results

* `BareCurves.Band.Turns.isFlatPart`: there the rotation along the limit curve is constant in flat
  coordinates.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)}

namespace Band

variable (B : Band J' i t₀ u)

/-- The points of both half discs with parameters in `O`. -/
def parts (O : Set ℂ) : Set u.carrier :=
  B.left '' (halfDisc B.radius ∩ O) ∪ B.right '' (halfDisc B.radius ∩ O)

/-- The parameter of the points of the half discs. -/
def coord (p : u.carrier) : ℂ :=
  B.chart 0 (u.toFun p) 0 + B.chart 0 (u.toFun p) 1

variable {O : Set ℂ} {a : ℂ}

theorem isOpen_parts (hO : IsOpen O) : IsOpen (B.parts O) :=
  (B.isEdgeDisc_left.isOpen_image hO).union (B.isEdgeDisc_right.isOpen_image hO)

/-- Both half discs of radius `s`. -/
theorem parts_ball {s : ℝ} (hs : s ≤ B.radius) :
    B.parts (ball 0 s) = B.left '' halfDisc s ∪ B.right '' halfDisc s := by
  have h1 : halfDisc B.radius ∩ ball 0 s = halfDisc s := by
    ext a
    exact ⟨fun h => ⟨h.1.1, mem_ball_zero_iff.1 h.2⟩,
      fun h => ⟨⟨h.1, h.2.trans_le hs⟩, mem_ball_zero_iff.2 h.2⟩⟩
  rw [parts, h1]

theorem parts_mono {O' : Set ℂ} (h : O ⊆ O') : B.parts O ⊆ B.parts O' :=
  union_subset_union (image_mono (inter_subset_inter_right _ h))
    (image_mono (inter_subset_inter_right _ h))

theorem left_mem_parts (ha : a ∈ halfDisc B.radius) : B.left a ∈ B.parts O ↔ a ∈ O := by
  refine ⟨?_, fun h => .inl ⟨a, ⟨ha, h⟩, rfl⟩⟩
  rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
  · exact B.isEdgeDisc_left.injOn hb.1 ha h ▸ hb.2
  · exact absurd ⟨b, hb.1, h⟩ (disjoint_left.1 B.disjoint ⟨a, ha, rfl⟩)

theorem right_mem_parts (ha : a ∈ halfDisc B.radius) : B.right a ∈ B.parts O ↔ a ∈ O := by
  refine ⟨?_, fun h => .inr ⟨a, ⟨ha, h⟩, rfl⟩⟩
  rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
  · exact absurd ⟨b, hb.1, h⟩ (disjoint_right.1 B.disjoint ⟨a, ha, rfl⟩)
  · exact B.isEdgeDisc_right.injOn hb.1 ha h ▸ hb.2

/-- Closed half discs are closed. -/
theorem isClosed_parts {s : ℝ} (hs : s < B.radius) : IsClosed (B.parts (closedBall 0 s)) := by
  have := u.borderedRiemannSurface.toT2Space
  have h1 : halfDisc B.radius ∩ closedBall 0 s = {a : ℂ | 0 ≤ a.im} ∩ closedBall 0 s := by
    ext a
    simp only [halfDisc, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_lt hs⟩, h.2⟩⟩
  have h2 : IsCompact (halfDisc B.radius ∩ closedBall 0 s) := by
    rw [h1]
    exact (isCompact_closedBall 0 s).inter_left (isClosed_le continuous_const Complex.continuous_im)
  exact ((h2.image_of_continuousOn (B.isEdgeDisc_left.contMDiffOn.continuousOn.mono
    inter_subset_left)).isClosed).union (h2.image_of_continuousOn
      (B.isEdgeDisc_right.contMDiffOn.continuousOn.mono inter_subset_left)).isClosed

/-- The points off the half discs. -/
theorem notMem_parts_iff {s : ℝ} (hs : s ≤ B.radius) {p : u.carrier} :
    p ∉ B.parts (ball 0 s) ↔ ∀ a ∈ halfDisc s, p ≠ B.left a ∧ p ≠ B.right a := by
  refine ⟨fun h a ha => ⟨?_, ?_⟩, fun h => ?_⟩
  · rintro rfl
    exact h ((B.left_mem_parts ⟨ha.1, ha.2.trans_le hs⟩).2 (mem_ball_zero_iff.2 ha.2))
  · rintro rfl
    exact h ((B.right_mem_parts ⟨ha.1, ha.2.trans_le hs⟩).2 (mem_ball_zero_iff.2 ha.2))
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    exacts [(h a ⟨ha.1.1, mem_ball_zero_iff.1 ha.2⟩).1 rfl,
      (h a ⟨ha.1.1, mem_ball_zero_iff.1 ha.2⟩).2 rfl]

/-- Every component has points off the half discs. -/
theorem connectedComponent_inter_nonempty {s : ℝ} (hs : s < B.radius) (hs0 : 0 ≤ s)
    (p : u.carrier) : (connectedComponent p ∩ (B.parts (closedBall 0 s))ᶜ).Nonempty := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have h1 : IsClopen (connectedComponent p) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨c, hsc, hc⟩ := exists_between hs
  have hc' : (c : ℂ) ∈ halfDisc B.radius := by
    refine ⟨by simp, ?_⟩
    rwa [Complex.norm_real, Real.norm_of_nonneg (hs0.trans hsc.le)]
  have hcs : (c : ℂ) ∉ closedBall 0 s := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hs0.trans hsc.le)]
    exact hsc.not_ge
  by_contra h
  rcases not_not.1 fun h2 => h ⟨p, mem_connectedComponent, h2⟩ with ⟨a, ha, hap⟩ | ⟨a, ha, hap⟩
  · refine h ⟨B.left c, (B.isEdgeDisc_left.mem_iff h1 ha.1 hc').1 ?_, fun h2 => hcs
      ((B.left_mem_parts hc').1 h2)⟩
    exact hap ▸ mem_connectedComponent
  · refine h ⟨B.right c, (B.isEdgeDisc_right.mem_iff h1 ha.1 hc').1 ?_, fun h2 => hcs
      ((B.right_mem_parts hc').1 h2)⟩
    exact hap ▸ mem_connectedComponent

theorem chart_left (ha : a ∈ halfDisc B.radius) : (0, u.toFun (B.left a)) ∈ B.region ∧
    B.chart 0 (u.toFun (B.left a)) = ![a, 0, 0] := by
  have h := B.path_left 0 (mem_ball_self (pow_pos B.radius_pos 2)) a ha (by
    rw [abs_zero]
    exact mul_nonneg B.radius_pos.le (norm_nonneg a))
  rwa [B.path_zero, Complex.ofReal_zero, neg_zero, zero_div] at h

theorem chart_right (ha : a ∈ halfDisc B.radius) : (0, u.toFun (B.right a)) ∈ B.region ∧
    B.chart 0 (u.toFun (B.right a)) = ![0, a, 0] := by
  have h := B.path_right 0 (mem_ball_self (pow_pos B.radius_pos 2)) a ha (by
    rw [abs_zero]
    exact mul_nonneg B.radius_pos.le (norm_nonneg a))
  rwa [B.path_zero, Complex.ofReal_zero, neg_zero, zero_div] at h

theorem coord_left (ha : a ∈ halfDisc B.radius) : B.coord (B.left a) = a := by
  simp [coord, (B.chart_left ha).2]

theorem coord_right (ha : a ∈ halfDisc B.radius) : B.coord (B.right a) = a := by
  simp [coord, (B.chart_right ha).2]

open Classical in
/-- The function `h` of the parameter on the first half disc, and `h'` on the second. -/
def glue {Y : Type*} (h h' : ℂ → Y) (p : u.carrier) : Y :=
  if p ∈ B.left '' halfDisc B.radius then h (B.coord p) else h' (B.coord p)

section Glue

variable {Y : Type*} (h h' : ℂ → Y)

theorem glue_left (ha : a ∈ halfDisc B.radius) : B.glue h h' (B.left a) = h a := by
  rw [glue, if_pos ⟨a, ha, rfl⟩, B.coord_left ha]

theorem glue_right (ha : a ∈ halfDisc B.radius) : B.glue h h' (B.right a) = h' a := by
  rw [glue, if_neg (disjoint_right.1 B.disjoint ⟨a, ha, rfl⟩), B.coord_right ha]

end Glue

/-- On both half discs the normal part of `z` has the coordinates `c • (-1, 1, 0) + z 2 • (0, 0, 1)`
with this `c`. -/
def normalForm : u.carrier → (Fin 3 → ℂ) →L[ℂ] ℂ :=
  B.glue (fun _ => .proj 1) fun _ => -.proj 0

theorem normalForm_left (ha : a ∈ halfDisc B.radius) : B.normalForm (B.left a) = .proj 1 :=
  B.glue_left _ _ ha

theorem normalForm_right (ha : a ∈ halfDisc B.radius) : B.normalForm (B.right a) = -.proj 0 :=
  B.glue_right _ _ ha

/-- The coefficient of the pole: `1 / a` on the first half disc and `-1 / b` on the second. -/
def poleFactor : u.carrier → ℂ :=
  B.glue (fun a => a⁻¹) fun b => -b⁻¹

theorem poleFactor_smul (ξ : Fin 3 → ℂ) :
    (fun p => B.poleFactor p • ξ) = B.glue (fun a => a⁻¹ • ξ) fun b => -b⁻¹ • ξ := by
  funext p
  unfold poleFactor glue
  split_ifs <;> rfl

variable {B}

theorem chart_mem {p : u.carrier} (hp : p ∈ B.parts O) :
    (0, u.toFun p) ∈ B.region ∧ B.coord p ∈ halfDisc B.radius ∩ O := by
  rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact ⟨(B.chart_left ha.1).1, by rwa [B.coord_left ha.1]⟩
  · exact ⟨(B.chart_right ha.1).1, by rwa [B.coord_right ha.1]⟩

theorem mem_parts_of_coord_mem {O' : Set ℂ} {p : u.carrier} (hp : p ∈ B.parts O')
    (h : B.coord p ∈ O) : p ∈ B.parts O := by
  rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact (B.left_mem_parts ha.1).2 (by rwa [B.coord_left ha.1] at h)
  · exact (B.right_mem_parts ha.1).2 (by rwa [B.coord_right ha.1] at h)

/-- Near a point of the half discs the glued function is a function of the parameter. -/
theorem exists_eventually_glue {Y : Type*} (h h' : ℂ → Y) {p : u.carrier} (hp : p ∈ B.parts O) :
    ∃ H ∈ ({h, h'} : Set (ℂ → Y)), ∀ᶠ q in 𝓝 p, B.glue h h' q = H (B.coord q) := by
  rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · refine ⟨h, .inl rfl, ?_⟩
    filter_upwards [(B.isEdgeDisc_left.isOpen_image isOpen_univ).mem_nhds ⟨a, ⟨ha.1, trivial⟩, rfl⟩]
    rintro _ ⟨b, hb, rfl⟩
    rw [B.glue_left _ _ hb.1, B.coord_left hb.1]
  · refine ⟨h', .inr rfl, ?_⟩
    filter_upwards [(B.isEdgeDisc_right.isOpen_image isOpen_univ).mem_nhds
      ⟨a, ⟨ha.1, trivial⟩, rfl⟩]
    rintro _ ⟨b, hb, rfl⟩
    rw [B.glue_right _ _ hb.1, B.coord_right hb.1]

/-- Glued functions are smooth. -/
theorem contMDiffAt_glue (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {h h' : ℂ → Y} {p : u.carrier} (hp : p ∈ B.parts O)
    (hh : ContDiffWithinAt ℝ ∞ h (halfDisc B.radius) (B.coord p))
    (hh' : ContDiffWithinAt ℝ ∞ h' (halfDisc B.radius) (B.coord p)) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Y) ∞ (B.glue h h') p := by
  have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ B.coord p := by
    let l : (Fin 3 → ℂ) →L[ℂ] ℂ := .proj 0 + .proj 1
    exact (l.restrictScalars ℝ).contMDiff.contMDiffAt.comp p
      ((B.isFlatChart.contMDiffAt (chart_mem hp).1).comp p (hu p))
  obtain ⟨H, hH, hHp⟩ := exists_eventually_glue h h' hp
  have h2 : ContDiffWithinAt ℝ ∞ H (halfDisc B.radius) (B.coord p) := by
    rcases hH with rfl | rfl
    exacts [hh, hh']
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hHp
  have h3 : B.coord ⁻¹' halfDisc B.radius ∈ 𝓝 p := by
    filter_upwards [(B.isOpen_parts isOpen_univ).mem_nhds (B.parts_mono (subset_univ O) hp)]
      with q hq using (chart_mem hq).2.1
  exact (h2.contMDiffWithinAt.comp p h1.contMDiffWithinAt (mapsTo_preimage _ _)).contMDiffAt h3

theorem contMDiffAt_poleFactor_smul (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) (ξ : Fin 3 → ℂ)
    {p : u.carrier} (hp : p ∈ B.parts O) (h0 : B.coord p ≠ 0) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun p => B.poleFactor p • ξ) p := by
  rw [poleFactor_smul]
  have h1 := (contDiffAt_inv ℝ (n := ∞) h0).contDiffWithinAt (s := halfDisc B.radius)
  exact contMDiffAt_glue hu hp (h1.smul contDiffWithinAt_const)
    (h1.neg.smul contDiffWithinAt_const)

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}

/-- Over the half discs the rotation along the limit curve is constant in flat coordinates. -/
theorem Turns.isFlatPart (T : B.Turns N W) : IsFlatPart (J' t₀) i u.toFun T.limit (B.chart 0)
    ![-1, 1, 0] B.normalForm (B.parts (ball 0 T.size)) where
  isOpen := B.isOpen_parts isOpen_ball
  exists_isFlatChart := by
    refine ⟨fun r => J' (B.time r), B.chart, B.region, 0, congrArg J' B.time_zero, rfl,
      B.isFlatChart, ?_⟩
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    exacts [(B.chart_left ha.1).1, (B.chart_right ha.1).1]
  turn_apply := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) v z
    · rw [T.limit_left a ⟨ha.1.1, mem_ball_zero_iff.1 ha.2⟩, B.normalForm_left ha.1]
      rfl
    · rw [T.limit_right a ⟨ha.1.1, mem_ball_zero_iff.1 ha.2⟩, B.normalForm_right ha.1]
      change -(z 0 • _ + z 2 • _) = -z 0 • _ - z 2 • _
      module
  eventually_eq p hp := by
    obtain ⟨H, hH, h⟩ := exists_eventually_glue (Y := (Fin 3 → ℂ) →L[ℂ] ℂ) (fun _ => .proj 1)
      (fun _ => -.proj 0) hp
    filter_upwards [h] with q hq
    refine hq.trans (Eq.trans ?_ h.self_of_nhds.symm)
    rcases hH with rfl | rfl <;> rfl
  form_apply := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · simp [B.normalForm_left ha.1]
    · simp [B.normalForm_right ha.1]
  apply_two := rfl
  im_eq_zero _ _ _ k := by fin_cases k <;> simp

/-- Glued holomorphic functions are holomorphic. -/
theorem Turns.dbar_glue_eq_zero (T : B.Turns N W) (hu : IsBorderedCurve (J' t₀) i u.toFun) {n : ℕ}
    {h h' : ℂ → Fin n → ℂ} {p : u.carrier} (hp : p ∈ B.parts (ball 0 T.size))
    (hh : DifferentiableAt ℂ h (B.coord p)) (hh' : DifferentiableAt ℂ h' (B.coord p)) :
    dbar (B.glue h h') p = 0 := by
  obtain ⟨H, hH, hHp⟩ := exists_eventually_glue h h' hp
  have h2 : DifferentiableAt ℂ H (B.coord p) := by
    rcases hH with rfl | rfl
    exacts [hh, hh']
  rw [dbar, Filter.EventuallyEq.mfderiv_eq hHp]
  have h3 : DifferentiableAt ℂ (fun z : Fin 3 → ℂ => z 0 + z 1) (B.chart 0 (u.toFun p)) := by
    fun_prop
  exact T.isFlatPart.dbar_comp_eq_zero hu hp (h2.comp (B.chart 0 (u.toFun p)) h3)

end Band

end BareCurves

end
