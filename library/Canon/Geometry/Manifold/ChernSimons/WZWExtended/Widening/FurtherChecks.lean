import Canon.Geometry.Manifold.ChernSimons.WZWExtended
import Mathlib.Topology.Instances.AddCircle.Defs

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

namespace WZWFurtherChecks

/-- The left end `-1/2` or `0` of a chart window `(w, w + 1)` of the circle `ℝ/ℤ`. -/
def window (b : Bool) : ℝ := if b then -1 / 2 else 0

/-- The chart of the circle `ℝ/ℤ` on the window `(w, w + 1)`: the inverse of `t ↦ t mod 1`. -/
def circleCoord (b : Bool) : OpenPartialHomeomorph UnitAddCircle ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (window b)).symm

open Classical in
/-- The window used at a point of the circle: `(-1/2, 1/2)` at `0`, else `(0, 1)`. -/
def pick (t : UnitAddCircle) : Bool := if t = 0 then true else false

theorem window_true_ne : (((window true : ℝ)) : UnitAddCircle) ≠ 0 := by
  intro h
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := -1 / 2)
    (x := -1 / 2) (y := 0) (by norm_num) (by norm_num)).1 (by simpa [window] using h)
  norm_num at this

theorem ne_window_pick (t : UnitAddCircle) : t ≠ ((window (pick t) : ℝ) : UnitAddCircle) := by
  classical
  by_cases h : t = 0
  · have hp : pick t = true := by simp [pick, h]
    rw [hp, h]; exact window_true_ne.symm
  · have hp : pick t = false := by simp [pick, h]
    rw [hp, window, if_neg Bool.false_ne_true]
    simpa using h

/-- The circle `ℝ/ℤ` charted on `ℝ` by the two windows (made an instance locally below). -/
@[instance_reducible] def circleChartedSpace : ChartedSpace ℝ UnitAddCircle where
  atlas := range circleCoord
  chartAt t := circleCoord (pick t)
  mem_chart_source t := ne_window_pick t
  chart_mem_atlas _ := ⟨_, rfl⟩

attribute [local instance] circleChartedSpace

theorem chartAt_circle (t : UnitAddCircle) : chartAt ℝ t = circleCoord (pick t) := rfl

/-- Near a point `z` off the window's end, the window chart read through `ℝ → ℝ/ℤ` is a
translation by an integer. -/
theorem circleCoord_coe_eventuallyEq (b : Bool) {z : ℝ}
    (hz : (z : UnitAddCircle) ≠ ((window b : ℝ) : UnitAddCircle)) :
    (fun y : ℝ ↦ circleCoord b (y : UnitAddCircle)) =ᶠ[𝓝 z]
      fun y ↦ y - (toIcoDiv one_pos (window b) z : ℝ) := by
  have e := eventuallyEq_toIcoDiv_nhds one_pos (window b)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr hz)
  filter_upwards [e] with y hy
  change toIcoMod one_pos (window b) y = _
  rw [← self_sub_toIcoDiv_zsmul, hy, zsmul_one]

/-- The circle `ℝ/ℤ` is a smooth 1-manifold: its changes of chart are locally translations. -/
theorem circleIsManifold : IsManifold 𝓘(ℝ, ℝ) ∞ UnitAddCircle :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨c, rfl⟩ := he
    obtain ⟨d, rfl⟩ := he'
    intro x hx
    have hx' : x ∈ ((circleCoord c).symm ≫ₕ circleCoord d).source := by simpa using hx.1
    obtain ⟨-, hxs⟩ := hx'
    have hv : (circleCoord d ∘ (circleCoord c).symm) =ᶠ[𝓝 x] _ :=
      circleCoord_coe_eventuallyEq d (z := x) hxs
    have h : ContDiffAt ℝ ∞ (circleCoord d ∘ (circleCoord c).symm) x :=
      (contDiff_id.sub contDiff_const).contDiffAt.congr_of_eventuallyEq hv
    simpa using h.contDiffWithinAt

attribute [local instance] circleIsManifold

/-- The quotient map `ℝ → ℝ/ℤ` is smooth for the window charts. -/
theorem contMDiff_coe : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ((↑) : ℝ → UnitAddCircle) := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨(AddCircle.continuous_mk' (1 : ℝ)).continuousAt, ?_⟩
  have hv := circleCoord_coe_eventuallyEq (pick (z : UnitAddCircle))
    (ne_window_pick (z : UnitAddCircle))
  have hd : ContDiffAt ℝ ∞
      (fun y : ℝ ↦ circleCoord (pick (z : UnitAddCircle)) (y : UnitAddCircle)) z :=
    (contDiff_id.sub contDiff_const).contDiffAt.congr_of_eventuallyEq hv
  simpa [Function.comp_def, chartAt_circle, chartAt_self_eq] using hd.contDiffWithinAt

/-- On the source of a window chart, `ℝ → ℝ/ℤ` undoes the chart. -/
theorem coe_circleCoord {b : Bool} {t : UnitAddCircle} (ht : t ∈ (circleCoord b).source) :
    ((circleCoord b t : ℝ) : UnitAddCircle) = t :=
  (circleCoord b).left_inv ht

end WZWFurtherChecks

section ConstLoops

variable (G : Type*) [Group G]

/-- The constant loops `g ∈ G ⊆ LG`, as a subgroup of `ℝ → G`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §4.2.2, prose.
Catalogue: qt-con-free-loop-group. -/
def constLoops : Subgroup (ℝ → G) := (Pi.constMonoidHom ℝ G).range

theorem mem_constLoops_iff (γ : ℝ → G) : γ ∈ constLoops G ↔ ∃ g : G, γ = fun _ ↦ g := by
  simp only [constLoops, MonoidHom.mem_range, eq_comm]
  rfl

theorem const_mem_constLoops (g : G) : (fun _ : ℝ ↦ g) ∈ constLoops G :=
  (mem_constLoops_iff G _).2 ⟨g, rfl⟩

end ConstLoops

section Loops

open WZWFurtherChecks

attribute [local instance] WZWFurtherChecks.circleChartedSpace WZWFurtherChecks.circleIsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The smooth loops `LG` are the smooth maps `S¹ = ℝ/ℤ → G` read through `ℝ → ℝ/ℤ`: composing
with the quotient map is a bijection from the `C^∞` maps `AddCircle 1 → G` (for the window charts
of `ℝ/ℤ`) onto the carrier of `loopGroup`; the inverse descends a `1`-periodic loop to `ℝ/ℤ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §4.2.2, prose.
Catalogue: qt-con-free-loop-group. -/
def circleMapsEquivLoopGroup :
    {f : UnitAddCircle → G // ContMDiff 𝓘(ℝ, ℝ) I ∞ f} ≃ loopGroup I G where
  toFun f := ⟨f.1 ∘ (↑), f.2.comp contMDiff_coe, fun x ↦ by
    simp only [Function.comp_apply, AddCircle.coe_add_period]⟩
  invFun γ := ⟨γ.2.2.lift, by
    intro t
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective t
    have hs : ((z : ℝ) : UnitAddCircle) ∈ (chartAt ℝ ((z : ℝ) : UnitAddCircle)).source :=
      mem_chart_source ℝ _
    have he : γ.2.2.lift =ᶠ[𝓝 ((z : ℝ) : UnitAddCircle)]
        (γ.1 ∘ chartAt ℝ ((z : ℝ) : UnitAddCircle)) := by
      filter_upwards [(chartAt ℝ ((z : ℝ) : UnitAddCircle)).open_source.mem_nhds hs]
        with s hs'
      conv_lhs => rw [← coe_circleCoord hs']
      exact Function.Periodic.lift_coe _ _
    have hc : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (γ.1 ∘ chartAt ℝ ((z : ℝ) : UnitAddCircle))
        ((z : ℝ) : UnitAddCircle) :=
      (γ.2.1 _).comp _ (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℝ)))
    exact hc.congr_of_eventuallyEq he⟩
  left_inv f := by
    ext t
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective t
    rfl
  right_inv γ := by
    ext x
    rfl

/-- `circleMapsEquivLoopGroup` is composition with `ℝ → ℝ/ℤ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §4.2.2, prose.
Catalogue: qt-con-free-loop-group. -/
theorem circleMapsEquivLoopGroup_apply (f : {f : UnitAddCircle → G // ContMDiff 𝓘(ℝ, ℝ) I ∞ f})
    (x : ℝ) : (circleMapsEquivLoopGroup I G f : ℝ → G) x = f.1 (x : UnitAddCircle) := rfl

/-- The carrier of `loopGroup` is in bijection, by composing with `ℝ → AddCircle 1`, with the
`ContMDiff` maps `AddCircle 1 → G` (window charts on `ℝ/ℤ`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §4.2.2, prose.
Catalogue: qt-con-free-loop-group. -/
theorem bijective_comp_coe_loopGroup :
    Function.Bijective fun f : {f : UnitAddCircle → G // ContMDiff 𝓘(ℝ, ℝ) I ∞ f} ↦
      (⟨f.1 ∘ (↑), (circleMapsEquivLoopGroup I G f).2⟩ : loopGroup I G) :=
  (circleMapsEquivLoopGroup I G).bijective

theorem constLoops_le_loopGroup : constLoops G ≤ loopGroup I G := by
  intro γ hγ
  obtain ⟨g, rfl⟩ := (mem_constLoops_iff G γ).1 hγ
  exact ⟨contMDiff_const, fun _ ↦ rfl⟩

theorem constLoop_mem_loopGroup (g : G) : (fun _ : ℝ ↦ g) ∈ loopGroup I G :=
  constLoops_le_loopGroup I G (const_mem_constLoops G g)

variable {I G}

/-- A loop `γ ∈ LG` factors uniquely as the constant loop `γ(0)` times a based loop:
`γ = γ(0) · β` with `β = γ(0)⁻¹ γ ∈ ΩG` (constant on the left).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §4.2.2, prose.
Catalogue: qt-con-free-loop-group. -/
theorem existsUnique_const_mul_based {γ : ℝ → G} (hγ : γ ∈ loopGroup I G) :
    ∃! p : G × (ℝ → G), p.2 ∈ basedLoopGroup I G ∧ γ = (fun _ ↦ p.1) * p.2 := by
  refine ⟨(γ 0, (fun _ ↦ (γ 0)⁻¹) * γ), ⟨⟨(loopGroup I G).mul_mem
    (constLoop_mem_loopGroup I G (γ 0)⁻¹) hγ, by simp⟩, by ext; simp⟩, ?_⟩
  rintro ⟨g, β⟩ ⟨hβ, rfl⟩
  have h0 : β 0 = 1 := hβ.2
  refine Prod.ext ?_ ?_
  · simp [h0]
  · ext x
    simp [h0]

/-- A loop `γ ∈ LG` factors uniquely as a based loop times the constant loop `γ(0)`:
`γ = β · γ(0)` with `β = γ · γ(0)⁻¹ ∈ ΩG` (constant on the right).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §4.2.2, prose.
Catalogue: qt-con-free-loop-group. -/
theorem existsUnique_based_mul_const {γ : ℝ → G} (hγ : γ ∈ loopGroup I G) :
    ∃! p : G × (ℝ → G), p.2 ∈ basedLoopGroup I G ∧ γ = p.2 * fun _ ↦ p.1 := by
  refine ⟨(γ 0, γ * (fun _ ↦ (γ 0)⁻¹)), ⟨⟨(loopGroup I G).mul_mem hγ
    (constLoop_mem_loopGroup I G (γ 0)⁻¹), by simp⟩, by ext; simp⟩, ?_⟩
  rintro ⟨g, β⟩ ⟨hβ, rfl⟩
  have h0 : β 0 = 1 := hβ.2
  refine Prod.ext ?_ ?_
  · simp [h0]
  · ext x
    simp [h0]

variable (I G)

/-- `LG / G ≅ ΩG`: the map `γ ↦ γ · γ(0)⁻¹` induces a bijection from the quotient of `LG` by the
constant loops acting on the RIGHT (the left cosets `γ G`, Mathlib's `⧸`) onto `basedLoopGroup`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §4.2.2, prose.
Catalogue: qt-con-free-loop-group. -/
def loopQuotientEquivBased :
    loopGroup I G ⧸ (constLoops G).subgroupOf (loopGroup I G) ≃ basedLoopGroup I G where
  toFun := Quotient.lift
    (fun γ : loopGroup I G ↦ (⟨γ.1 * fun _ ↦ (γ.1 0)⁻¹, (loopGroup I G).mul_mem γ.2
      (constLoop_mem_loopGroup I G (γ.1 0)⁻¹), by simp⟩ : basedLoopGroup I G))
    (by
      rintro γ δ h
      obtain ⟨g, hg⟩ := (mem_constLoops_iff G _).1
        (Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 h))
      have hδ : δ.1 = γ.1 * fun _ ↦ g := by
        rw [← hg]; simp
      ext x
      simp [hδ, mul_assoc])
  invFun β := (⟨β.1, β.2.1⟩ : loopGroup I G)
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H γ =>
      apply QuotientGroup.eq.2
      rw [Subgroup.mem_subgroupOf, mem_constLoops_iff]
      exact ⟨γ.1 0, by ext x; simp⟩
  right_inv β := by
    ext x
    simp [β.2.2]

/-- `loopQuotientEquivBased` sends the class of `γ` to `γ · γ(0)⁻¹`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §4.2.2, prose.
Catalogue: qt-con-free-loop-group. -/
theorem loopQuotientEquivBased_mk (γ : loopGroup I G) (x : ℝ) :
    (loopQuotientEquivBased I G (γ : loopGroup I G ⧸ _) : ℝ → G) x = γ.1 x * (γ.1 0)⁻¹ := rfl

/-- `G \ LG ≅ ΩG`: the map `γ ↦ γ(0)⁻¹ · γ` induces a bijection from the quotient of `LG` by the
constant loops acting on the LEFT (the right cosets `G γ`) onto `basedLoopGroup`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §4.2.2, prose.
Catalogue: qt-con-free-loop-group. -/
def loopRightQuotientEquivBased :
    Quotient (QuotientGroup.rightRel ((constLoops G).subgroupOf (loopGroup I G))) ≃
      basedLoopGroup I G where
  toFun := Quotient.lift
    (fun γ : loopGroup I G ↦ (⟨(fun _ ↦ (γ.1 0)⁻¹) * γ.1, (loopGroup I G).mul_mem
      (constLoop_mem_loopGroup I G (γ.1 0)⁻¹) γ.2, by simp⟩ : basedLoopGroup I G))
    (by
      rintro γ δ h
      obtain ⟨g, hg⟩ := (mem_constLoops_iff G _).1
        (Subgroup.mem_subgroupOf.1 (QuotientGroup.rightRel_apply.1 h))
      have hδ : δ.1 = (fun _ ↦ g) * γ.1 := by
        rw [← hg]; simp
      ext x
      simp [hδ, mul_assoc])
  invFun β := Quotient.mk _ (⟨β.1, β.2.1⟩ : loopGroup I G)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h γ =>
      refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
      rw [Subgroup.mem_subgroupOf, mem_constLoops_iff]
      exact ⟨γ.1 0, by ext x; simp⟩
  right_inv β := by
    ext x
    simp [β.2.2]

end Loops

end LieGroup
