import Canon.Geometry.Orbifold.Geometric
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness

open Set Topology Filter
open scoped ContDiff Manifold

noncomputable section

namespace GeometricGXWidening

section OneChart

variable (H : Type*) [TopologicalSpace H] (P : StructureGroupoid H)

/-- The chart `id : H → H` with trivial local group. -/
def oneChart : OrbifoldChart P H where
  source := ⟨univ, isOpen_univ⟩
  group := ⊥
  finite_group := Finite.of_injective (fun _ => ()) fun a b _ =>
    Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)
  group_mem g hg := ⟨OpenPartialHomeomorph.refl H, P.id_mem, rfl, fun x => by
    obtain rfl := Subgroup.mem_bot.1 hg; rfl⟩
  interior_fixedPoints g hg h1 := absurd (Subgroup.mem_bot.1 hg) h1
  proj := Subtype.val
  continuous_proj := continuous_subtype_val
  isOpenMap_proj := isOpen_univ.isOpenMap_subtype_val
  proj_eq_proj_iff x y := ⟨fun h => ⟨1, Subgroup.one_mem _, Subtype.ext h⟩,
    fun ⟨g, hg, h⟩ => by obtain rfl := Subgroup.mem_bot.1 hg; exact congrArg Subtype.val h⟩

/-- The identity embedding of `oneChart` into itself. -/
def oneChartHom : (oneChart H P).Hom id (oneChart H P) where
  toFun := id
  mem := ⟨OpenPartialHomeomorph.refl H, P.id_mem, rfl, fun _ => rfl⟩
  hom := MonoidHom.id _
  map_apply _ _ := rfl
  proj_apply _ := rfl

variable [T2Space H]

/-- `H` as an orbifold with the single chart `oneChart`. -/
def oneChartOrbifold : OrbifoldAtlas P H where
  atlas := {oneChart H P}
  t2Space := inferInstance
  covers x := ⟨oneChart H P, rfl, ⟨x, trivial⟩, rfl⟩
  compatible c hc d hd x _ := by
    obtain rfl : c = oneChart H P := hc
    obtain rfl : d = oneChart H P := hd
    exact ⟨oneChart H P, rfl, ⟨⟨x, trivial⟩, rfl⟩, ⟨oneChartHom H P⟩, ⟨oneChartHom H P⟩⟩

end OneChart

/-- The real line as a smooth orbifold: one chart, trivial local group. -/
abbrev line : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, ℝ)) ℝ := oneChartOrbifold ℝ _

/-- Homeomorphisms of `ℝ` act on `ℝ` by evaluation. -/
local instance homeoAction : MulAction (ℝ ≃ₜ ℝ) ℝ where
  smul f x := f x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The homeomorphism `x ↦ x + max x 0` of `ℝ`: the identity on `(-∞, 0]`, doubling on
`[0, ∞)`; its inverse is `y ↦ min y (y / 2)`. -/
def kink : ℝ ≃ₜ ℝ where
  toFun x := x + max x 0
  invFun y := min y (y / 2)
  left_inv x := by
    show min (x + max x 0) ((x + max x 0) / 2) = x
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, add_zero, min_eq_left (by linarith)]
    · rw [max_eq_left h, min_eq_right (by linarith)]
      ring
  right_inv y := by
    show min y (y / 2) + max (min y (y / 2)) 0 = y
    rcases le_total y 0 with h | h
    · rw [min_eq_left (by linarith), max_eq_right h, add_zero]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  continuous_toFun := continuous_id.add (continuous_id.max continuous_const)
  continuous_invFun := continuous_id.min (continuous_id.div_const 2)

/-- The line is a `(G, ℝ)`-orbifold for `G` the group of all homeomorphisms of `ℝ`: its local
group and its chart embeddings are the identity, the action of `1`. -/
theorem isGX_line_homeomorph : line.IsGX (ℝ ≃ₜ ℝ) := by
  refine ⟨fun g => g.continuous, fun c hc γ hγ _ => ⟨1, ?_⟩, fun c hc d hd f _ => ⟨1, ?_⟩⟩
  · obtain rfl : c = oneChart ℝ _ := hc
    obtain rfl := Subgroup.mem_bot.1 hγ
    exact Eventually.of_forall fun _ => rfl
  · obtain rfl : c = oneChart ℝ _ := hc
    obtain rfl : d = oneChart ℝ _ := hd
    exact Eventually.of_forall fun y => f.proj_apply y

/-- `kink` is a developing map of the line along `p = id` for `G = ℝ ≃ₜ ℝ`: a homeomorphism,
which lifts `p` through the chart followed by the element `kink` of `G`. -/
theorem isDevelopingMap_line_kink : line.IsDevelopingMap (ℝ ≃ₜ ℝ) (id : ℝ → ℝ) kink := by
  refine ⟨isGX_line_homeomorph, kink.isLocalHomeomorph, fun m c hc _ => ⟨kink, ?_⟩⟩
  obtain rfl : c = oneChart ℝ _ := hc
  exact Eventually.of_forall fun m' => ⟨⟨m', trivial⟩, rfl, rfl⟩

/-- The element `kink` of `G = ℝ ≃ₜ ℝ` does not act real-analytically: it agrees with the
identity near `-1`, so an analytic `kink` would be the identity on `ℝ`, but `kink 1 = 2`. -/
theorem not_analyticOnNhd_kink : ¬ AnalyticOnNhd ℝ (fun x : ℝ => kink • x) univ := by
  intro h
  have hEq : (fun x : ℝ => kink • x) =ᶠ[𝓝 (-1)] fun x : ℝ => x := by
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    show x + max x 0 = x
    rw [max_eq_right (le_of_lt hx), add_zero]
  have h1 := h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id isPreconnected_univ
    (mem_univ _) hEq (mem_univ (1 : ℝ))
  change (1 : ℝ) + max 1 0 = 1 at h1
  norm_num at h1

/-- The source's hypothesis, as we formalise it, fails in Lean at `G = ℝ ≃ₜ ℝ`: not every element of `G` is a real-analytic
map of `ℝ`. -/
theorem not_forall_analyticOnNhd_homeomorph :
    ¬ ∀ g : ℝ ≃ₜ ℝ, AnalyticOnNhd ℝ (fun x : ℝ => g • x) univ :=
  fun h => not_analyticOnNhd_kink (h kink)

/-- The rigidity form of the source's hypothesis, as we formalise it, fails in Lean at `G = ℝ ≃ₜ ℝ`: `kink ≠ 1` fixes the
nonempty open set `(-∞, 0)` pointwise. -/
theorem not_rigid_homeomorph :
    ¬ ∀ g : ℝ ≃ₜ ℝ, ∀ U : Set ℝ, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = x) → g = 1 := by
  intro h
  have hk := h kink (Iio 0) isOpen_Iio ⟨-1, by norm_num⟩ fun x hx => by
    show x + max x 0 = x
    rw [max_eq_right (le_of_lt hx), add_zero]
  have h1 := congrArg (fun g : ℝ ≃ₜ ℝ => g 1) hk
  change (1 : ℝ) + max 1 0 = 1 at h1
  norm_num at h1

/-- The printed case: for `G = ℝˣ` acting by scaling (a real-analytic action) the line is a
`(G, ℝ)`-orbifold. -/
theorem isGX_line_units : line.IsGX ℝˣ := by
  refine ⟨fun g => continuous_const_smul g, fun c hc γ hγ _ => ⟨1, ?_⟩,
    fun c hc d hd f _ => ⟨1, ?_⟩⟩
  · obtain rfl : c = oneChart ℝ _ := hc
    obtain rfl := Subgroup.mem_bot.1 hγ
    exact Eventually.of_forall fun y => (one_smul ℝˣ (y : ℝ)).symm
  · obtain rfl : c = oneChart ℝ _ := hc
    obtain rfl : d = oneChart ℝ _ := hd
    exact Eventually.of_forall fun y => (f.proj_apply y).trans (one_smul ℝˣ (y : ℝ)).symm

/-- Rigidity holds for `G = ℝˣ` acting by scaling: a unit that fixes a nonempty open subset of
`ℝ` pointwise is `1`. -/
theorem rigid_units :
    ∀ g : ℝˣ, ∀ U : Set ℝ, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = x) → g = 1 := by
  intro g U hU ⟨x, hx⟩ hfix
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have h1 := hfix x hx
  have h2 := hfix (x + ε / 2) (hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε))
  rw [Units.smul_def, smul_eq_mul] at h1 h2
  have h3 : ((g : ℝ) - 1) * (ε / 2) = 0 := by linear_combination h2 - h1
  rcases mul_eq_zero.1 h3 with h | h
  · exact Units.val_eq_one.1 (by linarith)
  · exact absurd h (half_pos hε).ne'

end GeometricGXWidening
