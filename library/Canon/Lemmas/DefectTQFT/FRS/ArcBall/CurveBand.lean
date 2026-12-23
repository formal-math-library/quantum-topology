/-
The points of a ribbon along a curve of space with a constant framing direction.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Ribbons along curves of space

A ribbon along a curve of space, framed by one direction, as a set of decorated points: the point,
any positive or negative multiple of the velocity as prescribed, and any framing in the open half
plane of that direction.  A map of space that keeps the framing direction carries such a ribbon to
such a ribbon, and a change of parameter only changes the interval and the direction.

## Main definitions

* `DefectTQFT.ArcBall.curveBand γ F σ I X`: the decorated points.

## Main results

* `DefectTQFT.ArcBall.image_curveBand`: images under maps of space.
* `DefectTQFT.ArcBall.curveBand_comp`: changes of parameter.
-/

open Set Filter
open scoped Topology

noncomputable section

universe u

namespace DefectTQFT.ArcBall

variable {C : Type u}

/-- The decorated points of the ribbon along `γ` over `I` framed by `F`, of colour `X`: `σ` is
the sense in which it runs. -/
def curveBand (γ : ℝ → ℝ × ℝ × ℝ) (F : ℝ × ℝ × ℝ) (σ : ℝ) (I : Set ℝ) (X : C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ s ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (γ s, (a * σ) • deriv γ s, b • F + c • deriv γ s, X)}

/-- A map of space on decorated points. -/
def pushSpace (M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
  (M z.1, fderiv ℝ M z.1 z.2.1, fderiv ℝ M z.1 z.2.2.1, z.2.2.2)

theorem curveBand_union (γ : ℝ → ℝ × ℝ × ℝ) (F : ℝ × ℝ × ℝ) (σ : ℝ) (I J : Set ℝ) (X : C) :
    curveBand γ F σ (I ∪ J) X = curveBand γ F σ I X ∪ curveBand γ F σ J X := by
  ext z
  simp only [curveBand, mem_union, mem_ofPred_eq, or_and_right, exists_or]

theorem fst_mem_of_mem_curveBand {γ : ℝ → ℝ × ℝ × ℝ} {F : ℝ × ℝ × ℝ} {σ : ℝ} {I : Set ℝ}
    {X : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ curveBand γ F σ I X) : z.1 ∈ γ '' I := by
  obtain ⟨s, hs, a, -, b, -, c, rfl⟩ := hz
  exact ⟨s, hs, rfl⟩

theorem image_fst_curveBand (γ : ℝ → ℝ × ℝ × ℝ) (F : ℝ × ℝ × ℝ) (σ : ℝ) (I : Set ℝ) (X : C) :
    Prod.fst '' curveBand γ F σ I X = γ '' I := by
  refine Subset.antisymm ?_ fun p ⟨s, hs, he⟩ =>
    ⟨(γ s, (1 * σ) • deriv γ s, (1 : ℝ) • F + (0 : ℝ) • deriv γ s, X),
      ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, he⟩
  rintro p ⟨z, hz, rfl⟩
  exact fst_mem_of_mem_curveBand hz

theorem sep_curveBand (γ : ℝ → ℝ × ℝ × ℝ) (F : ℝ × ℝ × ℝ) (σ : ℝ) (I : Set ℝ) (X : C)
    (P : Set (ℝ × ℝ × ℝ)) :
    {z ∈ curveBand γ F σ I X | z.1 ∈ P} = curveBand γ F σ (I ∩ γ ⁻¹' P) X := by
  ext z
  constructor
  · rintro ⟨⟨s, hs, a, ha, b, hb, c, rfl⟩, hP⟩
    exact ⟨s, ⟨hs, hP⟩, a, ha, b, hb, c, rfl⟩
  · rintro ⟨s, ⟨hs, hP⟩, a, ha, b, hb, c, rfl⟩
    exact ⟨⟨s, hs, a, ha, b, hb, c, rfl⟩, hP⟩

/-- **The image of a ribbon along a curve.** -/
theorem image_curveBand {γ : ℝ → ℝ × ℝ × ℝ} {F F' : ℝ × ℝ × ℝ} {σ : ℝ} {I : Set ℝ} {X : C}
    {M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hγ : ∀ s ∈ I, DifferentiableAt ℝ γ s)
    (hM : ∀ s ∈ I, DifferentiableAt ℝ M (γ s))
    (hF : ∀ s ∈ I, ∃ k > (0 : ℝ), fderiv ℝ M (γ s) F = k • F') :
    pushSpace M '' curveBand γ F σ I X = curveBand (M ∘ γ) F' σ I X := by
  have hd : ∀ s ∈ I, deriv (M ∘ γ) s = fderiv ℝ M (γ s) (deriv γ s) := fun s hs =>
    ((hM s hs).hasFDerivAt.comp_hasDerivAt s (hγ s hs).hasDerivAt).deriv
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    obtain ⟨k, hk, hkF⟩ := hF s hs
    refine ⟨s, hs, a, ha, b * k, mul_pos hb hk, c, ?_⟩
    simp only [pushSpace, map_smul, map_add, hkF, hd s hs, smul_smul, Function.comp_apply]
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨k, hk, hkF⟩ := hF s hs
    refine ⟨_, ⟨s, hs, a, ha, b / k, div_pos hb hk, c, rfl⟩, ?_⟩
    simp only [pushSpace, map_smul, map_add, hkF, hd s hs, smul_smul, div_mul_cancel₀ b hk.ne',
      Function.comp_apply]

/-- **A change of parameter of a ribbon along a curve.** -/
theorem curveBand_comp {γ : ℝ → ℝ × ℝ × ℝ} {u : ℝ → ℝ} {F : ℝ × ℝ × ℝ} {σ τ : ℝ} {I : Set ℝ}
    {X : C} (hτ : τ * τ = 1) (hu : ∀ s ∈ I, DifferentiableAt ℝ u s ∧ 0 < τ * deriv u s)
    (hγ : ∀ s ∈ I, DifferentiableAt ℝ γ (u s)) :
    curveBand (γ ∘ u) F σ I X = curveBand γ F (σ * τ) (u '' I) X := by
  have hd : ∀ s ∈ I, deriv (γ ∘ u) s = deriv u s • deriv γ (u s) := fun s hs =>
    ((hγ s hs).hasDerivAt.scomp s (hu s hs).1.hasDerivAt).deriv
  ext z
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨u s, mem_image_of_mem u hs, a * (τ * deriv u s), mul_pos ha (hu s hs).2, b, hb,
      c * deriv u s, ?_⟩
    simp only [hd s hs, smul_smul, Function.comp_apply]
    congr 3
    linear_combination (-(a * σ * deriv u s)) * hτ
  · rintro ⟨_, ⟨s, hs, rfl⟩, a, ha, b, hb, c, rfl⟩
    have hne : deriv u s ≠ 0 := fun h => by simpa [h] using (hu s hs).2
    refine ⟨s, hs, a / (τ * deriv u s), div_pos ha (hu s hs).2, b, hb, c / deriv u s, ?_⟩
    simp only [hd s hs, smul_smul, div_mul_cancel₀ c hne, Function.comp_apply]
    congr 3
    have hτ0 : τ ≠ 0 := left_ne_zero_of_mul_eq_one hτ
    field_simp
    linear_combination σ * hτ

/-- A ribbon depends only on the germs of the curve along the interval. -/
theorem curveBand_congr {γ γ' : ℝ → ℝ × ℝ × ℝ} {F : ℝ × ℝ × ℝ} {σ : ℝ} {I : Set ℝ} {X : C}
    (h : ∀ s ∈ I, γ =ᶠ[𝓝 s] γ') : curveBand γ F σ I X = curveBand γ' F σ I X := by
  ext z
  constructor <;> rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩ <;>
    exact ⟨s, hs, a, ha, b, hb, c, by simp [(h s hs).deriv_eq, (h s hs).eq_of_nhds]⟩

end DefectTQFT.ArcBall

end
