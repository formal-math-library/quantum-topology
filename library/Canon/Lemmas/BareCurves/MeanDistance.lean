/-
Almost complex structures along a map that are near each other in the mean.
-/
import Canon.Lemmas.BareCurves.CurveLimits

/-!
# Structures that are near in the mean

Two almost complex structures along a map, which may depend on the point of its domain, may be near
each other except on a part of the domain whose area is small.

## Main definition

* `BareCurves.IsMeanWithin σ J ε u B B'`: **along the map `u` the structures `B` and `B'` are within
  `ε` in the mean**.
-/

open Manifold MeasureTheory Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Along the map `u` the structures `B` and `B'`**, which may depend on the point of its domain,
**are within `ε` in the mean**. -/
def IsMeanWithin (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) (ε : ℝ) {L : Set X}
    (u : BareMap L) (B B' : u.carrier → EndoField E X) : Prop :=
  ∀ μ, IsAreaMeasure u σ μ → ∃ g : u.carrier → ℝ, Continuous g ∧
    ∫ p, g p ^ 2 ∂μ ≤ ε ^ 2 * (1 + area u σ) ∧
    ∀ p, IsWithin σ J (g p) (u.toFun p) (B p (u.toFun p)) (B' p (u.toFun p))

variable {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {ε ε' : ℝ} {L : Set X} {u : BareMap L}
  {B B' B'' : u.carrier → EndoField E X}

/-- The triangle inequality for two different distances. -/
theorem isWithin_sqrt (hσ : σ.IsTamed J) {x : X}
    {A B C : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hB : IsWithin σ J ε x A B)
    (hC : IsWithin σ J ε' x A C) : IsWithin σ J √(2 * (ε ^ 2 + ε' ^ 2)) x B C := fun v => by
  have h1 : (B - C) v = (A - C) v - (A - B) v := by simp
  have h2 := apply_two_sub_le (E := E) (f := σ.toFun x) (A := J x) (apply_nonneg_of_isTamed σ hσ x)
    ((A - C) v) ((A - B) v)
  rw [h1, Real.sq_sqrt (by positivity)]
  exact h2.trans ((mul_le_mul_of_nonneg_left (add_le_add (hC v) (hB v)) two_pos.le).trans_eq
    (by ring))

/-- Structures that are near each other everywhere. -/
theorem IsMeanWithin.of_isWithin
    (h : ∀ p, IsWithin σ J ε (u.toFun p) (B p (u.toFun p)) (B' p (u.toFun p))) :
    IsMeanWithin σ J ε u B B' := fun μ hμ => by
  refine ⟨fun _ => ε, continuous_const, ?_, h⟩
  rw [integral_const, smul_eq_mul, hμ.real_univ]
  nlinarith [sq_nonneg ε]

theorem IsMeanWithin.symm (h : IsMeanWithin σ J ε u B B') : IsMeanWithin σ J ε u B' B :=
  fun μ hμ => (h μ hμ).imp fun _ hg => ⟨hg.1, hg.2.1, fun p => isWithin_symm (hg.2.2 p)⟩

theorem IsMeanWithin.mono (h : IsMeanWithin σ J ε u B B') (h0 : 0 ≤ ε) (hε : ε ≤ ε') :
    IsMeanWithin σ J ε' u B B' := fun μ hμ => (h μ hμ).imp fun _ hg => by
  have h1 : 0 ≤ area u σ := hμ.real_univ ▸ measureReal_nonneg
  exact ⟨hg.1, hg.2.1.trans (by gcongr), hg.2.2⟩

/-- The triangle inequality, up to a factor. -/
theorem IsMeanWithin.two_mul (hσ : σ.IsTamed J) (h : IsMeanWithin σ J ε u B B')
    (h' : IsMeanWithin σ J ε u B B'') : IsMeanWithin σ J (2 * ε) u B' B'' := fun μ hμ => by
  have := hμ.1
  obtain ⟨g, hg, hgμ, hgw⟩ := h μ hμ
  obtain ⟨g', hg', hgμ', hgw'⟩ := h' μ hμ
  have hi {g : u.carrier → ℝ} (hg : Continuous g) : Integrable (fun p => g p ^ 2) μ :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨fun p => √(2 * (g p ^ 2 + g' p ^ 2)), by fun_prop, ?_, fun p v => ?_⟩
  · calc ∫ p, √(2 * (g p ^ 2 + g' p ^ 2)) ^ 2 ∂μ = 2 * (∫ p, g p ^ 2 ∂μ + ∫ p, g' p ^ 2 ∂μ) := by
          rw [← integral_add (hi hg) (hi hg'), ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun p => Real.sq_sqrt (by positivity))
      _ ≤ _ := by linarith
  · exact isWithin_sqrt hσ (hgw p) (hgw' p) v

end BareCurves
