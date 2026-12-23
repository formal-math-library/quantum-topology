/-
Intersections of discs in a fibred chart with a function with several values.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Sign
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Winding
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscSum
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Regular

/-!
# Sheets and discs

A smooth function whose graph is complex in a fibred chart is a holomorphic disc.  So a disc in one
of the planes across the cylinder over the orbit meets a curve that consists of such graphs as often
as it has values in the disc, with their multiplicities.

## Main definition

* `EmbeddedContact.Ends.IsSheetAt K μ x f`: near the point `x` of the base the function `f` is a
  sheet of the curve with multiplicity `μ`.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.eventually_count_eq_sum`: intersections with discs.
-/

open Complex Filter Function Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {x : ℝ × ℝ}

/-- Near the point `x` of the base the function `f` is smooth, its graph is complex, and the curve
with multiplicity `μ` is this graph near the value at `x`, with a constant multiplicity. -/
structure IsSheetAt (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (μ : ℝ × ℝ × ℂ → ℕ) (x : ℝ × ℝ)
    (f : ℝ × ℝ → ℂ) : Prop where
  eventually_isComplexSlope :
    ∀ᶠ x' in 𝓝 x, ContDiffAt ℝ ∞ f x' ∧ IsComplexSlope K (x'.2, f x') (fderiv ℝ f x')
  eventually_eq : ∀ᶠ p in 𝓝 (x.1, x.2, f x), μ p ≠ 0 → f (p.1, p.2.1) = p.2.2 ∧
    μ p = μ (x.1, x.2, f x)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {σ : ℤˣ} {C : Set M} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {m : ℝ × M → ℕ} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}

/-- **The intersections with a disc** in a plane of the chart are the values in the disc. -/
theorem IsFibredChart.eventually_count_eq_sum (hΦ : IsFibredChart α X σ C K Φ)
    (hX : IsTamedStructure α X) (hc : ∀ n, IsDiscCount (Z n) (c n))
    (hZ : TendstoCurve α X univ Z c a m) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw : ‖w‖ + ρ < 1)
    {F : Finset ℂ} (hF : ∀ z, ‖z - w‖ ≤ ρ → (m (Φ (x.1, x.2, z)) ≠ 0 ↔ z ∈ F))
    (hF1 : ∀ z ∈ F, ‖z - w‖ < ρ)
    (hf : ∀ z ∈ F, ∃ f, f x = z ∧ IsSheetAt K (fun p => m (Φ p)) x f) :
    ∀ᶠ n in atTop, c n (fun z => raise (a n) (Φ (x.1, x.2, w + ρ * z))) =
      ∑ z ∈ F, (m (Φ (x.1, x.2, z)) : ℤ) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hz1 {z : ℂ} (hz : ‖z - w‖ < ρ) : ‖z‖ < 1 := by
    linarith [norm_le_norm_add_norm_sub' z w]
  -- the discs
  have h1 : ∀ z ∈ F, ∃ φ : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1) φ ∧ φ 0 = Φ (x.1, x.2, z) ∧
      intersectionSign α φ (fun z => Φ (x.1, x.2, z)) 0 z = 1 ∧
      ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (Φ (x.1, x.2, z)), m q ≠ 0 →
        m q = m (Φ (x.1, x.2, z)) ∧ ∃ ζ ∈ U, φ ζ = q := fun z hz => by
    obtain ⟨f, rfl, hf⟩ := hf z hz
    have hz' := hz1 (hF1 _ hz)
    obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 (hf.eventually_isComplexSlope.and
      (hf.eventually_isComplexSlope.self_of_nhds.1.continuousAt.norm.eventually_lt
        continuousAt_const hz'))
    obtain ⟨g, hg, hg0, hgb, hg1⟩ := hΦ.toIsFibredTube.exists_disc hOo
      (fun x' hx' => (hO x' hx').1.1.contDiffWithinAt) (fun x' hx' => (hO x' hx').1.2) hxO
    have hg2 (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : ‖(g ζ).2.2‖ < 1 := by
      rw [(hg1 ζ hζ).2.1]
      exact (hO _ (hg1 ζ hζ).1).2
    have h0 := mem_ball_self (x := (0 : ℂ)) one_pos
    refine ⟨fun ζ => Φ (g ζ), hΦ.isHolomorphicMap isOpen_ball hg hg2
      fun ζ hζ => (hg1 ζ hζ).2.2.2, congrArg Φ hg0, ?_, fun U hU => ?_⟩
    · have h2 := hΦ.intersectionSign_eq_one hX one_ne_zero (w := f x)
        ((hg.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)) (hg2 0 h0)
        (by simp [hg0]) (hg1 0 h0).2.2.2 (hg1 0 h0).2.2.1
      simpa [hg0] using h2
    · rw [← hΦ.map_nhds_eq hz', eventually_map]
      have h3 : Tendsto (fun p : ℝ × ℝ × ℂ => (p.1, p.2.1)) (𝓝 (x.1, x.2, f x)) (𝓝 x) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ × ℂ => (p.1, p.2.1)).tendsto (x.1, x.2, f x)
      have h4 := image_mem_map (m := fun ζ => ((g ζ).1, (g ζ).2.1))
        (inter_mem hU (isOpen_ball.mem_nhds h0))
      rw [hgb] at h4
      filter_upwards [hf.eventually_eq, h3.eventually_mem h4] with p h5 h6 h7
      obtain ⟨h8, h9⟩ := h5 h7
      obtain ⟨ζ, hζ, h10⟩ := h6
      refine ⟨h9, ζ, hζ.1, congrArg Φ ?_⟩
      have h10 : ((g ζ).1, (g ζ).2.1) = (p.1, p.2.1) := h10
      have h11 := (hg1 ζ hζ.2).2.1
      rw [h10, h8] at h11
      exact Prod.ext (Prod.mk.inj h10).1 (Prod.ext (Prod.mk.inj h10).2 h11)
  have : Nonempty (ℝ × M) := ⟨Φ 0⟩
  choose! φ hφ1 hφ2 hφ3 hφ4 using h1
  let A (z : ℂ) : ℂ := (z - w) / ρ
  have hA (z : ℂ) : w + ρ * A z = z := by
    simp only [A, mul_div_cancel₀ _ hρ0, add_sub_cancel]
  have hA' (z : ℂ) : A (w + ρ * z) = z := by
    simp only [A, add_sub_cancel_left, mul_div_cancel_left₀ _ hρ0]
  have hAn (z : ℂ) : ‖A z‖ = ‖z - w‖ / ρ := by
    simp only [A, norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z => Φ (x.1, x.2, w + ρ * z) :=
    hΦ.contMDiff.comp (ContDiff.contMDiff (by fun_prop))
  have hD1 : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z => Φ (x.1, x.2, z) :=
    hΦ.contMDiff.comp (ContDiff.contMDiff (by fun_prop))
  have hs (z : ℂ) (hz : z ∈ F) : intersectionSign α (φ z) (fun z => Φ (x.1, x.2, w + ρ * z)) 0
      (A z) = 1 := by
    rw [← hφ3 z hz, ← intersectionSign_add_mul (hD1.mdifferentiable (by simp) z) hρ.ne',
      ← intersectionSign_add_mul (hD.mdifferentiable (by simp) (A z)) one_ne_zero]
    congr 1
    funext ζ
    congr 3
    rw [mul_add, ← add_assoc, hA]
    simp
  have h2 := hZ.eventually_eq_sum hc hD (F := F.image A) (φ := fun z => φ (w + ρ * z)) ?_ ?_ ?_
  · filter_upwards [h2] with n h2
    rw [h2, Finset.sum_image fun z _ z' _ h => by rw [← hA z, ← hA z', h]]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [hA, hs z hz, one_mul]
  · rw [Finset.forall_mem_image]
    intro z hz
    rw [hAn, div_lt_one hρ]
    exact hF1 z hz
  · intro z hz
    have h3 : ‖w + ρ * z - w‖ ≤ ρ := by
      rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hz)
    rw [hF _ h3, Finset.mem_image]
    exact ⟨fun h => ⟨_, h, hA' z⟩, by rintro ⟨z', hz', rfl⟩; rwa [hA]⟩
  · rw [Finset.forall_mem_image]
    intro z hz
    simp only [hA]
    exact ⟨hφ1 z hz, hφ2 z hz, by rw [hs z hz]; exact one_ne_zero, hφ4 z hz⟩

end EmbeddedContact.Ends
