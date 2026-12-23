/-
Holomorphic half-cylinders converge exponentially.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.EmbeddedContact.Ends.LongCylinders

/-!
# Exponential convergence of half-cylinders

A holomorphic half-cylinder that converges to the cylinder over a nondegenerate closed orbit
converges exponentially, with all derivatives, up to a shift of the height: its pieces of finite
length are long cylinders close to the orbit.

## Main results

* `EmbeddedContact.Ends.IsHalfCylinder.exists_hasDecay`
-/

open Filter Topology Asymptotics Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK : IsTubeStructure K)
  {u : ℝ × ℝ → ℝ × ℝ × ℂ} {s₀ : ℝ}

/-- The higher derivatives do not change under translations of the source and the target. -/
theorem norm_iteratedFDeriv_succ_comp_add_sub_const {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a : E) (b : F) (n : ℕ)
    (x : E) : ‖iteratedFDeriv ℝ (n + 1) (fun y => f (y + a) - b) x‖ =
      ‖iteratedFDeriv ℝ n (fderiv ℝ f) (x + a)‖ := by
  have h : fderiv ℝ (fun y => f (y + a) - b) = fun y => fderiv ℝ f (y + a) := by
    funext y
    rw [fderiv_sub_const, fderiv_comp_add_right]
  rw [← norm_iteratedFDeriv_fderiv, h, iteratedFDeriv_comp_add_right]

/-- The derivatives of a half-cylinder minus the cylinder over the orbit. -/
theorem IsHalfCylinder.hasDecay_fderiv (hn : Function.Injective (loopOperator hK.isSymmetricLoop))
    (hu : IsHalfCylinder K s₀ u) :
    ∃ δ > 0, HasDecay δ (fderiv ℝ fun z => u z - (z.1, z.2, 0)) := by
  obtain ⟨ε, hε, δ, hδ, H⟩ := exists_norm_iteratedFDeriv_le hK hn
  have hclose : ∀ᶠ z in comap Prod.fst atTop, |(u z).2.1 - z.2| ≤ ε ∧ ‖(u z).2.2‖ ≤ ε := by
    filter_upwards [hu.tendsto.eventually (Metric.closedBall_mem_nhds _ hε)] with z hz
    exact norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 hz)
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (eventually_comap.1 (hclose.and (eventually_lt_fst s₀)))
  have hv : ContDiffOn ℝ ∞ (fun z => u z - (z.1, z.2, 0)) {z | s₀ < z.1} :=
    hu.contDiffOn.sub (by fun_prop)
  refine ⟨δ, hδ, ⟨s₀, hv.fderiv_of_isOpen (isOpen_lt_fst s₀) (by simp)⟩, fun n => ?_⟩
  obtain ⟨C, hC⟩ := H (n + 1)
  refine .of_bound (C * Real.exp (δ * s₁)) ?_
  filter_upwards [eventually_lt_fst (s₁ + 1)] with z hz
  have hwin (y : ℝ × ℝ) (hy : |y.1| < z.1 - s₁) := hs₁ (y + (z.1, 0)).1
    (by simp only [Prod.fst_add]; linarith [(abs_lt.1 hy).1]) _ rfl
  obtain ⟨a₀, θ₀, h⟩ := hC (z.1 - s₁) (fun y => u (y + (z.1, 0)))
    (hu.contDiffOn.comp (by fun_prop) fun y hy => (hwin y hy).2)
    (fun y hy => by
      rw [fderiv_comp_add_right]
      exact hu.holomorphic _ (hwin y hy).2)
    (fun s t hs => by
      have := hu.map_add_one _ t (hwin (s, 0) hs).2
      simpa using this)
    (fun y hy => by simpa using (hwin y hy).1)
  have h1 := h (0, z.2) (by simp only [abs_zero]; linarith)
  have h2 := norm_iteratedFDeriv_succ_comp_add_sub_const (fun z => u z - (z.1, z.2, 0)) (z.1, 0)
    (a₀ - z.1, θ₀, 0) n (0, z.2)
  have h3 : (0, z.2) + (z.1, 0) = z := by ext <;> simp
  have h4 (y : ℝ × ℝ) : u (y + (z.1, 0)) - ((y + (z.1, 0)).1, (y + (z.1, 0)).2, 0) -
      (a₀ - z.1, θ₀, 0) = u (y + (z.1, 0)) - (y.1 + a₀, y.2 + θ₀, 0) := by
    ext <;> simp <;> ring
  rw [h3, funext h4] at h2
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add, ← h2]
  refine h1.trans_eq (congrArg (fun x => C * Real.exp x) ?_)
  rw [abs_zero]
  ring

/-- **Half-cylinders converge exponentially** to the cylinder over a nondegenerate orbit. -/
theorem IsHalfCylinder.exists_hasDecay (hn : Function.Injective (loopOperator hK.isSymmetricLoop))
    (hu : IsHalfCylinder K s₀ u) :
    ∃ δ > 0, ∃ a₀ : ℝ, HasDecay δ fun z => u z - (z.1 + a₀, z.2, 0) := by
  obtain ⟨δ, hδ, h⟩ := hu.hasDecay_fderiv hK hn
  obtain ⟨c, hc⟩ := h.exists_sub_const hδ (hu.contDiffOn.sub (by fun_prop))
  have h1 := (continuous_snd.tendsto _).comp (hc.tendsto hδ)
  have h2 : Tendsto (fun z => (u z - (z.1, z.2, 0) - c).2) (comap Prod.fst atTop) (𝓝 (0 - c.2)) :=
    hu.tendsto.sub_const c.2 |>.congr fun z => by ext <;> simp
  have h3 : c.2 = 0 := by simpa using tendsto_nhds_unique h1 h2
  refine ⟨δ, hδ, c.1, hc.congr (.of_forall fun z => ?_)⟩
  ext <;> simp [h3]
  ring

end EmbeddedContact.Ends
