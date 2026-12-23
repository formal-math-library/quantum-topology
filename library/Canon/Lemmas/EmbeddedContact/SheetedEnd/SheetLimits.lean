/-
The slopes of holomorphic curves near a closed orbit tend to zero.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Composition
import Canon.Lemmas.EmbeddedContact.Flat.Bounds
import Canon.Lemmas.EmbeddedContact.SheetedEnd.SmallSlope

/-!
# The sheets far out

Far out the sheets of a holomorphic curve near a closed orbit are close to the cylinder over it with
their tangent planes.

## Main results

* `EmbeddedContact.Ends.IsSheeted.tendsto_sheet`
-/

open Complex Filter Function Metric Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ S : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- **The sheets** and their slopes tend to zero. -/
theorem IsSheeted.tendsto_sheet (hK : IsFibredTube K) (h : IsSheeted K s₀ y y') (hS : s₀ ≤ S)
    {f : Fin n → ℝ × ℝ → ℂ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) {x | S < x.1})
    (hy : ∀ x : ℝ × ℝ, S < x.1 → Injective (y x) ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i,
      y x (σ i) = f i x ∧ y' x (σ i) = fderiv ℝ (f i) x) (i : Fin n) :
    Tendsto (f i) (comap Prod.fst atTop) (𝓝 0) ∧
      Tendsto (fderiv ℝ (f i)) (comap Prod.fst atTop) (𝓝 0) := by
  have h1 (x : ℝ × ℝ) (hx : S < x.1) : ‖f i x‖ ≤ ‖y x‖ := by
    obtain ⟨-, σ, hσ⟩ := hy x hx
    exact (hσ i).1 ▸ norm_le_pi_norm (y x) (σ i)
  refine ⟨squeeze_zero_norm' (eventually_comap_fst.2 ⟨S, h1⟩)
    (tendsto_norm_zero.comp h.tendsto_zero), Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  have hp (t : ℝ) (z : ℂ) : fderiv ℝ K (t + 1, z) = fderiv ℝ K (t, z) := by
    have h2 : (fun p => K (p + (1, 0))) = K := funext fun ⟨t, z⟩ => by simpa using hK.periodic t z
    have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := K) (x := (t, z)) (1, 0)
    rw [h2] at h3
    simpa using h3.symm
  obtain ⟨B, -, hB⟩ := Flat.exists_norm_le one_pos (hK.contDiff.continuous_fderiv (by simp)) hp
  obtain ⟨δ, hδ, h2⟩ := exists_forall_norm_fderiv_le B (half_pos hε)
  obtain ⟨S₁, h3⟩ := eventually_comap_fst.1
    ((tendsto_norm_zero.comp h.tendsto_zero).eventually_lt_const hδ)
  refine eventually_comap_fst.2 ⟨max S S₁ + 1, fun x hx => ?_⟩
  have h4 (x' : ℝ × ℝ) (hx' : x' ∈ ball x (1 / 2)) : max S S₁ < x'.1 := by
    have h5 := (abs_lt.1 ((norm_fst_le _).trans_lt (mem_ball_iff_norm.1 hx'))).1
    rw [Prod.fst_sub] at h5
    linarith
  rw [dist_zero_right]
  refine (h2 K hK (fun p hp => hB p.1 p.2 hp.le) (f i) x ((hf i).mono fun x' hx' =>
    (le_max_left _ _).trans_lt (h4 x' hx')) fun x' hx' => ⟨?_, ?_⟩).trans_lt (half_lt_self hε)
  · exact (h1 x' ((le_max_left _ _).trans_lt (h4 x' hx'))).trans_lt
      (h3 x' ((le_max_right _ _).trans_lt (h4 x' hx')))
  · have h5 := (le_max_left _ _).trans_lt (h4 x' hx')
    obtain ⟨h6, σ, hσ⟩ := hy x' h5
    rw [← (hσ i).1, ← (hσ i).2]
    exact h.isComplexSlope x' _ (hS.trans_lt h5) h6

end EmbeddedContact.Ends
