import Canon.Lemmas.CobordismLow.Generic.NullProjection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic bands and small translations

Bands in a finite number of phases are periodic functions, each one near the walls of its phase
and zero near those of the others.  A smooth map from fewer variables than values misses zero
after almost every translation; so translations free the walls, one phase at a time.

## Main results

* `CobordismGeneral.Walls.exists_bands`: the bands.
* `CobordismGeneral.Walls.dense_setOf_forall_add_ne_zero`: the translations are dense.
-/

open Set Filter Module
open scoped ContDiff Topology Real

noncomputable section

namespace CobordismGeneral.Walls

/-- **Bands.** For `R` phases `κ / R` there are smooth functions of one variable, each one near the
translates of its phase by integers and zero near those of the other phases. -/
theorem exists_bands (R : ℕ) :
    ∃ β : Fin R → ℝ → ℝ, (∀ κ, ContDiff ℝ ∞ (β κ)) ∧
      ∀ (κ : Fin R) (k : ℤ) (u : ℝ), u = ((κ : ℕ) : ℝ) / R + k →
        β κ =ᶠ[𝓝 u] 1 ∧ ∀ κ', κ' ≠ κ → β κ' =ᶠ[𝓝 u] 0 := by
  classical
  let c : Fin R × Fin R → ℝ := fun p ↦
    if p.1 = p.2 then 0 else Real.cos (2 * π * ((((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) / R))
  have hc : ∀ p, c p < 1 := fun p ↦ by
    simp only [c]
    split_ifs with h
    · exact one_pos
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 ↦ h ?_
    obtain ⟨j, hj⟩ := (Real.cos_eq_one_iff _).1 h1
    have hR : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt p.1.isLt)
    field_simp at hj
    have h2 : j * R = ((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ) := by exact_mod_cast (show
      (j : ℝ) * R = ((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) by linarith)
    have hlt : |((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ)| < R := by
      rw [abs_lt]
      omega
    rw [← h2, abs_mul, Nat.abs_cast] at hlt
    have hj0 : j = 0 := by
      by_contra hne
      have := Int.one_le_abs hne
      nlinarith
    rw [hj0, zero_mul] at h2
    exact Fin.ext (by omega)
  obtain ⟨b, hb1, hb⟩ : ∃ b < (1 : ℝ), ∀ p, c p < b := by
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ p, c p < t := eventually_all.2 fun p ↦
      (eventually_gt_nhds (hc p)).filter_mono nhdsWithin_le_nhds
    obtain ⟨b, hb, hb1⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨b, hb1, hb⟩
  let β : Fin R → ℝ → ℝ := fun κ x ↦
    Real.smoothTransition ((Real.cos (2 * π * (x - ((κ : ℕ) : ℝ) / R)) - b) / ((1 - b) / 2))
  have hcont : ∀ κ : Fin R, Continuous fun x ↦ Real.cos (2 * π * (x - ((κ : ℕ) : ℝ) / R)) :=
    fun κ ↦ by fun_prop
  refine ⟨β, fun κ ↦ Real.smoothTransition.contDiff.comp
    (((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
      contDiff_const).div_const _), fun κ k u hu ↦ ?_⟩
  have hval : ∀ κ' : Fin R, Real.cos (2 * π * (u - ((κ' : ℕ) : ℝ) / R)) =
      Real.cos (2 * π * ((((κ : ℕ) : ℝ) - ((κ' : ℕ) : ℝ)) / R)) := fun κ' ↦ by
    rw [hu, show 2 * π * (((κ : ℕ) : ℝ) / R + k - ((κ' : ℕ) : ℝ) / R) =
      2 * π * ((((κ : ℕ) : ℝ) - ((κ' : ℕ) : ℝ)) / R) + k * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi]
  constructor
  · have h1 : (1 + b) / 2 < Real.cos (2 * π * (u - ((κ : ℕ) : ℝ) / R)) := by
      rw [hval κ, sub_self, zero_div, mul_zero, Real.cos_zero]
      linarith
    filter_upwards [((hcont κ).tendsto u).eventually_const_lt h1] with x hx
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  · intro κ' hne
    have h0 : Real.cos (2 * π * (u - ((κ' : ℕ) : ℝ) / R)) < b := by
      rw [hval κ']
      simpa [c, Ne.symm hne] using hb (κ, κ')
    filter_upwards [((hcont κ').tendsto u).eventually_lt_const h0] with x hx
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- **Small translations.** Countably many continuously differentiable maps from fewer variables
than values miss zero after a translation, for a dense set of translations. -/
theorem dense_setOf_forall_add_ne_zero {ι : Type*} [Countable ι] {Z W : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (φ : ι → Z → W) (U : ι → Set Z) (hdim : finrank ℝ Z < finrank ℝ W)
    (hφ : ∀ i, ∀ z ∈ U i, ContDiffAt ℝ 1 (φ i) z) :
    Dense {c : W | ∀ i, ∀ z ∈ U i, φ i z + c ≠ 0} := by
  have hd : ∀ i (x : W × Z), x.2 ∈ U i → ContDiffAt ℝ 1 (fun x : W × Z ↦ φ i x.2 + x.1) x :=
    fun i x hx ↦ ((hφ i x.2 hx).comp x contDiffAt_snd).add contDiffAt_fst
  have h := CobordismLow.dense_setOf_forall_ne_zero (P := W) (Z := fun _ : ι ↦ Z)
    (W := fun _ ↦ W) (fun i x ↦ φ i x.2 + x.1) (fun i ↦ Prod.snd ⁻¹' U i) (fun _ ↦ hdim)
    fun i x hx _ ↦ ⟨hd i x hx, fun w ↦ ⟨w, by
      have e : (fun p : W ↦ φ i x.2 + p) = (fun y : W × Z ↦ φ i y.2 + y.1) ∘ fun p ↦ (p, x.2) :=
        rfl
      have h₁ : HasFDerivAt (fun p : W ↦ φ i x.2 + p) (ContinuousLinearMap.id ℝ W) x.1 :=
        (hasFDerivAt_id x.1).const_add (φ i x.2)
      have h₂ : HasFDerivAt (fun p : W ↦ φ i x.2 + p) _ x.1 := e ▸
        (((hd i x hx).differentiableAt one_ne_zero).hasFDerivAt).comp x.1
          (hasFDerivAt_prodMk_left x.1 x.2)
      exact DFunLike.congr_fun (h₂.unique h₁) w⟩⟩
  exact h.mono fun c hc ↦ hc

end CobordismGeneral.Walls
