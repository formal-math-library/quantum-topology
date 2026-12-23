/-
Shears of a Banach space along a fixed vector.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Shears along a vector

For a function `σ` on a real normed space `E` and a vector `v`, the map `z ↦ z + σ z • v` moves
every point along its line in the direction `v`.  On the line through `z` it reads
`t ↦ t + σ (z + t • v)`; if the derivative `1 + ∂ᵥσ` of this function is positive everywhere,
the map is increasing on every line, hence injective, and if `σ` is bounded it is surjective.
Its differential `d ↦ d + (Dσ d) • v` is then bijective, so the map is a diffeomorphism.

Unlike a perturbation of the identity with Lipschitz constant less than one
(`LipschitzPerturbation.homeomorph`), the function `σ` may be steep in the directions other than
`v`.

## Main results

* `DirectionalShear.injective`, `DirectionalShear.surjective`: the shear is a bijection.
* `DirectionalShear.bijective_fderiv`: its differential is bijective.
* `DirectionalShear.exists_diffeomorph`: the shear as a diffeomorphism of `E`.
* `DirectionalShear.exists_diffeomorph_prod`: a family of scaled shears as a diffeomorphism of
  `ℝ × E`.
-/

open scoped ContDiff Manifold
open Filter Function

namespace DirectionalShear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : E → ℝ}

/-- The derivative of the shear along the line through `z` in the direction `v`. -/
theorem hasDerivAt_line (hσ : Differentiable ℝ σ) (z v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => t + σ (z + t • v)) (1 + fderiv ℝ σ (z + t • v) v) t := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  exact (hasDerivAt_id t).add ((hσ _).hasFDerivAt.comp_hasDerivAt t h1)

/-- A shear with `1 + ∂ᵥσ > 0` is increasing along every line in the direction `v`. -/
theorem strictMono_line (hσ : Differentiable ℝ σ) (v : E)
    (hpos : ∀ z, 0 < 1 + fderiv ℝ σ z v) (z : E) : StrictMono fun t : ℝ => t + σ (z + t • v) :=
  strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_line hσ z v t).deriv]
    exact hpos _

/-- A shear with `1 + ∂ᵥσ > 0` is injective. -/
theorem injective (hσ : Differentiable ℝ σ) (v : E) (hpos : ∀ z, 0 < 1 + fderiv ℝ σ z v) :
    Injective fun z => z + σ z • v := by
  intro z z' h
  have h' : z + σ z • v = z' + σ z' • v := h
  have hz' : z' = z + (σ z - σ z') • v := by
    rw [sub_smul, ← add_sub_assoc, h']
    abel
  have h0 : (fun t : ℝ => t + σ (z + t • v)) (σ z - σ z') =
      (fun t : ℝ => t + σ (z + t • v)) 0 := by
    simp only [zero_smul, add_zero, zero_add]
    rw [← hz']
    ring
  have ht : σ z - σ z' = 0 := (strictMono_line hσ v hpos z).injective h0
  rw [hz', ht, zero_smul, add_zero]

/-- A shear by a bounded continuous function is surjective. -/
theorem surjective (hσ : Continuous σ) (v : E) {M : ℝ} (hM : ∀ z, |σ z| ≤ M) :
    Surjective fun z => z + σ z • v := by
  intro w
  have hcont : Continuous fun t : ℝ => t + σ (w + t • v) := by fun_prop
  have htop : Tendsto (fun t : ℝ => t + σ (w + t • v)) atTop atTop :=
    tendsto_atTop_mono (fun t => by
      have := (abs_le.1 (hM (w + t • v))).1
      simp only [id_eq]
      linarith) (tendsto_atTop_add_const_right atTop (-M) tendsto_id)
  have hbot : Tendsto (fun t : ℝ => t + σ (w + t • v)) atBot atBot :=
    tendsto_atBot_mono (fun t => by
      have := (abs_le.1 (hM (w + t • v))).2
      simp only [id_eq]
      linarith) (tendsto_atBot_add_const_right atBot M tendsto_id)
  obtain ⟨t, ht⟩ := hcont.surjective htop hbot 0
  have ht' : t + σ (w + t • v) = 0 := ht
  refine ⟨w + t • v, ?_⟩
  change w + t • v + σ (w + t • v) • v = w
  rw [add_assoc, ← add_smul, ht', zero_smul, add_zero]

/-- The differential of a shear. -/
theorem hasFDerivAt (hσ : Differentiable ℝ σ) (v z : E) :
    HasFDerivAt (fun z => z + σ z • v)
      (ContinuousLinearMap.id ℝ E + (fderiv ℝ σ z).smulRight v) z :=
  (hasFDerivAt_id z).add ((hσ z).hasFDerivAt.smul_const v)

/-- The differential of a shear is bijective where `1 + ∂ᵥσ` does not vanish. -/
theorem bijective_fderiv (hσ : Differentiable ℝ σ) (v z : E)
    (hne : 1 + fderiv ℝ σ z v ≠ 0) : Bijective (fderiv ℝ (fun z => z + σ z • v) z) := by
  rw [(hasFDerivAt hσ v z).fderiv]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun d hd => ?_
    have hd' : d + fderiv ℝ σ z d • v = 0 := by simpa using hd
    have h1 : fderiv ℝ σ z d * (1 + fderiv ℝ σ z v) = 0 := by
      have h2 := congrArg (fderiv ℝ σ z) hd'
      rw [map_add, map_smul, map_zero, smul_eq_mul] at h2
      linarith
    rw [(mul_eq_zero.1 h1).resolve_right hne, zero_smul, add_zero] at hd'
    exact hd'
  · intro e
    refine ⟨e - (fderiv ℝ σ z e / (1 + fderiv ℝ σ z v)) • v, ?_⟩
    have h1 : fderiv ℝ σ z e / (1 + fderiv ℝ σ z v) * (1 + fderiv ℝ σ z v) = fderiv ℝ σ z e :=
      div_mul_cancel₀ _ hne
    have h2 : v + fderiv ℝ σ z v • v = (1 + fderiv ℝ σ z v) • v := by rw [add_smul, one_smul]
    simp only [add_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.smulRight_apply, map_sub, map_smul]
    rw [h2, smul_smul, h1]
    abel

/-- The value of the differential of a function on a vector is the derivative of the function
along the line in the direction of the vector. -/
theorem fderiv_apply_eq_deriv (hσ : Differentiable ℝ σ) (z v : E) :
    fderiv ℝ σ z v = deriv (fun t : ℝ => σ (z + t • v)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h2 := (hσ (z + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  rw [zero_smul, add_zero] at h2
  exact h2.deriv.symm

/-- **A shear along a vector is a diffeomorphism.**  If `σ` is smooth and bounded and
`1 + ∂ᵥσ > 0` everywhere, the map `z ↦ z + σ z • v` is a diffeomorphism of `E`. -/
theorem exists_diffeomorph [CompleteSpace E] (hσ : ContDiff ℝ ∞ σ) (v : E)
    (hpos : ∀ z, 0 < 1 + fderiv ℝ σ z v) {M : ℝ} (hM : ∀ z, |σ z| ≤ M) :
    ∃ φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ∀ z, φ z = z + σ z • v := by
  have hd : Differentiable ℝ σ := hσ.differentiable (by simp)
  have hf : ContDiff ℝ ∞ fun z => z + σ z • v := contDiff_id.add (hσ.smul contDiff_const)
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    hf.contMDiff ⟨injective hd v hpos, surjective hσ.continuous v hM⟩ fun z => by
      rw [mfderiv_eq_fderiv]
      exact bijective_fderiv hd v z (hpos z).ne'
  exact ⟨φ, fun z => congrFun hφ z⟩

/-- **A family of scaled shears is a diffeomorphism of the product with the line.**  If `σ` is
smooth and bounded with `|∂ᵥσ| ≤ κ < 1` everywhere and `θ` is a smooth function on the line with
values in `[0, 1]`, the map `(u, z) ↦ (u, z + (θ u * σ z) • v)` is a diffeomorphism of
`ℝ × E`. -/
theorem exists_diffeomorph_prod [CompleteSpace E] (hσ : ContDiff ℝ ∞ σ) (v : E) {κ : ℝ}
    (hκ : κ < 1) (hd : ∀ z, |fderiv ℝ σ z v| ≤ κ) {M : ℝ} (hM : ∀ z, |σ z| ≤ M) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθ01 : ∀ u, θ u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ φ : (ℝ × E) ≃ₘ^∞⟮𝓘(ℝ, ℝ × E), 𝓘(ℝ, ℝ × E)⟯ (ℝ × E),
      ∀ z, φ z = (z.1, z.2 + (θ z.1 * σ z.2) • v) := by
  have hs : ContDiff ℝ ∞ fun z : ℝ × E => θ z.1 * σ z.2 :=
    (hθ.comp contDiff_fst).mul (hσ.comp contDiff_snd)
  have hpos : ∀ z : ℝ × E,
      0 < 1 + fderiv ℝ (fun z : ℝ × E => θ z.1 * σ z.2) z ((0 : ℝ), v) := by
    intro z
    rw [fderiv_apply_eq_deriv (hs.differentiable (by simp))]
    have h1 : (fun t : ℝ => θ (z + t • ((0 : ℝ), v)).1 * σ (z + t • ((0 : ℝ), v)).2) =
        fun t : ℝ => θ z.1 * σ (z.2 + t • v) := by
      funext t
      simp
    rw [h1, deriv_const_mul_field, ← fderiv_apply_eq_deriv (hσ.differentiable (by simp))]
    have h2 := abs_le.1 (hd z.2)
    nlinarith [(hθ01 z.1).1, (hθ01 z.1).2, h2.1, h2.2]
  have hbd : ∀ z : ℝ × E, |θ z.1 * σ z.2| ≤ |M| := by
    intro z
    rw [abs_mul, abs_of_nonneg (hθ01 z.1).1]
    calc θ z.1 * |σ z.2| ≤ 1 * |σ z.2| := by gcongr; exact (hθ01 z.1).2
      _ = |σ z.2| := one_mul _
      _ ≤ M := hM z.2
      _ ≤ |M| := le_abs_self M
  obtain ⟨φ, hφ⟩ := exists_diffeomorph hs ((0 : ℝ), v) hpos hbd
  exact ⟨φ, fun z => by rw [hφ z]; exact Prod.ext (by simp) (by simp)⟩

end DirectionalShear
