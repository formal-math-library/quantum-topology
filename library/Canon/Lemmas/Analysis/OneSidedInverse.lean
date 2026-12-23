import Canon.Lemmas.Analysis.ParametricInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Sign.Defs

/-!
# Inverses of maps that keep a wall

A smooth map of `ℝ³`, with parameters, that is the identity on the wall and has a positive
derivative across it keeps the sides of the wall, and so does its inverse.

## Main results

* `OneSided.le_fderiv_up`: a bound for the derivative from one side.
* `OneSided.exists_inverse`: the inverse.
-/

open Set Filter Topology
open scoped ContDiff

namespace OneSided

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The direction across the wall. -/
abbrev up : (Fin 3 → ℝ) := Pi.single 2 1

variable {G : (Fin 3 → ℝ) × V → Fin 3 → ℝ} {z₀ : (Fin 3 → ℝ) × V}

/-- The derivative along a line across the wall. -/
theorem hasDerivAt_line {z : (Fin 3 → ℝ) × V} {r : ℝ}
    (hG : DifferentiableAt ℝ G (z + r • (up, 0))) :
    HasDerivAt (fun r : ℝ => G (z + r • (up, 0)) 2) (fderiv ℝ G (z + r • (up, 0)) (up, 0) 2) r := by
  have h1 : HasDerivAt (fun r : ℝ => z + r • ((up, 0) : (Fin 3 → ℝ) × V)) (up, 0) r := by
    simpa using ((hasDerivAt_id r).smul_const ((up, 0) : (Fin 3 → ℝ) × V)).const_add z
  exact hasDerivAt_pi.1 (hG.hasFDerivAt.comp_hasDerivAt r h1) 2

/-- On a side of the wall a map grows at least in proportion to the height, so its derivative across
the wall is positive. -/
theorem le_fderiv_up (hG : DifferentiableAt ℝ G z₀) (h0 : G z₀ 2 = 0) {s : ℤˣ} {ε : ℝ}
    (hε : ∀ᶠ r in 𝓝[>] (0 : ℝ), ε * r ≤ (s : ℤ) * G (z₀ + ((s : ℤ) * r : ℝ) • (up, 0)) 2) :
    ε ≤ fderiv ℝ G z₀ (up, 0) 2 := by
  have hs : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
  have hz : z₀ + ((s : ℤ) * (0 : ℝ) : ℝ) • ((up, 0) : (Fin 3 → ℝ) × V) = z₀ := by simp
  have h2 : HasDerivAt (fun r : ℝ => (s : ℤ) * G (z₀ + ((s : ℤ) * r : ℝ) • (up, 0)) 2)
      (fderiv ℝ G z₀ (up, 0) 2) 0 := by
    have h3 := (hasDerivAt_line (z := z₀) (r := (s : ℤ) * (0 : ℝ)) (hz.symm ▸ hG)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul ((s : ℤ) : ℝ))
    refine (h3.const_mul ((s : ℤ) : ℝ)).congr_deriv ?_
    rw [hz, mul_one, mul_comm (fderiv ℝ G z₀ (up, 0) 2), ← mul_assoc, hs, one_mul]
  refine ge_of_tendsto (b := ε) (x := 𝓝[>] (0 : ℝ))
    (h2.tendsto_slope.mono_left (nhdsWithin_mono _ fun r hr => ne_of_gt hr)) ?_
  filter_upwards [hε, self_mem_nhdsWithin] with r hr hr0
  rwa [slope_def_field, hz, h0, mul_zero, sub_zero, sub_zero, le_div_iff₀ hr0]

/-- A map that takes the wall to itself and has a positive derivative across it keeps the sides. -/
theorem eventually_sign_eq (hG : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ G z) (h0 : z₀.1 2 = 0)
    (hw : ∀ᶠ z in 𝓝 z₀, z.1 2 = 0 → G z 2 = 0) (hpos : 0 < fderiv ℝ G z₀ (up, 0) 2) :
    ∀ᶠ z in 𝓝 z₀, SignType.sign (G z 2) = SignType.sign (z.1 2) := by
  have hd : ∀ᶠ z in 𝓝 z₀, 0 < fderiv ℝ G z (up, 0) 2 := by
    have h1 : ContinuousAt (fun z => fderiv ℝ G z (up, 0) 2) z₀ :=
      (continuous_apply 2).continuousAt.comp
        ((hG.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
          continuousAt_const)
    exact h1.eventually (lt_mem_nhds hpos)
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 (hG.and (hw.and hd))
  filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
  let z' : (Fin 3 → ℝ) × V := (Function.update z.1 2 0, z.2)
  have hz' : z' + z.1 2 • (up, 0) = z := by
    refine Prod.ext (funext fun i => ?_) (by simp [z'])
    by_cases hi : i = 2
    · subst hi
      simp [z']
    · simp [z', hi]
  have hz'r : z' ∈ Metric.ball z₀ r := by
    refine Metric.mem_ball.2 (lt_of_le_of_lt ?_ (Metric.mem_ball.1 hz))
    refine max_le_max ((dist_pi_le_iff dist_nonneg).2 fun i => ?_) le_rfl
    by_cases hi : i = 2
    · subst hi
      simp [z', h0]
    · simpa [z', hi] using dist_le_pi_dist z.1 z₀.1 i
  let D : Set ℝ := {u | z' + u • ((up, 0) : (Fin 3 → ℝ) × V) ∈ Metric.ball z₀ r}
  have hD : Convex ℝ D := by
    have := (convex_ball z₀ r).affine_preimage (AffineMap.lineMap z' (z' + (up, 0)) : ℝ →ᵃ[ℝ] _)
    refine (congrArg (Convex ℝ) (Set.ext fun u => ?_)).mp this
    simp [D, AffineMap.lineMap_apply, add_comm]
  have hmono : StrictMonoOn (fun u : ℝ => G (z' + u • (up, 0)) 2) D := by
    have h1 : ∀ u ∈ D, HasDerivAt (fun u : ℝ => G (z' + u • (up, 0)) 2)
        (fderiv ℝ G (z' + u • (up, 0)) (up, 0) 2) u := fun u hu =>
      hasDerivAt_line ((H _ hu).1.differentiableAt (by simp))
    refine strictMonoOn_of_deriv_pos hD (fun u hu => (h1 u hu).continuousAt.continuousWithinAt)
      fun u hu => ?_
    have hu' : u ∈ D := interior_subset hu
    rw [(h1 u hu').deriv]
    exact (H _ hu').2.2
  have h0D : (0 : ℝ) ∈ D := by
    refine mem_ofPred.2 ?_
    rwa [zero_smul, add_zero]
  have hzD : z.1 2 ∈ D := by
    refine mem_ofPred.2 ?_
    rwa [hz']
  have hg0 : G (z' + (0 : ℝ) • (up, 0)) 2 = 0 := by
    rw [zero_smul, add_zero]
    exact (H _ hz'r).2.1 (by simp [z'])
  rcases lt_trichotomy (z.1 2) 0 with h | h | h
  · have := hmono hzD h0D h
    beta_reduce at this
    rw [hz', hg0] at this
    rw [sign_neg h, sign_neg this]
  · rw [h, (H z hz).2.1 h]
  · have := hmono h0D hzD h
    beta_reduce at this
    rw [hz', hg0] at this
    rw [sign_pos h, sign_pos this]

/-- **The inverse of a map that is the identity on the wall** and has a positive derivative across
it. -/
theorem exists_inverse [CompleteSpace V] (hG : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ G z)
    (h0 : z₀.1 2 = 0) (hw : ∀ᶠ z in 𝓝 z₀, z.1 2 = 0 → G z = z.1)
    (hpos : 0 < fderiv ℝ G z₀ (up, 0) 2) : ∃ K : (Fin 3 → ℝ) × V → Fin 3 → ℝ,
      (∀ᶠ w in 𝓝 z₀, ContDiffAt ℝ ∞ K w) ∧ (∀ᶠ w in 𝓝 z₀, G (K w, w.2) = w.1) ∧
        (∀ᶠ z in 𝓝 z₀, K (G z, z.2) = z.1) ∧
          ∀ᶠ w in 𝓝 z₀, SignType.sign (K w 2) = SignType.sign (w.1 2) := by
  have hd : HasFDerivAt G (fderiv ℝ G z₀) z₀ :=
    (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hwall : ∀ a : Fin 3 → ℝ, a 2 = 0 → fderiv ℝ G z₀ (a, 0) = a := fun a ha => by
    have h1 : HasDerivAt (fun r : ℝ => z₀ + r • ((a, 0) : (Fin 3 → ℝ) × V)) (a, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, 0) : (Fin 3 → ℝ) × V)).const_add z₀
    have hz : z₀ + (0 : ℝ) • ((a, 0) : (Fin 3 → ℝ) × V) = z₀ := by simp
    have hd' : HasFDerivAt G (fderiv ℝ G z₀) (z₀ + (0 : ℝ) • (a, 0)) := by rwa [hz]
    have h2 : HasDerivAt (fun r : ℝ => G (z₀ + r • (a, 0))) (fderiv ℝ G z₀ (a, 0)) 0 :=
      hd'.comp_hasDerivAt (0 : ℝ) h1
    have h3 : HasDerivAt (fun r : ℝ => z₀.1 + r • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z₀.1
    refine h2.unique (h3.congr_of_eventuallyEq ?_)
    have h4 : Tendsto (fun r : ℝ => z₀ + r • ((a, 0) : (Fin 3 → ℝ) × V)) (𝓝 0) (𝓝 z₀) := by
      have := h1.continuousAt.tendsto
      rwa [hz] at this
    filter_upwards [h4.eventually hw] with r hr
    exact hr (by simp [h0, ha])
  have hadd : ∀ a b : Fin 3 → ℝ, fderiv ℝ G z₀ (a + b, 0) =
      fderiv ℝ G z₀ (a, 0) + fderiv ℝ G z₀ (b, 0) := fun a b => by
    rw [← map_add, Prod.mk_add_mk, add_zero]
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    (fderiv ℝ G z₀ : (Fin 3 → ℝ) × V →ₗ[ℝ] Fin 3 → ℝ) ∘ₗ LinearMap.inl ℝ _ _
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun a ha => by
    have ha' : fderiv ℝ G z₀ (a, 0) = 0 := ha
    have e : a = (a - a 2 • up) + a 2 • up := (sub_add_cancel _ _).symm
    have h1 : (a - a 2 • up : Fin 3 → ℝ) 2 = 0 := by simp
    have h2 : fderiv ℝ G z₀ (a, 0) = a - a 2 • up + a 2 • fderiv ℝ G z₀ (up, 0) := by
      conv_lhs => rw [e]
      rw [hadd, hwall _ h1, ← map_smul, Prod.smul_mk, smul_zero]
    have h3 : a 2 = 0 := by
      have h4 := congrFun (h2.symm.trans ha') 2
      rw [Pi.add_apply, h1, zero_add, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4
      exact (mul_eq_zero.1 h4).resolve_right hpos.ne'
    rw [← hwall a h3, ha']
  have hG0 : G z₀ = z₀.1 := hw.self_of_nhds h0
  have hG0' : (G z₀, z₀.2) = z₀ := Prod.ext hG0 rfl
  obtain ⟨K, hK, hGK, hKG⟩ := exists_contDiffAt_inverse_fst hG
    (show Function.Bijective fun a => fderiv ℝ G z₀ (a, 0) from
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩)
  rw [hG0'] at hK hGK
  refine ⟨K, hK, hGK, hKG, ?_⟩
  have hK0 : (K z₀, z₀.2) = z₀ := Prod.ext ((congrArg K hG0').symm.trans hKG.self_of_nhds) rfl
  have h1 : Tendsto (fun w : (Fin 3 → ℝ) × V => (K w, w.2)) (𝓝 z₀) (𝓝 z₀) := by
    have := hK.self_of_nhds.continuousAt.prodMk continuousAt_snd
    rwa [ContinuousAt, hK0] at this
  filter_upwards [hGK, h1.eventually (eventually_sign_eq hG h0
    (hw.mono fun z hz h => (congrFun (hz h) 2).trans h) hpos)] with w hw' h2
  rw [← h2, hw']

end OneSided
