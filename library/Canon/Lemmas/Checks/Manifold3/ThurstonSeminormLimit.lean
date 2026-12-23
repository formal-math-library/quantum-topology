/-
The Thurston seminorm of a real class as a limit of norms of integral classes.
-/
import Canon.Lemmas.GroupTheory.HomLattice
import Canon.Manifold3.ThurstonSeminorm
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Thurston seminorm by rays and continuity

Thurston's norm is given on integral classes.  It is extended to rational classes by linearity on
the rays from the origin and to real classes by continuity.  For a finitely generated fundamental
group, a seminorm extends the Thurston norm in the sense of `Manifold3.IsThurstonSeminorm` exactly
when it is this extension.

* `Checks.ThurstonSeminorm.exists_tendsto_div`: every real class is a limit of rational ones.
* `Checks.ThurstonSeminorm.isThurstonSeminorm_iff_tendsto`: the value at a limit of the rational
  classes `φₖ / nₖ` is the limit of the numbers `x(φₖ) / nₖ`.
-/

open Filter Topology Manifold3

namespace Checks.ThurstonSeminorm

variable {N : Type*} [TopologicalSpace N] {x₀ : N}

/-- If the fundamental group is finitely generated, there are finitely many loops `g i` and integral
classes `e i` such that a real class is the combination of the `e i` with its values at the `g i` as
coefficients. -/
theorem exists_dual_classes [Group.FG (FundamentalGroup N x₀)] :
    ∃ (n : ℕ) (g : Fin n → FundamentalGroup N x₀)
      (e : Fin n → (FundamentalGroup N x₀ →* Multiplicative ℤ)),
      ∀ v : RealFirstCohomology N x₀, v = ∑ i, v (Additive.ofMul (g i)) • realClass (e i) := by
  have : Group.FG (Abelianization (FundamentalGroup N x₀)) := QuotientGroup.fg _
  obtain ⟨n, h, e, -, hf⟩ :=
    AddMonoidHom.exists_dual_family (Additive (Abelianization (FundamentalGroup N x₀)))
  choose g hg using fun i ↦ QuotientGroup.mk_surjective (h i).toMul
  refine ⟨n, g, fun i ↦ (AddMonoidHom.toMultiplicativeRight (e i)).comp Abelianization.of,
    fun v ↦ ?_⟩
  have hv : ∀ x : FundamentalGroup N x₀, MonoidHom.toAdditiveLeft
      (Abelianization.lift (AddMonoidHom.toMultiplicativeRight v))
      (Additive.ofMul (Abelianization.of x)) = v (Additive.ofMul x) := fun _ ↦ rfl
  have hg' : ∀ i, Additive.ofMul (Abelianization.of (g i)) = h i := fun i ↦ hg i
  refine AddMonoidHom.ext fun x ↦ ?_
  rw [AddMonoidHom.finsetSum_apply]
  refine ((hv x.toMul).symm.trans (hf ℝ _ _)).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← hg', hv, zsmul_eq_mul, mul_comm]
  rfl

/-- The rational classes are dense in the real ones: every real class is the limit of classes
`φₖ / nₖ` with `φₖ` integral. -/
theorem exists_tendsto_div [Group.FG (FundamentalGroup N x₀)] (v : RealFirstCohomology N x₀) :
    ∃ (φ : ℕ → (FundamentalGroup N x₀ →* Multiplicative ℤ)) (n : ℕ → ℕ), (∀ k, n k ≠ 0) ∧
      ∀ γ, Tendsto (fun k ↦ realClass (φ k) γ / n k) atTop (𝓝 (v γ)) := by
  obtain ⟨m, g, e, he⟩ := exists_dual_classes (N := N) (x₀ := x₀)
  refine ⟨fun k ↦ ∏ i, e i ^ ⌊v (Additive.ofMul (g i)) * (k + 1 : ℕ)⌋, fun k ↦ k + 1,
    fun k ↦ k.succ_ne_zero, fun γ ↦ ?_⟩
  have h1 : ∀ k : ℕ,
      realClass (∏ i, e i ^ ⌊v (Additive.ofMul (g i)) * (k + 1 : ℕ)⌋) γ / (k + 1 : ℕ) =
        ∑ i, (⌊v (Additive.ofMul (g i)) * (k + 1 : ℕ)⌋ : ℝ) / (k + 1 : ℕ) * realClass (e i) γ := by
    intro k
    have h (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
        realClass φ γ = ((φ γ.toMul).toAdd : ℝ) := rfl
    simp only [h, MonoidHom.finsetProd_apply, toAdd_prod, MonoidHom.zpow_apply, toAdd_zpow,
      smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.sum_div, div_mul_eq_mul_div]
  have h2 : v γ = ∑ i, v (Additive.ofMul (g i)) * realClass (e i) γ := by
    conv_lhs => rw [he v]
    rw [AddMonoidHom.finsetSum_apply]
    rfl
  have h3 : ∀ a : ℝ, Tendsto (fun k : ℕ ↦ (⌊a * (k + 1 : ℕ)⌋ : ℝ) / (k + 1 : ℕ)) atTop (𝓝 a) := by
    intro a
    have h0 : Tendsto (fun k : ℕ ↦ a - 1 / ((k : ℝ) + 1)) atTop (𝓝 a) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun k ↦ ?_) fun k ↦ ?_
    · have hk : (0 : ℝ) < k + 1 := by positivity
      have := (Int.sub_one_lt_floor (a * (k + 1 : ℕ))).le
      push_cast at this ⊢
      rw [le_div_iff₀ hk, sub_mul, one_div_mul_cancel hk.ne']
      exact this
    · have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      exact (div_le_iff₀ hk).2 (Int.floor_le _)
  rw [h2]
  simp only [h1]
  exact tendsto_finsetSum _ fun i _ ↦ (h3 _).mul_const _

/-- A seminorm extends the Thurston norm exactly when the norm is finite on integral classes and
the seminorm is its extension by linearity on rays and by continuity: its value at a real class `v`
is the limit of `x(φₖ) / nₖ` for all integral classes `φₖ` and numbers `nₖ` with `φₖ / nₖ → v`. -/
theorem isThurstonSeminorm_iff_tendsto [Group.FG (FundamentalGroup N x₀)]
    (p : Seminorm ℝ (RealFirstCohomology N x₀)) :
    IsThurstonSeminorm p ↔
      (∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, thurstonNormOfHom φ ≠ ⊤) ∧
        ∀ (v : RealFirstCohomology N x₀) (φ : ℕ → (FundamentalGroup N x₀ →* Multiplicative ℤ))
          (n : ℕ → ℕ), (∀ k, n k ≠ 0) →
          (∀ γ, Tendsto (fun k ↦ realClass (φ k) γ / n k) atTop (𝓝 (v γ))) →
            Tendsto (fun k ↦ ((thurstonNormOfHom (φ k)).toNat : ℝ) / n k) atTop (𝓝 (p v)) := by
  constructor
  · intro h
    refine ⟨fun φ hφ ↦ ?_, fun v φ n _ hv ↦ ?_⟩
    · obtain ⟨m, hm, -⟩ := h φ
      simp [hφ] at hm
    · obtain ⟨m, g, e, he⟩ := exists_dual_classes (N := N) (x₀ := x₀)
      have h1 : ∀ k, ((thurstonNormOfHom (φ k)).toNat : ℝ) / n k =
          p ((n k : ℝ)⁻¹ • realClass (φ k)) := by
        intro k
        obtain ⟨c, hc, hp⟩ := h (φ k)
        rw [map_smul_eq_mul, hp, hc]
        simp [div_eq_inv_mul]
      have h2 : ∀ k, ‖p ((n k : ℝ)⁻¹ • realClass (φ k)) - p v‖ ≤
          ∑ i, |realClass (φ k) (Additive.ofMul (g i)) / n k - v (Additive.ofMul (g i))| *
            p (realClass (e i)) := by
        intro k
        refine (abs_sub_map_le_sub p _ _).trans ?_
        conv_lhs => rw [he ((n k : ℝ)⁻¹ • realClass (φ k) - v)]
        refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans
          (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [map_smul_eq_mul, Real.norm_eq_abs]
        refine le_of_eq (congrArg (fun a : ℝ ↦ |a - _| * _) ?_)
        exact (div_eq_inv_mul _ _).symm
      simp only [h1]
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k ↦ norm_nonneg _) h2 ?_)
      rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin m)))]
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hv (Additive.ofMul (g i)))).mul_const
        (p (realClass (e i))))
  · rintro ⟨hfin, h⟩ φ
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (hfin φ)
    refine ⟨m, hm.symm, ?_⟩
    have h1 := h (realClass φ) (fun _ ↦ φ) (fun _ ↦ 1) (fun _ ↦ one_ne_zero) fun γ ↦ by simp
    simpa [← hm] using tendsto_nhds_unique h1 tendsto_const_nhds

end Checks.ThurstonSeminorm
