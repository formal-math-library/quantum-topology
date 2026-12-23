import Canon.Export.FiniteType.KZHolonomy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Solutions of the reduced equation at elements of a nilpotent ideal

When the two elements lie in a two-sided ideal some power of which vanishes, a solution on the
unit interval is fixed by its normalised limit at an end, so the holonomy is unique.

## Main results

* `Export.IsKZHolonomy.unique`
-/

noncomputable section

open Filter Set

open scoped Topology

namespace Export

variable {A : Type*} [Ring A] [Algebra ℂ A] {I : Ideal A} {a b : A}

/-- A power `t ^ c` is one modulo an ideal that holds `c`. -/
theorem logPower_sub_one_mem [I.IsTwoSided] [Nontrivial A] {c : A} (hn : IsNilpotent c)
    (hc : c ∈ I) (t : ℝ) : logPower c t - 1 ∈ I := by
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (pos_nilpotencyClass_iff.2 hn).ne'
  rw [logPower, hn', Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [pow_succ c, Algebra.smul_def]
  exact I.mul_mem_left _ (I.mul_mem_left _ hc)

/-- A solution with vanishing normalised limit at an end is zero. -/
theorem eq_zero_of_tendsto_zero [I.IsTwoSided] {m : ℕ} (hI : I ^ m = ⊥) (ha : a ∈ I) (hb : b ∈ I)
    {D q : ℝ → A} (hD : IsKZSolutionOnUnitInterval a b D) (hq : ∀ t, q t - 1 ∈ I)
    {F : Filter ℝ} [F.NeBot] (hF : Ioo (0 : ℝ) 1 ∈ F)
    (hlim : ∀ ℓ : Module.Dual ℂ A, Tendsto (fun t => ℓ (q t * D t)) F (𝓝 0))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : D t = 0 := by
  suffices h : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, D s ∈ (I ^ j).restrictScalars ℂ by
    have := h m t ht
    rwa [Submodule.restrictScalars_mem, hI, Submodule.mem_bot] at this
  intro j
  induction j with
  | zero => intro s _; simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ j ih =>
    intro s hs
    by_contra hne
    obtain ⟨ℓ, hℓ, hker⟩ := Submodule.exists_le_ker_of_notMem hne
    have hmul : ∀ {r : A} {y : A}, r ∈ I → y ∈ (I ^ j).restrictScalars ℂ → ℓ (r * y) = 0 :=
      fun {r y} hr hy => hker (by
        rw [Submodule.restrictScalars_mem] at *
        rw [Ideal.IsTwoSided.pow_succ]
        exact Ideal.mul_mem_mul hr hy)
    have hcoef : ∀ u : ℝ, (u : ℂ)⁻¹ • a + ((u : ℂ) - 1)⁻¹ • b ∈ I.restrictScalars ℂ := fun u =>
      add_mem (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hD u hu ℓ).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hD u hu ℓ).deriv, hmul (hcoef u) (ih u hu)]; rfl)
    have he : (fun u => ℓ (q u * D u)) =ᶠ[F] fun _ => c := eventually_of_mem hF fun u hu => by
      have h0 := hmul (hq u) (ih u hu)
      rw [sub_mul, one_mul, map_sub, sub_eq_zero] at h0
      exact h0.trans (hc u hu)
    have hc0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds ((hlim ℓ).congr' he)
    exact hℓ ((hc s hs).trans hc0)

/-- Two solutions with one normalised limit at an end agree. -/
theorem eq_of_tendsto_one [I.IsTwoSided] {m : ℕ} (hI : I ^ m = ⊥) (ha : a ∈ I) (hb : b ∈ I)
    {G H q : ℝ → A} (hG : IsKZSolutionOnUnitInterval a b G)
    (hH : IsKZSolutionOnUnitInterval a b H) (hq : ∀ t, q t - 1 ∈ I)
    {F : Filter ℝ} [F.NeBot] (hF : Ioo (0 : ℝ) 1 ∈ F)
    (lG : ∀ ℓ : Module.Dual ℂ A, Tendsto (fun t => ℓ (q t * G t)) F (𝓝 (ℓ 1)))
    (lH : ∀ ℓ : Module.Dual ℂ A, Tendsto (fun t => ℓ (q t * H t)) F (𝓝 (ℓ 1)))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : G t = H t := by
  refine sub_eq_zero.1 (eq_zero_of_tendsto_zero hI ha hb (D := fun s => G s - H s)
    (fun u hu ℓ => ?_) hq hF (fun ℓ => ?_) ht)
  · simp only [map_sub, mul_sub]
    exact (hG u hu ℓ).sub (hH u hu ℓ)
  · simpa [mul_sub, map_sub] using (lG ℓ).sub (lH ℓ)

/-- The holonomy at elements of a nilpotent ideal is unique. -/
theorem IsKZHolonomy.unique [I.IsTwoSided] {m : ℕ} (hI : I ^ m = ⊥) (ha : a ∈ I) (hb : b ∈ I)
    {Φ Ψ : A} (h : IsKZHolonomy a b Φ) (h' : IsKZHolonomy a b Ψ) : Φ = Ψ := by
  nontriviality A
  obtain ⟨na, nb, G₀, G₁, h₀, h₁, l₀, l₁, e⟩ := h
  obtain ⟨-, -, H₀, H₁, k₀, k₁, m₀, m₁, e'⟩ := h'
  have e₀ := fun {t} (ht : t ∈ Ioo (0 : ℝ) 1) => eq_of_tendsto_one hI ha hb h₀ k₀
    (fun t => logPower_sub_one_mem na.neg (I.neg_mem ha) t) (Ioo_mem_nhdsGT one_pos) l₀ m₀ ht
  have e₁ := fun {t} (ht : t ∈ Ioo (0 : ℝ) 1) => eq_of_tendsto_one hI ha hb h₁ k₁
    (fun t => logPower_sub_one_mem nb.neg (I.neg_mem hb) (1 - t)) (Ioo_mem_nhdsLT one_pos)
    l₁ m₁ ht
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => ?_
  have hev : (fun t => (ℓ.comp (LinearMap.mulRight ℂ (Φ - Ψ))) (logPower (-b) (1 - t) * G₁ t))
      =ᶠ[𝓝[<] 1] fun _ => 0 := eventually_of_mem (Ioo_mem_nhdsLT one_pos) fun t ht => by
    have h1 : G₁ t * (Φ - Ψ) = 0 := by
      rw [mul_sub, ← e t ht, e₀ ht, e' t ht, ← e₁ ht, sub_self]
    simp [mul_assoc, h1]
  have := tendsto_nhds_unique tendsto_const_nhds
    ((l₁ (ℓ.comp (LinearMap.mulRight ℂ (Φ - Ψ)))).congr' hev)
  simpa using this.symm

end Export
