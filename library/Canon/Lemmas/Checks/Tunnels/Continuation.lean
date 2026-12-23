/-
Continuation of a function along tunnels.
-/
import Canon.Lemmas.Checks.Tunnels.ThinTunnels
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Continuation of a function along tunnels

## Main results

* `Checks.Tunnels.exists_growsAt`: a function near a set which grows at the ends of tunnels attached
  to the set continues along the tunnels, and grows away from their axes.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.Tunnels

open Manifold3.TunnelFilling

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **Continuation along tunnels.**  A function near a set which grows at the ends of tunnels
continues along the tunnels. -/
theorem exists_growsAt {ι : Type*} [Finite ι] {S : Set M} {φ : ι → E3 → M}
    (hφ : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ i) ∧ Injective (φ i))
    (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hS : ∀ i, φ i ⁻¹' S = {q | 1 ≤ |q 2|}) {g : M → ℝ} {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hg : ∀ i q, q 0 ^ 2 + q 1 ^ 2 ≤ 4 → 1 - η ≤ |q 2| → |q 2| ≤ 1 → GrowsAt g (φ i) q) :
    ∃ L : M → ℝ, (∀ x ∈ S, L =ᶠ[𝓝 x] g) ∧
      ∀ i q, q 0 ^ 2 + q 1 ^ 2 ≤ 1 → |q 2| ≤ 1 → GrowsAt L (φ i) q := by
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  set δ : ℝ := (1 - η / 3) ^ 2 - (1 - η / 2) ^ 2
  have hδ : 0 < δ := by simp only [δ]; nlinarith
  set κ : ℝ → ℝ := fun z => s (((1 - η / 3) ^ 2 - z ^ 2) / δ)
  have hκ1 : ∀ z, |z| ≤ 1 - η / 2 → κ z = 1 := fun z hz => by
    refine Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 ?_)
    simp only [δ]
    nlinarith [sq_abs z, abs_nonneg z]
  have hκ0 : ∀ z, 1 - η / 3 ≤ |z| → κ z = 0 := fun z hz => by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hδ.le)
    nlinarith [sq_abs z, abs_nonneg z]
  set R : E3 → ℝ := fun q => q 0 ^ 2 + q 1 ^ 2
  set θ : E3 → ℝ := fun q => κ (q 2) * (1 - s ((R q - 2) / 2))
  have hθ1 : ∀ q, R q ≤ 2 → θ q = κ (q 2) := fun q hq => by
    have h1 : s ((R q - 2) / 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [θ, h1, sub_zero, mul_one]
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hR : ContDiff ℝ ∞ R := ((hc 0).pow 2).add ((hc 1).pow 2)
  have hκs : ContDiff ℝ ∞ κ := hs.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const δ)
  have hθ : ContDiff ℝ ∞ θ := (hκs.comp (hc 2)).mul
    (contDiff_const.sub (hs.comp ((hR.sub contDiff_const).div_const 2)))
  -- the function on the manifold
  set Φ : ι × E3 → M := fun p => φ p.1 p.2
  have hΦ : Injective Φ := by
    rintro ⟨i, q⟩ ⟨j, q'⟩ h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (mem_range_self q) ((show φ i q = φ j q' from h) ▸
        mem_range_self q')
    exact congrArg (Prod.mk i) ((hφ i).2 h)
  set L : M → ℝ := extend Φ (fun p => (1 - θ p.2) * g (Φ p) + θ p.2 * R p.2) g
  have hL : ∀ i q, L (φ i q) = (1 - θ q) * g (φ i q) + θ q * R q := fun i q =>
    hΦ.extend_apply _ g (i, q)
  have hL' : ∀ x, (∀ i q, φ i q = x → θ q = 0) → L x = g x := fun x hx => by
    by_cases h : ∃ p, Φ p = x
    · obtain ⟨⟨i, q⟩, rfl⟩ := h
      rw [hL, hx i q rfl]
      ring
    · exact extend_apply' _ _ _ h
  refine ⟨L, fun x hx => ?_, fun i q hq hz => ?_⟩
  · set Z : Set E3 := {q | R q ≤ 4 ∧ |q 2| ≤ 1 - η / 3}
    have hZ : IsCompact Z := by
      refine (isCompact_closedBall (0 : E3) 3).of_isClosed_subset ?_ ?_
      · exact (isClosed_le hR.continuous continuous_const).inter
          (isClosed_le (hc 2).continuous.abs continuous_const)
      · rintro q ⟨hr, hz⟩
        rw [mem_closedBall_zero_iff, ← abs_of_nonneg (norm_nonneg q),
          ← abs_of_pos (three_pos (α := ℝ)), ← sq_le_sq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three]
        simp only [R] at hr
        nlinarith [sq_abs (q 2), abs_nonneg (q 2)]
    have hU : IsOpen (⋃ i, φ i '' Z)ᶜ := (isClosed_iUnion_of_finite fun i =>
      (hZ.image (hφ i).1.contMDiff.continuous).isClosed).isOpen_compl
    have hxU : x ∈ (⋃ i, φ i '' Z)ᶜ := fun h => by
      obtain ⟨i, q, ⟨-, h1⟩, rfl⟩ := mem_iUnion.1 h
      have h2 : 1 ≤ |q 2| := (Set.ext_iff.1 (hS i) q).1 hx
      linarith
    filter_upwards [hU.mem_nhds hxU] with y hy
    refine hL' y fun i q h => ?_
    by_contra h0
    refine hy (mem_iUnion.2 ⟨i, q, ⟨?_, ?_⟩, h⟩)
    · by_contra! h1
      exact h0 (mul_eq_zero_of_right _ (sub_eq_zero.2
        (Real.smoothTransition.one_of_one_le (by linarith)).symm))
    · by_contra! h1
      exact h0 (mul_eq_zero_of_left (hκ0 _ h1.le) _)
  · have hb : Bijective (mfderiv (𝓡 3) (𝓡 3) (φ i) q) :=
      (((hφ i).1 q).mfderivToContinuousLinearEquiv (by simp)).bijective
    have ht : Tendsto (fun r : ℝ => thin r q) (𝓝 1) (𝓝 q) :=
      (continuous_thin.comp (continuous_id.prodMk continuous_const)).tendsto' 1 q (thin_one q)
    have hRt : ∀ r, R (thin r q) = r ^ 2 * R q := fun r => by
      simp only [R, thin]
      simp
      ring
    have hR0 : q 0 ≠ 0 ∨ q 1 ≠ 0 → 0 < R q := fun h => by
      simp only [R]
      rcases h with h | h <;> positivity
    have hq2 : ∀ᶠ q' in 𝓝 q, R q' < 2 :=
      hR.continuous.continuousAt.eventually (eventually_lt_nhds (hq.trans_lt one_lt_two))
    have hRd : HasDerivAt (fun r : ℝ => r ^ 2 * R q) (2 * R q) 1 :=
      ((hasDerivAt_pow 2 (1 : ℝ)).mul_const _).congr_deriv (by simp)
    rcases lt_or_ge |q 2| (1 - η / 2) with h | h
    · have h1 : ∀ᶠ q' in 𝓝 q, L (φ i q') = R q' := by
        filter_upwards [hq2, (hc 2).continuous.abs.continuousAt.eventually (eventually_lt_nhds h)]
          with q' h2 h3
        rw [hL, hθ1 _ h2.le, hκ1 _ (le_of_lt h3)]
        ring
      refine ⟨Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hφ i).1.contMDiff.contMDiffAt hb
        hR.contMDiff.contMDiffAt h1, fun h0 h0' => ?_, fun h0 => ⟨?_, 2 * R q, ?_, ?_⟩⟩
      · rw [h1.self_of_nhds]
        simp [R, h0, h0']
      · rw [h1.self_of_nhds]
        exact hR0 h0
      · exact mul_pos two_pos (hR0 h0)
      · refine hRd.congr_of_eventuallyEq ?_
        filter_upwards [ht.eventually h1] with r hr
        rw [hr, hRt]
    · obtain ⟨g1, g2, g3⟩ := hg i q (hq.trans (by norm_num)) (by linarith) hz
      have hκ' : 0 ≤ κ (q 2) ∧ κ (q 2) ≤ 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      refine ⟨Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hφ i).1.contMDiff.contMDiffAt hb
        (((contDiff_const.sub hθ).contMDiff.contMDiffAt.mul (g1.comp q
          (hφ i).1.contMDiff.contMDiffAt)).add (hθ.mul hR).contMDiff.contMDiffAt)
        (Eventually.of_forall (hL i)), fun h0 h0' => ?_, fun h0 => ?_⟩
      · rw [hL, g2 h0 h0']
        simp [R, h0, h0']
      · obtain ⟨h1, d, hd, h2⟩ := g3 h0
        have h3 := hR0 h0
        refine ⟨?_, (1 - κ (q 2)) * d + κ (q 2) * (2 * R q), ?_, ?_⟩
        · rw [hL, hθ1 _ (by linarith [hq2.self_of_nhds])]
          rcases hκ'.2.eq_or_lt with h4 | h4
          · rw [h4]
            linarith
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h4) h1) (mul_nonneg hκ'.1 h3.le)
        · rcases hκ'.2.eq_or_lt with h4 | h4
          · rw [h4]
            linarith
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h4) hd)
              (mul_nonneg hκ'.1 (by linarith))
        · refine ((h2.const_mul _).add (hRd.const_mul _)).congr_of_eventuallyEq ?_
          filter_upwards [ht.eventually hq2] with r hr
          rw [hL, hθ1 _ (le_of_lt hr), hRt]
          rfl

end Checks.Tunnels
