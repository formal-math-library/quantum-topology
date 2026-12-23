/-
The curve around two punctures of the disc and its half twist.
-/
import Canon.Braid.ExponentSum
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.InnerDisc
import Canon.Lemmas.ConfigurationSpace.DiscBraidIso
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Curves around two punctures

The small circle around two neighbouring punctures is carried by a homeomorphism of the punctured
disc to a simple closed curve around two punctures.  If it is carried to the small circle around two
others, the half twist of the first pair is conjugate to that of the second by the braid of the
homeomorphism.

## Main results

* `Braid.conj_σ_eq_of_image_pairCircle`: the conjugation of the half twists.
-/

noncomputable section

open Metric

namespace Braid

/-- The circle around the punctures `i` and `i + 1` of the disc. -/
def pairCircle (n i : ℕ) : Set (closedBall (0 : ℂ) 1) :=
  {z | ‖(z : ℂ) - standardMid n i‖ = 2 / ((n : ℝ) + 1)}

/-- The part of the disc outside the circle. -/
def outerPart (n i : ℕ) : Set (closedBall (0 : ℂ) 1) :=
  {z | 2 / ((n : ℝ) + 1) < ‖(z : ℂ) - standardMid n i‖}

/-- The boundary of the disc lies outside. -/
theorem mem_outerPart_of_norm_eq_one {n i : ℕ} (hi : i < n - 1) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ = 1) : z ∈ outerPart n i := by
  have h1 := norm_standardMid_add_le hi (le_refl (3 / ((n : ℝ) + 1)))
  have h2 := norm_sub_norm_le (z : ℂ) (standardMid n i)
  have h3 : 2 / ((n : ℝ) + 1) < 3 / ((n : ℝ) + 1) := by gcongr; norm_num
  change 2 / ((n : ℝ) + 1) < ‖(z : ℂ) - standardMid n i‖
  linarith

/-- The part outside is connected. -/
theorem isPreconnected_outerPart {n i : ℕ} (hi : i < n - 1) : IsPreconnected (outerPart n i) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  set m : ℂ := ((standardMid n i : ℝ) : ℂ)
  set ρ : ℝ := 2 / ((n : ℝ) + 1)
  have hρ : 0 < ρ := by positivity
  refine isPreconnected_of_forall (1 : ℂ) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy0 : 0 < ‖(y : ℂ) - m‖ := hρ.trans hy
  have hy1 : ‖(y : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
  -- the ray from `y` away from the centre leaves the disc
  obtain ⟨τ, ⟨hτ0, -⟩, hτ⟩ : (1 : ℝ) ∈ (fun t : ℝ => ‖(y : ℂ) + t * (y - m)‖) ''
      Set.Icc 0 (2 / ‖(y : ℂ) - m‖) := by
    refine intermediate_value_Icc (by positivity) (by fun_prop) ⟨by simpa using hy1, ?_⟩
    have h := norm_sub_le ((y : ℂ) + (2 / ‖(y : ℂ) - m‖ : ℝ) * (y - m)) y
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hy0.ne'] at h
    change 1 ≤ ‖(y : ℂ) + (2 / ‖(y : ℂ) - m‖ : ℝ) * (y - m)‖
    linarith
  simp only at hτ
  refine ⟨segment ℝ (y : ℂ) (y + τ * (y - m)) ∪ sphere 0 1, ?_, Or.inr (by simp),
    Or.inl (left_mem_segment ℝ _ _), ?_⟩
  · rintro z (hz | hz)
    · have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 <|
        (convex_closedBall (0 : ℂ) 1).segment_subset (mem_closedBall_zero_iff.2 hy1)
          (mem_closedBall_zero_iff.2 hτ.le) hz
      refine ⟨⟨z, mem_closedBall_zero_iff.2 hz1⟩, ?_, rfl⟩
      rw [segment_eq_image'] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      have e : (y : ℂ) + θ • (y + τ * (y - m) - y) - m = ((1 + θ * τ : ℝ) : ℂ) * (y - m) := by
        rw [Complex.real_smul]
        push_cast
        ring
      have h0 : 0 ≤ θ * τ := mul_nonneg hθ.1 hτ0
      change ρ < ‖(y : ℂ) + θ • (y + τ * (y - m) - y) - m‖
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hy.trans_le (le_mul_of_one_le_left hy0.le (by linarith))
    · have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      exact ⟨⟨z, mem_closedBall_zero_iff.2 hz1.le⟩, mem_outerPart_of_norm_eq_one hi hz1, rfl⟩
  · refine IsPreconnected.union ((y : ℂ) + τ * (y - m)) (right_mem_segment ℝ _ _)
      (mem_sphere_zero_iff_norm.2 hτ) (convex_segment _ _).isPreconnected
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _)

/-- A homeomorphism that carries the circle of one pair to that of another carries the part outside
the first into the part outside the second. -/
theorem apply_mem_outerPart {n i j : ℕ} (hi : i < n - 1) (hj : j < n - 1)
    {g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (hfix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = z)
    (hg : g '' pairCircle n i = pairCircle n j) {z : closedBall (0 : ℂ) 1} (hz : z ∈ outerPart n i) :
    g z ∈ outerPart n j := by
  have hc : IsPreconnected (g '' outerPart n i) :=
    (isPreconnected_outerPart hi).image _ g.continuous.continuousOn
  have ho : IsOpen (outerPart n j) := isOpen_lt continuous_const (by fun_prop)
  have ho' : IsOpen {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ) - standardMid n j‖ < 2 / ((n : ℝ) + 1)} :=
    isOpen_lt (by fun_prop) continuous_const
  have hsub : g '' outerPart n i ⊆ outerPart n j ∪
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ) - standardMid n j‖ < 2 / ((n : ℝ) + 1)} := by
    rintro _ ⟨x, hx, rfl⟩
    rcases lt_trichotomy ‖(g x : ℂ) - standardMid n j‖ (2 / ((n : ℝ) + 1)) with h | h | h
    · exact Or.inr h
    · have h' : g x ∈ g '' pairCircle n i := hg ▸ h
      obtain ⟨x', hx', e⟩ := h'
      rw [g.injective e] at hx'
      exact absurd hx' (ne_of_gt hx)
    · exact Or.inl h
  have h1 : ((1 : ℂ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hone : (⟨1, h1⟩ : closedBall (0 : ℂ) 1) ∈ g '' outerPart n i :=
    ⟨⟨1, h1⟩, mem_outerPart_of_norm_eq_one hi (by simp), hfix _ (by simp)⟩
  refine hc.subset_left_of_subset_union ho ho' ?_ hsub
    ⟨⟨1, h1⟩, hone, mem_outerPart_of_norm_eq_one hj (by simp)⟩ ⟨z, hz, rfl⟩
  refine Set.disjoint_left.2 fun w hw hw' => ?_
  simp only [outerPart, Set.mem_ofPred_eq] at hw hw'
  exact lt_asymm hw hw'

open BraidGroup (σ)

/-- The homomorphism that sends the generators to the half twists is injective. -/
theorem injective_of_σ {n : ℕ} {f : BraidGroup n →* DiscBraidGroup (standardPunctures n)}
    (hσ : ∀ i, f (σ i) = QuotientGroup.mk (halfTwist n i)) : Function.Injective f := by
  obtain ⟨f', hf', hσ'⟩ := exists_braidGroup_hom_bijective n
  obtain rfl : f = f' := PresentedGroup.ext fun i => (hσ i).trans (hσ' i).symm
  exact hf'.1

/-- If a homeomorphism carries the circle of one pair to that of another, its braid carries the half
twist of the first to that of the second. -/
theorem conj_σ_eq_of_image_pairCircle {n : ℕ}
    {f : BraidGroup n →* DiscBraidGroup (standardPunctures n)}
    (hσ : ∀ i, f (σ i) = QuotientGroup.mk (halfTwist n i)) {b : BraidGroup n}
    {g : discHomeoGroup (standardPunctures n)} (hb : f b = QuotientGroup.mk g) {i j : Fin (n - 1)}
    (h : g.1 '' pairCircle n i = pairCircle n j) : b * σ i * b⁻¹ = σ j := by
  have h' : g.1.symm '' pairCircle n j = pairCircle n i := by
    rw [← h, ← Set.image_comp, Homeomorph.symm_comp_self, Set.image_id]
  have hr : 2 / ((n : ℝ) + 1) < 3 / ((n : ℝ) + 1) := by gcongr; norm_num
  obtain ⟨k, hk⟩ := exists_mk_eq_zpow_of_support j (g := g * halfTwist n i * g⁻¹) fun z hz => by
    have hz' : g.1.symm z ∈ outerPart n i :=
      apply_mem_outerPart j.isLt i.isLt (g⁻¹).2.1 h' (hr.trans_le hz)
    have e : (halfTwist n i).1 (g.1.symm z) = g.1.symm z := Subtype.ext <|
      DiscTwist.rotate_of_le (by positivity) _ (le_of_lt hz')
    change g.1 ((halfTwist n i).1 (g.1.symm z)) = z
    rw [e, Homeomorph.apply_symm_apply]
  have e : b * σ i * b⁻¹ = σ j ^ k := injective_of_σ hσ <| by
    rw [map_mul, map_mul, map_inv, map_zpow, hb, hσ, hσ, ← hk]
    rfl
  have hk1 : k = 1 := by
    have h1 := congrArg (BraidGroup.exponentSum n) e
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_zpow, BraidGroup.exponentSum_σ,
      BraidGroup.exponentSum_σ] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at h2
    exact h2.symm
  rw [e, hk1, zpow_one]

end Braid
