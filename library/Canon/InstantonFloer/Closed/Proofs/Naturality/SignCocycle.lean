/-
Signs of pairs of critical points which multiply along composites.
-/
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ChainIndex
import Canon.InstantonFloer.Closed.Proofs.Naturality.RotatedClasses

/-!
# Signs that multiply along composites

A sign of each pair of irreducible critical points which multiplies along composites and does not
change under gauge transformations gives a character of the gauge group.  When this character is a
power of the degree, the signs of the pairs joined by trajectories of index one are products of
signs of the two generators and of a sign which depends only on the degree of the first.

## Main definitions

* `FarTopology.InstantonClosed.IsSignCocycle`: the two laws.

## Main results

* `FarTopology.InstantonClosed.IsSignCocycle.character_mul`: the character is multiplicative.
* `FarTopology.InstantonClosed.IsSignCocycle.exists_degreeSigns`: the decomposition.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

/-- A sign of pairs of irreducible critical points which multiplies along composites and is
invariant under the gauge group. -/
structure IsSignCocycle (ε : Form M → Form M → ℤˣ) : Prop where
  /-- The sign of a composite. -/
  comp : ∀ α ∈ criticalSet P π, IsIrreducible e α → ∀ β ∈ criticalSet P π, IsIrreducible e β →
    ∀ γ ∈ criticalSet P π, IsIrreducible e γ → ε α β * ε β γ = ε α γ
  /-- Gauge transformations of both points keep the sign. -/
  gauge : ∀ α ∈ criticalSet P π, IsIrreducible e α → ∀ β ∈ criticalSet P π, IsIrreducible e β →
    ∀ g ∈ gaugeGroup M, ε (gaugeTransform e g α) (gaugeTransform e g β) = ε α β

variable {P π} {ε : Form M → Form M → ℤˣ} (hε : IsSignCocycle P π ε) {α β : Form M}
  (hα : α ∈ criticalSet P π) (hαi : IsIrreducible e α)
include hε hα hαi

/-- The sign from a point to itself is one. -/
theorem IsSignCocycle.self : ε α α = 1 := by
  have h := hε.comp α hα hαi α hα hαi α hα hαi
  rwa [Int.units_mul_self, eq_comm] at h

/-- The sign is symmetric. -/
theorem IsSignCocycle.symm (hβ : β ∈ criticalSet P π) (hβi : IsIrreducible e β) :
    ε β α = ε α β := by
  have h := hε.comp α hα hαi β hβ hβi α hα hαi
  rw [hε.self hα hαi] at h
  exact (eq_inv_of_mul_eq_one_right h).trans (Int.units_inv_eq_self _)

variable [CompactSpace M]

/-- **The character of the gauge group is multiplicative.** -/
theorem IsSignCocycle.character_mul {g k : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hk : k ∈ gaugeGroup M) :
    ε α (gaugeTransform e (g * k) α) =
      ε α (gaugeTransform e g α) * ε α (gaugeTransform e k α) := by
  have hgc := gaugeTransform_mem_criticalSet P π hg hα
  have hgi := isIrreducible_gaugeTransform hαi hg
  rw [show g * k = fun x => g x * k x from rfl, gaugeTransform_mul e hg hk,
    ← hε.comp α hα hαi _ (gaugeTransform_mem_criticalSet P π hk hα)
      (isIrreducible_gaugeTransform hαi hk) _ (gaugeTransform_mem_criticalSet P π hk hgc)
      (isIrreducible_gaugeTransform hgi hk), hε.gauge α hα hαi _ hgc hgi k hk, mul_comm]

variable [T2Space M]

/-- **Signs of generators and of degrees.**  If the character is a power of the degree, the sign of
a pair joined by a trajectory of index one is the product of the signs of its generators and of a
sign of the degree of the first. -/
theorem IsSignCocycle.exists_degreeSigns {δ : ℝ} (hδ : IsShift P π δ)
    (flow_gauge : ∀ g ∈ gaugeGroup M, ∀ L, IsPath 0 (gaugeTransform e g 0) L → ∃ n : ℤ,
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (L t)) 0 1 n ∧
        (n : ℝ) = 8 * gaugeDegree e g)
    (d : OrientationData P π)
    (hindex : ∀ a b, ∀ p ∈ indexOneTrajectories d a b, ∀ B,
      IsPath (d.rep a) (gaugeTransform e p.2 (d.rep b)) B →
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 (-1))
    {μ : ℤˣ} (hμ : ∀ g ∈ gaugeGroup M, ∀ n : ℤ, gaugeDegree e g = n →
      ε α (gaugeTransform e g α) = μ ^ n) :
    ∃ (η : IrreducibleCriticalClass P π → ℤˣ) (θ : ZMod 8 → ℤˣ), ∀ j a, HasDegree a j →
      ∀ b, ∀ p ∈ indexOneTrajectories d a b,
        θ j * η a * η b = ε (d.rep a) (gaugeTransform e p.2 (d.rep b)) := by
  have hrep : ∀ a, IsIrreducible e (d.rep a) := fun a => by
    obtain ⟨B, hB, -⟩ := (d.representative a).2
    have hB' : B.1 = d.rep a := hB
    exact hB' ▸ B.2.2
  choose n hn using fun a => exists_isSpectralFlow_shiftedHessian P π δ
    (isPath_segment isConnection_trivial (mem_criticalSet_rep d a).1)
  refine ⟨fun a => ε α (d.rep a) * μ ^ (n a / 8), fun j => if j = 0 then μ else 1,
    fun j a hj b p hp => ?_⟩
  obtain ⟨B₀, hB₀, hdeg⟩ := (d.representative a).2
  have hBa : B₀.1 = d.rep a := hB₀
  -- the degree is the flow
  have hja : ((n a : ℤ) : ZMod 8) = j := hj.2 B₀ hdeg _ (hBa ▸
    (isGrade_iff_of_isShift P π hδ (.inr ⟨mem_criticalSet_rep d a, hrep a⟩)).2
      ⟨_, n a, isPath_segment isConnection_trivial (mem_criticalSet_rep d a).1, hn a, rfl⟩)
  have hg := hp.1
  have hgb := gaugeTransform_mem_criticalSet P π hg (mem_criticalSet_rep d b)
  obtain ⟨q, hq⟩ := exists_int_gaugeDegree_eq (e := e) hg
  -- flows from the trivial connection
  obtain ⟨k, hk⟩ := exists_isSpectralFlow_shiftedHessian P π δ
    (isPath_segment (mem_criticalSet_rep d b).1 hgb.1)
  have e₁ := flow_eq_mul_gaugeDegree P π flow_gauge hg
    (isPath_segment (mem_criticalSet_rep d b).1 hgb.1) hk
  rw [hq] at e₁
  have h₁ := isSpectralFlow_shiftedHessian_add P π δ
    (isPath_segment isConnection_trivial (mem_criticalSet_rep d b).1)
    (isPath_segment (mem_criticalSet_rep d b).1 hgb.1)
    (isPath_segment isConnection_trivial hgb.1) (hn b) hk
  have h₂ := isSpectralFlow_shiftedHessian_add P π δ
    (isPath_segment isConnection_trivial (mem_criticalSet_rep d a).1)
    (isPath_segment (mem_criticalSet_rep d a).1 hgb.1)
    (isPath_segment isConnection_trivial hgb.1) (hn a)
    (hindex a b p hp _ (isPath_segment (mem_criticalSet_rep d a).1 hgb.1))
  have hflow : n b + k = n a + -1 := h₁.unique h₂
  have hk8 : k = 8 * q := by exact_mod_cast e₁
  -- the sign of the pair
  have hbi := hrep b
  have hgbi := isIrreducible_gaugeTransform hbi hg
  have hpair : ε (d.rep a) (gaugeTransform e p.2 (d.rep b)) =
      ε α (d.rep a) * (μ ^ q * ε α (d.rep b)) := by
    rw [← hε.comp _ (mem_criticalSet_rep d a) (hrep a) α hα hαi _ hgb hgbi,
      hε.symm hα hαi (mem_criticalSet_rep d a) (hrep a),
      ← hε.comp α hα hαi _ (gaugeTransform_mem_criticalSet P π hg hα)
        (isIrreducible_gaugeTransform hαi hg) _ hgb hgbi,
      hε.gauge α hα hαi _ (mem_criticalSet_rep d b) hbi _ hg, hμ _ hg q hq]
  -- the powers of the character
  have hθ : (if j = 0 then μ else 1) * (μ ^ (n a / 8) * μ ^ (n b / 8)) = μ ^ q := by
    have h2 : ∀ i : ℤ, μ ^ (2 * i) = 1 := fun i => by
      rw [zpow_mul, zpow_two, Int.units_mul_self, one_zpow]
    have hz : j = 0 ↔ n a % 8 = 0 := by
      rw [← hja, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.dvd_iff_emod_eq_zero
    have hq8 : 8 * q = n a - 1 - n b := by omega
    rw [← zpow_add]
    split_ifs with h0
    · rw [mul_comm, ← zpow_add_one, show n a / 8 + n b / 8 + 1 = q + 2 * (n b / 8 + 1) by
        have := hz.1 h0; omega, zpow_add, h2, mul_one]
    · rw [one_mul, show n a / 8 + n b / 8 = q + 2 * (n b / 8) by
        have := mt hz.2 h0; omega, zpow_add, h2, mul_one]
  rw [hpair, ← hθ]
  simp only [mul_assoc, mul_comm, mul_left_comm]

end FarTopology.InstantonClosed
