/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.ClosedBraid.Swept
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.Standing
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A link extended by closed curves made of pieces

Pieces of curves in space, one for every place, continue each other along a permutation of the
places.  They close up to one curve for every cycle of the permutation, and these curves with a
link that they miss form a link.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.pieceStrand`: the strand that runs through the pieces, one in every turn.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_extendedLink`: the extended link.
-/

open Set Function Filter
open Braid Braid.ClosedBraid
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {g : ℕ} (π : Equiv.Perm (Fin g)) (p : Fin g → ℝ → EuclideanSpace ℝ (Fin 3))

/-- The strand from the place `k`: in the turn `j` it runs through the piece of the place to which
`π ^ j` carries `k`. -/
def pieceStrand (k : Fin g) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  p ((π ^ ⌊θ / (2 * Real.pi)⌋) k) (Int.fract (θ / (2 * Real.pi)))

/-- A full turn carries a strand to that of the next place. -/
theorem pieceStrand_add_two_pi (k : Fin g) (θ : ℝ) :
    pieceStrand π p k (θ + 2 * Real.pi) = pieceStrand π p (π k) θ := by
  have h : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + ((1 : ℤ) : ℝ) := by
    rw [Int.cast_one, add_div, div_self (by positivity)]
  rw [pieceStrand, pieceStrand, h, Int.floor_add_intCast, Int.fract_add_intCast, zpow_add_one,
    Equiv.Perm.mul_apply]

variable {π p}

/-- Where pieces continue each other, a strand is near every parameter the piece of its turn. -/
theorem pieceStrand_eventuallyEq (hjoin : ∀ a, ∀ᶠ v in 𝓝 (0 : ℝ), p a (1 + v) = p (π a) v)
    (k : Fin g) (θ₀ : ℝ) :
    pieceStrand π p k =ᶠ[𝓝 θ₀] fun θ => p ((π ^ ⌊θ₀ / (2 * Real.pi)⌋) k)
      (θ / (2 * Real.pi) - ⌊θ₀ / (2 * Real.pi)⌋) := by
  set j := ⌊θ₀ / (2 * Real.pi)⌋ with hj
  have hlo : (j : ℝ) ≤ θ₀ / (2 * Real.pi) := Int.floor_le _
  have hup : θ₀ / (2 * Real.pi) < j + 1 := Int.lt_floor_add_one _
  have hT : Tendsto (fun θ : ℝ => θ / (2 * Real.pi)) (𝓝 θ₀) (𝓝 (θ₀ / (2 * Real.pi))) :=
    (continuous_id.div_const _).continuousAt
  have hright : ∀ θ : ℝ, (j : ℝ) ≤ θ / (2 * Real.pi) → θ / (2 * Real.pi) < j + 1 →
      pieceStrand π p k θ = p ((π ^ j) k) (θ / (2 * Real.pi) - j) := fun θ h1 h2 => by
    rw [pieceStrand, Int.fract, Int.floor_eq_iff.2 ⟨h1, h2⟩]
  rcases hlo.lt_or_eq with hlt | heq
  · filter_upwards [hT.eventually (Ioo_mem_nhds hlt hup)] with θ hθ
    exact hright θ hθ.1.le hθ.2
  · have hv : Tendsto (fun θ : ℝ => θ / (2 * Real.pi) - j) (𝓝 θ₀) (𝓝 0) := by
      simpa [heq] using hT.sub_const (j : ℝ)
    filter_upwards [hv.eventually (hjoin ((π ^ (j - 1)) k)),
      hT.eventually (Ioo_mem_nhds (show (j : ℝ) - 1 < _ by linarith) hup)] with θ hθ hI
    rcases lt_or_ge (θ / (2 * Real.pi)) (j : ℝ) with h | h
    · have hf : ⌊θ / (2 * Real.pi)⌋ = j - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith [hI.1], by push_cast; linarith⟩
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at hθ
      rw [pieceStrand, Int.fract, hf, ← hθ]
      congr 1
      push_cast
      ring
    · exact hright θ h hI.2

/-- Smooth immersed pieces that continue each other give smooth immersed strands. -/
theorem contDiff_pieceStrand (hjoin : ∀ a, ∀ᶠ v in 𝓝 (0 : ℝ), p a (1 + v) = p (π a) v)
    (hs : ∀ a, ∀ v ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (p a) v)
    (hd : ∀ a, ∀ v ∈ Icc (0 : ℝ) 1, deriv (p a) v ≠ 0) (k : Fin g) :
    ContDiff ℝ ∞ (pieceStrand π p k) ∧ ∀ θ, deriv (pieceStrand π p k) θ ≠ 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmem : ∀ θ : ℝ, θ / (2 * Real.pi) - ⌊θ / (2 * Real.pi)⌋ ∈ Icc (0 : ℝ) 1 := fun θ =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨contDiff_iff_contDiffAt.2 fun θ => ?_, fun θ => ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (pieceStrand_eventuallyEq hjoin k θ)
    exact (hs _ _ (hmem θ)).comp θ ((contDiffAt_id.div_const _).sub contDiffAt_const)
  · have hg : HasDerivAt
        (fun s : ℝ => s / (2 * Real.pi) - ⌊θ / (2 * Real.pi)⌋) (1 / (2 * Real.pi)) θ :=
      ((hasDerivAt_id' θ).div_const _).sub_const _
    rw [(((((hs _ _ (hmem θ)).differentiableAt (by simp)).hasDerivAt).scomp θ
        hg).congr_of_eventuallyEq
      (pieceStrand_eventuallyEq hjoin k θ)).deriv]
    exact smul_ne_zero (by positivity) (hd _ _ (hmem θ))

/-- Strands through disjoint pieces meet only as the permutation prescribes. -/
theorem pieceStrand_eq_imp
    (hinj : ∀ a a', ∀ v ∈ Ico (0 : ℝ) 1, ∀ v' ∈ Ico (0 : ℝ) 1, p a v = p a' v' → a = a' ∧ v = v')
    (k l : Fin g) (θ θ' : ℝ) (h : pieceStrand π p k θ = pieceStrand π p l θ') :
    ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (π ^ j) k = l := by
  set i := ⌊θ / (2 * Real.pi)⌋ with hi
  set i' := ⌊θ' / (2 * Real.pi)⌋ with hi'
  obtain ⟨ha, hv⟩ := hinj _ _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h
  refine ⟨i - i', ?_, ?_⟩
  · rw [Int.fract, Int.fract, ← hi, ← hi'] at hv
    have hpi := Real.pi_pos
    have : θ / (2 * Real.pi) = θ' / (2 * Real.pi) + ((i - i' : ℤ) : ℝ) := by push_cast; linarith
    field_simp at this
    linarith
  · apply (π ^ i').injective
    rwa [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]

/-- **The extended link.**  Immersed disjoint pieces that continue each other along a permutation
and miss a link close up, one curve for each cycle, to a link extending it. -/
theorem exists_extendedLink {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (hjoin : ∀ a, ∀ᶠ v in 𝓝 (0 : ℝ), p a (1 + v) = p (π a) v)
    (hs : ∀ a, ∀ v ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (p a) v)
    (hd : ∀ a, ∀ v ∈ Icc (0 : ℝ) 1, deriv (p a) v ≠ 0)
    (hinj : ∀ a a', ∀ v ∈ Ico (0 : ℝ) 1, ∀ v' ∈ Ico (0 : ℝ) 1, p a v = p a' v' → a = a' ∧ v = v')
    (hoff : ∀ i t a, ∀ v ∈ Ico (0 : ℝ) 1, L i t ≠ p a v) :
    ∃ (K : ℕ) (f : Fin K → Fin g) (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + K)),
      (∀ a, ∃! c, π.SameCycle (f c) a) ∧ (∀ i t, L' (Fin.castAdd K i) t = L i t) ∧
      ∀ c t, L' (Fin.natAdd m c) t = pieceStrand π p (f c) (minimalPeriod π (f c) * t) := by
  obtain ⟨K, f, hf⟩ := exists_cycle_bases π
  let S := sweptLink π (pieceStrand π p) f hf (fun k => (contDiff_pieceStrand hjoin hs hd k).1)
    (pieceStrand_add_two_pi π p) (pieceStrand_eq_imp hinj)
    fun k => (contDiff_pieceStrand hjoin hs hd k).2
  let γ : Fin (m + K) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Fin.addCases (fun i => L i) fun c => S c
  have hne : ∀ i t c s, L i t ≠ S c s := fun i t c s =>
    hoff i t _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  refine ⟨K, f, Knot.Link.ofContDiff γ ?_ ?_ ?_ ?_, hf, fun i t => ?_, fun c t => ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun c => ?_) i
    · simp only [γ, Fin.addCases_left]
      exact (L.contMDiff i).contDiff
    · simp only [γ, Fin.addCases_right]
      exact (S.contMDiff c).contDiff
  · intro i
    refine Fin.addCases (fun i => ?_) (fun c => ?_) i
    · simp only [γ, Fin.addCases_left]
      exact L.periodic i
    · simp only [γ, Fin.addCases_right]
      exact S.periodic c
  · intro i
    refine Fin.addCases (fun i => ?_) (fun c => ?_) i
    · simp only [γ, Fin.addCases_left]
      exact fun t h => L.mfderiv_ne_zero i t (by
        rw [mfderiv_eq_fderiv, show fderiv ℝ (fun t => L i t) t = 0 from
          ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv, h]; rfl)]; rfl)
    · simp only [γ, Fin.addCases_right]
      exact deriv_sweptCurve_ne_zero π (pieceStrand π p) (f c)
        (contDiff_pieceStrand hjoin hs hd (f c)).2
  · intro i j s t
    refine Fin.addCases (fun i => ?_) (fun c => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun d => ?_) j <;>
        simp only [γ, Fin.addCases_left, Fin.addCases_right] <;> intro h
    · exact ⟨congrArg _ (L.injective h).1, (L.injective h).2⟩
    · exact absurd h (hne _ _ _ _)
    · exact absurd h.symm (hne _ _ _ _)
    · exact ⟨congrArg _ (S.injective h).1, (S.injective h).2⟩
  · rw [Knot.Link.ofContDiff_apply]
    simp only [γ, Fin.addCases_left]
  · rw [Knot.Link.ofContDiff_apply]
    simp only [γ, Fin.addCases_right]
    rfl

end FieldTheoryResults.SurgeryHQFT

end
