import Canon.Lemmas.Checks.Quantum.StabilizerGroundSpace

/-!
# The gap above the code space of a stabilizer group

Let `g₁, …, gₘ` generate a stabilizer group. Its code space is the space of ground states of the
Hamiltonian `H = -∑ gₐ` (`Checks.StabilizerGroup.groundSpace_neg_sum`), and every state orthogonal
to it has an energy that is larger by `2` at least, whatever the number of qubits. When the
generators are independent, the code space of `n` qubits has dimension `2 ^ (n - m)`.

* `two_sub_le_energy`: the gap above the ground space.
* `finrank_mul_two_pow`: the dimension for independent generators.
-/

namespace Checks.StabilizerGround

open Quantum
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {g : Fin m → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}

/-- The energy `⟨ψ, H ψ⟩` of a state for the Hamiltonian `H = -∑ gₐ`. -/
noncomputable def energy (g : Fin m → unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (ψ : QubitSpace ι) : ℝ :=
  (⟪ψ, (-∑ a, (g a : QubitSpace ι →L[ℂ] QubitSpace ι)) ψ⟫_ℂ).re

/-- The energy of a state is `-m` times its square norm and half of the squares of the distances
that the generators move it. -/
theorem energy_eq (ψ : QubitSpace ι) : energy g ψ =
    -m * ‖ψ‖ ^ 2 + (∑ a, ‖(g a : QubitSpace ι →L[ℂ] QubitSpace ι) ψ - ψ‖ ^ 2) / 2 := by
  have h : ∀ a, ‖(g a : QubitSpace ι →L[ℂ] QubitSpace ι) ψ - ψ‖ ^ 2 =
      2 * ‖ψ‖ ^ 2 - 2 * (⟪ψ, (g a : QubitSpace ι →L[ℂ] QubitSpace ι) ψ⟫_ℂ).re := fun a => by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), ContinuousLinearMap.norm_map_of_mem_unitary (g a).2 ψ]
    simp only [RCLike.re_to_complex]
    ring
  simp only [h, energy, neg_apply, sum_apply, inner_neg_right, inner_sum, Complex.neg_re,
    Complex.re_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

variable (hS : IsStabilizerGroup (Subgroup.closure (Set.range g)))
include hS

/-- A vector orthogonal to those fixed by finitely many of the generators is moved by `2` times
its norm at least, in the mean square. -/
theorem four_mul_le_sum (s : Finset (Fin m)) (ψ : QubitSpace ι)
    (h : ∀ φ : QubitSpace ι, (∀ a ∈ s, (g a : QubitSpace ι →L[ℂ] QubitSpace ι) φ = φ) →
      ⟪φ, ψ⟫_ℂ = 0) :
    4 * ‖ψ‖ ^ 2 ≤ ∑ a ∈ s, ‖(g a : QubitSpace ι →L[ℂ] QubitSpace ι) ψ - ψ‖ ^ 2 := by
  classical
  induction s using Finset.induction_on generalizing ψ with
  | empty => simp [inner_self_eq_zero.mp (h ψ (by simp))]
  | insert b s hb ih =>
    set B : QubitSpace ι →L[ℂ] QubitSpace ι := (g b : QubitSpace ι →L[ℂ] QubitSpace ι) with hB
    have hBB : ∀ v, B (B v) = v := fun v => by
      rw [← mul_apply_eq_comp, hB, ← Submonoid.coe_mul, StabilizerGroup.mul_self_eq_one hS
        (Subgroup.subset_closure ⟨b, rfl⟩)]
      rfl
    have hBn : ∀ v, ‖B v‖ = ‖v‖ := ContinuousLinearMap.norm_map_of_mem_unitary (g b).2
    have hBi : ∀ v w, ⟪B v, w⟫_ℂ = ⟪v, B w⟫_ℂ := fun v w => by
      conv_lhs => rw [← hBB w]
      exact ContinuousLinearMap.inner_map_map_of_mem_unitary (g b).2 v (B w)
    have hcomm : ∀ a v, (g a : QubitSpace ι →L[ℂ] QubitSpace ι) (B v) =
        B ((g a : QubitSpace ι →L[ℂ] QubitSpace ι) v) := fun a v => by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hB, ← Submonoid.coe_mul, ← Submonoid.coe_mul,
        hS.commute _ (Subgroup.subset_closure ⟨a, rfl⟩) _ (Subgroup.subset_closure ⟨b, rfl⟩)]
    have h1 := ih (ψ + B ψ) fun φ hφ => by
      rw [inner_add_right, ← hBi, ← inner_add_left]
      refine h _ fun a ha => ?_
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rw [map_add, ← hB, hBB, add_comm]
      · rw [map_add, hcomm, hφ a ha]
    have h2 : ∀ a, ‖(g a : QubitSpace ι →L[ℂ] QubitSpace ι) (ψ + B ψ) - (ψ + B ψ)‖ ^ 2 ≤
        4 * ‖(g a : QubitSpace ι →L[ℂ] QubitSpace ι) ψ - ψ‖ ^ 2 := fun a => by
      have h3 : (g a : QubitSpace ι →L[ℂ] QubitSpace ι) (ψ + B ψ) - (ψ + B ψ) =
          ((g a : QubitSpace ι →L[ℂ] QubitSpace ι) ψ - ψ) +
            B ((g a : QubitSpace ι →L[ℂ] QubitSpace ι) ψ - ψ) := by
        rw [map_add, hcomm, map_sub]
        abel
      have h4 := norm_add_le ((g a : QubitSpace ι →L[ℂ] QubitSpace ι) ψ - ψ)
        (B ((g a : QubitSpace ι →L[ℂ] QubitSpace ι) ψ - ψ))
      rw [hBn] at h4
      rw [h3]
      calc _ ≤ (2 * ‖(g a : QubitSpace ι →L[ℂ] QubitSpace ι) ψ - ψ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
        _ = _ := by ring
    have h5 : ‖ψ + B ψ‖ ^ 2 + ‖B ψ - ψ‖ ^ 2 = 4 * ‖ψ‖ ^ 2 := by
      have := parallelogram_law_with_norm ℂ ψ (B ψ)
      rw [hBn, norm_sub_rev] at this
      linarith
    have h6 := Finset.sum_le_sum fun a (_ : a ∈ s) => h2 a
    rw [← Finset.mul_sum] at h6
    rw [Finset.sum_insert hb, ← hB]
    linarith

/-- The gap: a state orthogonal to the ground space has an energy of at least `2 - m` times its
square norm, so `2` more than the ground states, whatever the number of qubits and generators. -/
theorem two_sub_le_energy {ψ : QubitSpace ι}
    (hψ : ψ ∈ (stabilizerCodeSpace (Subgroup.closure (Set.range g)))ᗮ) :
    (2 - m) * ‖ψ‖ ^ 2 ≤ energy g ψ := by
  have h := four_mul_le_sum hS Finset.univ ψ fun φ hφ =>
    (Submodule.mem_orthogonal _ ψ).mp hψ φ
      (StabilizerGroup.mem_codeSpace_closure_iff.mpr fun a => hφ a (Finset.mem_univ a))
  rw [energy_eq]
  linarith

/-- With independent generators, the code space of `n` qubits has dimension `2 ^ (n - m)`. -/
theorem finrank_mul_two_pow
    (hg : ∀ a, g a ∉ Subgroup.closure (g '' {a}ᶜ)) :
    Module.finrank ℂ (stabilizerCodeSpace (Subgroup.closure (Set.range g))) * 2 ^ m =
      2 ^ Fintype.card ι := by
  have hlin : LinearIndependent (ZMod 2) fun a =>
      pauliBits (g a : QubitSpace ι →L[ℂ] QubitSpace ι) := by
    rw [linearIndependent_iff_notMem_span]
    intro a ha
    have hle : Subgroup.closure (g '' {a}ᶜ) ≤ Subgroup.closure (Set.range g) :=
      Subgroup.closure_mono (Set.image_subset_range _ _)
    have hr : Set.range (fun b : ({a}ᶜ : Set (Fin m)) => g b) = g '' {a}ᶜ :=
      (Set.image_eq_range _ _).symm
    have hmem : pauliBits (g a : QubitSpace ι →L[ℂ] QubitSpace ι) ∈
        bitsSubmodule _ (hle.trans hS.le_pauliGroup) := by
      have h1 := bitsSubmodule_closure_eq_span (fun b : ({a}ᶜ : Set (Fin m)) => g b)
        (by rw [hr]; exact hle.trans hS.le_pauliGroup)
      simp only [hr] at h1
      rw [h1]
      refine Submodule.span_mono ?_ ha
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb.2⟩, rfl⟩
    obtain ⟨t, ht, hta⟩ := hmem
    exact hg a (hS.injOn_pauliBits (hle ht) (Subgroup.subset_closure ⟨a, rfl⟩) hta ▸ ht)
  rw [← hS.finrank_codeSpace, bitsSubmodule_closure_eq_span g, finrank_span_eq_card hlin,
    Fintype.card_fin]

end Checks.StabilizerGround
