/-
The lifts of the edges at the base vertex of the graph of primitive classes.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.EdgeIdentities
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.HandlePushStep
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.SymplecticOrbits
import Canon.Casson.Morita.Proofs.JohnsonKernel.TwistGroup

/-!
# The lifts of the edges

Let a homomorphism of the stabiliser of the surface word kill the twists of blocks and the
automorphisms inner modulo the word.  By the recursion of the push, the pushes of the classes of
the handle one in the front genus two then come from behind the first handle.  So the square of
the rotation of the handle zero normalises the group fixing `a 0`, and the exchange carries the
twist along the join into that group.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.map_pushOneFactors_eq`: the push of `a 1` is from behind.
* `FiniteTypeFoundations.JohnsonKernel.flip_conj_mem`: the flip normalises the group fixing `a 0`.
* `FiniteTypeFoundations.JohnsonKernel.edge_conj_gamma_mem`: the lift of an edge.
* `FiniteTypeFoundations.JohnsonKernel.exists_degenerate_lift`: the degenerate triangle.
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (blockTwist)

variable {n : ℕ} {G : Type*} [Group G] (π : wordStabilizer (n + 2) →* G)

/-- The window of the front genus two. -/
abbrev front (n : ℕ) : wordStabilizer 2 →* wordStabilizer (n + 2) :=
  window (p := 0) (by omega : 0 + 2 ≤ n + 2)

/-- The values of the front window on the named elements. -/
theorem front_values :
    front n (alpha 0) = alpha 0 ∧ front n (alpha 1) = alpha 1 ∧ front n (beta 0) = beta 0 ∧
      front n (beta 1) = beta 1 ∧ front n (gamma (0 : Fin 1)) = gamma (0 : Fin (n + 1)) ∧
      front n (exchange (0 : Fin 1)) = exchange (0 : Fin (n + 1)) ∧
      front n (handlePushA 0) = handlePushA n ∧ front n (handlePushB 0) = handlePushB n := by
  have e0 : placeHandle (p := 0) (by omega : 0 + 2 ≤ n + 2) (0 : Fin 2) = 0 := Fin.ext rfl
  have e1 : placeHandle (p := 0) (by omega : 0 + 2 ≤ n + 2) (1 : Fin 2) = 1 :=
    Fin.ext (by simp)
  have a0 := window_alpha_beta (p := 0) (by omega : 0 + 2 ≤ n + 2) (0 : Fin 2)
  have a1 := window_alpha_beta (p := 0) (by omega : 0 + 2 ≤ n + 2) (1 : Fin 2)
  rw [e0] at a0
  rw [e1] at a1
  have hg : front n (gamma (0 : Fin 1)) = gamma (0 : Fin (n + 1)) :=
    (window_gamma (q := 0) (by omega : 0 + 2 ≤ n + 2) (0 : Fin 1)).trans
      (congrArg gamma (Fin.ext rfl))
  refine ⟨a0.1, a1.1, a0.2, a1.2, hg,
    (window_exchange (q := 0) (by omega : 0 + 2 ≤ n + 2) (0 : Fin 1)).trans
      (congrArg exchange (Fin.ext rfl)), ?_, ?_⟩
  · simp only [handlePushA_eq, map_mul, hg, a1.1]
  · simp only [handlePushB_eq, handlePushA_eq, map_mul, map_inv, hg, a1.1, a1.2]

variable (hπ : ∀ p h hph, π (blockTwist p h hph) = 1)
  (hinner : ∀ θ w, Realises θ w → π θ = 1)

include hπ in
/-- The front twists of blocks are killed. -/
theorem map_front_blockTwist {p h : ℕ} (hph : p + h ≤ 2) :
    π (front n (blockTwist p h hph)) = 1 := by
  rw [front, window_blockTwist, hπ]

include hπ in
include hπ hinner in
/-- The push of the class `a 1` in the front genus two is one from behind. -/
theorem map_pushOneFactors_eq :
    π (front n pushOneFactors.prod) =
      π (tail (n + 1) ((alpha 0)⁻¹ * (handlePush n * alpha 0)⁻¹ * alpha 0)) := by
  obtain ⟨a0, a1, -, -, -, he, -, -⟩ := front_values (n := n)
  set E := exchange (0 : Fin (n + 1)) with hE
  have hx : E * alpha 0 * E⁻¹ = tail (n + 1) (alpha 0) := by
    have h := congrArg (front n) exchange_mul_alpha_beta.1
    simp only [map_mul, he, a0, a1] at h
    rw [(tail_alpha_beta (0 : Fin (n + 1))).1, Fin.succ_zero_eq_one, mul_inv_eq_iff_eq_mul, h]
  have hP : π (handlePush (n + 1)) = (π (alpha 0))⁻¹ := by
    rw [← mul_eq_one_iff_eq_inv, ← map_mul]
    exact hinner _ _ (realises_handlePush (n + 1))
  have hW : π (front n (handlePush 1)) = (π (alpha 0))⁻¹ * (π (alpha 0))⁻¹ * (π E)⁻¹ *
      (π (tail (n + 1) (handlePush n)))⁻¹ * π E := by
    have h := congrArg π (handlePush_step n)
    simp only [map_mul, map_inv, hπ, hP, one_mul, mul_one, ← hE] at h
    have h2 : π (front n (handlePush 1)) = (π (alpha 0))⁻¹ * (π (alpha 0) *
        π (front n (handlePush 1)) * (π E)⁻¹ * π (tail (n + 1) (handlePush n))) *
          (π (tail (n + 1) (handlePush n)))⁻¹ * π E := by group
    rw [h2, ← h]
    group
  simp only [pushOneFactors, List.prod_cons, List.prod_nil, mul_one, map_mul, map_inv,
    mul_inv_rev, he, a0, hW, ← hx]
  group

include hπ hinner in
/-- **The pushes of the classes of the handle one come from behind the first handle.** -/
theorem push_mem_fixingGroup :
    π (front n pushOneFactors.prod) ∈ (fixingGroup n).map π ∧
      π (front n pushTurnedFactors.prod) ∈ (fixingGroup n).map π := by
  obtain ⟨-, -, -, b1, -, -, -, -⟩ := front_values (n := n)
  have hα : π (tail (n + 1) (alpha 0)) ∈ (fixingGroup n).map π :=
    Subgroup.mem_map_of_mem π (tail_mem_fixingGroup (alpha_beta_mem_twistGroup n).1)
  have hm : π (front n pushOneFactors.prod) ∈ (fixingGroup n).map π := by
    rw [map_pushOneFactors_eq π hπ hinner]
    simp only [map_mul, map_inv, mul_inv_rev]
    exact mul_mem (mul_mem (inv_mem hα) (mul_mem (inv_mem hα)
      (inv_mem (map_tail_handlePush_mem π hπ)))) hα
  refine ⟨hm, ?_⟩
  have hb : π (front n (beta 1)) ∈ (fixingGroup n).map π := by
    rw [b1, ← Fin.succ_zero_eq_one, ← (tail_alpha_beta (0 : Fin (n + 1))).2]
    exact Subgroup.mem_map_of_mem π (tail_mem_fixingGroup (alpha_beta_mem_twistGroup n).2)
  simp only [pushTurnedFactors, List.prod_append, List.prod_cons, List.prod_nil, mul_one, map_mul,
    map_inv]
  exact mul_mem (mul_mem hb hm) (inv_mem hb)

include hπ hinner in
/-- **The square of the rotation normalises the group fixing `a 0`.** -/
theorem flip_conj_mem :
    π ((beta 0 * (alpha 0)⁻¹ * beta 0) * (beta 0 * (alpha 0)⁻¹ * beta 0) * handlePushA n *
        ((beta 0 * (alpha 0)⁻¹ * beta 0) * (beta 0 * (alpha 0)⁻¹ * beta 0))⁻¹) ∈
      (fixingGroup n).map π := by
  obtain ⟨a0, a1, b0, -, -, -, hA, hB⟩ := front_values (n := n)
  obtain ⟨hp, hq⟩ := push_mem_fixingGroup π hπ hinner
  set ρ := π.comp (front n) with hρ
  set J := flipFactors.prod with hJ
  have hJn : front n J =
      (beta 0 * (alpha 0)⁻¹ * beta 0) * (beta 0 * (alpha 0)⁻¹ * beta 0) := by
    simp only [hJ, flipFactors, List.prod_cons, List.prod_nil, mul_one, map_mul, map_inv, a0, b0,
      mul_assoc]
  rw [← hJn, ← hA, ← map_inv, ← map_mul, ← map_mul]
  show ρ (J * handlePushA 0 * J⁻¹) ∈ _
  have hm : ∀ φ, front n φ ∈ fixingGroup n → ρ φ ∈ (fixingGroup n).map π := fun φ h =>
    ⟨_, h, rfl⟩
  have hx : ρ (alpha 0) ∈ (fixingGroup n).map π := hm _ (a0 ▸ mem_fixingGroup.1)
  have hy : ρ (alpha 1) ∈ (fixingGroup n).map π := hm _ (by
    rw [a1, ← Fin.succ_zero_eq_one, ← (tail_alpha_beta (0 : Fin (n + 1))).1]
    exact tail_mem_fixingGroup (alpha_beta_mem_twistGroup n).1)
  have hu : ρ (J * handlePushB 0 * J⁻¹) ∈ (fixingGroup n).map π := by
    have e : J * handlePushB 0 * J⁻¹ = pushTurnedFactors.prod⁻¹ * pushOneFactors.prod *
        blockTwist 0 1 (Nat.le_succ 1) * (alpha 0 * alpha 0) * (handlePushB 0)⁻¹ :=
      eq_mul_inv_of_mul_eq flip_conj_handlePushB
    rw [e]
    simp only [map_mul, map_inv]
    refine mul_mem (mul_mem (mul_mem (mul_mem (inv_mem ?_) ?_) ?_) (mul_mem hx hx))
      (inv_mem (hm _ (hB ▸ mem_fixingGroup.2.2)))
    · exact hq
    · exact hp
    · rw [show ρ (blockTwist 0 1 (Nat.le_succ 1)) = 1 from map_front_blockTwist π hπ _]
      exact one_mem _
  have hA' : handlePushA 0 = alpha 1 * handlePushB 0 * (alpha 1)⁻¹ * (handlePushB 0)⁻¹ := by
    have h := prod_eq_prod (l := factorsA 0)
      (r := [alpha (1 : Fin 2)] ++ factorsB 0 ++ [(alpha (1 : Fin 2))⁻¹] ++
        invFactors (factorsB 0)) (by decide +kernel)
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, prod_invFactors] at h
    exact h
  have hc : J * alpha 1 = alpha 1 * J := by
    have h := prod_eq_prod (l := flipFactors ++ [alpha (1 : Fin 2)])
      (r := [alpha (1 : Fin 2)] ++ flipFactors) (by decide +kernel)
    simpa only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] using h
  have : J * handlePushA 0 * J⁻¹ = alpha 1 * (J * handlePushB 0 * J⁻¹) * (alpha 1)⁻¹ *
      (J * handlePushB 0 * J⁻¹)⁻¹ := by
    calc J * handlePushA 0 * J⁻¹
        = (J * alpha 1) * handlePushB 0 * (J * alpha 1)⁻¹ * (J * (handlePushB 0)⁻¹ * J⁻¹) := by
          rw [hA']; group
      _ = _ := by rw [hc]; group
  rw [this]
  simp only [map_mul ρ, map_inv ρ] at hu ⊢
  exact mul_mem (mul_mem (mul_mem hy hu) (inv_mem hy)) (inv_mem hu)

include hπ in
/-- The push of the class `a 0` of the front genus two from the pushes of the handle one. -/
theorem map_front_push_eq :
    π (front n (handlePush 1 * alpha 0)) = π (alpha 0) * ((π (handlePushB n))⁻¹ *
      (π (handlePushA n))⁻¹ * π (handlePushB n) * π (handlePushA n)) * π (alpha 0) := by
  obtain ⟨a0, -, -, -, -, -, hA, hB⟩ := front_values (n := n)
  have h : handlePush 1 = alpha 0 * blockTwist 1 1 le_rfl *
      ((handlePushB 0)⁻¹ * (handlePushA 0)⁻¹ * handlePushB 0 * handlePushA 0) := by
    rw [handlePushA_commutator]; group
  rw [h]
  simp only [map_mul, map_inv, a0, hA, hB, map_front_blockTwist π hπ, mul_one]

include hπ in
/-- The push of the class `a 0` of the front genus two is in the group fixing `a 0`. -/
theorem front_push_mem :
    π (front n (handlePush 1 * alpha 0)) ∈ (fixingGroup n).map π := by
  have hx : π (alpha 0) ∈ (fixingGroup n).map π := ⟨_, mem_fixingGroup.1, rfl⟩
  have hu : π (handlePushA n) ∈ (fixingGroup n).map π := ⟨_, mem_fixingGroup.2.1, rfl⟩
  have hv : π (handlePushB n) ∈ (fixingGroup n).map π := ⟨_, mem_fixingGroup.2.2, rfl⟩
  rw [map_front_push_eq π hπ]
  exact mul_mem (mul_mem hx (mul_mem (mul_mem (mul_mem (inv_mem hv) (inv_mem hu)) hv) hu)) hx

include hπ hinner in
/-- **The exchange carries the twist along the join into the group fixing `a 0`.** -/
theorem edge_conj_gamma_mem :
    π ((exchange (0 : Fin (n + 1)))⁻¹ * gamma (0 : Fin (n + 1)) * exchange (0 : Fin (n + 1))) ∈
      (fixingGroup n).map π := by
  obtain ⟨a0, a1, -, -, hg, he, hA, -⟩ := front_values (n := n)
  obtain ⟨hp, -⟩ := push_mem_fixingGroup π hπ hinner
  have hX : π (front n (handlePush 1 * alpha 0)) ∈ (fixingGroup n).map π :=
    front_push_mem π hπ
  rw [← he, ← hg, ← map_inv, ← map_mul, ← map_mul, exchange_inv_conj_gamma_pushes]
  simp only [map_mul, map_inv, map_front_blockTwist π hπ, inv_one, mul_one, one_mul] at hX ⊢
  refine mul_mem (mul_mem (inv_mem hX) hp) ?_
  rw [hg, show gamma (0 : Fin (n + 1)) = handlePushA n * (alpha 1)⁻¹ by
    rw [handlePushA_eq, mul_inv_cancel_right]]
  refine ⟨_, mul_mem mem_fixingGroup.2.1 (inv_mem ?_), rfl⟩
  rw [← Fin.succ_zero_eq_one, ← (tail_alpha_beta (0 : Fin (n + 1))).1]
  exact tail_mem_fixingGroup (alpha_beta_mem_twistGroup n).1

include hπ hinner in
/-- **The degenerate triangle.** -/
theorem exists_degenerate_lift :
    ∃ q ∈ fixingGroup n, ∃ r ∈ fixingGroup n ⊔ Subgroup.zpowers
        ((beta 0 * (alpha 0)⁻¹ * beta 0) * (beta 0 * (alpha 0)⁻¹ * beta 0)),
      π ((exchange (0 : Fin (n + 1)))⁻¹ * handlePushB n * exchange (0 : Fin (n + 1))) =
        π (q * handlePushB n * exchange (0 : Fin (n + 1)) * r) := by
  obtain ⟨a0, -, b0, -, -, he, hA, hB⟩ := front_values (n := n)
  obtain ⟨hp, hq⟩ := push_mem_fixingGroup π hπ hinner
  obtain ⟨q, hq1, hq2⟩ := mul_mem (inv_mem hp) hq
  obtain ⟨X, hX1, hX2⟩ := front_push_mem π hπ
  refine ⟨q, hq1, ((beta 0 * (alpha 0)⁻¹ * beta 0) * (beta 0 * (alpha 0)⁻¹ * beta 0))⁻¹ *
    (X * (alpha 0)⁻¹ * (handlePushA n)⁻¹ * handlePushB n), ?_, ?_⟩
  · refine mul_mem (inv_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))
      (Subgroup.mem_sup_left (mul_mem (mul_mem (mul_mem hX1 (inv_mem ?_)) (inv_mem ?_)) ?_))
    exacts [mem_fixingGroup.1, mem_fixingGroup.2.1, mem_fixingGroup.2.2]
  · have h := congrArg (π.comp (front n)) exchange_inv_conj_handlePushB
    simp only [MonoidHom.comp_apply, map_mul, map_inv, map_front_blockTwist π hπ, flipFactors,
      List.prod_cons, List.prod_nil, a0, b0, he, hA, hB, inv_one, mul_one, one_mul] at h
    simp only [map_mul, map_inv, a0] at hX2 ⊢
    rw [h, hq2, hX2]
    simp only [mul_assoc, mul_inv_rev]

end FiniteTypeFoundations.JohnsonKernel
