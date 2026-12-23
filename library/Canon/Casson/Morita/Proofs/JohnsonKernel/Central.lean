/-
The commutators of the pushes of handles along the first one.
-/
import Canon.Casson.Morita.Proofs.Core.Homomorphisms
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerKernel
import Canon.Casson.Morita.Proofs.JohnsonKernel.Normaliser

/-!
# Commutators of pushes along the first handle

A homomorphism of the stabiliser of the surface word that kills the twists of blocks makes the
push of a loop round some of the handles commute with what fixes the loop, by the kernel of capping
in that genus.  So the commutators of the pushes of the handles along the first commute with the
pushes and with the twist of the first handle.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.commute_window_handlePush`
* `FiniteTypeFoundations.JohnsonKernel.commute_commutator_push`
* `FiniteTypeFoundations.JohnsonKernel.commute_commutatorElement_push`
-/

open scoped commutatorElement

namespace FiniteTypeFoundations.JohnsonKernel

open QuotientGroup (mk)
open Surface.Johnson (wordStabilizer genA genB)
open MoritaCore (Aut blockTwist relatorConj)

variable {g : ℕ} {G : Type*} [Group G]

section Kill

variable (π : wordStabilizer g →* G)
  (hπ : ∀ p h (hph : p + h ≤ g), π (blockTwist p h hph) = 1)

include hπ in
/-- **The push of a block commutes with what fixes its loop.** -/
theorem commute_window_handlePush {n p : ℕ} (hn : 1 ≤ n) (h : p + (n + 1) ≤ g)
    (β : wordStabilizer (n + 1)) (hβ : (β : Aut (n + 1)) (genA 0) = genA 0) :
    Commute (π (window h (handlePush n * alpha 0))) (π (window h β)) := by
  set W := handlePush n * alpha 0
  have hW := realises_handlePush n
  have hconj : ∀ z, (mk ((β * W * β⁻¹ : wordStabilizer (n + 1)).1 z) : _ ⧸ wordClosure (n + 1)) =
      mk ((W : Aut (n + 1)) z) := fun z => by
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
    rw [mk_apply_congr β (y := (genA 0)⁻¹ * (β : Aut (n + 1))⁻¹ z * ((genA 0)⁻¹)⁻¹)
      (realises_iff.1 hW _)]
    simp only [map_mul, map_inv, hβ, MulAut.apply_inv_self, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv]
    exact (realises_iff.1 hW z).symm
  have htriv : ∀ u, ((β * W * β⁻¹ * W⁻¹ : wordStabilizer (n + 1)) : Aut (n + 1)) u * u⁻¹ ∈
      wordClosure (n + 1) := fun u => by
    have e := hconj ((W : Aut (n + 1))⁻¹ u)
    rw [MulAut.apply_inv_self] at e
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
    simpa only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply] using e
  obtain ⟨j, hj⟩ := mem_zpowers_relatorConj_of_trivial (by omega) _ htriv
  have e := congrArg (π.comp (window h)) hj
  rw [map_zpow, MonoidHom.comp_apply, ← MoritaCore.blockTwist_self, window_blockTwist, hπ,
    one_zpow, MonoidHom.comp_apply, map_mul, map_mul, map_mul, map_inv, map_mul, map_mul, map_mul,
    map_inv, map_inv, map_inv] at e
  exact eq_mul_inv_iff_mul_eq.1 (mul_inv_eq_one.1 e.symm).symm

end Kill

section Base

/-- The window of all handles is the identity. -/
theorem window_self {k : ℕ} (α : wordStabilizer k) :
    window (p := 0) (zero_add k).le α = α := by
  have e : placeHandle (p := 0) (zero_add k).le = id := funext fun i => Fin.ext (zero_add _)
  exact window_eq _ (fun a => by simp [place, e, Sum.map_id_id])
    fun b hb => absurd (by simp [place, e] : place _ b = b) (hb b)

/-- The twist of the first handle fixes the pushes of the next. -/
theorem commute_alpha_handlePush :
    Commute (alpha 0) (handlePushA 0) ∧ Commute (alpha 0) (handlePushB 0) ∧
      Commute (alpha 0) (handlePushA₂) ∧ Commute (alpha 0) (handlePushB₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact alpha_zero_mul_handlePush
  · have h := prod_eq_prod (l := [alpha 0] ++ factorsB 0) (r := factorsB 0 ++ [alpha 0]) (by
        decide +kernel)
    simpa [handlePushB, Commute, SemiconjBy, List.prod_append, mul_assoc] using h
  · have h := prod_eq_prod (l := [alpha 0] ++ factorsA₂) (r := factorsA₂ ++ [alpha 0]) (by
        decide +kernel)
    simpa [handlePushA₂, factorsA₂, handlePushA, Commute, SemiconjBy, List.prod_append, mul_assoc]
      using h
  · have h := prod_eq_prod (l := [alpha 0] ++ factorsB₂) (r := factorsB₂ ++ [alpha 0]) (by
        decide +kernel)
    simpa [handlePushB₂, factorsB₂, handlePushB, Commute, SemiconjBy, List.prod_append, mul_assoc]
      using h

/-- The pushes fix the loop `a 0`. -/
theorem handlePush_apply_genA :
    (handlePushA 0 : Aut 2) (genA 0) = genA 0 ∧ (handlePushB 0 : Aut 2) (genA 0) = genA 0 ∧
      (handlePushA₂ : Aut 3) (genA 0) = genA 0 ∧ (handlePushB₂ : Aut 3) (genA 0) = genA 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The twist of the first handle in a window at the start. -/
theorem window_alpha_zero {m n : ℕ} (h : 0 + (m + 1) ≤ n + 1) :
    window h (alpha 0) = alpha 0 :=
  (window_alpha_beta h 0).1.trans (congrArg alpha (Fin.ext (zero_add _)))

/-- **The commutator of the two pushes in genus two.** -/
theorem commute_commutator (π : wordStabilizer 2 →* G)
    (hπ : ∀ p h (hph : p + h ≤ 2), π (blockTwist p h hph) = 1) (β : wordStabilizer 2)
    (hβ : (β : Aut 2) (genA 0) = genA 0) (hx : Commute (π (alpha 0)) (π β)) :
    Commute (π ((handlePushB 0)⁻¹ * (handlePushA 0)⁻¹ * handlePushB 0 * handlePushA 0)) (π β) := by
  have hW : ∀ {α : wordStabilizer 2}, (α : Aut 2) (genA 0) = genA 0 →
      Commute (π (handlePush 1 * alpha 0)) (π α) := fun hα => by
    have h := commute_window_handlePush (g := 2) π hπ (p := 0) le_rfl (zero_add 2).le _ hα
    rwa [window_self, window_self] at h
  rw [handlePushA_commutator, show handlePush 1 = handlePush 1 * alpha 0 * (alpha 0)⁻¹ from
    (mul_inv_cancel_right _ _).symm]
  simp only [map_mul, map_inv, hπ, inv_one, one_mul]
  rw [← map_mul π (handlePush 1)]
  exact hx.inv_left.mul_left ((hW hβ).mul_left hx.inv_left)

/-- **The commutators of the pushes in genus three.** -/
theorem commute_commutator_three (π : wordStabilizer 3 →* G)
    (hπ : ∀ p h (hph : p + h ≤ 3), π (blockTwist p h hph) = 1) :
    ∀ u ∈ [alpha 0, handlePushA 1, handlePushB 1, handlePushA₂, handlePushB₂],
      Commute (π ((handlePushB 1)⁻¹ * (handlePushA 1)⁻¹ * handlePushB 1 * handlePushA 1))
        (π u) := by
  obtain ⟨eA, eB⟩ := window_handlePushAB (k := 0) (n := 1) (by omega : 0 + 2 ≤ 3)
  have ex := window_alpha_zero (m := 1) (n := 2) (by omega)
  obtain ⟨hA, hB, hA', hB'⟩ := commute_alpha_handlePush
  obtain ⟨fA, fB, fA', fB'⟩ := handlePush_apply_genA
  -- the first commutator and the pushes of the handle one
  have h1 : ∀ β : wordStabilizer 2, (β : Aut 2) (genA 0) = genA 0 → Commute (alpha 0) β →
      Commute (π ((handlePushB 1)⁻¹ * (handlePushA 1)⁻¹ * handlePushB 1 * handlePushA 1))
        (π (window (p := 0) (by omega : 0 + 2 ≤ 3) β)) := fun β hβ hxβ => by
    have h := commute_commutator (π.comp (window (p := 0) (g := 3) (by omega : 0 + 2 ≤ 3)))
      (fun p h hph => by rw [MonoidHom.comp_apply, window_blockTwist, hπ]) β hβ (hxβ.map _)
    simpa only [MonoidHom.comp_apply, map_mul, map_inv, eA, eB] using h
  have hA1 := eA ▸ h1 _ fA hA
  have hB1 := eB ▸ h1 _ fB hB
  have hx1 := ex ▸ h1 (alpha 0) (alpha_beta_gen 0 0).1 (Commute.refl _)
  -- the product of the two
  have h12 : ∀ β : wordStabilizer 3, (β : Aut 3) (genA 0) = genA 0 → Commute (π (alpha 0)) (π β) →
      Commute (π ((handlePushB 1)⁻¹ * (handlePushA 1)⁻¹ * handlePushB 1 * handlePushA 1 *
        (handlePushB₂⁻¹ * handlePushA₂⁻¹ * handlePushB₂ * handlePushA₂))) (π β) := fun β hβ hx => by
    have hW := commute_window_handlePush (g := 3) π hπ (p := 0) (n := 2) (by omega) (zero_add 3).le
      β hβ
    rw [window_self, window_self] at hW
    rw [handlePush_commutator_mul, show handlePush 2 = handlePush 2 * alpha 0 * (alpha 0)⁻¹ from
      (mul_inv_cancel_right _ _).symm]
    simp only [map_mul, map_inv, hπ, inv_one, one_mul]
    rw [← map_mul π (handlePush 2)]
    exact ((hx.inv_left.mul_left hx.inv_left).mul_left hx.inv_left).mul_left
      (hW.mul_left hx.inv_left)
  -- the second commutator is the first moved by the exchange
  have he : handlePushB₂⁻¹ * handlePushA₂⁻¹ * handlePushB₂ * handlePushA₂ =
      exchange (1 : Fin 2) * ((handlePushB 1)⁻¹ * (handlePushA 1)⁻¹ * handlePushB 1 *
        handlePushA 1) * (exchange (1 : Fin 2))⁻¹ := by
    simp [handlePushA₂, handlePushB₂, mul_assoc]
  set C := (handlePushB 1)⁻¹ * (handlePushA 1)⁻¹ * handlePushB 1 * handlePushA 1
  set D := handlePushB₂⁻¹ * handlePushA₂⁻¹ * handlePushB₂ * handlePushA₂
  have hmove : ∀ u, Commute (π C) (π u) →
      Commute (π D) (π (exchange (1 : Fin 2) * u * (exchange (1 : Fin 2))⁻¹)) := fun u hu => by
    simpa [he] using hu.map (MulAut.conj (π (exchange (1 : Fin 2))))
  have hsolve : ∀ u, Commute (π (C * D)) (π u) → Commute (π D) (π u) → Commute (π C) (π u) :=
    fun u h h' => by simpa using h.mul_left h'.inv_left
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  exacts [hx1, hA1, hB1, hsolve _ (h12 _ fA' (hA'.map π)) (hmove _ hA1),
    hsolve _ (h12 _ fB' (hB'.map π)) (hmove _ hB1)]

/-- The twist along a join moves the commutator of two pushes to one of neighbouring handles. -/
theorem commute_bracket {x a b d u : G} (hxa : Commute x a)
    (hc : Commute (b⁻¹ * a⁻¹ * b * a) d) (hu : Commute (b⁻¹ * a⁻¹ * b * a) u)
    (hu' : Commute ((x * a⁻¹ * b * a * d * a⁻¹)⁻¹ * a⁻¹ * (x * a⁻¹ * b * a * d * a⁻¹) * a) u) :
    Commute (a * d⁻¹ * a⁻¹ * d) u := by
  have e : (x * a⁻¹ * b * a * d * a⁻¹)⁻¹ * a⁻¹ * (x * a⁻¹ * b * a * d * a⁻¹) * a =
      a * d⁻¹ * a⁻¹ * d * (b⁻¹ * a⁻¹ * b * a) := by
    calc _ = a * d⁻¹ * a⁻¹ * b⁻¹ * a * (x⁻¹ * a⁻¹ * x) * a⁻¹ * b * a * d := by group
      _ = a * d⁻¹ * a⁻¹ * ((b⁻¹ * a⁻¹ * b * a) * d) := by
        rw [mul_assoc x⁻¹, ← hxa.inv_right.eq]
        group
      _ = _ := by rw [hc.eq]; group
  rw [e] at hu'
  simpa only [mul_inv_cancel_right] using hu'.mul_left hu.inv_left

end Base

section Pushes

variable {n : ℕ}

/-- The twist of the first handle commutes with the pushes. -/
theorem commute_alpha_push (k : Fin (n + 1)) :
    Commute (alpha 0) (pushA k) ∧ Commute (alpha 0) (pushB k) := by
  obtain ⟨eA, eB⟩ := window_handlePushAB (k := 0) (n := n) (by omega)
  have ex := window_alpha_zero (m := 1) (n := n + 1) (by omega)
  induction k using Fin.induction with
  | zero =>
    rw [pushA_zero, pushB_zero, ← eA, ← eB, ← ex]
    exact ⟨commute_alpha_handlePush.1.map _, commute_alpha_handlePush.2.1.map _⟩
  | succ k ih =>
    have hx : Commute (alpha 0) (exchange k.succ) := by
      rw [show exchange k.succ = _ from (congrArg exchange (Fin.ext (by simp))).trans
        (window_exchange (m := 1) (n := n + 1) (q := k + 1)
          (by omega : (k : ℕ) + 1 + 2 ≤ n + 2) 0).symm]
      exact (commute_window_alpha_zero _ (by omega) _).symm
    rw [pushA_succ, pushB_succ]
    exact ⟨(hx.mul_right ih.1).mul_right hx.inv_right, (hx.mul_right ih.2).mul_right hx.inv_right⟩

variable (π : wordStabilizer (n + 2) →* G)
  (hπ : ∀ p h (hph : p + h ≤ n + 2), π (blockTwist p h hph) = 1)

include hπ in
/-- The first commutator of pushes commutes with every push. -/
theorem commute_commutator_push {u : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n) :
    Commute (π ((handlePushB n)⁻¹ * (handlePushA n)⁻¹ * handlePushB n * handlePushA n)) (π u) := by
  set C := (handlePushB n)⁻¹ * (handlePushA n)⁻¹ * handlePushB n * handlePushA n with hC
  obtain ⟨eA, eB⟩ := window_handlePushAB (k := 0) (n := n) (by omega)
  have ex := window_alpha_zero (m := 1) (n := n + 1) (by omega)
  obtain ⟨fA, fB, -⟩ := handlePush_apply_genA
  obtain ⟨hA, hB, -⟩ := commute_alpha_handlePush
  have h2 : ∀ β : wordStabilizer 2, (β : Aut 2) (genA 0) = genA 0 → Commute (alpha 0) β →
      Commute (π C) (π (window (p := 0) (by omega : 0 + 2 ≤ n + 2) β)) := fun β hβ hxβ => by
    have h := commute_commutator (π.comp (window (p := 0) (g := n + 2) (by omega : 0 + 2 ≤ n + 2)))
      (fun p h hph => by rw [MonoidHom.comp_apply, window_blockTwist, hπ]) β hβ (hxβ.map _)
    simpa only [MonoidHom.comp_apply, map_mul, map_inv, eA, eB, hC] using h
  have hk : ∀ k : Fin (n + 1), Commute (π C) (π (pushA k)) ∧ Commute (π C) (π (pushB k)) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      rw [pushA_zero, pushB_zero, ← eA, ← eB]
      exact ⟨h2 _ fA hA, h2 _ fB hB⟩
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have h3 : 0 + 3 ≤ m + 1 + 2 := by omega
        obtain ⟨fA3, fB3⟩ := window_handlePushAB (k := 1) (n := m + 1) h3
        have hc := commute_commutator_three (π.comp (window (p := 0) h3))
          (fun p h hph => by rw [MonoidHom.comp_apply, window_blockTwist, hπ])
        have he : window (p := 0) h3 (exchange (1 : Fin 2)) = exchange k.succ :=
          (window_exchange (m := 2) (n := m + 2) (q := 0) h3 1).trans
            (congrArg exchange (Fin.ext (by simp [hk0])))
        have hk1 : k.castSucc = 0 := Fin.ext hk0
        rw [pushA_succ, pushB_succ, hk1, pushA_zero, pushB_zero, ← fA3, ← fB3, ← he, ← map_inv,
          ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← handlePushA₂, ← handlePushB₂]
        have hcA := hc handlePushA₂ (by simp)
        have hcB := hc handlePushB₂ (by simp)
        simp only [MonoidHom.comp_apply, map_mul, map_inv, fA3, fB3] at hcA hcB
        simp only [hC, map_mul, map_inv]
        exact ⟨hcA, hcB⟩
      · have hE : Commute C (exchange k.succ) := by
          have h2' := window_exchange (m := 1) (n := n + 1) (q := k + 1)
            (by omega : (k : ℕ) + 1 + 2 ≤ n + 2) 0
          have hCw : window (p := 0) (by omega : 0 + 2 ≤ n + 2)
              ((handlePushB 0)⁻¹ * (handlePushA 0)⁻¹ * handlePushB 0 * handlePushA 0) = C := by
            simp only [map_mul, map_inv, eA, eB, hC]
          rw [← hCw, show exchange k.succ = _ from
            (congrArg exchange (Fin.ext (by simp))).trans h2'.symm]
          exact window_commute _ _ (by omega) _ _
        have hE' := hE.map π
        have hstep : ∀ v, Commute (π C) (π v) →
            Commute (π C) (π (exchange k.succ * v * (exchange k.succ)⁻¹)) := fun v hv => by
          have := (hE'.mul_right hv).mul_right hE'.inv_right
          simpa only [map_mul, map_inv] using this
        rw [pushA_succ, pushB_succ]
        exact ⟨hstep _ ih.1, hstep _ ih.2⟩
  refine Subgroup.closure_induction (fun v hv => ?_) ?_ (fun v w _ _ hv hw => ?_)
    (fun v _ hv => ?_) hu
  · rcases hv with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    exacts [ex ▸ h2 _ (alpha_beta_gen 0 0).1 (Commute.refl _), (hk k).1, (hk k).2]
  · simp
  · simpa only [map_mul] using hv.mul_right hw
  · simpa only [map_inv] using hv.inv_right

/-- The twist of the handle two on the first push of the handle one and of its own. -/
theorem beta_two_conj_push {m : ℕ} :
    beta (0 : Fin (m + 1)).succ.succ * pushA (0 : Fin (m + 2)) *
        (beta (0 : Fin (m + 1)).succ.succ)⁻¹ = pushA 0 ∧
      beta (0 : Fin (m + 1)).succ.succ * pushA (0 : Fin (m + 1)).succ *
        (beta (0 : Fin (m + 1)).succ.succ)⁻¹ =
        pushB (0 : Fin (m + 1)).succ * pushA (0 : Fin (m + 1)).succ := by
  have h3 : 0 + 3 ≤ m + 1 + 2 := by omega
  obtain ⟨fA, fB⟩ := window_handlePushAB (k := 1) (n := m + 1) h3
  have he : window (p := 0) h3 (exchange (1 : Fin 2)) = exchange (0 : Fin (m + 1)).succ :=
    (window_exchange (m := 2) (n := m + 2) (q := 0) h3 1).trans
      (congrArg exchange (Fin.ext (by simp)))
  have hb2 : window (p := 0) h3 (beta 2) = beta (0 : Fin (m + 1)).succ.succ :=
    (window_alpha_beta h3 2).2.trans
      (congrArg beta (Fin.ext (by simp [Nat.mod_eq_of_lt (show 2 < m + 1 + 2 by omega)])))
  have hA : window (p := 0) h3 handlePushA₂ = pushA (0 : Fin (m + 1)).succ ∧
      window (p := 0) h3 handlePushB₂ = pushB (0 : Fin (m + 1)).succ := by
    rw [pushA_succ, pushB_succ, Fin.castSucc_zero, pushA_zero, pushB_zero, handlePushA₂,
      handlePushB₂, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, he, fA, fB]
    exact ⟨rfl, rfl⟩
  have hfix : beta 2 * handlePushA 1 * (beta 2)⁻¹ = handlePushA 1 := by
    have h := prod_eq_prod (l := [beta (2 : Fin 3)] ++ factorsA 1 ++ [(beta 2)⁻¹])
      (r := factorsA 1) (by decide +kernel)
    simpa [handlePushA, List.prod_append, mul_assoc] using h
  have hmove : beta 2 * handlePushA₂ * (beta 2)⁻¹ = handlePushB₂ * handlePushA₂ := by
    have h := prod_eq_prod (l := [beta (2 : Fin 3)] ++ factorsA₂ ++ [(beta 2)⁻¹])
      (r := factorsB₂ ++ factorsA₂) (by decide +kernel)
    simpa [handlePushA₂, handlePushB₂, factorsA₂, factorsB₂, handlePushA, handlePushB,
      List.prod_append, mul_assoc] using h
  have e1 := congrArg (window (p := 0) h3) hfix
  have e2 := congrArg (window (p := 0) h3) hmove
  simp only [map_mul, map_inv, fA, hb2, hA.1, hA.2] at e1 e2
  rw [pushA_zero]
  exact ⟨e1, e2⟩

include hπ in
/-- **The commutators of pushes commute with the pushes.**  The image of the group of the pushes
is of class two. -/
theorem commute_commutatorElement_push
    {u v w : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n) (hv : v ∈ pushGroup n)
    (hw : w ∈ pushGroup n) : Commute (π ⁅u, v⁆) (π w) := by
  set U := (pushGroup n).map π with hU
  have hnorm : 0 < n → ∀ θ : wordStabilizer (n + 1),
      π (tail (n + 1) θ) ∈ Subgroup.normalizer (U : Set G) := fun hn θ => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact map_tail_mem_normalizer π hπ θ
  set Z := Subgroup.centralizer (U : Set G)
  have hgen : ∀ g₀ ∈ pushGenerators n, π g₀ ∈ U := fun g₀ h =>
    Subgroup.mem_map_of_mem π (Subgroup.subset_closure h)
  have hx : π (alpha 0) ∈ U := hgen _ (by simp [pushGenerators])
  have hA : ∀ k, π (pushA k) ∈ U := fun k => hgen _ (by simp [pushGenerators])
  have hB : ∀ k, π (pushB k) ∈ U := fun k => hgen _ (by simp [pushGenerators])
  have hconjU' : 0 < n → ∀ θ : wordStabilizer (n + 1), ∀ a ∈ U,
      (π (tail (n + 1) θ))⁻¹ * a * π (tail (n + 1) θ) ∈ U := fun hn θ a ha =>
    (Subgroup.mem_normalizer_iff''.1 (hnorm hn θ) a).1 ha
  -- equivariance, symmetry, products
  have hconjZ : 0 < n → ∀ θ : wordStabilizer (n + 1), ∀ z ∈ Z,
      π (tail (n + 1) θ) * z * (π (tail (n + 1) θ))⁻¹ ∈ Z := fun hn θ z hz a ha => by
    have h := (Commute.symm (hz _ (hconjU' hn θ a ha) : Commute _ z)).map
      (MulAut.conj (π (tail (n + 1) θ)))
    exact (show Commute (π (tail (n + 1) θ) * z * (π (tail (n + 1) θ))⁻¹) a by
      simpa [mul_assoc] using h).symm
  have hmul : ∀ a b c : G, b ∈ U → ⁅a, b⁆ ∈ Z → ⁅a, c⁆ ∈ Z → ⁅a, b * c⁆ ∈ Z :=
    fun a b c hb h h' => by
    rw [show ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) by
      simp [commutatorElement_def, mul_assoc], h' b hb, mul_inv_cancel_right]
    exact mul_mem h h'
  have hswap : ∀ a b : G, ⁅a, b⁆ ∈ Z → ⁅b, a⁆ ∈ Z := fun a b h => by
    rw [← commutatorElement_inv]
    exact inv_mem h
  have hinv : ∀ a b : G, b ∈ U → ⁅a, b⁆ ∈ Z → ⁅a, b⁻¹⁆ ∈ Z := fun a b hb h => by
    rw [show ⁅a, b⁻¹⁆ = b⁻¹ * ⁅a, b⁆⁻¹ * b⁻¹⁻¹ by simp [commutatorElement_def, mul_assoc],
      (inv_mem h : _ ∈ Z) _ (inv_mem hb), mul_inv_cancel_right]
    exact inv_mem h
  have hall : ∀ a : G, ⁅a, π (alpha 0)⁆ ∈ Z → (∀ k, ⁅a, π (pushA k)⁆ ∈ Z) →
      (∀ k, ⁅a, π (pushB k)⁆ ∈ Z) → ∀ b ∈ U, ⁅a, b⁆ ∈ Z := by
    rintro a h1 h2 h3 _ ⟨b, hb, rfl⟩
    refine Subgroup.closure_induction (fun c hc => ?_) ?_ (fun c d hc _ h h' => ?_)
      (fun c hc h => ?_) hb
    · rcases hc with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
      exacts [h1, h2 k, h3 k]
    · simp
    · rw [map_mul]
      exact hmul a _ _ (Subgroup.mem_map_of_mem π hc) h h'
    · rw [map_inv]
      exact hinv a _ (Subgroup.mem_map_of_mem π hc) h
  -- the twist of the first handle
  have hxc : ∀ k, ⁅π (pushA k), π (alpha 0)⁆ ∈ Z ∧ ⁅π (pushB k), π (alpha 0)⁆ ∈ Z := fun k => by
    rw [← map_commutatorElement, ← map_commutatorElement,
      commutatorElement_eq_one_iff_commute.2 (commute_alpha_push k).1.symm,
      commutatorElement_eq_one_iff_commute.2 (commute_alpha_push k).2.symm, map_one]
    exact ⟨one_mem _, one_mem _⟩
  -- the two pushes of one handle
  set C := π ((handlePushB n)⁻¹ * (handlePushA n)⁻¹ * handlePushB n * handlePushA n) with hC
  have hCZ : C ∈ Z := by
    rintro _ ⟨a, ha, rfl⟩
    exact (commute_commutator_push π hπ ha).symm
  have h00 : ⁅π (pushA 0), π (pushB 0)⁆ ∈ Z := by
    have e : ⁅π (pushA 0), π (pushB 0)⁆ = π (pushA 0) * π (pushB 0) * C⁻¹ *
        (π (pushA 0) * π (pushB 0))⁻¹ := by
      simp [hC, pushA_zero, pushB_zero, commutatorElement_def, mul_assoc]
    rw [e, ← (inv_mem hCZ : C⁻¹ ∈ Z) _ (mul_mem (hA 0) (hB 0)) |>.symm, mul_inv_cancel_right]
    exact inv_mem hCZ
  -- the first push of the handle one
  have h0 : ∀ k, ⁅π (pushA 0), π (pushA k)⁆ ∈ Z ∧ ⁅π (pushA 0), π (pushB k)⁆ ∈ Z := fun k => by
    induction k using Fin.induction with
    | zero => exact ⟨by simp, h00⟩
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain rfl : k = 0 := Fin.ext hk0
        obtain ⟨gA', gB', -, -⟩ := gamma_one_conj_handlePush (n := m + 1) (by omega)
        have gA : gamma (0 : Fin (m + 1)).succ * pushA (0 : Fin (m + 2)) *
            (gamma (0 : Fin (m + 1)).succ)⁻¹ = pushA 0 := gA'
        have gB : gamma (0 : Fin (m + 1)).succ * pushB (0 : Fin (m + 2)) *
            (gamma (0 : Fin (m + 1)).succ)⁻¹ = alpha 0 * (pushA 0)⁻¹ * pushB 0 * pushA 0 *
              pushA (0 : Fin (m + 1)).succ * (pushA 0)⁻¹ := gB'
        obtain ⟨bA, bA'⟩ := beta_two_conj_push (m := m)
        have tg := tail_gamma (0 : Fin (m + 1))
        have tb := (tail_alpha_beta (0 : Fin (m + 1)).succ).2
        have hA01 : ⁅π (pushA (0 : Fin (m + 2))), π (pushA (0 : Fin (m + 1)).succ)⁆ ∈ Z := by
          have h : (π (tail (m + 2) (gamma 0))) * C * (π (tail (m + 2) (gamma 0)))⁻¹ ∈ Z :=
            hconjZ m.succ_pos _ C hCZ
          rw [tg] at h
          have hγA := congrArg π gA
          have hγB := congrArg π gB
          simp only [map_mul, map_inv] at hγA hγB
          have e : ∀ a b t : G, t * (b⁻¹ * a⁻¹ * b * a) * t⁻¹ = (t * b * t⁻¹)⁻¹ * (t * a * t⁻¹)⁻¹ *
              (t * b * t⁻¹) * (t * a * t⁻¹) := fun a b t => by group
          simp only [hC, map_mul, map_inv, e, ← pushA_zero, ← pushB_zero, hγA, hγB] at h
          have hD := hinv (π (pushA 0)) (π (pushA (0 : Fin (m + 1)).succ))⁻¹
            (inv_mem (hA _)) fun a ha => Commute.symm <| by
              have hc := commute_bracket (a := π (pushA 0)) (b := π (pushB 0))
                (d := π (pushA (0 : Fin (m + 1)).succ)) (u := a)
                ((commute_alpha_push 0).1.map π)
                (by simpa only [hC, map_mul, map_inv, ← pushA_zero, ← pushB_zero] using
                  Commute.symm (hCZ _ (hA _)))
                (by simpa only [hC, map_mul, map_inv, ← pushA_zero, ← pushB_zero] using
                  Commute.symm (hCZ _ ha))
                (by simpa only [mul_assoc] using Commute.symm (h a ha))
              simpa [commutatorElement_def] using hc
          simpa using hD
        refine ⟨hA01, ?_⟩
        have h : ⁅π (pushA (0 : Fin (m + 2))),
            π (pushB (0 : Fin (m + 1)).succ) * π (pushA (0 : Fin (m + 1)).succ)⁆ ∈ Z := by
          have h' := hconjZ m.succ_pos (beta (0 : Fin (m + 1)).succ) _ hA01
          rw [tb, conjugate_commutatorElement, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
            ← map_mul, bA, bA', map_mul] at h'
          exact h'
        have := hmul _ _ _ (mul_mem (hB _) (hA _)) h (hinv _ _ (hA _) hA01)
        rwa [mul_inv_cancel_right] at this
      · have te := (tail_exchange_blockTwist (m := n)).1 k
        have hE : Commute (pushA (0 : Fin (n + 1))) (exchange k.succ) := by
          rw [pushA_zero, ← (window_handlePushAB (k := 0) (n := n) (by omega)).1,
            show exchange k.succ = _ from (congrArg exchange (Fin.ext (by simp))).trans
              (window_exchange (m := 1) (n := n + 1) (q := k + 1)
                (by omega : (k : ℕ) + 1 + 2 ≤ n + 2) 0).symm]
          exact window_commute _ _ (by omega) _ _
        have hstep : ∀ b, ⁅π (pushA 0), π b⁆ ∈ Z →
            ⁅π (pushA 0), π (exchange k.succ * b * (exchange k.succ)⁻¹)⁆ ∈ Z := fun b hb => by
          have h := hconjZ k.pos (exchange k) _ hb
          rw [te, conjugate_commutatorElement, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
            ← map_mul, hE.symm.eq, mul_inv_cancel_right] at h
          exact h
        rw [pushA_succ, pushB_succ]
        exact ⟨hstep _ ih.1, hstep _ ih.2⟩
  have hA0 : ∀ b ∈ U, ⁅π (pushA 0), b⁆ ∈ Z :=
    hall _ (hxc 0).1 (fun k => (h0 k).1) fun k => (h0 k).2
  -- the second push of the handle one
  have hB0 : ∀ b ∈ U, ⁅π (pushB 0), b⁆ ∈ Z := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hall _ (hxc 0).2 (fun k => by rw [Fin.eq_zero k]; exact hswap _ _ h00)
        fun k => by rw [Fin.eq_zero k]; simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hn' : 0 < m + 1 := m.succ_pos
      intro b hb
      have hb1 : tail (m + 2) (beta 0) = beta (1 : Fin (m + 3)) :=
        (tail_alpha_beta _).2.trans (congrArg beta Fin.succ_zero_eq_one)
      have bA1 := (window_conj_handlePush (n := m + 1)).2.1
      rw [← pushA_zero, ← pushB_zero] at bA1
      set τ := π (tail (m + 2) (beta 0))
      have h := hconjZ hn' (beta 0) _ (hA0 _ (hconjU' hn' (beta 0) b hb))
      rw [conjugate_commutatorElement, show τ * (τ⁻¹ * b * τ) * τ⁻¹ = b by group,
        show τ * π (pushA 0) * τ⁻¹ = π (pushB 0) * π (pushA 0) by
          rw [← map_mul π (pushB 0), ← bA1, map_mul, map_mul, map_inv, ← hb1]] at h
      have h' := hmul b _ _ (mul_mem (hB 0) (hA 0)) (hswap _ _ h)
        (hinv _ _ (hA 0) (hswap _ _ (hA0 b hb)))
      rw [mul_inv_cancel_right] at h'
      exact hswap _ _ h'
  -- every push
  have hk : ∀ k, (∀ b ∈ U, ⁅π (pushA k), b⁆ ∈ Z) ∧ ∀ b ∈ U, ⁅π (pushB k), b⁆ ∈ Z := fun k => by
    induction k using Fin.induction with
    | zero => exact ⟨hA0, hB0⟩
    | succ k ih =>
      have hstep : ∀ a, (∀ b ∈ U, ⁅π a, b⁆ ∈ Z) →
          ∀ b ∈ U, ⁅π (exchange k.succ * a * (exchange k.succ)⁻¹), b⁆ ∈ Z := fun a ha b hb => by
        rw [← (tail_exchange_blockTwist (m := n)).1 k]
        have h := hconjZ k.pos (exchange k) _ (ha _ (hconjU' k.pos (exchange k) b hb))
        rw [conjugate_commutatorElement] at h
        simpa [mul_assoc] using h
      rw [pushA_succ, pushB_succ]
      exact ⟨hstep _ ih.1, hstep _ ih.2⟩
  have hfin : ⁅π u, π v⁆ ∈ Z := hswap _ _ <| hall _ (hswap _ _ (hall _ (by simp)
    (fun k => hswap _ _ (hxc k).1) (fun k => hswap _ _ (hxc k).2) _ (Subgroup.mem_map_of_mem π hv)))
    (fun k => hswap _ _ ((hk k).1 _ (Subgroup.mem_map_of_mem π hv)))
    (fun k => hswap _ _ ((hk k).2 _ (Subgroup.mem_map_of_mem π hv))) _
    (Subgroup.mem_map_of_mem π hu)
  rw [map_commutatorElement]
  exact (hfin _ (Subgroup.mem_map_of_mem π hw) : Commute (π w) _).symm

end Pushes

end FiniteTypeFoundations.JohnsonKernel
