/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.FanStar

/-!
# Every fan becomes regular after finitely many starrings of edges

Edges are starred at the zeros of functionals that vanish on walls of the fan, until no cone is cut
by the zeros of any of them.

* `DefectTQFT.Linear.IsRegularizable`, `DefectTQFT.Linear.IsFan.exists_isRegularizable`.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

noncomputable section

variable {V N : Type*} [DecidableEq V] [AddCommGroup N] [Module ℝ N]

variable {A : Set (Dual ℝ N)} {ρ : V → N} {H : V → ℝ} {L : Chain V}

/-- A fan with a strictly convex function is regular. -/
theorem IsRegular.of_isConvexAt (hi : ∀ s ∈ L.support, LinearIndependent ℝ fun v : s => ρ v)
    (h : ∀ s s' v v', IsWall L s s' v v' → IsConvexAt ∅ ρ H s s' v v') : IsRegular ρ L := by
  choose! m hm using fun s hs => exists_dual_eq (hi s hs) H
  refine ⟨H, m, hm, fun s hs s' hs' v hv v' hv' he hne => ?_⟩
  have hw : IsWall L s s' v v' := ⟨hs, hs', hv, hv', he, hne⟩
  obtain ⟨c, hc, -, hcv', hcρ, hH | ⟨φ, hφ, -⟩⟩ := h s s' v v' hw
  swap
  · exact hφ.elim
  have h₀ := congrArg (m s) hcρ
  rw [hw.linearCombination_eq hc, map_zero, map_add, map_sum, map_smul, smul_eq_mul,
    sum_congr rfl fun z hz => by rw [map_smul, hm s hs z hz]] at h₀
  rw [hw.linearCombination_eq hc, smul_eq_mul] at hH
  exact lt_of_mul_lt_mul_left (by linarith) hcv'.le

/-- The absolute value of a functional whose zeros do not cut a cone is convex at its walls. -/
theorem IsWall.linearCombination_abs_nonneg {s s' : Finset V} {v v' : V} (h : IsWall L s s' v v')
    {c : V →₀ ℝ} (hc : c.support ⊆ s ∪ s') (hcv' : 0 < c v')
    (hcρ : Finsupp.linearCombination ℝ ρ c = 0) {φ : Dual ℝ N}
    (hφ : (∀ z ∈ s, 0 ≤ φ (ρ z)) ∨ ∀ z ∈ s, φ (ρ z) ≤ 0) :
    0 ≤ Finsupp.linearCombination ℝ (fun z => |φ (ρ z)|) c := by
  have h₀ := congrArg φ hcρ
  rw [h.linearCombination_eq hc, map_zero, map_add, map_sum, map_smul, smul_eq_mul] at h₀
  rw [h.linearCombination_eq hc, smul_eq_mul]
  rcases hφ with hφ | hφ
  · rw [sum_congr rfl fun z hz => by rw [abs_of_nonneg (hφ z hz), ← map_smul]]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (φ (ρ v'))) hcv'.le]
  · rw [sum_congr rfl fun z hz => by rw [abs_of_nonpos (hφ z hz), smul_neg, ← map_smul],
      sum_neg_distrib]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (φ (ρ v'))) hcv'.le]

/-- If the zeros of the functionals in `A` cut no cone, a sum of absolute values makes a convex
function strictly convex. -/
theorem exists_isConvexAt_empty (hA : A.Finite)
    (h : ∀ s s' v v', IsWall L s s' v v' → IsConvexAt A ρ H s s' v v')
    (hcut : ∀ φ ∈ A, ∀ s ∈ L.support, (∀ z ∈ s, 0 ≤ φ (ρ z)) ∨ ∀ z ∈ s, φ (ρ z) ≤ 0) :
    ∃ H' : V → ℝ, ∀ s s' v v', IsWall L s s' v v' → IsConvexAt ∅ ρ H' s s' v v' := by
  obtain ⟨H', hH'⟩ := exists_isConvexFor_false hA.toFinset (fun φ z => |φ (ρ z)|) h
    fun s s' v v' hw c hc hcv hcv' hcρ => ⟨fun φ hφ => hw.linearCombination_abs_nonneg hc hcv' hcρ
      (hcut φ (hA.mem_toFinset.1 hφ) s hw.mem_left), fun ⟨φ, hφ, h₀, hφv, hφv'⟩ =>
        ⟨φ, hA.mem_toFinset.2 hφ, by
          rw [hw.linearCombination_eq hc, sum_eq_single_of_mem v hw.left fun z hz hzv => by
            rw [h₀ z (mem_erase.2 ⟨hzv, hz⟩), abs_zero, smul_zero]]
          exact add_pos (mul_pos hcv' (abs_pos.2 hφv')) (mul_pos hcv (abs_pos.2 hφv))⟩⟩
  refine ⟨H', fun s s' v v' hw => ?_⟩
  obtain ⟨c, hc, hcv, hcv', hcρ, hH⟩ := hH' s s' v v' hw
  exact ⟨c, hc, hcv, hcv', hcρ, hH.imp_right False.elim⟩

/-- The fan becomes regular after `k` starrings. -/
def IsRegularizable : ℕ → (V → N) → Chain V → Prop
  | 0, ρ, L => IsFan ρ L ∧ IsRegular ρ L
  | k + 1, ρ, L => IsFan ρ L ∧ ∃ (e : Finset V) (α : V → ℝ) (t : V), e.Nonempty ∧
      (∃ s ∈ L.support, e ⊆ s) ∧ (∀ x ∈ e, 0 < α x) ∧ (∀ s ∈ L.support, t ∉ s) ∧
        IsRegularizable k (Function.update ρ t (∑ x ∈ e, α x • ρ x)) (starAt e t L)

/-- The edges of `L` cut by the zeros of `φ`. -/
def cutEdges (φ : Dual ℝ N) (ρ : V → N) (L : Chain V) : Finset (V × V) :=
  L.support.biUnion fun s => {p ∈ s ×ˢ s | 0 < φ (ρ p.1) ∧ φ (ρ p.2) < 0}

theorem mem_cutEdges {φ : Dual ℝ N} {a b : V} : (a, b) ∈ cutEdges φ ρ L ↔
    ∃ s ∈ L.support, a ∈ s ∧ b ∈ s ∧ 0 < φ (ρ a) ∧ φ (ρ b) < 0 := by
  simp [cutEdges, and_assoc]

/-- If no edge is cut, no cone is. -/
theorem nonneg_or_nonpos_of_cutEdges {φ : Dual ℝ N} (h : cutEdges φ ρ L = ∅) {s : Finset V}
    (hs : s ∈ L.support) : (∀ z ∈ s, 0 ≤ φ (ρ z)) ∨ ∀ z ∈ s, φ (ρ z) ≤ 0 := by
  by_contra! hs'
  obtain ⟨⟨b, hb, hφb⟩, a, ha, hφa⟩ := hs'
  exact notMem_empty (a, b) (h ▸ mem_cutEdges.2 ⟨s, hs, ha, hb, hφa, hφb⟩)

variable {a b t : V} {α β : ℝ}

/-- A starring on the zeros of `φ` leaves one cut edge less. -/
theorem cutEdges_starAt_subset (ht : ∀ s ∈ L.support, t ∉ s) {φ : Dual ℝ N}
    (hφ : φ (ρ t) = 0) :
    cutEdges φ ρ (starAt {a, b} t L) ⊆ (cutEdges φ ρ L).erase (a, b) := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨s, hs, hx, hy, hφx, hφy⟩ := mem_cutEdges.1 hxy
  rw [mem_erase, mem_cutEdges, Ne, Prod.mk_inj]
  rcases mem_support_starAt ht hs with ⟨hs, hab⟩ | ⟨u, hu, hab, z, hz, rfl⟩
  · refine ⟨?_, s, hs, hx, hy, hφx, hφy⟩
    rintro ⟨rfl, rfl⟩
    exact hab (by simp [insert_subset_iff, hx, hy])
  · have hx' := mem_of_mem_insert_of_ne hx (by rintro rfl; exact hφx.ne' hφ)
    have hy' := mem_of_mem_insert_of_ne hy (by rintro rfl; exact hφy.ne hφ)
    refine ⟨?_, u, hu, mem_of_mem_erase hx', mem_of_mem_erase hy', hφx, hφy⟩
    rintro ⟨rfl, rfl⟩
    rcases mem_insert.1 hz with rfl | hz
    · exact ne_of_mem_erase hx' rfl
    · exact ne_of_mem_erase hy' (mem_singleton.1 hz).symm

/-- A starring keeps the cones of which `φ` cuts none. -/
theorem cutEdges_starAt_eq_empty (ht : ∀ s ∈ L.support, t ∉ s) {φ : Dual ℝ N}
    (hα : 0 < α) (hβ : 0 < β) (hρ : ρ t = α • ρ a + β • ρ b) (hφ : cutEdges φ ρ L = ∅) :
    cutEdges φ ρ (starAt {a, b} t L) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro ⟨x, y⟩ hxy
  obtain ⟨s, hs, hx, hy, hφx, hφy⟩ := mem_cutEdges.1 hxy
  rcases mem_support_starAt ht hs with ⟨hs, -⟩ | ⟨u, hu, hab, z, -, rfl⟩
  · exact notMem_empty (x, y) (hφ ▸ mem_cutEdges.2 ⟨s, hs, hx, hy, hφx, hφy⟩)
  · have ha : a ∈ u := hab (by simp)
    have hb : b ∈ u := hab (by simp)
    have hφt : φ (ρ t) = α * φ (ρ a) + β * φ (ρ b) := by simp [hρ]
    rcases nonneg_or_nonpos_of_cutEdges hφ hu with h | h
    · refine hφy.not_ge ((mem_insert.1 hy).elim (fun hy => ?_) fun hy => h y (mem_of_mem_erase hy))
      rw [hy, hφt]
      exact add_nonneg (mul_nonneg hα.le (h a ha)) (mul_nonneg hβ.le (h b hb))
    · refine hφx.not_ge ((mem_insert.1 hx).elim (fun hx => ?_) fun hx => h x (mem_of_mem_erase hx))
      rw [hx, hφt]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα.le (h a ha))
        (mul_nonpos_of_nonneg_of_nonpos hβ.le (h b hb))

/-- Starring an edge keeps fans and their convex functions. -/
theorem IsFan.starAt_update (h : IsFan ρ L)
    (hH : ∀ s s' v v', IsWall L s s' v v' → IsConvexAt A ρ H s s' v v')
    (ht : ∀ s ∈ L.support, t ∉ s) {s : Finset V} (hs : s ∈ L.support) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (hα : 0 < α) (hβ : 0 < β) :
    IsFan (Function.update ρ t (α • ρ a + β • ρ b)) (starAt {a, b} t L) ∧
      ∃ H', ∀ s s' v v', IsWall (starAt {a, b} t L) s s' v v' →
        IsConvexAt A (Function.update ρ t (α • ρ a + β • ρ b)) H' s s' v v' := by
  set ρ' := Function.update ρ t (α • ρ a + β • ρ b) with hρ'
  have hρ {s : Finset V} (hs : s ∈ L.support) {x : V} (hx : x ∈ s) : ρ' x = ρ x :=
    Function.update_of_ne (ne_of_mem_of_not_mem hx (ht s hs)) _ _
  have hi : ∀ s ∈ L.support, LinearIndependent ℝ fun v : s => ρ' v := fun s hs => by
    simpa only [hρ hs (Subtype.prop _)] using h.linearIndependent s hs
  have hH' : ∀ s s' v v', IsWall L s s' v v' → IsConvexAt A ρ' H s s' v v' := by
    intro s s' v v' hw
    obtain ⟨c, hc, hcv, hcv', hcρ, hc'⟩ := hH s s' v v' hw
    refine ⟨c, hc, hcv, hcv', ?_, hc'.imp_right ?_⟩
    · rw [hρ', linearCombination_update ρ _ (Finsupp.notMem_support_iff.1 fun h => ?_), hcρ]
      exact (mem_union.1 (hc h)).elim (ht s hw.mem_left) (ht s' hw.mem_right)
    · rintro ⟨φ, hφ, h₀, hφv, hφv'⟩
      refine ⟨φ, hφ, fun x hx => ?_, ?_, ?_⟩
      · rw [hρ hw.mem_left (mem_of_mem_erase hx), h₀ x hx]
      · rwa [hρ hw.mem_left hw.left]
      · rwa [hρ hw.mem_right hw.right]
  let w : V →₀ ℝ := Finsupp.single a α + Finsupp.single b β
  have hw₀ : ∀ x ∈ ({a, b} : Finset V), 0 < w x := by
    simp [w, hab, hab.symm, hα, hβ]
  have hw : w.support = {a, b} := by
    refine subset_antisymm (Finsupp.support_add.trans (union_subset ?_ ?_)) fun x hx =>
      Finsupp.mem_support_iff.2 (hw₀ x hx).ne'
    · exact Finsupp.support_single_subset.trans (by simp)
    · exact Finsupp.support_single_subset.trans (by simp)
  have hte : t ∉ ({a, b} : Finset V) := fun h => ht s hs (by
    rcases mem_insert.1 h with rfl | h
    exacts [ha, mem_singleton.1 h ▸ hb])
  have hwρ : Finsupp.linearCombination ℝ ρ' w = ρ' t := by
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, hρ hs ha,
      hρ hs hb, hρ', Function.update_self]
  obtain ⟨ε, hε⟩ := (eventually_isConvexAt hH' ht hte hw hw₀ hwρ).exists
  exact ⟨.of_isConvexAt (by rw [bd_starAt, h.bd_eq_zero, map_zero])
    (fun s hs => card_of_mem_support_starAt ht h.card_eq hs)
    (fun s hs => linearIndependent_of_mem_support_starAt ht hte hw hwρ hi hs) hε, _, hε⟩

/-- Every fan becomes regular after finitely many starrings of edges. -/
theorem IsFan.exists_isRegularizable [Infinite V] [FiniteDimensional ℝ N] (h : IsFan ρ L) :
    ∃ k, IsRegularizable k ρ L := by
  classical
  obtain ⟨A, hA, hconv⟩ := h.exists_isConvexAt
  suffices key : ∀ (B : Finset (Dual ℝ N)) (ρ : V → N) (L : Chain V), IsFan ρ L →
      (∃ H, ∀ s s' v v', IsWall L s s' v v' → IsConvexAt A ρ H s s' v v') →
      (∀ φ ∈ A, φ ∉ B → cutEdges φ ρ L = ∅) → ∃ k, IsRegularizable k ρ L from
    key hA.toFinset ρ L h ⟨0, hconv⟩ fun φ hφ hφ' => absurd (hA.mem_toFinset.2 hφ) hφ'
  intro B
  induction B using Finset.induction_on with
  | empty =>
    rintro ρ L hF ⟨H, hH⟩ hcut
    obtain ⟨H', hH'⟩ := exists_isConvexAt_empty hA hH fun φ hφ s hs =>
      nonneg_or_nonpos_of_cutEdges (hcut φ hφ (notMem_empty φ)) hs
    exact ⟨0, hF, .of_isConvexAt hF.linearIndependent hH'⟩
  | insert φ B hφB ih =>
    intro ρ L hF hH hcut
    induction hn : (cutEdges φ ρ L).card using Nat.strong_induction_on generalizing ρ L with
    | _ n ihn =>
      rcases eq_empty_or_nonempty (cutEdges φ ρ L) with h₀ | ⟨⟨a, b⟩, hab⟩
      · refine ih ρ L hF hH fun ψ hψ hψB => ?_
        rcases eq_or_ne ψ φ with rfl | hψφ
        exacts [h₀, hcut ψ hψ (by simp [hψφ, hψB])]
      obtain ⟨s, hs, ha, hb, hφa, hφb⟩ := mem_cutEdges.1 hab
      have hne : a ≠ b := by
        rintro rfl
        exact hφa.not_gt hφb
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (L.support.biUnion id)
      have ht : ∀ s ∈ L.support, t ∉ s := fun s hs h => ht (mem_biUnion.2 ⟨s, hs, h⟩)
      obtain ⟨H, hH⟩ := hH
      obtain ⟨hF', hH'⟩ := hF.starAt_update hH ht hs ha hb hne (neg_pos.2 hφb) hφa
      set ρ' := Function.update ρ t (-φ (ρ b) • ρ a + φ (ρ a) • ρ b) with hρ'
      have hρ {s : Finset V} (hs : s ∈ L.support) {x : V} (hx : x ∈ s) : ρ' x = ρ x :=
        Function.update_of_ne (ne_of_mem_of_not_mem hx (ht s hs)) _ _
      have hcuts (ψ : Dual ℝ N) : cutEdges ψ ρ' L = cutEdges ψ ρ L := by
        refine biUnion_congr rfl fun s hs => filter_congr fun p hp => ?_
        rw [hρ hs (mem_product.1 hp).1, hρ hs (mem_product.1 hp).2]
      have hρt : ρ' t = -φ (ρ b) • ρ' a + φ (ρ a) • ρ' b := by
        rw [hρ hs ha, hρ hs hb, hρ', Function.update_self]
      have hlt : (cutEdges φ ρ' (starAt {a, b} t L)).card < n := by
        refine hn ▸ (card_le_card (cutEdges_starAt_subset ht ?_)).trans_lt ?_
        · simp [hρt, hρ hs ha, hρ hs hb, mul_comm]
        · exact hcuts φ ▸ card_erase_lt_of_mem (hcuts φ ▸ hab)
      obtain ⟨k, hk⟩ := ihn _ hlt ρ' _ hF' hH' (fun ψ hψ hψB => cutEdges_starAt_eq_empty
        ht (neg_pos.2 hφb) hφa hρt (hcuts ψ ▸ hcut ψ hψ hψB)) rfl
      refine ⟨k + 1, hF, {a, b}, fun x => if x = a then -φ (ρ b) else φ (ρ a), t, by simp,
        ⟨s, hs, by simp [insert_subset_iff, ha, hb]⟩, ?_, ht, ?_⟩
      · simp [hne.symm, hφa, hφb]
      · rw [sum_pair hne]
        simpa only [if_true, if_neg hne.symm] using hk

end

end DefectTQFT.Linear
