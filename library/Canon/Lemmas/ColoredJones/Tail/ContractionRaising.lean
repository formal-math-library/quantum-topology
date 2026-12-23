/-
The kernel at the vertex made by contracting an arc still satisfies the raising identity.
-/
import Canon.Lemmas.ColoredJones.Tail.ContractionCycles
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# Raising across a contracted arc

When the arc joins two vertices, the total on each of them fixes the count on the arc, and the
identities at the two vertices cancel on the arc.  When the second end follows the first at one
vertex, the terms on the arc telescope over the count.

## Main results

* `ColoredJones.Tail.ContractionState.isRaising_contract`.
-/

open Equiv Finset

namespace ColoredJones.Tail

namespace ContractionState

variable {G R : Type*} [Fintype G] [DecidableEq G] [CommRing R] {P : ContractionState G R}
variable {η A : Rˣ} {N : ℕ} {a b d : G} {S : ℤ}

omit [Fintype G] [DecidableEq G] in
/-- A product of powers of one unit. -/
theorem prod_zpow_eq_zpow_sum (u : Rˣ) (s : Finset G) (f : G → ℤ) :
    ∏ z ∈ s, u ^ f z = u ^ ∑ z ∈ s, f z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert z s hz ih => rw [prod_insert hz, sum_insert hz, ih, zpow_add]

/-- `η ^ 4 = -A ^ 2` for integer exponents. -/
theorem zpow_four_eq (hη : (η : R) ^ 4 = -(A : R) ^ 2) :
    ((η ^ (4 : ℤ) : Rˣ) : R) = -((A ^ (2 : ℤ) : Rˣ) : R) := by
  rw [zpow_ofNat, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hη]

/-- If `η ^ 4 = -A ^ 2` then `η ^ 8 = A ^ 4`. -/
theorem zpow_eight_eq (hη : (η : R) ^ 4 = -(A : R) ^ 2) : η ^ (8 : ℤ) = A ^ (4 : ℤ) := by
  refine Units.ext ?_
  rw [show (8 : ℤ) = 4 + 4 by norm_num, zpow_add, Units.val_mul, zpow_four_eq hη]
  conv_rhs => rw [show (4 : ℤ) = 2 + 2 by norm_num, zpow_add, Units.val_mul]
  ring

omit [Fintype G] [DecidableEq G] in
/-- The factors around a vertex have product `1`. -/
theorem prod_raisingRatio (hη : (η : R) ^ 4 = -(A : R) ^ 2) (β m : G → ℤ) (s : Finset G)
    (hβ : ∑ z ∈ s, β z = 2 * (s.card : ℤ) - 4)
    (hm : 2 * ∑ z ∈ s, m z = (N : ℤ) * s.card + 2) :
    ∏ z ∈ s, raisingRatio η A N (β z) (m z) = 1 := by
  simp only [raisingRatio, prod_mul_distrib, prod_zpow_eq_zpow_sum, sum_sub_distrib,
    ← mul_sum, sum_const, nsmul_eq_mul]
  rw [show (s.card : ℤ) * 4 - 2 * ∑ z ∈ s, β z = 8 by omega,
    show 2 * ((s.card : ℤ) * N - 2 * ∑ z ∈ s, m z) = -4 by
      rw [mul_comm (s.card : ℤ)]; omega,
    zpow_eight_eq hη, ← zpow_add, add_neg_cancel, zpow_zero]

/-- If a function follows the factors around a vertex at all darts but one, it follows them at
that dart as well. -/
theorem step_of_others (hη : (η : R) ^ 4 = -(A : R) ^ 2) (σ : Perm G) (β m : G → ℤ) (c : G → R)
    (x : G) (hβ : ∑ z ∈ σ.cycleFinset x, β z = 2 * ((σ.cycleFinset x).card : ℤ) - 4)
    (hm : 2 * ∑ z ∈ σ.cycleFinset x, m z = (N : ℤ) * (σ.cycleFinset x).card + 2)
    (hc : ∀ z, σ.SameCycle x z → z ≠ x →
      c (σ z) = (raisingRatio η A N (β z) (m z) : R) * c z) :
    c (σ x) = (raisingRatio η A N (β x) (m x) : R) * c x := by
  have := Perm.step_of_prod_eq_one σ (fun z => raisingRatio η A N (β z) (m z)) c x
    (fun z h₁ h₂ => by rw [hc z h₁ h₂, Units.smul_def, smul_eq_mul])
    (prod_raisingRatio hη β m _ hβ hm)
  rwa [Units.smul_def, smul_eq_mul] at this

omit [CommRing R] in
/-- For an arc between two vertices the other joined darts are the disjoint union of those of the
two vertices. -/
theorem joined_erase_eq_of_not_sameCycle (hs : ¬ P.rot.SameCycle d (P.flip d)) :
    ((P.joined d).erase d).erase (P.flip d) =
        (P.rot.cycleFinset d).erase d ∪ (P.rot.cycleFinset (P.flip d)).erase (P.flip d) ∧
      Disjoint ((P.rot.cycleFinset d).erase d)
        ((P.rot.cycleFinset (P.flip d)).erase (P.flip d)) := by
  constructor
  · ext z
    simp only [joined, mem_erase, mem_union, Perm.mem_cycleFinset]
    constructor
    · rintro ⟨h₂, h₁, h | h⟩
      · exact Or.inl ⟨h₁, h⟩
      · exact Or.inr ⟨h₂, h⟩
    · rintro (⟨h₁, h⟩ | ⟨h₂, h⟩)
      · exact ⟨fun e => hs (e ▸ h), h₁, Or.inl h⟩
      · exact ⟨h₂, fun e => hs (e ▸ h).symm, Or.inr h⟩
  · rw [disjoint_left]
    intro z hz hz'
    simp only [mem_erase, Perm.mem_cycleFinset] at hz hz'
    exact hs (hz.2.trans hz'.2.symm)

omit [CommRing R] in
/-- When the second end follows the first, the joined darts are those of one vertex. -/
theorem joined_eq_of_rot_eq (hs : P.rot d = P.flip d) : P.joined d = P.rot.cycleFinset d := by
  rw [joined, Perm.cycleFinset_congr (f := P.rot) (x := P.flip d) (y := d), union_self]
  rw [← hs]
  exact (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl P.rot d)).symm

omit [Fintype G] [CommRing R] in
/-- A set without the two ends has the same total after the counts at the ends are set. -/
theorem pinch_sum {m : G → ℤ} {x : ℤ} (s : Finset G) (h₁ : d ∉ s) (h₂ : P.flip d ∉ s) :
    ∑ z ∈ s, P.pinch N m d x z = ∑ z ∈ s, m z :=
  sum_congr rfl fun _ hz => pinch_of_ne (fun e => h₁ (e ▸ hz)) fun e => h₂ (e ▸ hz)

omit [Fintype G] [CommRing R] in
/-- Lowering at a dart of a set lowers its total by `1`. -/
theorem sum_lower {m : G → ℤ} {z : G} {s : Finset G} (hz : z ∈ s) :
    ∑ w ∈ s, lower m z w = ∑ w ∈ s, m w - 1 := by
  rw [← sum_erase_add _ _ hz, ← sum_erase_add _ m hz, lower, Function.update_self,
    sum_congr rfl fun w hw => Function.update_of_ne (mem_erase.1 hw).1 _ _]
  ring

/-- Raising at a vertex made by two vertices. -/
theorem isRaising_merge (hη : (η : R) ^ 4 = -(A : R) ^ 2) (h : P.Contractible η A N a b S)
    (hc : P.Contracts a b d) (hs : ¬ P.rot.SameCycle d (P.flip d)) {y : G}
    (hy : y ≠ d ∧ y ≠ P.flip d) (hmem : y ∈ P.joined d) :
    (P.contract η N d).IsRaising η A N y := by
  intro m c hm hcyc
  obtain ⟨hC, hdisj⟩ := joined_erase_eq_of_not_sameCycle hs
  rw [cycleFinset_contract_of_mem hc hy hmem, hC, sum_union hdisj,
    card_union_of_disjoint hdisj] at hm
  rw [cycleFinset_contract_of_mem hc hy hmem, hC, sum_union hdisj]
  set C := P.rot.cycleFinset d with hCdef
  set C' := P.rot.cycleFinset (P.flip d) with hC'def
  have hdC : d ∈ C := Perm.mem_cycleFinset_self _ _
  have hdC' : P.flip d ∈ C' := Perm.mem_cycleFinset_self _ _
  have hCd' : P.flip d ∉ C := fun e => hs (Perm.mem_cycleFinset.1 e)
  have hC'd : d ∉ C' := fun e => hs (Perm.mem_cycleFinset.1 e).symm
  rw [show (((C.erase d).card + (C'.erase (P.flip d)).card : ℕ) : ℤ) = C.card + C'.card - 2 by
    have e₁ := card_erase_add_one hdC
    have e₂ := card_erase_add_one hdC'
    omega] at hm
  set S₁ := ∑ z ∈ C.erase d, m z with hS₁
  have sumC : ∀ x, ∑ z ∈ C, P.pinch N m d x z = S₁ + x := fun x => by
    rw [← sum_erase_add _ _ hdC, pinch_self (mem_inner.1 hc.left).1,
      pinch_sum _ (notMem_erase _ _) fun e => hCd' (mem_of_mem_erase e)]
  have sumC' : ∀ x, ∑ z ∈ C', P.pinch N m d x z =
      ∑ z ∈ C'.erase (P.flip d), m z + (N - x) := fun x => by
    rw [← sum_erase_add _ _ hdC', pinch_flip,
      pinch_sum _ (fun e => hC'd (mem_of_mem_erase e)) (notMem_erase _ _)]
  -- the count forced on the arc by a term that does not vanish
  have key₁ : ∀ z ∈ C.erase d, ∀ x, P.weight (P.pinch N (lower m z) d x) ≠ 0 →
      (0 ≤ x ∧ x ≤ N) ∧ 2 * (S₁ + x - 1) = (N : ℤ) * C.card := by
    intro z hz x hx
    simp only [mem_erase] at hz
    have hzd' : z ≠ P.flip d := fun e => hCd' (e ▸ hz.2)
    rw [lower_pinch hz.1 hzd'] at hx
    obtain ⟨h₀, h₁, h₂⟩ := h.support _ hx d hc.left
    rw [sum_lower hz.2, sumC] at h₂
    rw [lower, Function.update_of_ne hz.1.symm, pinch_self (mem_inner.1 hc.left).1] at h₀ h₁
    exact ⟨⟨h₀, h₁⟩, h₂⟩
  have key₂ : ∀ z ∈ C'.erase (P.flip d), ∀ x, P.weight (P.pinch N (lower m z) d x) ≠ 0 →
      (0 ≤ x ∧ x ≤ N) ∧ 2 * (S₁ + x) = (N : ℤ) * C.card := by
    intro z hz x hx
    simp only [mem_erase] at hz
    have hzd : z ≠ d := fun e => hC'd (e ▸ hz.2)
    rw [lower_pinch hzd hz.1] at hx
    obtain ⟨h₀, h₁, h₂⟩ := h.support _ hx d hc.left
    rw [lower, sum_congr rfl fun w (hw : w ∈ C) => Function.update_of_ne
      (fun e : w = z => hs ((Perm.mem_cycleFinset.1 hw).trans
        (by rw [e]; exact (Perm.mem_cycleFinset.1 hz.2).symm))) _ _, sumC] at h₂
    rw [lower, Function.update_of_ne hzd.symm, pinch_self (mem_inner.1 hc.left).1] at h₀ h₁
    exact ⟨⟨h₀, h₁⟩, h₂⟩
  by_cases hex : ∃ x : ℤ, 2 * (S₁ + x - 1) = (N : ℤ) * C.card
  swap
  · have z₁ : ∀ z ∈ C.erase d, (P.contract η N d).weight (lower m z) = 0 := fun z hz => by
      rw [contract_weight]
      refine sum_eq_zero fun x _ => ?_
      rw [not_ne_iff.1 fun hx => hex ⟨x, (key₁ z hz x hx).2⟩, mul_zero]
    have z₂ : ∀ z ∈ C'.erase (P.flip d), (P.contract η N d).weight (lower m z) = 0 :=
      fun z hz => by
        rw [contract_weight]
        refine sum_eq_zero fun x _ => ?_
        have hw : P.weight (P.pinch N (lower m z) d x) = 0 := not_ne_iff.1 fun hx =>
          hex ⟨x + 1, by have := (key₂ z hz x hx).2; linarith⟩
        rw [hw, mul_zero]
    rw [sum_eq_zero fun z hz => by rw [z₁ z hz, mul_zero],
      sum_eq_zero fun z hz => by rw [z₂ z hz, mul_zero], add_zero]
  obtain ⟨x₀, hx₀⟩ := hex
  have single : ∀ (z : G) (x₁ : ℤ),
      (∀ x, P.weight (P.pinch N (lower m z) d x) ≠ 0 → (0 ≤ x ∧ x ≤ N) ∧ x = x₁) →
      (P.contract η N d).weight (lower m z) = ((η ^ (P.turn d * (2 * x₁ - N)) : Rˣ) : R) *
        P.weight (P.pinch N (lower m z) d x₁) := by
    intro z x₁ hk
    rw [contract_weight]
    refine sum_eq_single x₁ (fun x _ hx => ?_) fun hn => ?_
    · rw [not_ne_iff.1 fun hw => hx (hk x hw).2, mul_zero]
    · rw [not_ne_iff.1 fun hw => hn (mem_Icc.2 (hk x₁ hw).1), mul_zero]
  have term₁ : ∀ z ∈ C.erase d, (P.contract η N d).weight (lower m z) =
      ((η ^ (P.turn d * (2 * x₀ - N)) : Rˣ) : R) * P.weight (lower (P.pinch N m d x₀) z) := by
    intro z hz
    rw [single z x₀ fun x hx => ⟨(key₁ z hz x hx).1, by have := (key₁ z hz x hx).2; omega⟩,
      lower_pinch (mem_erase.1 hz).1 fun e => hCd' (e ▸ mem_of_mem_erase hz)]
  have term₂ : ∀ z ∈ C'.erase (P.flip d), (P.contract η N d).weight (lower m z) =
      ((η ^ (P.turn d * (2 * (x₀ - 1) - N)) : Rˣ) : R) *
        P.weight (lower (P.pinch N m d (x₀ - 1)) z) := by
    intro z hz
    rw [single z (x₀ - 1) fun x hx => ⟨(key₂ z hz x hx).1, by
        have := (key₂ z hz x hx).2; omega⟩,
      lower_pinch (fun e : z = d => hC'd (e ▸ mem_of_mem_erase hz)) (mem_erase.1 hz).1]
  -- the function on the darts of the two vertices
  set p := P.rot.symm d with hp
  have hrp : P.rot p = d := P.rot.apply_symm_apply d
  have hpd : p ≠ d := fun e => hc.rot_ne_self h (e ▸ hrp)
  have hpC : P.rot.SameCycle d p := by
    conv => arg 2; rw [← hrp]
    exact Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _)
  have hpd' : p ≠ P.flip d := fun e => hs (e ▸ hpC)
  set cd : R := (raisingRatio η A N (P.corner p) (m p) : R) * c p with hcd
  set U : Rˣ := η ^ (2 * P.turn d) * A ^ (2 * ((N : ℤ) - 2 * x₀ + 1)) with hU
  set c' : G → R := fun z => if z = d then cd else if z = P.flip d then -(U : R) * cd else c z
    with hc'
  have gen : ∀ z, z ∈ P.joined d → z ≠ d → z ≠ P.flip d → P.rot z ≠ d → P.rot z ≠ P.flip d →
      c' (P.rot z) = (raisingRatio η A N (P.corner z) (m z) : R) * c' z := by
    intro z hz h₁ h₂ h₃ h₄
    have hsc : (P.contract η N d).rot.SameCycle y z := by
      rw [← Perm.mem_cycleFinset, cycleFinset_contract_of_mem hc hy hmem]
      exact mem_erase.2 ⟨h₂, mem_erase.2 ⟨h₁, hz⟩⟩
    have := hcyc z hsc
    rw [rot_contract_apply h hc h₁ h₂, if_neg h₃, if_neg h₄, contract_corner, if_neg h₃,
      if_neg h₄, add_zero, add_zero] at this
    simpa [hc', h₁, h₂, h₃, h₄] using this
  have relC : ∀ z, P.rot.SameCycle d z → z ≠ d →
      c' (P.rot z) = (raisingRatio η A N (P.corner z) (P.pinch N m d x₀ z) : R) * c' z := by
    intro z hz hzd
    have hzd' : z ≠ P.flip d := fun e => hs (e ▸ hz)
    rw [pinch_of_ne hzd hzd']
    by_cases h₃ : P.rot z = d
    · obtain rfl : z = p := P.rot.injective (h₃.trans hrp.symm)
      simp [hc', h₃, hzd, hzd', hcd]
    · exact gen z (mem_joined.2 (Or.inl hz)) hzd hzd' h₃ fun e => hs (e ▸
        Perm.sameCycle_apply_right.2 hz)
  have hβC := h.sum_corner d hc.left
  have hmC : 2 * ∑ z ∈ C, P.pinch N m d x₀ z = (N : ℤ) * C.card + 2 := by rw [sumC]; omega
  have hmC' : 2 * ∑ z ∈ C', P.pinch N m d (x₀ - 1) z = (N : ℤ) * C'.card + 2 := by
    rw [sumC']
    ring_nf at hm hx₀ ⊢
    omega
  have allC : ∀ z, P.rot.SameCycle d z →
      c' (P.rot z) = (raisingRatio η A N (P.corner z) (P.pinch N m d x₀ z) : R) * c' z := by
    intro z hz
    by_cases hzd : z = d
    · subst hzd
      exact step_of_others hη P.rot P.corner _ c' z hβC hmC relC
    · exact relC z hz hzd
  set r := P.rot.symm (P.flip d) with hr
  have hrr : P.rot r = P.flip d := P.rot.apply_symm_apply _
  have hrC : P.rot.SameCycle (P.flip d) r := by
    conv => arg 2; rw [← hrr]
    exact Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _)
  have hrcyc : C' = P.rot.cycleFinset r := Perm.cycleFinset_congr hrC
  have relC' : ∀ z, P.rot.SameCycle r z → z ≠ r →
      c' (P.rot z) =
        (raisingRatio η A N (P.corner z) (P.pinch N m d (x₀ - 1) z) : R) * c' z := by
    intro z hz hzr
    have hz' : P.rot.SameCycle (P.flip d) z := hrC.trans hz
    have hzd : z ≠ d := fun e => hs (e ▸ hz').symm
    by_cases hzd' : z = P.flip d
    · subst hzd'
      have hsc : (P.contract η N d).rot.SameCycle y p := by
        rw [← Perm.mem_cycleFinset, cycleFinset_contract_of_mem hc hy hmem]
        exact mem_erase.2 ⟨hpd', mem_erase.2 ⟨hpd, mem_joined.2 (Or.inl hpC)⟩⟩
      have := hcyc p hsc
      rw [rot_contract_apply h hc hpd hpd', if_pos hrp, contract_corner, if_pos hrp,
        if_neg (by rw [hrp]; exact hc.ne), add_zero] at this
      have e₁ : c' (P.rot (P.flip d)) = c (P.rot (P.flip d)) := by
        simp [hc', hc.rot_flip_ne h, hc.rot_flip_ne_self h]
      have e₂ : c' (P.flip d) = -(U : R) * cd := by simp [hc', hc.ne.symm]
      rw [e₁, this, e₂, pinch_flip, hcd]
      have eU : ((raisingRatio η A N (P.corner p + (P.corner (P.flip d) - P.turn d)) (m p) :
          Rˣ) : R) = -((raisingRatio η A N (P.corner (P.flip d)) ((N : ℤ) - (x₀ - 1)) * U *
            raisingRatio η A N (P.corner p) (m p) : Rˣ) : R) := by
        have e : raisingRatio η A N (P.corner (P.flip d)) ((N : ℤ) - (x₀ - 1)) * U *
            raisingRatio η A N (P.corner p) (m p) = η ^ (4 : ℤ) * A ^ (-2 : ℤ) *
              raisingRatio η A N (P.corner p + (P.corner (P.flip d) - P.turn d)) (m p) := by
          simp only [raisingRatio, hU]
          calc _ = η ^ (4 - 2 * P.corner (P.flip d) + 2 * P.turn d + (4 - 2 * P.corner p)) *
                A ^ (2 * ((N : ℤ) - 2 * (N - (x₀ - 1))) + 2 * ((N : ℤ) - 2 * x₀ + 1) +
                  2 * ((N : ℤ) - 2 * m p)) := by
                simp only [zpow_add]
                simp only [mul_assoc, mul_comm, mul_left_comm]
            _ = η ^ (4 + (4 - 2 * (P.corner p + (P.corner (P.flip d) - P.turn d)))) *
                A ^ (-2 + 2 * ((N : ℤ) - 2 * m p)) := by congr 2 <;> ring
            _ = _ := by
                simp only [zpow_add]
                simp only [mul_assoc, mul_comm, mul_left_comm]
        rw [e, Units.val_mul, Units.val_mul, zpow_four_eq hη, neg_mul, neg_mul, neg_neg,
          ← Units.val_mul, ← zpow_add]
        simp
      rw [eU]
      push_cast
      ring
    · rw [pinch_of_ne hzd hzd']
      exact gen z (mem_joined.2 (Or.inr hz')) hzd hzd'
        (fun e => hs (e ▸ Perm.sameCycle_apply_right.2 hz').symm)
        fun e => hzr (P.rot.injective (e.trans hrr.symm))
  have allC' : ∀ z, P.rot.SameCycle (P.flip d) z →
      c' (P.rot z) =
        (raisingRatio η A N (P.corner z) (P.pinch N m d (x₀ - 1) z) : R) * c' z := by
    intro z hz
    by_cases hzr : z = r
    · subst hzr
      exact step_of_others hη P.rot P.corner _ c' r
        (hrcyc ▸ h.sum_corner (P.flip d) hc.right) (hrcyc ▸ hmC') relC'
    · exact relC' z (hrC.symm.trans hz) hzr
  have E₁ := h.raising d hc.left _ c' hmC allC
  have E₂ := h.raising (P.flip d) hc.right _ c' hmC' allC'
  rw [← hCdef, ← sum_erase_add _ _ hdC, pinch_self (mem_inner.1 hc.left).1] at E₁
  rw [← hC'def, ← sum_erase_add _ _ hdC', pinch_flip] at E₂
  have W : lower (P.pinch N m d x₀) d = lower (P.pinch N m d (x₀ - 1)) (P.flip d) := by
    funext z
    rcases eq_or_ne z d with rfl | h₁
    · rw [lower, lower, Function.update_self, Function.update_of_ne hc.ne,
        pinch_self (mem_inner.1 hc.left).1, pinch_self (mem_inner.1 hc.left).1]
    rcases eq_or_ne z (P.flip d) with rfl | h₂
    · rw [lower, lower, Function.update_self, Function.update_of_ne h₁, pinch_flip, pinch_flip]
      ring
    · rw [lower, lower, Function.update_of_ne h₁, Function.update_of_ne h₂, pinch_of_ne h₁ h₂,
        pinch_of_ne h₁ h₂]
  have F₁ : ∑ z ∈ C.erase d, c z * raisingFactor A N (m z) *
      (P.contract η N d).weight (lower m z) = ((η ^ (P.turn d * (2 * x₀ - N)) : Rˣ) : R) *
        ∑ z ∈ C.erase d, c' z * raisingFactor A N (P.pinch N m d x₀ z) *
          P.weight (lower (P.pinch N m d x₀) z) := by
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have h₂ : z ≠ P.flip d := fun e => hCd' (e ▸ mem_of_mem_erase hz)
    rw [term₁ z hz, pinch_of_ne (mem_erase.1 hz).1 h₂]
    simp only [hc', (mem_erase.1 hz).1, h₂, ↓reduceIte]
    ring
  have F₂ : ∑ z ∈ C'.erase (P.flip d), c z * raisingFactor A N (m z) *
      (P.contract η N d).weight (lower m z) =
        ((η ^ (P.turn d * (2 * (x₀ - 1) - N)) : Rˣ) : R) *
        ∑ z ∈ C'.erase (P.flip d), c' z * raisingFactor A N (P.pinch N m d (x₀ - 1) z) *
          P.weight (lower (P.pinch N m d (x₀ - 1)) z) := by
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have h₁ : z ≠ d := fun e => hC'd (e ▸ mem_of_mem_erase hz)
    rw [term₂ z hz, pinch_of_ne h₁ (mem_erase.1 hz).1]
    simp only [hc', (mem_erase.1 hz).1, h₁, ↓reduceIte]
    ring
  rw [F₁, F₂]
  have hT := turn_mul_raisingFactor η A N (P.turn d) x₀
  rw [← hU] at hT
  rw [show (N : ℤ) - x₀ + 1 = N - (x₀ - 1) by ring] at hT
  have ed : c' d = cd := by simp [hc']
  have ed' : c' (P.flip d) = -(U : R) * cd := by simp [hc', hc.ne.symm]
  rw [ed, W] at E₁
  rw [ed'] at E₂
  linear_combination ((η ^ (P.turn d * (2 * x₀ - N)) : Rˣ) : R) * E₁ +
    ((η ^ (P.turn d * (2 * (x₀ - 1) - N)) : Rˣ) : R) * E₂ -
    cd * P.weight (lower (P.pinch N m d (x₀ - 1)) (P.flip d)) * hT

/-- Raising at a vertex that has lost a loop. -/
theorem isRaising_loop (hη : (η : R) ^ 4 = -(A : R) ^ 2) (h : P.Contractible η A N a b S)
    (hc : P.Contracts a b d) (hs : P.rot d = P.flip d) {y : G}
    (hy : y ≠ d ∧ y ≠ P.flip d) (hmem : y ∈ P.joined d) :
    (P.contract η N d).IsRaising η A N y := by
  intro m c hm hcyc
  set C := P.rot.cycleFinset d with hCdef
  have hJ : P.joined d = C := joined_eq_of_rot_eq hs
  have hdC : d ∈ C := Perm.mem_cycleFinset_self _ _
  have hd'C : P.flip d ∈ C.erase d := mem_erase.2 ⟨hc.ne.symm, by
    rw [hCdef, Perm.mem_cycleFinset, ← hs]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)⟩
  rw [cycleFinset_contract_of_mem hc hy hmem, hJ] at hm
  rw [cycleFinset_contract_of_mem hc hy hmem, hJ]
  set C₀ := (C.erase d).erase (P.flip d) with hC₀
  have hcard : (C₀.card : ℤ) = C.card - 2 := by
    have e₁ := card_erase_add_one hdC
    have e₂ := card_erase_add_one hd'C
    rw [hC₀]
    omega
  have split : ∀ f : G → R, ∑ z ∈ C, f z = ∑ z ∈ C₀, f z + f (P.flip d) + f d := fun f => by
    rw [← sum_erase_add _ _ hdC, ← sum_erase_add _ _ hd'C]
  have sumC : ∀ x, ∑ z ∈ C, P.pinch N m d x z = ∑ z ∈ C₀, m z + N := fun x => by
    rw [← sum_erase_add _ _ hdC, ← sum_erase_add _ _ hd'C, pinch_flip,
      pinch_self (mem_inner.1 hc.left).1,
      pinch_sum _ (fun e => (mem_erase.1 (mem_of_mem_erase e)).1 rfl) (notMem_erase _ _)]
    ring
  set p := P.rot.symm d with hp
  have hrp : P.rot p = d := P.rot.apply_symm_apply d
  have hpd : p ≠ d := fun e => hc.rot_ne_self h (e ▸ hrp)
  have hpd' : p ≠ P.flip d := fun e => hc.rot_flip_ne h (e ▸ hrp)
  set cd : R := (raisingRatio η A N (P.corner p) (m p) : R) * c p with hcd
  set c' : ℤ → G → R := fun x z => if z = d then cd else if z = P.flip d then
    (raisingRatio η A N (P.corner d) x : R) * cd else c z with hc'
  have rel : ∀ x z, P.rot.SameCycle d z → z ≠ P.flip d →
      c' x (P.rot z) =
        (raisingRatio η A N (P.corner z) (P.pinch N m d x z) : R) * c' x z := by
    intro x z hz hzd'
    by_cases hzd : z = d
    · subst hzd
      rw [pinch_self (mem_inner.1 hc.left).1, hs]
      simp [hc', hc.ne.symm]
    rw [pinch_of_ne hzd hzd']
    by_cases h₃ : P.rot z = d
    · obtain rfl : z = p := P.rot.injective (h₃.trans hrp.symm)
      simp [hc', h₃, hzd, hzd', hcd]
    · have h₄ : P.rot z ≠ P.flip d := fun e => hzd (P.rot.injective (e.trans hs.symm))
      have hsc : (P.contract η N d).rot.SameCycle y z := by
        rw [← Perm.mem_cycleFinset, cycleFinset_contract_of_mem hc hy hmem]
        exact mem_erase.2 ⟨hzd', mem_erase.2 ⟨hzd, mem_joined.2 (Or.inl hz)⟩⟩
      have := hcyc z hsc
      rw [rot_contract_apply h hc hzd hzd', if_neg h₃, if_neg h₄, contract_corner, if_neg h₃,
        if_neg h₄, add_zero, add_zero] at this
      simpa [hc', hzd, hzd', h₃, h₄] using this
  have hd'cyc : P.rot.SameCycle d (P.flip d) :=
    Perm.mem_cycleFinset.1 (mem_of_mem_erase hd'C)
  have hmC : ∀ x, 2 * ∑ z ∈ C, P.pinch N m d x z = (N : ℤ) * C.card + 2 := fun x => by
    rw [sumC, mul_add, hm, hcard]
    ring
  have all : ∀ x z, P.rot.SameCycle d z →
      c' x (P.rot z) =
        (raisingRatio η A N (P.corner z) (P.pinch N m d x z) : R) * c' x z := by
    intro x z hz
    by_cases hzd' : z = P.flip d
    · subst hzd'
      refine step_of_others hη P.rot P.corner _ (c' x) (P.flip d)
        (h.sum_corner _ hc.right) ?_ fun w hw hwne => rel x w (hd'cyc.trans hw) hwne
      rw [← Perm.cycleFinset_congr hd'cyc]
      exact hmC x
    · exact rel x z hz hzd'
  set star : ℤ → G → ℤ := fun x =>
    Function.update (Function.update m d (x - 1)) (P.flip d) ((N : ℤ) - x) with hstar
  set φ : ℤ → R := fun x => ((η ^ (P.turn d * (2 * x - N)) : Rˣ) : R) with hφ
  set g : ℤ → R := fun x => φ x * raisingFactor A N x * cd * P.weight (star x) with hg
  have hterm : ∀ x, ∑ z ∈ C₀, c z * raisingFactor A N (m z) *
      (φ x * P.weight (P.pinch N (lower m z) d x)) = -(g x - g (x + 1)) := by
    intro x
    have E := h.raising d hc.left _ (c' x) (hmC x) (all x)
    rw [← hCdef, split, pinch_flip, pinch_self (mem_inner.1 hc.left).1] at E
    have W₁ : lower (P.pinch N m d x) d = star x := by
      funext z
      rcases eq_or_ne z d with rfl | h₁
      · rw [lower, Function.update_self, pinch_self (mem_inner.1 hc.left).1, hstar]
        simp [hc.ne]
      rw [lower, Function.update_of_ne h₁]
      rcases eq_or_ne z (P.flip d) with rfl | h₂
      · rw [pinch_flip, hstar]
        simp
      · rw [pinch_of_ne h₁ h₂, hstar]
        simp [h₁, h₂]
    have W₂ : lower (P.pinch N m d x) (P.flip d) = star (x + 1) := by
      funext z
      rcases eq_or_ne z (P.flip d) with rfl | h₂
      · rw [lower, Function.update_self, pinch_flip, hstar]
        simp only [Function.update_self]
        ring
      rw [lower, Function.update_of_ne h₂]
      rcases eq_or_ne z d with rfl | h₁
      · rw [pinch_self (mem_inner.1 hc.left).1, hstar]
        simp [h₂]
      · rw [pinch_of_ne h₁ h₂, hstar]
        simp [h₁, h₂]
    have hinner : ∑ z ∈ C₀, c z * raisingFactor A N (m z) *
        (φ x * P.weight (P.pinch N (lower m z) d x)) =
        φ x * ∑ z ∈ C₀, c' x z * raisingFactor A N (P.pinch N m d x z) *
          P.weight (lower (P.pinch N m d x) z) := by
      rw [mul_sum]
      refine sum_congr rfl fun z hz => ?_
      simp only [hC₀, mem_erase] at hz
      rw [lower_pinch hz.2.1 hz.1, pinch_of_ne hz.2.1 hz.1]
      simp only [hc', hz.1, hz.2.1, ↓reduceIte]
      ring
    rw [hinner]
    have hd₁ : c' x d = cd := by simp [hc']
    have hd₂ : c' x (P.flip d) = (raisingRatio η A N (P.corner d) x : R) * cd := by
      simp [hc', hc.ne.symm]
    rw [W₁, W₂, hd₁, hd₂] at E
    have hT := turn_mul_raisingFactor η A N (P.turn d) (x + 1)
    rw [add_sub_cancel_right, show (N : ℤ) - (x + 1) + 1 = N - x by ring] at hT
    have hcorner : P.corner d = 4 - P.turn d := by
      have := hc.faceWeight_flip h hs
      omega
    have eU : ((η ^ (2 * P.turn d) * A ^ (2 * ((N : ℤ) - 2 * (x + 1) + 1)) : Rˣ) : R) =
        -(raisingRatio η A N (P.corner d) x : R) := by
      have e : η ^ (2 * P.turn d) * A ^ (2 * ((N : ℤ) - 2 * (x + 1) + 1)) =
          η ^ (4 : ℤ) * A ^ (-2 : ℤ) * raisingRatio η A N (P.corner d) x := by
        simp only [raisingRatio, hcorner]
        calc _ = η ^ (4 + (4 - 2 * (4 - P.turn d))) *
              A ^ (-2 + 2 * ((N : ℤ) - 2 * x)) := by congr 2 <;> ring
          _ = _ := by
              simp only [zpow_add]
              simp only [mul_assoc, mul_comm, mul_left_comm]
      rw [e, Units.val_mul, Units.val_mul, zpow_four_eq hη, neg_mul, neg_mul,
        ← Units.val_mul (A ^ (2 : ℤ)), ← zpow_add]
      simp
    rw [eU] at hT
    simp only [hg, hφ]
    linear_combination ((η ^ (P.turn d * (2 * x - N)) : Rˣ) : R) * E -
      cd * P.weight (star (x + 1)) * hT
  simp only [contract_weight, mul_sum]
  rw [sum_comm]
  simp only [hφ] at hterm
  rw [sum_congr rfl fun x _ => hterm x, sum_neg_distrib, sum_sub_distrib]
  have hshift : ∑ x ∈ Icc (0 : ℤ) N, g (x + 1) = ∑ x ∈ Icc (1 : ℤ) (N + 1), g x :=
    sum_nbij' (· + 1) (· - 1) (fun x hx => by simp at hx ⊢; omega)
      (fun x hx => by simp at hx ⊢; omega) (fun x _ => by simp) (fun x _ => by simp)
      fun x _ => rfl
  have h₀ : g 0 = 0 := by simp [hg, raisingFactor_zero]
  have h₁ : g ((N : ℤ) + 1) = 0 := by simp [hg, raisingFactor_top]
  have e₀ : ∑ x ∈ Icc (0 : ℤ) N, g x = ∑ x ∈ Icc (1 : ℤ) N, g x := by
    refine (sum_subset (fun x hx => ?_) fun x hx hx' => ?_).symm
    · simp only [mem_Icc] at hx ⊢
      omega
    · obtain rfl : x = 0 := by simp at hx hx'; omega
      exact h₀
  have e₁ : ∑ x ∈ Icc (1 : ℤ) (N + 1), g x = ∑ x ∈ Icc (1 : ℤ) N, g x := by
    refine (sum_subset (fun x hx => ?_) fun x hx hx' => ?_).symm
    · simp only [mem_Icc] at hx ⊢
      omega
    · obtain rfl : x = (N : ℤ) + 1 := by simp at hx hx'; omega
      exact h₁
  rw [hshift, e₀, e₁, sub_self, neg_zero]

/-- The contracted map satisfies the raising identity at every vertex. -/
theorem isRaising_contract (hη : (η : R) ^ 4 = -(A : R) ^ 2) (h : P.Contractible η A N a b S)
    (hc : P.Contracts a b d) {y : G} (hy : y ∈ (P.contract η N d).inner a b) :
    (P.contract η N d).IsRaising η A N y := by
  obtain ⟨hin, h₁, h₂⟩ := (mem_inner_contract h).1 hy
  by_cases hmem : y ∈ P.joined d
  · rcases hc.cases with hs | hs
    · exact isRaising_merge hη h hc hs ⟨h₁, h₂⟩ hmem
    · exact isRaising_loop hη h hc hs ⟨h₁, h₂⟩ hmem
  intro m c hm hcyc
  rw [cycleFinset_contract_of_notMem hc hmem] at hm ⊢
  have hout : ∀ z, P.rot.SameCycle y z → z ≠ d ∧ z ≠ P.flip d := fun z hz =>
    ⟨fun e => hmem (mem_joined.2 (Or.inl (e ▸ hz).symm)),
      fun e => hmem (mem_joined.2 (Or.inr (e ▸ hz).symm))⟩
  simp only [contract_weight, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  have E := h.raising y hin (P.pinch N m d x) c ?_ fun z hz => ?_
  · calc _ = ((η ^ (P.turn d * (2 * x - N)) : Rˣ) : R) *
          ∑ z ∈ P.rot.cycleFinset y, c z * raisingFactor A N (P.pinch N m d x z) *
            P.weight (lower (P.pinch N m d x) z) := by
          rw [mul_sum]
          refine sum_congr rfl fun z hz => ?_
          obtain ⟨z₁, z₂⟩ := hout z (Perm.mem_cycleFinset.1 hz)
          rw [lower_pinch z₁ z₂, pinch_of_ne z₁ z₂]
          ring
      _ = 0 := by rw [E, mul_zero]
  · rw [pinch_sum _ (fun e => (hout _ (Perm.mem_cycleFinset.1 e)).1 rfl)
      fun e => (hout _ (Perm.mem_cycleFinset.1 e)).2 rfl]
    exact hm
  · obtain ⟨z₁, z₂⟩ := hout z hz
    obtain ⟨w₁, w₂⟩ := hout (P.rot z) (Perm.sameCycle_apply_right.2 hz)
    have hsc : (P.contract η N d).rot.SameCycle y z := by
      rw [← Perm.mem_cycleFinset, cycleFinset_contract_of_notMem hc hmem]
      exact Perm.mem_cycleFinset.2 hz
    have := hcyc z hsc
    rw [rot_contract_apply h hc z₁ z₂, if_neg w₁, if_neg w₂, contract_corner, if_neg w₁,
      if_neg w₂, add_zero, add_zero] at this
    rw [pinch_of_ne z₁ z₂]
    exact this

end ContractionState

end ColoredJones.Tail
