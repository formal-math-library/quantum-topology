/-
The order on the rim of a triangle seen through the sides of a placed arc.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Side

/-!
# Rim order and sides

Going round the rim of a triangle, a place comes between the two ends of an arc exactly when it is
on the other side of the straight arc than the least vertex.

## Main results

* `SmithConjecture.Exchange.before_add_before`: the comparison.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {u : Finset V × ℤ → ℝ} {F : Finset V} {x : Finset V × ℤ}

/-- The rim keys of the three sides of a triangle. -/
theorem rimKey_triangle {a b c : V} (hab : a < b) (hbc : b < c) {X : Finset V × ℤ} :
    (X.1 = {a, b} → rimKey {a, b, c} X = toLex (0, X.2)) ∧
      (X.1 = {b, c} → rimKey {a, b, c} X = toLex (1, X.2)) ∧
      (X.1 = {a, c} → rimKey {a, b, c} X = toLex (2, -X.2)) := by
  have hac := hab.trans hbc
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> unfold rimKey
  · rw [if_pos]
    simp [e, hac.ne', hbc.ne', hac.le, hbc.le]
  · rw [if_neg, if_pos]
    · simp [e, hab.ne, hac.ne, hab.le, hac.le]
    · simp [e, hab.ne, hac.ne, hab.not_ge, hab.le]
  · rw [if_neg, if_neg]
    · simp [e, hab.ne', hbc.ne, hab.not_ge]
    · simp [e, hab.ne', hbc.ne, hbc.not_ge]

/-- The sides of a triangle. -/
theorem eq_side_of_subset {a b c : V} (hab : a < b) (hbc : b < c) {e : Finset V} (he : e.card = 2)
    (hF : e ⊆ {a, b, c}) : e = {a, b} ∨ e = {b, c} ∨ e = {a, c} := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 he
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
    Finset.mem_singleton] at hF
  rcases hF with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
    first
    | exact absurd rfl hpq
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact Or.inl (Finset.pair_comm _ _)
    | exact Or.inr (Or.inl (Finset.pair_comm _ _))
    | exact Or.inr (Or.inr (Finset.pair_comm _ _))

/-- The sides of a triangle are different. -/
theorem side_ne {a b c : V} (hab : a < b) (hbc : b < c) :
    ({a, b} : Finset V) ≠ {b, c} ∧ ({a, b} : Finset V) ≠ {a, c} ∧
      ({b, c} : Finset V) ≠ {a, c} := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : a ∈ ({b, c} : Finset V) := h ▸ by simp
    simp [hab.ne, (hab.trans hbc).ne] at this
  · have : b ∈ ({a, c} : Finset V) := h ▸ by simp
    simp [hab.ne', hbc.ne] at this
  · have : b ∈ ({a, c} : Finset V) := h ▸ by simp
    simp [hab.ne', hbc.ne] at this

/-- **Rim order and sides**: for numbers `X`, `X'`, `Z` on the edges of the ends of an arc and of
a further place, ordered on each edge like the places, the number `Z` comes between `X` and `X'`
exactly when the place and the least vertex are on different sides of the arc. -/
theorem before_add_before (hR : P.IsReduced) (hu : IsPlacing P u) (hx : P.IsIncidence F x)
    {X X' Z : Finset V × ℤ} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hX : X.1 = x.1)
    (hX' : X'.1 = (P.partner F x).1) (hZ : Z.1 ⊆ F) (hZ2 : Z.1.card = 2)
    (h₀ : X.1 = Z.1 → τ ≠ u x ∧ (X.2 < Z.2 ↔ u x < τ) ∧ X.2 ≠ Z.2)
    (h₁ : X'.1 = Z.1 → τ ≠ u (P.partner F x) ∧ (X'.2 < Z.2 ↔ u (P.partner F x) < τ) ∧ X'.2 ≠ Z.2)
    {m : V} (hm : IsLeast (↑F : Set V) m) :
    before F X Z + before F X' Z =
      sideBit P u F x (Pi.single m 1) + sideBit P u F x (location Z.1 τ) := by
  classical
  obtain ⟨a, b, c, hab, hbc, rfl⟩ : ∃ a b c, a < b ∧ b < c ∧ ({a, b, c} : Finset V) = F := by
    have h3 := card_of_mem_triangles hx.1
    refine ⟨F.orderEmbOfFin h3 0, F.orderEmbOfFin h3 1, F.orderEmbOfFin h3 2,
      (F.orderEmbOfFin h3).strictMono (by decide), (F.orderEmbOfFin h3).strictMono (by decide), ?_⟩
    conv_rhs => rw [← F.image_orderEmbOfFin_univ h3]
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from rfl]
    simp
  obtain rfl : a = m := by
    refine IsLeast.unique ⟨by simp, fun v hv => ?_⟩ hm
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    exacts [le_rfl, hab.le, (hab.trans hbc).le]
  obtain ⟨n₁, n₂, n₃⟩ := side_ne hab hbc
  have hac := hab.trans hbc
  have hux : u x < 1 := hu.lt_one x hx.2.1
  have hux' : u (P.partner {a, b, c} x) < 1 := hu.lt_one _ hx.partner.2.1
  have loc : ∀ {lo hi : V}, lo < hi → ({lo, hi} : Finset V) = Z.1 →
      sideBit P u {a, b, c} x (location Z.1 τ) = sideBit P u {a, b, c} x (Pi.single lo 1) +
        (if Z.1 = X.1 ∧ u x < τ then 1 else 0) +
          (if Z.1 = X'.1 ∧ u (P.partner {a, b, c} x) < τ then 1 else 0) := by
    intro lo hi hlt e
    rw [← e, sideBit_location hR hu hx hlt (e ▸ hZ) (Set.Ioo_subset_Icc_self hτ)
      (fun h => (h₀ (hX.trans (h.1.symm.trans e))).1 h.2)
      (fun h => (h₁ (hX'.trans (h.1.symm.trans e))).1 h.2), ← hX, ← hX']
  have mid : sideBit P u {a, b, c} x (Pi.single b 1) = sideBit P u {a, b, c} x (Pi.single a 1) +
      (if X.1 = {a, b} then 1 else 0) + (if X'.1 = {a, b} then 1 else 0) := by
    have h := sideBit_location hR hu hx hab (by simp [Finset.insert_subset_iff]) (τ := 1)
      ⟨zero_le_one, le_rfl⟩ (fun h => hux.ne h.2.symm) fun h => hux'.ne h.2.symm
    have e : (location ({a, b} : Finset V) 1 : V → ℝ) = Pi.single b 1 := by
      funext v
      rw [location_eq_combine hab]
      simp
    rw [e, ← hX, ← hX'] at h
    simpa [hux, hux', eq_comm (a := ({a, b} : Finset V))] using h
  have kX := rimKey_triangle hab hbc (X := X)
  have kX' := rimKey_triangle hab hbc (X := X')
  have kZ := rimKey_triangle hab hbc (X := Z)
  have eX := eq_side_of_subset hab hbc (hX ▸ P.card_fst hx.2.1) (hX ▸ hx.2.2)
  have eX' := eq_side_of_subset hab hbc (hX' ▸ P.card_fst hx.partner.2.1) (hX' ▸ hx.partner.2.2)
  have flip : ∀ {i j : ℤ} {s t : ℝ}, i ≠ j → t ≠ s → (i < j ↔ s < t) → (j < i ↔ ¬ s < t) := by
    intro i j s t hij hst h
    rw [← h]
    omega
  have two : ∀ p : ZMod 2, p + p = 0 := CharTwo.add_self_eq_zero
  unfold before
  rcases eq_side_of_subset hab hbc hZ2 hZ with eZ | eZ | eZ
  · rw [loc hab eZ.symm, ← add_assoc, ← add_assoc, two, zero_add, kZ.1 eZ]
    refine congrArg₂ (· + ·) ?_ ?_
    · rcases eX with e | e | e
      · rw [kX.1 e]
        simp [Prod.Lex.toLex_lt_toLex, eZ, e, (h₀ (e.trans eZ.symm)).2.1]
      · simp [kX.2.1 e, Prod.Lex.toLex_lt_toLex, eZ, e, n₁]
      · simp [kX.2.2 e, Prod.Lex.toLex_lt_toLex, eZ, e, n₂]
    · rcases eX' with e | e | e
      · rw [kX'.1 e]
        simp [Prod.Lex.toLex_lt_toLex, eZ, e, (h₁ (e.trans eZ.symm)).2.1]
      · simp [kX'.2.1 e, Prod.Lex.toLex_lt_toLex, eZ, e, n₁]
      · simp [kX'.2.2 e, Prod.Lex.toLex_lt_toLex, eZ, e, n₂]
  · have cA : ∀ A p q r t : ZMod 2, A + (A + p + q + r + t) = p + r + (q + t) := by decide
    rw [loc hbc eZ.symm, mid, cA, kZ.2.1 eZ]
    refine congrArg₂ (· + ·) ?_ ?_
    · rcases eX with e | e | e
      · simp [kX.1 e, Prod.Lex.toLex_lt_toLex, eZ, e, n₁.symm]
      · rw [kX.2.1 e]
        simp [Prod.Lex.toLex_lt_toLex, eZ, e, n₁.symm, (h₀ (e.trans eZ.symm)).2.1]
      · simp [kX.2.2 e, Prod.Lex.toLex_lt_toLex, eZ, e, n₂.symm, n₃]
    · rcases eX' with e | e | e
      · simp [kX'.1 e, Prod.Lex.toLex_lt_toLex, eZ, e, n₁.symm]
      · rw [kX'.2.1 e]
        simp [Prod.Lex.toLex_lt_toLex, eZ, e, n₁.symm, (h₁ (e.trans eZ.symm)).2.1]
      · simp [kX'.2.2 e, Prod.Lex.toLex_lt_toLex, eZ, e, n₂.symm, n₃]
  · have cA : ∀ A p q : ZMod 2, A + (A + p + q) = (1 + p) + (1 + q) := by decide
    rw [loc hac eZ.symm, cA, kZ.2.2 eZ]
    refine congrArg₂ (· + ·) ?_ ?_
    · rcases eX with e | e | e
      · simp [kX.1 e, Prod.Lex.toLex_lt_toLex, eZ, e, n₂.symm]
      · simp [kX.2.1 e, Prod.Lex.toLex_lt_toLex, eZ, e, n₃.symm]
      · obtain ⟨hne, hiff, hz⟩ := h₀ (e.trans eZ.symm)
        rw [kX.2.2 e]
        simp only [Prod.Lex.toLex_lt_toLex, lt_irrefl, false_or, true_and, neg_lt_neg_iff,
          flip hz hne hiff, eZ, e, ite_not]
        split_ifs <;> rfl
    · rcases eX' with e | e | e
      · simp [kX'.1 e, Prod.Lex.toLex_lt_toLex, eZ, e, n₂.symm]
      · simp [kX'.2.1 e, Prod.Lex.toLex_lt_toLex, eZ, e, n₃.symm]
      · obtain ⟨hne, hiff, hz⟩ := h₁ (e.trans eZ.symm)
        rw [kX'.2.2 e]
        simp only [Prod.Lex.toLex_lt_toLex, lt_irrefl, false_or, true_and, neg_lt_neg_iff,
          flip hz hne hiff, eZ, e, ite_not]
        split_ifs <;> rfl

end SmithConjecture.Exchange
