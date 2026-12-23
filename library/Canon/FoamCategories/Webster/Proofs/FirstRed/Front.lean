/-
Triples with a black strand next to the first red one, under the choices at the last red strand.
-/
import Canon.FoamCategories.Webster.Proofs.StandardLayerBases

/-!
# A black strand after the first red one

The rows of the choices at the last red strand keep the property of not beginning with two red
strands.  So diagrams of lower rank from or to such a triple factor through such triples of lower
rank.

## Main statements

* `FloerLinks.Webster.notTwoRedsFirst_iff`: the property along the cut at the last red strand.
* `FloerLinks.Webster.mul_e_mem_tripleIdeal`: lower rank from and to such a triple.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal)
open scoped Classical

universe u v

variable {I : Type u}

/-- A word does not begin with two red strands. -/
def NotTwoRedsFirst (w : List (Option I)) : Prop :=
  w.take 2 ≠ [none, none]

/-- What follows the first two strands does not matter. -/
theorem notTwoRedsFirst_append {A : List (Option I)} (h : 2 ≤ A.length) (B : List (Option I)) :
    NotTwoRedsFirst (A ++ B) ↔ NotTwoRedsFirst A := by
  rw [NotTwoRedsFirst, NotTwoRedsFirst, List.take_append_of_le_length h]

variable {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ}
  (lam : Fin (ℓ + 1) → I → ℕ) {ν : I →₀ ℕ}

/-- The ideal of the triples with a property. -/
def tripleIdeal (p : Triple ν (ℓ + 1) → Prop) : Ideal (TensorProductAlgebra P lam ν) :=
  (TwoSidedIdeal.span {y | ∃ v, p v ∧ TensorProductAlgebra.e P lam v = y}).asIdeal

/-- The ideal of a property is two-sided. -/
instance tripleIdeal_isTwoSided (p : Triple ν (ℓ + 1) → Prop) :
    (tripleIdeal P lam p).IsTwoSided :=
  inferInstanceAs (TwoSidedIdeal.asIdeal _).IsTwoSided

variable {P lam}

/-- The vertical strands of a triple with the property lie in its ideal. -/
theorem e_mem_tripleIdeal {p : Triple ν (ℓ + 1) → Prop} {v : Triple ν (ℓ + 1)} (h : p v) :
    TensorProductAlgebra.e P lam v ∈ tripleIdeal P lam p :=
  TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨v, h, rfl⟩)

/-- Induction over the ideal of a property. -/
theorem tripleIdeal_induction {p : Triple ν (ℓ + 1) → Prop}
    (M : AddSubgroup (TensorProductAlgebra P lam ν))
    (h : ∀ v a b, p v → a * TensorProductAlgebra.e P lam v * b ∈ M)
    {x : TensorProductAlgebra P lam ν} (hx : x ∈ tripleIdeal P lam p) : x ∈ M := by
  have hx' := TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 (TwoSidedIdeal.mem_asIdeal.1 hx)
  refine (AddSubgroup.closure_le M).2 ?_ hx'
  rintro _ ⟨_, ⟨a, -, _, ⟨v, hv, rfl⟩, rfl⟩, b, -, rfl⟩
  exact h v a b hv

/-- A two-sided ideal with the vertical strands contains the ideal. -/
theorem tripleIdeal_le {p : Triple ν (ℓ + 1) → Prop} {J : Ideal (TensorProductAlgebra P lam ν)}
    [J.IsTwoSided] (h : ∀ v, p v → TensorProductAlgebra.e P lam v ∈ J) :
    tripleIdeal P lam p ≤ J := fun _ hx =>
  tripleIdeal_induction J.toAddSubgroup
    (fun v a b hv => J.mul_mem_right b (J.mul_mem_left a (h v hv))) hx

/-- A weaker property has a larger ideal. -/
theorem tripleIdeal_mono {p p' : Triple ν (ℓ + 1) → Prop} (h : ∀ v, p v → p' v) :
    tripleIdeal P lam p ≤ tripleIdeal P lam p' :=
  tripleIdeal_le fun v hv => e_mem_tripleIdeal (h v hv)

/-- The ideals of rank are the ideals of their triples. -/
theorem rankIdeal_eq_tripleIdeal {r : Triple ν (ℓ + 1) → ℕ} {n q : ℕ} (hq : q ≤ n) :
    Ranked.rankIdeal (fun v => TensorProductAlgebra.e P lam v) r n q =
      tripleIdeal P lam fun v => r v < q := by
  refine le_antisymm ?_ (tripleIdeal_le fun v hv =>
    StandardStratification.chainIdeal_mono _ (Nat.succ_le_of_lt hv)
      (Ranked.idem_mem_rankIdeal (orthogonalIdempotents_e P lam) rfl (lt_of_lt_of_le hv hq)))
  intro x hx
  have hx' := TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 (TwoSidedIdeal.mem_asIdeal.1 hx)
  refine (AddSubgroup.closure_le (tripleIdeal P lam fun v => r v < q).toAddSubgroup).2 ?_ hx'
  rintro _ ⟨_, ⟨a, -, _, ⟨j, hj, rfl⟩, rfl⟩, b, -, rfl⟩
  refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (sum_mem fun v hv => ?_))
  exact e_mem_tripleIdeal (by rw [(Finset.mem_filter.1 hv).2]; exact hj)

/-- A triple begins with two red strands exactly when its left part does, or when all its black
strands follow the last red one. -/
theorem notTwoRedsFirst_iff (v : Triple ν (ℓ + 2)) :
    NotTwoRedsFirst v.1 ↔ NotTwoRedsFirst (leftPart v.1) ∧ tailLength v.1 < KLR.size ν := by
  obtain ⟨hv, -, hred, hlen, hle⟩ := exists_leftPart v
  obtain ⟨A, hA⟩ : ∃ A, leftPart v.1 = A := ⟨_, rfl⟩
  rw [hA] at hv hred hlen ⊢
  match A, hv, hred, hlen with
  | [], _, hred, _ => simp [redCount] at hred
  | [some b], _, hred, _ => simp [redCount] at hred
  | [none], hv, _, hlen =>
    refine iff_of_false (fun h => h (by rw [hv]; rfl)) fun h => ?_
    simp only [List.length_cons, List.length_nil] at hlen
    have := h.2
    omega
  | a :: b :: l, hv, hred, hlen =>
    rw [show NotTwoRedsFirst v.1 ↔ NotTwoRedsFirst (a :: b :: l) by
      rw [hv, notTwoRedsFirst_append (by simp)]]
    refine ⟨fun h => ⟨h, lt_of_le_of_ne hle fun he => h ?_⟩, And.left⟩
    have hb : ∀ {L : List (Option I)}, redCount L = L.length → ∀ x ∈ L, x = none := by
      intro L
      induction L with
      | nil => simp
      | cons x L ih =>
        intro h
        have hL : redCount L ≤ L.length := by
          rw [redCount_eq_redStrands, QuantumGroup.HighestWeightTensor.redStrands]
          exact List.countP_le_length
        cases x with
        | none =>
          simp only [redCount, List.length_cons, Nat.add_right_cancel_iff] at h
          simpa using ih h
        | some i =>
          simp only [redCount, List.length_cons] at h
          omega
    have h2 : redCount (a :: b :: l) = (a :: b :: l).length := by omega
    rw [hb h2 a (by simp), hb h2 b (by simp)]
    rfl

/-- The left part of a triple that does not begin with two red strands has two strands. -/
theorem two_le_length_leftPart {v : Triple ν (ℓ + 2)} (h : NotTwoRedsFirst v.1) :
    2 ≤ (leftPart v.1).length := by
  obtain ⟨hv, -, hred, hlen, -⟩ := exists_leftPart v
  obtain ⟨-, hlt⟩ := (notTwoRedsFirst_iff v).1 h
  omega

variable (P) (lam' : Fin (ℓ + 2) → I → ℕ)

/-- The rows of the choices under a triple that does not begin with two red strands do not
either. -/
theorem notTwoRedsFirst_choiceRow {z : Triple ν (ℓ + 2)} (h : NotTwoRedsFirst z.1)
    (i : Fin (lastChoices P lam' z).length) :
    NotTwoRedsFirst (choiceRow P lam' z i).1 := by
  have h2 := two_le_length_leftPart h
  obtain ⟨hz, -, -, -, -⟩ := exists_leftPart z
  obtain ⟨ht, -, -, -, -⟩ := exists_leftPart (choiceRow P lam' z i)
  obtain ⟨-, -, hl⟩ := (choiceRow_spec P lam' z i).1
  rw [hz, notTwoRedsFirst_append h2] at h
  rw [ht, hl, List.append_assoc, notTwoRedsFirst_append h2]
  exact h

/-- The rows of the choices over a triple that does not begin with two red strands do not
either. -/
theorem notTwoRedsFirst_cochoiceRow {w : Triple ν (ℓ + 2)} (h : NotTwoRedsFirst w.1)
    (j : Fin (lastCochoices P lam' w).length) :
    NotTwoRedsFirst (cochoiceRow P lam' w j).1 := by
  have h2 := two_le_length_leftPart h
  obtain ⟨hw, -, -, -, -⟩ := exists_leftPart w
  obtain ⟨ht, -, -, -, -⟩ := exists_leftPart (cochoiceRow P lam' w j)
  obtain ⟨-, -, hl⟩ := (cochoiceRow_spec P lam' w j).1
  rw [hw, notTwoRedsFirst_append h2] at h
  rw [ht, hl, List.append_assoc, notTwoRedsFirst_append h2]
  exact h

variable {P lam'}

/-- Lower rank from and to a triple that does not begin with two red strands factors through such
triples of lower rank. -/
theorem mul_e_mem_tripleIdeal {u : Triple ν (ℓ + 2)} (hu : NotTwoRedsFirst u.1) :
    ∀ q, ∀ x ∈ layerIdeal P lam' q,
      x * TensorProductAlgebra.e P lam' u ∈
          tripleIdeal P lam' (fun v => NotTwoRedsFirst v.1 ∧ tailLength v.1 < q) ∧
        TensorProductAlgebra.e P lam' u * x ∈
          tripleIdeal P lam' (fun v => NotTwoRedsFirst v.1 ∧ tailLength v.1 < q)
  | 0, x, hx => by
    rw [layerIdeal, rankIdeal_eq_tripleIdeal (Nat.zero_le _)] at hx
    have hx0 : x = 0 := tripleIdeal_induction ⊥
      (fun v a b h => absurd h (Nat.not_lt_zero _)) hx
    subst hx0
    simp
  | q + 1, x, hx => by
    set T := tripleIdeal P lam' (fun v => NotTwoRedsFirst v.1 ∧ tailLength v.1 < q + 1)
    have hlow : tripleIdeal P lam' (fun v => NotTwoRedsFirst v.1 ∧ tailLength v.1 < q) ≤ T :=
      tripleIdeal_mono fun v h => ⟨h.1, h.2.trans (Nat.lt_succ_self q)⟩
    have hrow : ∀ {t : Triple ν (ℓ + 2)}, NotTwoRedsFirst t.1 → tailLength t.1 = q →
        TensorProductAlgebra.e P lam' t ∈ T := fun h h' =>
      e_mem_tripleIdeal ⟨h, h' ▸ Nat.lt_succ_self q⟩
    constructor
    · refine Ranked.mem_span_of_mem_rankIdeal hx u
        (fun y => y * TensorProductAlgebra.e P lam' u ∈ T) (by simp) (fun y y' h h' => by rw [add_mul]; exact add_mem h h')
        (fun y h => by rw [neg_mul]; exact neg_mem h)
        (fun y h => hlow (mul_e_mem_tripleIdeal hu q y h).1) (fun w a b hw => ?_) |>
        fun h => by rwa [mul_assoc, TensorProductAlgebra.e_mul_self] at h
      rw [mul_assoc, TensorProductAlgebra.e_mul_self,
        show a * TensorProductAlgebra.e P lam' w * b * TensorProductAlgebra.e P lam' u =
          a * (TensorProductAlgebra.e P lam' w * b * TensorProductAlgebra.e P lam' u) by
            simp only [mul_assoc]]
      refine Ideal.mul_mem_left _ _ ?_
      obtain ⟨c, -, hc⟩ := exists_choiceSum_sub_mem P lam' w u hw b
      have h1 := hlow (mul_e_mem_tripleIdeal hu q _ hc).1
      rw [sub_mul, mul_assoc, TensorProductAlgebra.e_mul_self, Finset.sum_mul] at h1
      rw [← sub_add_cancel (TensorProductAlgebra.e P lam' w * b *
        TensorProductAlgebra.e P lam' u) (∑ i : ChoiceIndex P lam' q u, ofStendhal P lam' ν
          (StendhalAlgebra.e P lam' w * c i *
            StendhalAlgebra.e P lam' (choiceRow P lam' u i.1)) * choiceTerm P lam' u i.1 *
          TensorProductAlgebra.e P lam' u)]
      refine add_mem h1 (sum_mem fun i _ => ?_)
      rw [← (choiceTerm_fixed P lam' u i.1).1, ← mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
        (hrow (notTwoRedsFirst_choiceRow P lam' hu i.1)
          ((choiceRow_spec P lam' u i.1).1.1.trans i.2))))
    · rw [show x = x * 1 by rw [mul_one], ← sum_triple_e P lam' (ν := ν), Finset.mul_sum,
        Finset.mul_sum]
      refine sum_mem fun z _ => ?_
      refine Ranked.mem_span_of_mem_rankIdeal hx z
        (fun y => TensorProductAlgebra.e P lam' u * y ∈ T) (by simp) (fun y y' h h' => by rw [mul_add]; exact add_mem h h')
        (fun y h => by rw [mul_neg]; exact neg_mem h)
        (fun y h => hlow (mul_e_mem_tripleIdeal hu q y h).2) fun w a b hw => ?_
      obtain ⟨c, hc⟩ := exists_cochoiceSum_sub_mem P lam' u w hw a
      have h1 := hlow (mul_e_mem_tripleIdeal hu q _ hc).2
      simp only [mul_sub, ← mul_assoc, TensorProductAlgebra.e_mul_self, Finset.mul_sum] at h1
      simp only [← mul_assoc]
      refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_)
      rw [← sub_add_cancel (TensorProductAlgebra.e P lam' u * a *
        TensorProductAlgebra.e P lam' w) (∑ j : CochoiceIndex P lam' q u,
          TensorProductAlgebra.e P lam' u * cochoiceTerm P lam' u j.1 *
            TensorProductAlgebra.e P lam' (cochoiceRow P lam' u j.1) * c j *
            TensorProductAlgebra.e P lam' w)]
      refine add_mem h1 (sum_mem fun j _ => ?_)
      rw [mul_assoc (TensorProductAlgebra.e P lam' u) (cochoiceTerm P lam' u j.1),
        ← (cochoiceTerm_fixed P lam' u j.1).2]
      refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_))
      exact Ideal.mul_mem_left _ _
        (hrow (notTwoRedsFirst_cochoiceRow P lam' hu j.1)
          ((cochoiceRow_spec P lam' u j.1).1.1.trans j.2))

end FloerLinks.Webster

end
