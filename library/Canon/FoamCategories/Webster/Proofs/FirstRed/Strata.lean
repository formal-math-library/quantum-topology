/-
The stratification ending at the ideal of a black strand after the first red one.
-/
import Canon.FoamCategories.Webster.Proofs.FirstRed.Corner
import Canon.Lemmas.FloerLinks.Webster.Moves.Proofs.FirstRedInflation

/-!
# A stratification through the first-red ideal

By induction on the red strands there is a ranking of the triples with bases of its layers in
which the triples that begin with two red strands are exactly those of the top rank.  Its standard
stratification passes through the ideal of a black strand after the first red one.

## Main statements

* `FloerLinks.Webster.exists_frontRanking`: the ranking, with bases.
* `FloerLinks.Webster.exists_stratification_firstRedIdeal`: the stratification.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal)
open scoped Classical

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k} {ℓ : ℕ}

section TwoSided

variable {lam : Fin (ℓ + 2) → I → ℕ} {ν : I →₀ ℕ} {r : List (Option I) → ℕ} {q ρ : ℕ}

/-- The middles of rank `q` are independent from both sides modulo lower rank. -/
theorem mem_layerIdeal_of_sum_mem {w z : Triple ν (ℓ + 2)}
    (y : CochoiceIndex P lam q w × ChoiceIndex P lam q z → TensorProductAlgebra P lam ν)
    (hy : ∀ p, y p ∈ between P lam (cochoiceRow P lam w p.1.1) (choiceRow P lam z p.2.1))
    (h : ∑ p, cochoiceTerm P lam w p.1.1 * y p * choiceTerm P lam z p.2.1 ∈ layerIdeal P lam q)
    (p : CochoiceIndex P lam q w × ChoiceIndex P lam q z) : y p ∈ layerIdeal P lam q := by
  choose μ hμ j hj hsum using fun p : CochoiceIndex P lam q w × ChoiceIndex P lam q z =>
    Submodule.mem_sup.1 (between_le_middle P lam _ _
      ((cochoiceRow_spec P lam w p.1.1).1.1.trans p.1.2)
      ((choiceRow_spec P lam z p.2.1).1.1.trans p.2.2) (hy p))
  let m : LayerDomain P lam q w z := fun p => ⟨μ p, hμ p⟩
  have hm : layerMap P lam q w z m ∈ layerSpace P lam q := by
    rw [layerMap_apply]
    show ∑ p, cochoiceTerm P lam w p.1.1 * μ p * choiceTerm P lam z p.2.1 ∈ layerIdeal P lam q
    have : ∀ p, μ p = y p - j p := fun p => eq_sub_of_add_eq (hsum p)
    simp only [this, mul_sub, sub_mul, Finset.sum_sub_distrib]
    exact sub_mem h (sum_mem fun p _ => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hj p)))
  have h0 : μ p = 0 := congrArg Subtype.val (congrFun (eq_zero_of_layerMap_mem P lam m hm) p)
  rw [← hsum p, h0, zero_add]
  exact hj p

/-- The finer ideal is a combination of the choices with middles in it. -/
theorem exists_fineMiddles {x : TensorProductAlgebra P lam ν}
    (hx : x ∈ fineIdeal P lam r q ρ) (w z : Triple ν (ℓ + 2)) :
    ∃ y : CochoiceIndex P lam q w × ChoiceIndex P lam q z → TensorProductAlgebra P lam ν,
      (∀ p, y p ∈ between P lam (cochoiceRow P lam w p.1.1) (choiceRow P lam z p.2.1) ∧
        y p ∈ fineIdeal P lam r q ρ) ∧
      TensorProductAlgebra.e P lam w * x * TensorProductAlgebra.e P lam z -
        ∑ p, cochoiceTerm P lam w p.1.1 * y p * choiceTerm P lam z p.2.1 ∈
          layerIdeal P lam q := by
  refine tripleIdeal_induction
    { carrier := {x | ∃ y : CochoiceIndex P lam q w × ChoiceIndex P lam q z →
          TensorProductAlgebra P lam ν,
        (∀ p, y p ∈ between P lam (cochoiceRow P lam w p.1.1) (choiceRow P lam z p.2.1) ∧
          y p ∈ fineIdeal P lam r q ρ) ∧
        TensorProductAlgebra.e P lam w * x * TensorProductAlgebra.e P lam z -
          ∑ p, cochoiceTerm P lam w p.1.1 * y p * choiceTerm P lam z p.2.1 ∈
            layerIdeal P lam q}
      zero_mem' := ⟨0, fun p => ⟨zero_mem _, zero_mem _⟩, by simp⟩
      add_mem' := fun {a b} ⟨y, hy, h⟩ ⟨y', hy', h'⟩ =>
        ⟨y + y', fun p => ⟨add_mem (hy p).1 (hy' p).1, add_mem (hy p).2 (hy' p).2⟩, by
          convert add_mem h h' using 1
          simp only [mul_add, add_mul, Pi.add_apply, Finset.sum_add_distrib]
          abel⟩
      neg_mem' := fun {a} ⟨y, hy, h⟩ =>
        ⟨-y, fun p => ⟨neg_mem (hy p).1, neg_mem (hy p).2⟩, by
          convert neg_mem h using 1
          simp only [mul_neg, neg_mul, Pi.neg_apply, Finset.sum_neg_distrib]
          abel⟩ }
    (fun v a b hv => ?_) hx
  rw [AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  rcases hv with hv | hv
  · refine ⟨0, fun p => ⟨zero_mem _, zero_mem _⟩, ?_⟩
    simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (e_mem_layerIdeal P lam hv))))
  have hev : TensorProductAlgebra.e P lam v ∈ fineIdeal P lam r q ρ :=
    e_mem_tripleIdeal (Or.inr hv)
  obtain ⟨a', ha'⟩ := exists_cochoiceSum_sub_mem P lam w v hv.1 a
  obtain ⟨b', -, hb'⟩ := exists_choiceSum_sub_mem P lam v z hv.1 b
  refine ⟨fun p => TensorProductAlgebra.e P lam (cochoiceRow P lam w p.1.1) * a' p.1 *
    TensorProductAlgebra.e P lam v * ofStendhal P lam ν (StendhalAlgebra.e P lam v * b' p.2 *
      StendhalAlgebra.e P lam (choiceRow P lam z p.2.1)), fun p => ⟨?_, ?_⟩, ?_⟩
  · dsimp only
    rw [map_mul, map_mul]
    simp only [← mul_assoc]
    rw [mul_assoc (TensorProductAlgebra.e P lam (cochoiceRow P lam w p.1.1)),
      mul_assoc (TensorProductAlgebra.e P lam (cochoiceRow P lam w p.1.1)),
      mul_assoc (TensorProductAlgebra.e P lam (cochoiceRow P lam w p.1.1))]
    exact mul_mem_between P lam _ _ _
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hev)
  · set A := TensorProductAlgebra.e P lam w * a * TensorProductAlgebra.e P lam v
    set A' := ∑ j : CochoiceIndex P lam q w, cochoiceTerm P lam w j.1 *
      (TensorProductAlgebra.e P lam (cochoiceRow P lam w j.1) * a' j *
        TensorProductAlgebra.e P lam v)
    set B := TensorProductAlgebra.e P lam v * b * TensorProductAlgebra.e P lam z
    set B' := ∑ i : ChoiceIndex P lam q z, ofStendhal P lam ν (StendhalAlgebra.e P lam v * b' i *
      StendhalAlgebra.e P lam (choiceRow P lam z i.1)) * choiceTerm P lam z i.1
    have h1 : TensorProductAlgebra.e P lam w * (a * TensorProductAlgebra.e P lam v * b) *
        TensorProductAlgebra.e P lam z = A * B := by
      simp only [A, B, mul_assoc]
      rw [← mul_assoc (TensorProductAlgebra.e P lam v) (TensorProductAlgebra.e P lam v),
        TensorProductAlgebra.e_mul_self]
    have h2 : A' * B' = ∑ p : CochoiceIndex P lam q w × ChoiceIndex P lam q z,
        cochoiceTerm P lam w p.1.1 * (TensorProductAlgebra.e P lam (cochoiceRow P lam w p.1.1) *
          a' p.1 * TensorProductAlgebra.e P lam v * ofStendhal P lam ν (StendhalAlgebra.e P lam v *
            b' p.2 * StendhalAlgebra.e P lam (choiceRow P lam z p.2.1))) *
              choiceTerm P lam z p.2.1 := by
      simp only [A', B', Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [h1, ← h2, show A * B - A' * B' = (A - A') * B + A' * (B - B') by
      rw [sub_mul, mul_sub]; abel]
    exact add_mem (Ideal.mul_mem_right _ _ ha') (Ideal.mul_mem_left _ _ hb')

/-- Middles that combine into the finer ideal lie in it. -/
theorem mem_fineIdeal_of_sum_mem (hq : q ≤ KLR.size ν) {w z : Triple ν (ℓ + 2)}
    (y : CochoiceIndex P lam q w × ChoiceIndex P lam q z → TensorProductAlgebra P lam ν)
    (hy : ∀ p, y p ∈ between P lam (cochoiceRow P lam w p.1.1) (choiceRow P lam z p.2.1))
    (h : ∑ p, cochoiceTerm P lam w p.1.1 * y p * choiceTerm P lam z p.2.1 ∈
      fineIdeal P lam r q ρ)
    (p : CochoiceIndex P lam q w × ChoiceIndex P lam q z) : y p ∈ fineIdeal P lam r q ρ := by
  obtain ⟨y', hy', h'⟩ := exists_fineMiddles h w z
  have hfix : ∀ p : CochoiceIndex P lam q w × ChoiceIndex P lam q z,
      TensorProductAlgebra.e P lam w * (cochoiceTerm P lam w p.1.1 * y p *
        choiceTerm P lam z p.2.1) * TensorProductAlgebra.e P lam z =
      cochoiceTerm P lam w p.1.1 * y p * choiceTerm P lam z p.2.1 := fun p => by
    simp only [← mul_assoc, (cochoiceTerm_fixed P lam w p.1.1).1]
    rw [mul_assoc _ (choiceTerm P lam z p.2.1), (choiceTerm_fixed P lam z p.2.1).2]
  rw [Finset.mul_sum, Finset.sum_mul] at h'
  simp only [hfix] at h'
  rw [← Finset.sum_sub_distrib] at h'
  simp only [← sub_mul, ← mul_sub] at h'
  have h0 := mem_layerIdeal_of_sum_mem (fun p => y p - y' p)
    (fun p => sub_mem (hy p) (hy' p).1) h' p
  rw [← sub_add_cancel (y p) (y' p)]
  exact add_mem (layerIdeal_le_fineIdeal P lam r (by omega) h0) (hy' p).2

variable (hr : ∀ (ν₁ : I →₀ ℕ), KLR.size ν₁ ≤ KLR.size ν → ∀ u : Triple ν₁ (ℓ + 1),
  r u.1 < ρ → NotTwoRedsFirst u.1)

include hr in
/-- The finer ideal, seen from or at a triple that does not begin with two red strands. -/
theorem mul_e_mem_frontIdeal (hqν : q < KLR.size ν) {u : Triple ν (ℓ + 2)}
    (hu : NotTwoRedsFirst u.1) {x : TensorProductAlgebra P lam ν}
    (hx : x ∈ fineIdeal P lam r q ρ) {T : Ideal (TensorProductAlgebra P lam ν)} [T.IsTwoSided]
    (hlow : ∀ v : Triple ν (ℓ + 2), NotTwoRedsFirst v.1 →
      (tailLength v.1 < q ∨ tailLength v.1 = q ∧ r (leftPart v.1) < ρ) →
        TensorProductAlgebra.e P lam v ∈ T) :
    x * TensorProductAlgebra.e P lam u ∈ T ∧ TensorProductAlgebra.e P lam u * x ∈ T := by
  refine tripleIdeal_induction
    { carrier := {x | x * TensorProductAlgebra.e P lam u ∈ T ∧
        TensorProductAlgebra.e P lam u * x ∈ T}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb =>
        ⟨by rw [add_mul]; exact add_mem ha.1 hb.1, by rw [mul_add]; exact add_mem ha.2 hb.2⟩
      neg_mem' := fun {a} ha =>
        ⟨by rw [neg_mul]; exact neg_mem ha.1, by rw [mul_neg]; exact neg_mem ha.2⟩ }
    (fun v a b hv => ?_) hx
  rcases hv with hv | hv
  · have hle : tripleIdeal P lam (fun v => NotTwoRedsFirst v.1 ∧ tailLength v.1 < q) ≤ T :=
      tripleIdeal_le fun v h => hlow v h.1 (Or.inl h.2)
    have hJ : a * TensorProductAlgebra.e P lam v * b ∈ layerIdeal P lam q :=
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (e_mem_layerIdeal P lam hv))
    exact ⟨hle (mul_e_mem_tripleIdeal hu q _ hJ).1, hle (mul_e_mem_tripleIdeal hu q _ hJ).2⟩
  · obtain ⟨ν₁, ν₂, h, u', c', hc', he, -⟩ := exists_placeAppend v
    have hfront : NotTwoRedsFirst v.1 := by
      refine (notTwoRedsFirst_iff v).2 ⟨?_, hv.1 ▸ hqν⟩
      rw [← he, leftPart_placeAppend h u' hc']
      refine hr ν₁ (by rw [← h, KLR.size_add]; omega) u' ?_
      rw [← leftPart_placeAppend h u' hc', he]
      exact hv.2
    have hmem : a * TensorProductAlgebra.e P lam v * b ∈ T :=
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hlow v hfront (Or.inr hv)))
    exact ⟨Ideal.mul_mem_right _ _ hmem, Ideal.mul_mem_left _ _ hmem⟩

end TwoSided

/-- Layers without triples have empty bases. -/
theorem exists_layerBasis_of_forall_ne {lam : Fin (ℓ + 1) → I → ℕ} {ν : I →₀ ℕ}
    {r : Triple ν (ℓ + 1) → ℕ} {n q : ℕ} {z : Triple ν (ℓ + 1)} (h : ∀ w, r w ≠ q) :
    ∃ (m : ℕ) (t : Fin m → Triple ν (ℓ + 1)) (θ : Fin m → TensorProductAlgebra P lam ν),
      (∀ s, r (t s) = q ∧ TensorProductAlgebra.e P lam (t s) * θ s = θ s ∧
        θ s * TensorProductAlgebra.e P lam z = θ s) ∧
      (∀ w a b, r w = q → ∃ c : Fin m → TensorProductAlgebra P lam ν,
        a * TensorProductAlgebra.e P lam w * b * TensorProductAlgebra.e P lam z -
          ∑ s, c s * θ s ∈
            Ranked.rankIdeal (fun v => TensorProductAlgebra.e P lam v) r n q) ∧
      ∀ c : Fin m → TensorProductAlgebra P lam ν, ∑ s, c s * θ s ∈
          Ranked.rankIdeal (fun v => TensorProductAlgebra.e P lam v) r n q →
        ∀ s, c s * TensorProductAlgebra.e P lam (t s) ∈
          Ranked.rankIdeal (fun v => TensorProductAlgebra.e P lam v) r n q :=
  ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun w _ _ hw => absurd hw (h w),
    fun _ _ s => s.elim0⟩

/-- The top layer has the vertical strands as bases. -/
theorem exists_layerBasis_top {lam : Fin (ℓ + 1) → I → ℕ} {ν : I →₀ ℕ}
    {r : Triple ν (ℓ + 1) → ℕ} {n : ℕ} (z : Triple ν (ℓ + 1)) (hz : r z ≤ n) :
    ∃ (m : ℕ) (t : Fin m → Triple ν (ℓ + 1)) (θ : Fin m → TensorProductAlgebra P lam ν),
      (∀ s, r (t s) = n ∧ TensorProductAlgebra.e P lam (t s) * θ s = θ s ∧
        θ s * TensorProductAlgebra.e P lam z = θ s) ∧
      (∀ w a b, r w = n → ∃ c : Fin m → TensorProductAlgebra P lam ν,
        a * TensorProductAlgebra.e P lam w * b * TensorProductAlgebra.e P lam z -
          ∑ s, c s * θ s ∈
            Ranked.rankIdeal (fun v => TensorProductAlgebra.e P lam v) r (n + 1) n) ∧
      ∀ c : Fin m → TensorProductAlgebra P lam ν, ∑ s, c s * θ s ∈
          Ranked.rankIdeal (fun v => TensorProductAlgebra.e P lam v) r (n + 1) n →
        ∀ s, c s * TensorProductAlgebra.e P lam (t s) ∈
          Ranked.rankIdeal (fun v => TensorProductAlgebra.e P lam v) r (n + 1) n := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · refine ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun w a b _ => ⟨Fin.elim0, ?_⟩,
      fun _ _ s => s.elim0⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      rankIdeal_eq_tripleIdeal n.le_succ]
    exact Ideal.mul_mem_left _ _ (e_mem_tripleIdeal hlt)
  · refine ⟨1, fun _ => z, fun _ => TensorProductAlgebra.e P lam z, fun _ =>
      ⟨heq, TensorProductAlgebra.e_mul_self P lam z, TensorProductAlgebra.e_mul_self P lam z⟩,
      fun w a b _ => ⟨fun _ => a * TensorProductAlgebra.e P lam w * b, by simp⟩, fun c hc s => ?_⟩
    rwa [Fin.sum_univ_one, ← Subsingleton.elim s 0] at hc

variable (P)

/-- **A ranking with bases of its layers whose top rank holds exactly the triples that begin
with two red strands.** -/
theorem exists_frontRanking : ∀ (ℓ : ℕ) (lam : Fin (ℓ + 1) → I → ℕ) (N : ℕ),
    ∃ (r : List (Option I) → ℕ) (n : ℕ),
      (∀ ν : I →₀ ℕ, KLR.size ν ≤ N → ∀ w : Triple ν (ℓ + 1),
        r w.1 ≤ n ∧ (r w.1 < n ↔ NotTwoRedsFirst w.1)) ∧
      ∀ ν : I →₀ ℕ, KLR.size ν ≤ N → Ranked.HasLayerBases
        (fun w : Triple ν (ℓ + 1) => TensorProductAlgebra.e P lam w) (fun w => r w.1) (n + 1)
  | 0, lam, N => by
    refine ⟨fun _ => 0, 1, fun ν _ w => ⟨zero_le_one, iff_of_true zero_lt_one fun h => ?_⟩,
      fun ν _ q z => ?_⟩
    · have h1 := w.redCount_eq
      rw [← List.take_append_drop 2 w.1, h, redCount_append] at h1
      simp [redCount] at h1
      omega
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · refine ⟨1, fun _ => z, fun _ => TensorProductAlgebra.e P lam z, fun _ =>
          ⟨rfl, TensorProductAlgebra.e_mul_self P lam z, TensorProductAlgebra.e_mul_self P lam z⟩,
          fun w a b _ => ⟨fun _ => a * TensorProductAlgebra.e P lam w * b, by simp⟩,
          fun c hc s => ?_⟩
        rwa [Fin.sum_univ_one, ← Subsingleton.elim s 0] at hc
      · exact exists_layerBasis_of_forall_ne fun w => hq.ne
  | ℓ + 1, lam, N => by
    obtain ⟨r₁, n₁, hr₁, hB₁⟩ := exists_frontRanking ℓ (fun a => lam (Fin.castAdd 1 a)) N
    set n := (N + 1) * (n₁ + 1)
    let r : List (Option I) → ℕ := fun w =>
      if NotTwoRedsFirst w then tailLength w * (n₁ + 1) + r₁ (leftPart w) else n
    have hleft : ∀ (ν : I →₀ ℕ), KLR.size ν ≤ N → ∀ v : Triple ν (ℓ + 2),
        r₁ (leftPart v.1) ≤ n₁ ∧
          (r₁ (leftPart v.1) < n₁ ↔ NotTwoRedsFirst (leftPart v.1)) := fun ν hν v => by
      obtain ⟨ν₁, ν₂, h, u, c, hc, he, -⟩ := exists_placeAppend v
      rw [← he, leftPart_placeAppend h u hc]
      exact hr₁ ν₁ (by rw [← h, KLR.size_add] at hν; omega) u
    have hfront : ∀ (ν : I →₀ ℕ), KLR.size ν ≤ N → ∀ v : Triple ν (ℓ + 2),
        NotTwoRedsFirst v.1 ↔ tailLength v.1 < KLR.size ν ∧ r₁ (leftPart v.1) < n₁ :=
      fun ν hν v => by rw [notTwoRedsFirst_iff v, (hleft ν hν v).2, and_comm]
    have hlt : ∀ (ν : I →₀ ℕ), KLR.size ν ≤ N → ∀ v : Triple ν (ℓ + 2),
        NotTwoRedsFirst v.1 → r v.1 < n := fun ν hν v hv => by
      obtain ⟨h1, h2⟩ := (hfront ν hν v).1 hv
      simp only [r, if_pos hv, n]
      have h3 : (tailLength v.1 + 1) * (n₁ + 1) ≤ (N + 1) * (n₁ + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h3
      omega
    refine ⟨r, n, fun ν hν v => ?_, fun ν hν Q z => ?_⟩
    · by_cases hv : NotTwoRedsFirst v.1
      · exact ⟨(hlt ν hν v hv).le, iff_of_true (hlt ν hν v hv) hv⟩
      · simp [r, if_neg hv, hv]
    by_cases hQ : ∃ w : Triple ν (ℓ + 2), r w.1 = Q
    swap
    · exact exists_layerBasis_of_forall_ne fun w hw => hQ ⟨w, hw⟩
    obtain ⟨w₀, hw₀⟩ := hQ
    by_cases hfr : NotTwoRedsFirst w₀.1
    swap
    · obtain rfl : Q = n := by rw [← hw₀]; simp [r, if_neg hfr]
      refine exists_layerBasis_top (P := P) (lam := lam) (r := fun w => r w.1) z ?_
      by_cases hz : NotTwoRedsFirst z.1
      · exact (hlt ν hν z hz).le
      · simp [r, if_neg hz]
    set q := tailLength w₀.1
    set ρ := r₁ (leftPart w₀.1)
    obtain ⟨hqν, hρ⟩ : q < KLR.size ν ∧ ρ < n₁ := (hfront ν hν w₀).1 hfr
    have hQ' : Q = q * (n₁ + 1) + ρ := by rw [← hw₀]; simp only [r, if_pos hfr, q, ρ]
    have hQn : Q < n := hw₀ ▸ hlt ν hν w₀ hfr
    -- the class of the rank
    have hclass : ∀ v : Triple ν (ℓ + 2), r v.1 = Q ↔
        tailLength v.1 = q ∧ r₁ (leftPart v.1) = ρ := fun v => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · by_cases hv : NotTwoRedsFirst v.1
        · simp only [r, if_pos hv, hQ'] at h
          have h1 := (hleft ν hν v).1
          have h2 := congrArg (· / (n₁ + 1)) h
          simp only [Nat.add_comm (_ * _), Nat.add_mul_div_right _ _ (Nat.succ_pos n₁),
            Nat.div_eq_of_lt (show r₁ (leftPart v.1) < n₁ + 1 by omega),
            Nat.div_eq_of_lt (show ρ < n₁ + 1 by omega), zero_add] at h2
          rw [h2] at h
          exact ⟨h2, by omega⟩
        · simp only [r, if_neg hv] at h
          omega
      · rw [hQ']
        simp only [r, if_pos ((hfront ν hν v).2 ⟨h.1 ▸ hqν, h.2 ▸ hρ⟩), h.1, h.2]
    -- the ideals
    have hI : Ranked.rankIdeal (fun v : Triple ν (ℓ + 2) => TensorProductAlgebra.e P lam v)
        (fun v => r v.1) (n + 1) Q = tripleIdeal P lam fun v => r v.1 < Q :=
      rankIdeal_eq_tripleIdeal (by omega)
    have hIK : tripleIdeal P lam (fun v : Triple ν (ℓ + 2) => r v.1 < Q) ≤
        fineIdeal P lam r₁ q ρ := tripleIdeal_le fun v hv => by
      refine e_mem_tripleIdeal ?_
      by_cases hv' : NotTwoRedsFirst v.1
      · simp only [r, if_pos hv', hQ'] at hv
        rcases lt_trichotomy (tailLength v.1) q with h | h | h
        · exact Or.inl h
        · rw [h] at hv; exact Or.inr ⟨h, by omega⟩
        · have h3 : (q + 1) * (n₁ + 1) ≤ tailLength v.1 * (n₁ + 1) :=
            Nat.mul_le_mul_right _ h
          rw [Nat.add_mul, one_mul] at h3
          omega
      · simp only [r, if_neg hv'] at hv
        omega
    have hKI : ∀ u : Triple ν (ℓ + 2), NotTwoRedsFirst u.1 → ∀ x ∈ fineIdeal P lam r₁ q ρ,
        x * TensorProductAlgebra.e P lam u ∈ tripleIdeal P lam (fun v => r v.1 < Q) ∧
          TensorProductAlgebra.e P lam u * x ∈ tripleIdeal P lam (fun v => r v.1 < Q) :=
      fun u hu x hx => mul_e_mem_frontIdeal
        (fun ν₁ h₁ u' hu' => (hr₁ ν₁ (h₁.trans hν) u').2.1 (hu'.trans hρ)) hqν hu hx
        fun v hv h => e_mem_tripleIdeal (by
          simp only [r, if_pos hv, hQ']
          have h1 := (hleft ν hν v).1
          rcases h with h | ⟨h, h'⟩
          · have h3 : (tailLength v.1 + 1) * (n₁ + 1) ≤ q * (n₁ + 1) := Nat.mul_le_mul_right _ h
            rw [Nat.add_mul, one_mul] at h3
            omega
          · rw [h]; omega)
    -- the bases
    have hfine : ∀ i : ChoiceIndex P lam q z, ∃ (m : ℕ) (row : Fin m → Triple ν (ℓ + 2))
        (θ : Fin m → TensorProductAlgebra P lam ν),
        (∀ j, tailLength (row j).1 = q ∧ r₁ (leftPart (row j).1) = ρ ∧
          TensorProductAlgebra.e P lam (row j) * θ j = θ j ∧
            θ j * TensorProductAlgebra.e P lam (choiceRow P lam z i.1) = θ j) ∧
        (∀ (v : Triple ν (ℓ + 2)) b, tailLength v.1 = q → r₁ (leftPart v.1) = ρ →
          ∃ g : Fin m → TensorProductAlgebra P lam ν, TensorProductAlgebra.e P lam v * b *
            TensorProductAlgebra.e P lam (choiceRow P lam z i.1) - ∑ j, g j * θ j ∈
              fineIdeal P lam r₁ q ρ) ∧
        ∀ (v : Triple ν (ℓ + 2)) (g : Fin m → TensorProductAlgebra P lam ν),
          tailLength v.1 = q → (∀ j, g j ∈ between P lam v (row j)) →
            ∑ j, g j * θ j ∈ fineIdeal P lam r₁ q ρ → ∀ j, g j ∈ fineIdeal P lam r₁ q ρ := by
      intro i
      obtain ⟨ν₁, ν₂, h, u, c, hc, he, hsize⟩ := exists_placeAppend (choiceRow P lam z i.1)
      have hq : KLR.size ν₂ = q := hsize.trans ((choiceRow_spec P lam z i.1).1.1.trans i.2)
      rw [← he]
      exact exists_fineLayerBases P lam (r := r₁) (n := n₁ + 1) (hρ.le.trans n₁.le_succ) h hq u hc
        (hB₁ ν₁ (by rw [← h, KLR.size_add] at hν; omega))
    choose m row θ hθ hspan hfree using hfine
    let φ := (Fintype.equivFin (Σ i : ChoiceIndex P lam q z, Fin (m i))).symm
    let t : (Σ i : ChoiceIndex P lam q z, Fin (m i)) → Triple ν (ℓ + 2) := fun s => row s.1 s.2
    have ht : ∀ s, NotTwoRedsFirst (t s).1 := fun s =>
      (hfront ν hν _).2 ⟨(hθ s.1 s.2).1.trans_lt hqν, (hθ s.1 s.2).2.1.trans_lt hρ⟩
    refine ⟨_, fun s => t (φ s), fun s => θ (φ s).1 (φ s).2 * choiceTerm P lam z (φ s).1.1,
      fun s => ⟨(hclass _).2 ⟨(hθ _ _).1, (hθ _ _).2.1⟩, ?_, ?_⟩, fun w a b hw => ?_,
      fun c hc s => ?_⟩
    · rw [← mul_assoc, (hθ _ _).2.2.1]
    · rw [mul_assoc, (choiceTerm_fixed P lam z _).2]
    · obtain ⟨hwq, hwρ⟩ := (hclass w).1 hw
      obtain ⟨B, -, hB⟩ := exists_choiceSum_sub_mem P lam w z hwq b
      choose g hg using fun i : ChoiceIndex P lam q z =>
        hspan i w (ofStendhal P lam ν (B i)) hwq hwρ
      refine ⟨fun s => a * TensorProductAlgebra.e P lam w * g (φ s).1 (φ s).2, ?_⟩
      rw [hI, φ.sum_comp fun x : Σ i, Fin (m i) =>
        a * TensorProductAlgebra.e P lam w * g x.1 x.2 *
          (θ x.1 x.2 * choiceTerm P lam z x.1.1), Fintype.sum_sigma]
      set x := TensorProductAlgebra.e P lam w * b * TensorProductAlgebra.e P lam z -
        ∑ i, (∑ j, g i j * θ i j) * choiceTerm P lam z i.1 with hxdef
      have hx : x ∈ fineIdeal P lam r₁ q ρ := by
        rw [hxdef, ← sub_add_sub_cancel _ (∑ i : ChoiceIndex P lam q z, ofStendhal P lam ν
          (StendhalAlgebra.e P lam w * B i * StendhalAlgebra.e P lam (choiceRow P lam z i.1)) *
            choiceTerm P lam z i.1), ← Finset.sum_sub_distrib]
        refine add_mem (layerIdeal_le_fineIdeal P lam r₁ (by omega) hB) (sum_mem fun i _ => ?_)
        rw [← sub_mul, map_mul, map_mul]
        exact Ideal.mul_mem_right _ _ (hg i)
      have h2 := (hKI w ((hfront ν hν w).2 ⟨hwq ▸ hqν, hwρ ▸ hρ⟩) x hx).2
      convert Ideal.mul_mem_left _ a h2 using 1
      simp only [hxdef, mul_sub, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [← mul_assoc (TensorProductAlgebra.e P lam w) (TensorProductAlgebra.e P lam w),
        TensorProductAlgebra.e_mul_self]
    rw [hI] at hc ⊢
    obtain ⟨C, rfl⟩ : ∃ C : (Σ i, Fin (m i)) → _, c = fun s => C (φ s) :=
      ⟨fun x => c (φ.symm x), by simp⟩
    rw [φ.sum_comp fun x : Σ i, Fin (m i) =>
      C x * (θ x.1 x.2 * choiceTerm P lam z x.1.1)] at hc
    show C (φ s) * TensorProductAlgebra.e P lam (t (φ s)) ∈ _
    generalize φ s = x
    suffices hK : C x * TensorProductAlgebra.e P lam (t x) ∈ fineIdeal P lam r₁ q ρ by
      have h1 := (hKI (t x) (ht x) _ hK).1
      rwa [mul_assoc, TensorProductAlgebra.e_mul_self] at h1
    rw [← one_mul (C x), ← sum_triple_e P lam (ν := ν), Finset.sum_mul, Finset.sum_mul]
    refine sum_mem fun w _ => ?_
    choose a ha using fun x : Σ i, Fin (m i) =>
      exists_cochoiceSum_sub_mem P lam w (t x) (hθ x.1 x.2).1 (C x)
    let M : CochoiceIndex P lam q w → (Σ i, Fin (m i)) → TensorProductAlgebra P lam ν :=
      fun j x => TensorProductAlgebra.e P lam (cochoiceRow P lam w j.1) * a x j *
        TensorProductAlgebra.e P lam (t x)
    let Y : CochoiceIndex P lam q w × ChoiceIndex P lam q z → TensorProductAlgebra P lam ν :=
      fun p => ∑ j, M p.1 ⟨p.2, j⟩ * θ p.2 j
    have hY : ∀ p, Y p ∈
        between P lam (cochoiceRow P lam w p.1.1) (choiceRow P lam z p.2.1) := fun p =>
      sum_mem fun j _ => by
        rw [← (hθ p.2 j).2.2.2, ← mul_assoc]
        simp only [M, mul_assoc (TensorProductAlgebra.e P lam (cochoiceRow P lam w p.1.1))]
        rw [← mul_assoc]
        exact mul_mem_between P lam _ _ _
    have hsum : ∑ p, cochoiceTerm P lam w p.1.1 * Y p * choiceTerm P lam z p.2.1 ∈
        fineIdeal P lam r₁ q ρ := by
      have h1 : ∑ p, cochoiceTerm P lam w p.1.1 * Y p * choiceTerm P lam z p.2.1 =
          ∑ x : Σ i, Fin (m i), (∑ j, cochoiceTerm P lam w j.1 * M j x) *
            (θ x.1 x.2 * choiceTerm P lam z x.1.1) := by
        simp only [Y, Fintype.sum_prod_type, Fintype.sum_sigma, Finset.mul_sum, Finset.sum_mul,
          mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      rw [h1, ← sub_sub_cancel (TensorProductAlgebra.e P lam w *
        ∑ x : Σ i, Fin (m i), C x * (θ x.1 x.2 * choiceTerm P lam z x.1.1))
        (∑ x : Σ i, Fin (m i), (∑ j, cochoiceTerm P lam w j.1 * M j x) *
          (θ x.1 x.2 * choiceTerm P lam z x.1.1)), Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sub_mem (by rw [← Finset.mul_sum]; exact Ideal.mul_mem_left _ _ (hIK hc))
        (sum_mem fun x _ => ?_)
      rw [show TensorProductAlgebra.e P lam w * (C x * (θ x.1 x.2 * choiceTerm P lam z x.1.1)) =
          TensorProductAlgebra.e P lam w * C x * TensorProductAlgebra.e P lam (t x) *
            (θ x.1 x.2 * choiceTerm P lam z x.1.1) by
        simp only [t, mul_assoc]
        rw [← mul_assoc (TensorProductAlgebra.e P lam (row x.1 x.2)), (hθ x.1 x.2).2.2.1],
        ← sub_mul]
      exact Ideal.mul_mem_right _ _ (layerIdeal_le_fineIdeal P lam r₁ (by omega) (ha x))
    rw [← sub_add_cancel (TensorProductAlgebra.e P lam w * C x * _)
      (∑ j, cochoiceTerm P lam w j.1 * M j x)]
    refine add_mem (layerIdeal_le_fineIdeal P lam r₁ (by omega) (ha x))
      (sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_)
    obtain ⟨i, j'⟩ := x
    refine hfree i (cochoiceRow P lam w j.1) (fun j' => M j ⟨i, j'⟩)
      ((cochoiceRow_spec P lam w j.1).1.1.trans j.2) (fun j' => ?_)
      (mem_fineIdeal_of_sum_mem (r := r₁) hqν.le Y hY hsum (j, i)) j'
    exact mul_mem_between P lam _ _ _

variable (lam : Fin (ℓ + 2) → I → ℕ) (ν : I →₀ ℕ)

/-- **A standard stratification through the ideal of a black strand after the first red one**,
whose idempotents are sums of vertical strands. -/
theorem exists_stratification_firstRedIdeal :
    ∃ (S : StandardStratification (TensorProductAlgebra P lam ν)) (i : Fin S.length),
      S.ideal i = firstRedIdeal P lam ν ∧
        ∀ j, ∃ F : Finset (Triple ν (ℓ + 2)),
          S.idem j = ∑ w ∈ F, TensorProductAlgebra.e P lam w := by
  obtain ⟨r, n, hr, hB⟩ := exists_frontRanking P (ℓ + 1) lam (KLR.size ν)
  refine ⟨Ranked.stratification (orthogonalIdempotents_e P lam) (sum_triple_e P lam)
    (fun w => Nat.lt_succ_of_le (hr ν le_rfl w).1) (hB ν le_rfl), ⟨n, n.lt_succ_self⟩, ?_,
    fun j => ⟨Finset.univ.filter fun w => r w.1 = j, rfl⟩⟩
  show Ranked.rankIdeal (fun w : Triple ν (ℓ + 2) => TensorProductAlgebra.e P lam w)
    (fun w => r w.1) (n + 1) n = _
  rw [rankIdeal_eq_tripleIdeal n.le_succ]
  have : (firstRedIdeal P lam ν).IsTwoSided := inferInstanceAs (TwoSidedIdeal.asIdeal _).IsTwoSided
  refine le_antisymm (tripleIdeal_le fun v hv => ?_) fun x hx => ?_
  · have hv' := (hr ν le_rfl v).2.1 hv
    rcases hv1 : v.1 with _ | ⟨_ | i, _ | ⟨_ | i, l⟩⟩
    · exact absurd v.length_eq (by simp [hv1])
    · exact absurd v.length_eq (by simp [hv1]; omega)
    · exact absurd (by rw [hv1]; rfl) hv'
    · exact TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨v, i, l, hv1, rfl⟩)
    all_goals
      rw [TensorProductAlgebra.e_eq_zero_of_isViolated P lam (w := v) ⟨_, _, hv1⟩]
      exact zero_mem _
  · refine (TwoSidedIdeal.span_le.2 ?_ : _ ≤ TwoSidedIdeal.span _)
      (TwoSidedIdeal.mem_asIdeal.1 hx) |> TwoSidedIdeal.mem_asIdeal.2
    rintro _ ⟨w, i, l, hw, rfl⟩
    exact TwoSidedIdeal.subset_span ⟨w, (hr ν le_rfl w).2.2 (by simp [NotTwoRedsFirst, hw]), rfl⟩

end FloerLinks.Webster

end
