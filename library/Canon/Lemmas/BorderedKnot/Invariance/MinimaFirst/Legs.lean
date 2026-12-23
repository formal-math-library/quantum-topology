/-
The values of a minimum at the third point on the elements at its legs.
-/
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.LegEntries
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.MoveOperations
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstLetters

/-!
# A minimum at the third point on the elements at its legs

A value on an element at the legs is zero or the idempotent.  On the two elements that exchange
the intervals next to the cup, when nothing further left is occupied, it is the idempotent, by
the two swaps.  The structure equation makes the value on the element with weight two the product
of those on the two exchanges, and the same at the two ends of a move at another point.  Every
state is joined to a leftmost one by exchanges and such moves, so all these values are
idempotents.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MinimaFirst.IsThirdMinimum`: what is used of a minimum at `3`.

## Main results

* `BorderedKnot.MinimaFirst.IsThirdMinimum.kappa_legEntry`: the values.
* `BorderedKnot.MinimaFirst.isThirdMinimum`: a minimum at `3` has what is used of it.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra DAOperations Duality PureElement

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S S₂ : Finset ℕ} {M : DAOperations (m - 2) (k - 1) S₂ m k S}

/-- What the values at the legs use of a minimum at `3`. -/
structure IsThirdMinimum (M : DAOperations (m - 2) (k - 1) S₂ m k S) : Prop where
  bimodule : M.IsDABimodule
  flat : IsFlatMinimum 3 M
  swap : HasSwap 3 M
  reverse : HasReverseSwap 3 M
  maslov : ∀ x, M.maslov x = 0
  preferred : ∀ x, IsPreferred m 3 (M.right x).1
  exists_gen : ∀ z : IdemState m k, IsPreferred m 3 z.1 → ∃ x, M.right x = z
  right_injective : Function.Injective M.right
  legs : 3 ∈ S ↔ 4 ∉ S
  points : ∀ t ∈ Finset.Icc 1 (m - 2), t ∈ S₂ ↔ shiftUp 3 t ∈ S
  move : HasMoves 3 M

/-- Letters whose weights are those of one move are that move. -/
theorem eq_singleton_of_weight {w : List (PureElement m k S)} (hl : ∀ a ∈ w, a.IsLetter) {t : ℕ}
    (hw : ∀ v, inputWeight w v = if v = t then 1 else 0) :
    ∃ a, w = [a] ∧ IsMove t a := by
  rcases w with _ | ⟨a, r⟩
  · have := hw t
    simp [inputWeight] at this
  obtain ⟨i, hi, h0⟩ := hl a List.mem_cons_self
  have hadd : ∀ v, inputWeight (a :: r) v = a.totalWeight v + inputWeight r v := fun v => by
    simp [inputWeight]
  have hit : i = t := by
    by_contra hne
    have := hw i
    rw [hadd, if_neg hne] at this
    omega
  subst hit
  have ht := hw i
  rw [hadd, if_pos rfl] at ht
  have hr : r = [] := by
    rcases r with _ | ⟨a', r'⟩
    · rfl
    obtain ⟨j, hj, -⟩ := hl a' (by simp)
    have h1 := hw j
    rw [hadd, show inputWeight (a' :: r') j = a'.totalWeight j + inputWeight r' j by
      simp [inputWeight]] at h1
    split_ifs at h1 with h2
    · subst h2
      omega
    · omega
  subst hr
  refine ⟨a, rfl, fun v => ?_, Finset.eq_empty_of_forall_notMem fun v hv => ?_⟩
  · have := hw v
    rw [hadd] at this
    simp only [inputWeight, List.map_nil, List.sum_nil, add_zero, totalWeight] at this
    split_ifs at this ⊢ <;> omega
  · have := hw v
    rw [hadd] at this
    simp only [inputWeight, List.map_nil, List.sum_nil, add_zero, totalWeight, if_pos hv] at this
    split_ifs at this
    omega

/-- Letters whose weights are those of one move at either leg. -/
theorem eq_pair_of_weight {w : List (PureElement m k S)} (hl : ∀ a ∈ w, a.IsLetter)
    (hw : ∀ v, inputWeight w v = if v = 3 ∨ v = 4 then 1 else 0) :
    ∃ a b, w = [a, b] ∧ (IsMove 3 a ∧ IsMove 4 b ∨ IsMove 4 a ∧ IsMove 3 b) := by
  rcases w with _ | ⟨a, r⟩
  · have := hw 3
    simp [inputWeight] at this
  obtain ⟨i, hi, h0⟩ := hl a List.mem_cons_self
  have hadd : ∀ v, inputWeight (a :: r) v = a.totalWeight v + inputWeight r v := fun v => by
    simp [inputWeight]
  have hi34 : i = 3 ∨ i = 4 := by
    by_contra hne
    have := hw i
    rw [hadd, if_neg hne] at this
    omega
  have hwi := hw i
  rw [hadd, if_pos hi34] at hwi
  have hmove : IsMove i a := by
    obtain ⟨a', ha', ha⟩ := eq_singleton_of_weight (w := [a]) (t := i)
      (fun c hc => hl c (by simp_all)) fun v => by
        simp only [inputWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        split_ifs with hv
        · subst hv; omega
        · exact h0 v hv
    obtain rfl : a = a' := by simpa using ha'
    exact ha
  rcases hi34 with rfl | rfl
  · obtain ⟨b, rfl, hb⟩ := eq_singleton_of_weight (w := r) (t := 4)
      (fun c hc => hl c (List.mem_cons_of_mem _ hc)) fun v => by
        have := hw v
        rw [hadd, hmove.totalWeight] at this
        split_ifs at this ⊢ <;> omega
    exact ⟨a, b, rfl, Or.inl ⟨hmove, hb⟩⟩
  · obtain ⟨b, rfl, hb⟩ := eq_singleton_of_weight (w := r) (t := 3)
      (fun c hc => hl c (List.mem_cons_of_mem _ hc)) fun v => by
        have := hw v
        rw [hadd, hmove.totalWeight] at this
        split_ifs at this ⊢ <;> omega
    exact ⟨a, b, rfl, Or.inr ⟨hmove, hb⟩⟩

namespace IsThirdMinimum

/-- A value that is not zero: the weights at the legs agree, and it leads to a state above. -/
theorem of_ne_zero (h : IsThirdMinimum M) {x y : M.Gen} {ξ : DualBasis m k S}
    (hx : ξ.start = M.right x)
    (hne : kappa (DualBasis.retraction m k S) M.op x ξ y ≠ 0) :
    ξ.stop = M.right y ∧ ξ.elem.totalWeight 3 = ξ.elem.totalWeight 4 ∧
      ∃ b : PureElement (m - 2) (k - 1) S₂,
        coeff (kappa (DualBasis.retraction m k S) M.op x ξ y) b ≠ 0 ∧
        b.maslov + 1 = -ξ.elem.maslov ∧
          ∀ t ∈ Finset.Icc 1 (m - 2), b.totalWeight t = ξ.elem.totalWeight (shiftUp 3 t) := by
  obtain ⟨b, hb⟩ := Duality.exists_coeff_ne_zero hne
  obtain ⟨w, hw, -, hop, hwt, hdeg⟩ := of_coeff_kappa h.bimodule hb
  obtain ⟨h34, hout⟩ := h.flat x w y b hop
  rw [h.maslov, h.maslov] at hdeg
  refine ⟨?_, by rw [← hwt, ← hwt]; exact h34, b, hb, by omega,
    fun t ht => by rw [hout t ht, hwt]⟩
  have hc := h.bimodule.incoming x w y (ne_zero_of_coeff hop)
  exact Duality.composable_unique hw.1 (hx ▸ hc)

/-- Without weight away from the legs a value is zero or the idempotent. -/
theorem eq_zero_or_idem (h : IsThirdMinimum M) {x y : M.Gen} {ξ : DualBasis m k S}
    (hoff : ∀ t, t ≠ 3 → t ≠ 4 → ξ.elem.totalWeight t = 0) :
    kappa (DualBasis.retraction m k S) M.op x ξ y = 0 ∨
      kappa (DualBasis.retraction m k S) M.op x ξ y = basisElem (idem (M.left x)) := by
  have key : ∀ b, coeff (kappa (DualBasis.retraction m k S) M.op x ξ y) b ≠ 0 →
      b = idem (M.left x) := fun b hb => by
    obtain ⟨w, -, -, hop, hwt, -⟩ := of_coeff_kappa h.bimodule hb
    exact eq_idem_of_flat h.bimodule h.flat
      (fun t h3 h4 => (hwt t).trans (hoff t h3 h4)) hop
  have h2 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  rcases h2 (coeff (kappa (DualBasis.retraction m k S) M.op x ξ y) (idem (M.left x))) with e | e
  · refine Or.inl (Finsupp.ext fun b => by_contra fun hb => hb ?_)
    obtain rfl := key b hb
    exact e
  · refine Or.inr (Finsupp.ext fun b => ?_)
    by_cases hb : b = idem (M.left x)
    · subst hb
      exact e.trans Finsupp.single_eq_same.symm
    · exact (by_contra fun hne => hb (key b hne) :
        coeff (kappa (DualBasis.retraction m k S) M.op x ξ y) b = 0).trans
          (Finsupp.single_eq_of_ne hb).symm

/-- Without weight away from the legs the degree is one. -/
theorem maslov_eq (h : IsThirdMinimum M) {x y : M.Gen} {ξ : DualBasis m k S}
    (hx : ξ.start = M.right x) (hoff : ∀ t, t ≠ 3 → t ≠ 4 → ξ.elem.totalWeight t = 0)
    (hne : kappa (DualBasis.retraction m k S) M.op x ξ y ≠ 0) : ξ.elem.maslov = -1 := by
  obtain ⟨-, -, b, hb, hdeg, -⟩ := h.of_ne_zero hx hne
  obtain rfl : b = idem (M.left x) := by
    rcases h.eq_zero_or_idem hoff with e | e
    · exact absurd e hne
    · exact eq_of_coeff_basisElem e hb
  rw [(idem_gradings _).1] at hdeg
  omega

/-- With weight two at both legs and one at another point there is no value. -/
theorem eq_zero_of_shift (h : IsThirdMinimum M) {x y : M.Gen} {ξ : DualBasis m k S} {t : ℕ}
    (hx : ξ.start = M.right x) (ht : t ∈ Finset.Icc 1 m) (h3 : t ≠ 3) (h4 : t ≠ 4)
    (ht1 : ξ.elem.totalWeight t ≠ 0) (hlegs : ξ.elem.totalWeight 3 ≠ 0) :
    kappa (DualBasis.retraction m k S) M.op x ξ y = 0 := by
  by_contra hne
  obtain ⟨-, h34, b, -, hdeg, hout⟩ := h.of_ne_zero hx hne
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_legs h.legs
  obtain ⟨-, hm4⟩ := (h.preferred x).1
  obtain ⟨-, c2, cc⟩ := ξ.elem.upward_cost
  obtain ⟨e0, e2, -⟩ := b.upward_cost
  rw [Finset.mem_Icc] at ht
  have hdmem : d ∈ (Finset.Icc 1 m \ S) ∩ Finset.Icc 1 m := by simp [hd]; omega
  have hd0 : ξ.elem.totalWeight d ≠ 0 := by rcases hdu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  by_cases hS : t ∈ S
  · obtain ⟨t', hmem, hst⟩ : ∃ t' ∈ Finset.Icc 1 (m - 2), shiftUp 3 t' = t :=
      ⟨if t < 3 then t else t - 2, by rw [Finset.mem_Icc]; split_ifs <;> omega, by
        unfold shiftUp; split_ifs <;> omega⟩
    have hT := (h.points _ hmem).2 (hst.symm ▸ hS)
    have e := e2 _ (Finset.mem_inter.2 ⟨hT, hmem⟩)
    rw [hout _ hmem, hst] at e
    have := c2 d hdmem
    omega
  · have := cc d hdmem t (by simp [hS]; omega) (fun e => by omega) hd0 ht1
    omega

/-- The value on the element with weight two is the product of those on the two exchanges. -/
theorem kappa_two_eq (h : IsThirdMinimum M) {x y : M.Gen} {ξ a b : DualBasis m k S}
    (hξ : IsLegEntry 2 ξ) (hξs : ξ.start = M.right x) (hξt : ξ.stop = M.right x)
    (ha : IsLegEntry 1 a) (has : a.start = M.right x) (hat : a.stop = M.right y)
    (hb : IsLegEntry 1 b) (hbs : b.start = M.right y) (hbt : b.stop = M.right x) :
    kappa (DualBasis.retraction m k S) M.op x ξ x =
      kappa (DualBasis.retraction m k S) M.op x a y *
        kappa (DualBasis.retraction m k S) M.op y b x := by
  obtain ⟨-, hm4⟩ := (h.preferred x).1
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_legs h.legs
  have h3 := (h.preferred x).2.1
  have h3y := (h.preferred y).2.1
  have hex := ha.exchange (has.symm ▸ h3) (hat.symm ▸ h3y)
  rw [has, hat] at hex
  obtain ⟨η, hηs, hηt, hηg, hηw⟩ := exists_bothLegs hm4 h.legs (M.right x) h3 (by tauto)
  have hηtw : ∀ t, η.elem.totalWeight t = if t = 3 ∨ t = 4 then 2 else 0 := fun t => by
    simp [totalWeight, hηg, hηw t]
  have hdI : d ∈ (Finset.Icc 1 m \ S) ∩ Finset.Icc 1 m := by simp [hd]; omega
  have hηm : η.elem.maslov = -2 := by
    rw [PureElement.maslov, hηg, Finset.sum_eq_single d]
    · rw [hηtw, if_pos (by omega)]
      rfl
    · intro t ht hne
      have : t ≠ u := fun e => (Finset.mem_sdiff.1 (Finset.mem_inter.1 ht).1).2 (e ▸ hu)
      rw [hηtw, if_neg (by omega)]
      rfl
    · exact fun hn => absurd hdI hn
  have hdiff : kappa (DualBasis.retraction m k S) M.op x η x = 0 := by
    by_contra hne
    obtain ⟨-, -, b', -, hdeg, -⟩ := h.of_ne_zero hηs hne
    have := b'.upward_cost.1
    omega
  have hgξ : ξ.elem.gens = {d} := by
    rw [hξ.gens_eq (Or.inr rfl) hm4 hdu hd hu, if_pos rfl]
  have hderiv : PureElement.deriv d ξ.elem = some η.elem := by
    rw [PureElement.deriv, if_pos (by simp [hgξ])]
    refine Eq.trans ?_ (ofData_self η.elem)
    rw [ξ.left_eq, ξ.right_eq, η.left_eq, η.right_eq, hξs, hξt, hηs, hηt, hηg, hgξ,
      Finset.erase_singleton]
    congr 1
    funext t
    have e : ξ.elem.totalWeight t = η.elem.totalWeight t := by
      by_cases t3 : t = 3
      · rw [t3, hξ.left_leg, hηtw, if_pos (Or.inl rfl)]
      by_cases t4 : t = 4
      · rw [t4, hξ.right_leg, hηtw, if_pos (Or.inr rfl)]
      rw [hξ.other t t3 t4, hηtw, if_neg (by omega)]
    simp only [totalWeight, hgξ, hηg, Finset.mem_singleton, Finset.notMem_empty, if_false] at e
    simp only [SlicePure.raise]
    split_ifs at e ⊢ <;> omega
  have hdual : DualBasis.dual η = Finsupp.single ξ 1 := by
    refine Finsupp.ext fun ζ => ?_
    by_cases hζ : ζ = ξ
    · subst hζ
      rw [Finsupp.single_eq_same, DualBasis.dual_apply, differential_basisElem, hgξ,
        Finset.sum_singleton, hderiv]
      exact Finsupp.single_eq_same
    rw [Finsupp.single_eq_of_ne hζ]
    by_contra hne
    apply hζ
    have hdeg := DualBasis.degree_of_mem_dual (Finsupp.mem_support_iff.2 hne)
    rw [DualBasis.dual_apply] at hne
    obtain ⟨j, hj⟩ := exists_deriv_of_coeff hne
    obtain ⟨el, er, etw⟩ := of_deriv_eq_some hj
    simp only [DualBasis.degree] at hdeg
    refine IsLegEntry.eq (Or.inr rfl) hm4 h.legs ⟨by omega, ?_, ?_, fun t a b => ?_⟩ hξ ?_ ?_
    · rw [← etw, hηtw, if_pos (Or.inl rfl)]
    · rw [← etw, hηtw, if_pos (Or.inr rfl)]
    · rw [← etw, hηtw, if_neg (by omega)]
    · exact IdemState.compl_injective (by rw [← ζ.left_eq, ← el, η.left_eq, hηs, hξs])
    · exact IdemState.compl_injective (by rw [← ζ.right_eq, ← er, η.right_eq, hηt, hξt])
  have hga : ∀ {q : DualBasis m k S}, IsLegEntry 1 q → q.elem.gens = ∅ := fun hq => by
    rw [hq.gens_eq (Or.inl rfl) hm4 hdu hd hu, if_neg (by omega)]
  have hcut : DualBasis.cut η (a, b) ≠ 0 := by
    have hmul : PureElement.mul a.elem b.elem = some η.elem := by
      rw [PureElement.mul, if_pos ⟨by rw [a.right_eq, b.left_eq, hat, hbs], by simp [hga ha]⟩]
      refine Eq.trans ?_ (ofData_self η.elem)
      rw [a.left_eq, b.right_eq, η.left_eq, η.right_eq, has, hbt, hηs, hηt, hηg, hga ha, hga hb,
        Finset.empty_union]
      congr 1
      funext t
      have e1 : a.elem.totalWeight t = if t = 3 ∨ t = 4 then 1 else 0 := by
        split_ifs with ht
        · rcases ht with rfl | rfl
          exacts [ha.left_leg, ha.right_leg]
        · exact ha.other t (by omega) (by omega)
      have e2 : b.elem.totalWeight t = if t = 3 ∨ t = 4 then 1 else 0 := by
        split_ifs with ht
        · rcases ht with rfl | rfl
          exacts [hb.left_leg, hb.right_leg]
        · exact hb.other t (by omega) (by omega)
      simp only [totalWeight, hga ha, hga hb, Finset.notMem_empty, if_false, add_zero] at e1 e2
      rw [e1, e2, hηw]
      split_ifs <;> rfl
    rw [DualBasis.cut_apply, mul_def, mulHom_basisElem, hmul]
    exact Finsupp.single_eq_same.trans_ne one_ne_zero
  have hrel := kappa_structure h.bimodule x x η
  rw [hdiff, map_zero, zero_add, hdual, Finsupp.linearCombination_single, one_smul,
    matMul_eq_sum (X := M) _ {(a, b)} (by simpa using hcut) ?_, Finset.sum_singleton,
    Finset.sum_eq_single y ?_ (by simp)] at hrel
  · exact eq_of_sub_eq_zero (by rw [ZModModule.sub_eq_add]; exact hrel)
  · intro z _ hz
    by_contra hne
    exact hz (h.right_injective ((h.of_ne_zero has (left_ne_zero_of_mul hne)).1.symm.trans hat))
  · intro q hq z hne
    obtain ⟨e1, e2, e3⟩ := DualBasis.splits_retraction.ends η q (Finsupp.mem_support_iff.2 hq)
    change q.1.start = η.start at e1
    change q.1.stop = q.2.start at e2
    change q.2.stop = η.stop at e3
    have hq' := hq
    rw [DualBasis.cut_apply] at hq'
    have htw : ∀ t, η.elem.totalWeight t = q.1.elem.totalWeight t + q.2.elem.totalWeight t :=
      totalWeight_mul (mul_of_coeff hq')
    have hq1 := left_ne_zero_of_mul hne
    have hq2 := right_ne_zero_of_mul hne
    obtain ⟨hstop, w1, -⟩ := h.of_ne_zero (e1.trans hηs) hq1
    obtain ⟨-, w2, -⟩ := h.of_ne_zero (e2.symm.trans hstop) hq2
    have o1 : ∀ t, t ≠ 3 → t ≠ 4 → q.1.elem.totalWeight t = 0 := fun t a b => by
      have := htw t; rw [hηtw, if_neg (by omega)] at this; omega
    have o2 : ∀ t, t ≠ 3 → t ≠ 4 → q.2.elem.totalWeight t = 0 := fun t a b => by
      have := htw t; rw [hηtw, if_neg (by omega)] at this; omega
    have m1 := h.maslov_eq (e1.trans hηs) o1 hq1
    have m2 := h.maslov_eq (e2.symm.trans hstop) o2 hq2
    have hpos : ∀ {q : DualBasis m k S}, q.elem.maslov = -1 →
        (∀ t, t ≠ 3 → t ≠ 4 → q.elem.totalWeight t = 0) →
          q.elem.totalWeight 3 = q.elem.totalWeight 4 → q.elem.totalWeight 3 ≠ 0 :=
      fun {q} hm1 ho he h0 => by
        have hsum := q.elem.neg_maslov_eq
        rw [Finset.sum_eq_zero fun t _ => ?_, hm1] at hsum
        · simp at hsum
        · have ht0 : q.elem.totalWeight t = 0 := by
            by_cases t3 : t = 3
            · rw [t3, h0]
            by_cases t4 : t = 4
            · rw [t4, ← he, h0]
            exact ho t t3 t4
          have hg : t ∉ q.elem.gens := fun hg => by simp [totalWeight, hg] at ht0
          simp [ht0, hg]
    have p1 := hpos m1 o1 w1
    have p2 := hpos m2 o2 w2
    have t3 := htw 3
    rw [hηtw, if_pos (Or.inl rfl)] at t3
    have l1 : IsLegEntry 1 q.1 := ⟨m1, by omega, by omega, o1⟩
    have l2 : IsLegEntry 1 q.2 := ⟨m2, by omega, by omega, o2⟩
    have hzy : q.1.stop = M.right y := by
      have hexq := l1.exchange ((e1.trans hηs).symm ▸ h3) (hstop.symm ▸ (h.preferred z).2.1)
      rw [e1.trans hηs] at hexq
      refine Subtype.ext ?_
      rcases hexq with ⟨p, -, e⟩ | ⟨p, -, e⟩ <;> rcases hex with ⟨p', q', e'⟩ | ⟨p', q', e'⟩
      · rw [e, e']
      · exact absurd p q'
      · exact absurd p q'
      · rw [e, e']
    rw [Finset.mem_singleton]
    exact Prod.ext (IsLegEntry.eq (Or.inl rfl) hm4 h.legs l1 ha ((e1.trans hηs).trans has.symm)
      (hzy.trans hat.symm))
      (IsLegEntry.eq (Or.inl rfl) hm4 h.legs l2 hb ((e2.symm.trans hzy).trans hbs.symm)
        ((e3.trans hηt).trans hbt.symm))

/-- The value on the element with weight two is carried back along a move at another point. -/
theorem kappa_move_eq (h : IsThirdMinimum M) {x y : M.Gen} {t : ℕ} (ht : t ∈ Finset.Icc 1 m)
    (h3t : t ≠ 3) (h4t : t ≠ 4) {e : DualElement m k S} (he : IsMove t e)
    (hel : e.left = (M.right x).compl) (her : e.right = (M.right y).compl)
    {ξ ζ : DualBasis m k S} (hξ : IsLegEntry 2 ξ) (hξs : ξ.start = M.right x)
    (hξt : ξ.stop = M.right x) (hζ : IsLegEntry 2 ζ) (hζs : ζ.start = M.right y)
    (hζt : ζ.stop = M.right y) (hfree : t < 3 → t ∉ (M.right x).1)
    (hnext : t + 1 = 3 → 4 ∈ (M.right x).1)
    (hE : kappa (DualBasis.retraction m k S) M.op y ζ y = basisElem (idem (M.left y))) :
    kappa (DualBasis.retraction m k S) M.op x ξ x = basisElem (idem (M.left x)) := by
  obtain ⟨-, hm4⟩ := (h.preferred x).1
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_legs h.legs
  obtain ⟨η, f, hηs, hηt, hfs, hft, hfe, hηw, hηg⟩ := exists_shiftEntry hm4 h.legs
    (h.preferred x).2.1 (h.preferred y).2.1 (h.preferred x).2.2 ht h3t h4t hel her he
  specialize hηg d hd (by omega)
  have hfw : ∀ v, f.elem.totalWeight v = if v = t then 1 else 0 := fun v => by
    rw [hfe, he.totalWeight]
  -- the word of the move
  obtain ⟨w₀, hw₀, hc₀⟩ := f.realisable
  have hword : ∀ w, IsWord f.start w f.stop → coeff (wordMap w) f.elem ≠ 0 →
      ∃ a, w = [a] ∧ IsMove t a ∧ a.left = f.start ∧ a.right = f.stop := fun w hw hc => by
    obtain ⟨a, rfl, ha⟩ := eq_singleton_of_weight (fun a ha => by
        obtain ⟨v, hv⟩ :=
          exists_partner_of_wordMap_ne_zero (fun e => hc (by simp [e, coeff_eq])) a ha
        exact (PureElement.data_of_partner hv).1)
      fun v => (data_of_coeff_wordMap hc v).trans (hfw v)
    exact ⟨a, rfl, ha, hw.1.1, hw.1.2⟩
  obtain ⟨a, rfl, ha, hal, har⟩ := hword w₀ hw₀ hc₀
  have hf : kappa (DualBasis.retraction m k S) M.op x f y = M.op x [a] y :=
    kappa_eq_op fun w hw hc => by
      obtain ⟨b, rfl, hb, hbl, hbr⟩ := hword w hw hc
      rw [PureElement.ext (hbl.trans hal.symm) (hbr.trans har.symm)
        (funext fun v => (hb.1 v).trans (ha.1 v).symm) (hb.2.trans ha.2.symm)]
  have hf0 := h.move x y t a ha h3t h4t (hal.trans hfs) (har.trans hft) hfree hnext
  -- no other term of the structure equation
  have hvanish : ∀ q : DualBasis m k S, q.start = M.right x →
      (∀ v, q.elem.totalWeight v = η.elem.totalWeight v) →
        kappa (DualBasis.retraction m k S) M.op x q y = 0 := fun q hq hw =>
    h.eq_zero_of_shift hq ht h3t h4t (by rw [hw, hηw, if_neg (by omega), if_pos rfl]; omega)
      (by rw [hw, hηw, if_pos (Or.inl rfl)]; omega)
  have hdiff := hvanish η hηs fun _ => rfl
  have hdual : Finsupp.linearCombination (ZMod 2)
      (fun q => kappa (DualBasis.retraction m k S) M.op x q y) (DualBasis.dual η) = 0 := by
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hne := Finsupp.mem_support_iff.1 hq
    rw [DualBasis.dual_apply] at hne
    obtain ⟨j, hj⟩ := exists_deriv_of_coeff hne
    obtain ⟨el, -, etw⟩ := of_deriv_eq_some hj
    beta_reduce
    rw [hvanish q (IdemState.compl_injective (by rw [← q.left_eq, ← el, η.left_eq, hηs]))
      fun v => (etw v).symm, smul_zero]
  have hgf : f.elem.gens = ∅ := hfe ▸ he.2
  have hgξ : ξ.elem.gens = {d} := by
    rw [hξ.gens_eq (Or.inr rfl) hm4 hdu hd hu, if_pos rfl]
  have hgζ : ζ.elem.gens = {d} := by
    rw [hζ.gens_eq (Or.inr rfl) hm4 hdu hd hu, if_pos rfl]
  have hcut : ∀ q : DualBasis m k S × DualBasis m k S, q.1.start = η.start →
      q.1.stop = q.2.start → q.2.stop = η.stop → Disjoint q.1.elem.gens q.2.elem.gens →
      q.1.elem.gens ∪ q.2.elem.gens = η.elem.gens →
      (∀ v, q.1.elem.totalWeight v + q.2.elem.totalWeight v = η.elem.totalWeight v) →
        DualBasis.cut η q ≠ 0 := fun q e1 e2 e3 e4 e5 e6 => by
    have hmul : PureElement.mul q.1.elem q.2.elem = some η.elem := by
      rw [PureElement.mul, if_pos ⟨by rw [q.1.right_eq, q.2.left_eq, e2], e4⟩]
      refine Eq.trans ?_ (ofData_self η.elem)
      rw [q.1.left_eq, q.2.right_eq, η.left_eq, η.right_eq, e1, e3, e5]
      congr 1
      funext v
      have e := e6 v
      simp only [totalWeight, ← e5, Finset.mem_union] at e
      have : v ∈ q.1.elem.gens → v ∉ q.2.elem.gens := fun p => Finset.disjoint_left.1 e4 p
      split_ifs at e <;> first | omega | simp_all
    rw [DualBasis.cut_apply, mul_def, mulHom_basisElem, hmul]
    exact Finsupp.single_eq_same.trans_ne one_ne_zero
  have hsum : ∀ q : DualBasis m k S, IsLegEntry 2 q → ∀ v,
      q.elem.totalWeight v + f.elem.totalWeight v = η.elem.totalWeight v := fun q hq v => by
    rw [hηw, hfw]
    by_cases v3 : v = 3
    · subst v3; rw [hq.left_leg]; simp [h3t.symm]
    by_cases v4 : v = 4
    · subst v4; rw [hq.right_leg]; simp [h4t.symm]
    rw [hq.other v v3 v4, if_neg (show ¬(v = 3 ∨ v = 4) by omega)]
    omega
  have hc1 : DualBasis.cut η (ξ, f) ≠ 0 :=
    hcut (ξ, f) (hξs.trans hηs.symm) (hξt.trans hfs.symm) (hft.trans hηt.symm)
      (by simp [hgf]) (by simp [hgf, hgξ, hηg]) (hsum ξ hξ)
  have hc2 : DualBasis.cut η (f, ζ) ≠ 0 :=
    hcut (f, ζ) (hfs.trans hηs.symm) (hft.trans hζs.symm) (hζt.trans hηt.symm)
      (by simp [hgf]) (by simp [hgf, hgζ, hηg])
      (fun v => (add_comm _ _).trans (hsum ζ hζ v))
  have hpair : (ξ, f) ≠ (f, ζ) := fun e => by
    have h1 := hfw 3
    rw [← show ξ = f from congrArg Prod.fst e, hξ.left_leg, if_neg h3t.symm] at h1
    omega
  have hrel := kappa_structure h.bimodule x y η
  rw [hdiff, map_zero, zero_add, hdual, zero_add,
    matMul_eq_sum (X := M) _ {(ξ, f), (f, ζ)} (by simpa using ⟨hc1, hc2⟩) ?_,
    Finset.sum_pair hpair, Finset.sum_eq_single x ?_ (by simp),
    Finset.sum_eq_single y ?_ (by simp)] at hrel
  · rw [hE, hf, show M.op x [a] y * basisElem (idem (M.left y)) = M.op x [a] y from
      (h.bimodule.idem_mul_op x [a] y).2] at hrel
    rcases h.eq_zero_or_idem (y := x) (x := x) (ξ := ξ) hξ.other with e | e
    · rw [e, zero_mul, zero_add] at hrel
      exact absurd hrel hf0
    · exact e
  · intro z _ hz
    by_contra hne
    exact hz (h.right_injective ((h.of_ne_zero hfs (left_ne_zero_of_mul hne)).1.symm.trans hft))
  · intro z _ hz
    by_contra hne
    exact hz (h.right_injective ((h.of_ne_zero hξs (left_ne_zero_of_mul hne)).1.symm.trans hξt))
  · intro q hq z hne
    obtain ⟨e1, e2, e3⟩ := DualBasis.splits_retraction.ends η q (Finsupp.mem_support_iff.2 hq)
    change q.1.start = η.start at e1
    change q.1.stop = q.2.start at e2
    change q.2.stop = η.stop at e3
    rw [DualBasis.cut_apply] at hq
    have htw : ∀ v, η.elem.totalWeight v = q.1.elem.totalWeight v + q.2.elem.totalWeight v :=
      totalWeight_mul (mul_of_coeff hq)
    have hq1 := left_ne_zero_of_mul hne
    have hq2 := right_ne_zero_of_mul hne
    obtain ⟨hstop, w1, -⟩ := h.of_ne_zero (e1.trans hηs) hq1
    obtain ⟨-, w2, -⟩ := h.of_ne_zero (e2.symm.trans hstop) hq2
    have t3 := htw 3
    have t4 := htw 4
    have tt := htw t
    rw [hηw, if_pos (Or.inl rfl)] at t3
    rw [hηw, if_pos (Or.inr rfl)] at t4
    rw [hηw, if_neg (by omega), if_pos rfl] at tt
    have o : ∀ v, v ≠ 3 → v ≠ 4 → v ≠ t →
        q.1.elem.totalWeight v = 0 ∧ q.2.elem.totalWeight v = 0 := fun v a b c => by
      have := htw v; rw [hηw, if_neg (by omega), if_neg c] at this; omega
    have hmove : ∀ {q : DualBasis m k S}, q.start = f.start → q.stop = f.stop →
        (∀ v, q.elem.totalWeight v = if v = t then 1 else 0) → q = f := fun {q} s1 s2 hw => by
      have hg : q.elem.gens = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
        have := hw v
        simp only [totalWeight, if_pos hv] at this
        split_ifs at this
        omega
      refine DualBasis.ext (PureElement.ext ?_ ?_ (funext fun v => ?_) (hg.trans hgf.symm))
      · rw [q.left_eq, f.left_eq, s1]
      · rw [q.right_eq, f.right_eq, s2]
      · have := (hw v).trans (hfw v).symm
        simpa [totalWeight, hg, hgf] using this
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hq1t : q.1.elem.totalWeight t = 0
    · have l2 : q.2.elem.totalWeight 3 = 0 := by
        by_contra h0
        exact hq2 (h.eq_zero_of_shift (e2.symm.trans hstop) ht h3t h4t (by omega) h0)
      have o1 : ∀ v, v ≠ 3 → v ≠ 4 → q.1.elem.totalWeight v = 0 := fun v a b => by
        by_cases c : v = t
        exacts [c ▸ hq1t, (o v a b c).1]
      have l1 : IsLegEntry 2 q.1 := ⟨h.maslov_eq (e1.trans hηs) o1 hq1, by omega, by omega, o1⟩
      have hst := stop_eq_of_even (ξ := q.1) (by rw [l1.left_leg]; exact even_two)
        (by rw [l1.right_leg]; exact even_two) o1
      refine Or.inl (Prod.ext (IsLegEntry.eq (Or.inr rfl) hm4 h.legs l1 hξ
        ((e1.trans hηs).trans hξs.symm) ((hst.trans (e1.trans hηs)).trans hξt.symm))
        (hmove ((e2.symm.trans (hst.trans (e1.trans hηs))).trans hfs.symm)
          ((e3.trans hηt).trans hft.symm) fun v => ?_))
      split_ifs with c
      · subst c; omega
      by_cases a : v = 3
      · subst a; omega
      by_cases b : v = 4
      · subst b; omega
      exact (o v a b c).2
    · have l1 : q.1.elem.totalWeight 3 = 0 := by
        by_contra h0
        exact hq1 (h.eq_zero_of_shift (e1.trans hηs) ht h3t h4t hq1t h0)
      have o2 : ∀ v, v ≠ 3 → v ≠ 4 → q.2.elem.totalWeight v = 0 := fun v a b => by
        by_cases c : v = t
        · subst c; omega
        exact (o v a b c).2
      have hs2 := e2.symm.trans hstop
      have l2 : IsLegEntry 2 q.2 := ⟨h.maslov_eq hs2 o2 hq2, by omega, by omega, o2⟩
      have hst := stop_eq_of_even (ξ := q.2) (by rw [l2.left_leg]; exact even_two)
        (by rw [l2.right_leg]; exact even_two) o2
      refine Or.inr (Prod.ext (hmove ((e1.trans hηs).trans hfs.symm)
        ((e2.trans (hst.symm.trans (e3.trans hηt))).trans hft.symm) fun v => ?_)
        (IsLegEntry.eq (Or.inr rfl) hm4 h.legs l2 hζ
          ((hst.symm.trans (e3.trans hηt)).trans hζs.symm) ((e3.trans hηt).trans hζt.symm)))
      split_ifs with c
      · subst c; omega
      by_cases a : v = 3
      · subst a; omega
      by_cases b : v = 4
      · subst b; omega
      exact (o v a b c).1

/-- A letter list of an element with the weights of an exchange. -/
theorem exchange_word {ξ : DualBasis m k S} (hξ : IsLegEntry 1 ξ)
    {w : List (PureElement m k S)} (hw : IsWord ξ.start w ξ.stop)
    (hc : coeff (wordMap w) ξ.elem ≠ 0) :
    ∃ a b, w = [a, b] ∧ a.left = ξ.start ∧ a.right = b.left ∧ b.right = ξ.stop ∧
      (IsMove 3 a ∧ IsMove 4 b ∨ IsMove 4 a ∧ IsMove 3 b) := by
  obtain ⟨a, b, rfl, h⟩ := eq_pair_of_weight (w := w) (fun a ha => by
      obtain ⟨v, hv⟩ :=
        exists_partner_of_wordMap_ne_zero (fun e => hc (by simp [e, coeff_eq])) a ha
      exact (PureElement.data_of_partner hv).1)
    fun v => by
      rw [data_of_coeff_wordMap hc]
      split_ifs with hv
      · rcases hv with rfl | rfl
        exacts [hξ.left_leg, hξ.right_leg]
      · exact hξ.other v (by omega) (by omega)
  exact ⟨a, b, rfl, hw.1.1, hw.1.2.1.symm, hw.1.2.2, h⟩

/-- The value on an exchange from the right of the cup is the idempotent. -/
theorem kappa_back (h : IsThirdMinimum M) {x y : M.Gen} {b : DualBasis m k S}
    (hb : IsLegEntry 1 b) (hbs : b.start = M.right y) (hbt : b.stop = M.right x)
    (h4 : 4 ∈ (M.right y).1) (h2 : 2 ∉ (M.right y).1) :
    kappa (DualBasis.retraction m k S) M.op y b x = basisElem (idem (M.left y)) := by
  have h3 := (h.preferred y).2.1
  have hshape : ∀ {w}, IsWord b.start w b.stop → coeff (wordMap w) b.elem ≠ 0 →
      ∃ e₁ e₂, w = [e₁, e₂] ∧ IsMove 4 e₁ ∧ IsMove 3 e₂ ∧ e₁.left = M.right y ∧
        e₁.right.1 = insert 3 ((M.right y).1.erase 4) ∧ e₁.right = e₂.left ∧
          e₂.right = M.right x := fun {w} hw hc => by
    obtain ⟨e₁, e₂, rfl, hl, hm, hr, hmv⟩ := exchange_word hb hw hc
    rw [hbs] at hl
    rw [hbt] at hr
    rcases hmv with ⟨m1, m2⟩ | ⟨m1, m2⟩
    · have := move_cases m1 (by omega)
      simp [hl, h2, h3] at this
    · refine ⟨e₁, e₂, rfl, m1, m2, hl, ?_, hm, hr⟩
      rcases move_cases m1 (by omega) with ⟨p, -, -⟩ | ⟨-, -, e⟩
      · exact absurd (hl ▸ p) h3
      · rw [e, hl]
  obtain ⟨w₀, hw₀, hc₀⟩ := b.realisable
  obtain ⟨e₁, e₂, rfl, m1, m2, l1, r1, hmid, r2⟩ := hshape hw₀ hc₀
  rw [kappa_eq_op (w₀ := [e₁, e₂]) fun w hw hc => by
    obtain ⟨f₁, f₂, rfl, n1, n2, k1, s1, hmid', s2⟩ := hshape hw hc
    have e : f₁.right = e₁.right := Subtype.ext (s1.trans r1.symm)
    rw [PureElement.ext (k1.trans l1.symm) e (funext fun v => (n1.1 v).trans (m1.1 v).symm)
        (n1.2.trans m1.2.symm),
      PureElement.ext (hmid'.symm.trans (e.trans hmid)) (s2.trans r2.symm)
        (funext fun v => (n2.1 v).trans (m2.1 v).symm) (n2.2.trans m2.2.symm)]]
  refine op_eq_idem_of_flat h.bimodule h.flat (fun t a b => ?_) (h.swap y x h4 h2 ?_ e₁ e₂ m1 m2
    l1 r1 hmid r2)
  · simp [inputWeight, m1.totalWeight, m2.totalWeight, a, b]
  · have hx3 : 3 ∉ b.stop.1 := hbt.symm ▸ (h.preferred x).2.1
    rcases hb.exchange (hbs.symm ▸ h3) hx3 with ⟨p, -, -⟩ | ⟨-, -, e⟩
    · exact absurd (hbs ▸ p) h2
    · rw [hbs, hbt] at e
      exact e

/-- The value on an exchange from the left of the cup, if nothing further left is occupied, is
the idempotent. -/
theorem kappa_base (h : IsThirdMinimum M) {x y : M.Gen} {a : DualBasis m k S}
    (ha : IsLegEntry 1 a) (has : a.start = M.right x) (hat : a.stop = M.right y)
    (h2 : 2 ∈ (M.right x).1) (h4 : 4 ∉ (M.right x).1) (hlow : ∀ t, t < 2 → t ∉ (M.right x).1) :
    kappa (DualBasis.retraction m k S) M.op x a y = basisElem (idem (M.left x)) := by
  have h3 := (h.preferred x).2.1
  have hshape : ∀ {w}, IsWord a.start w a.stop → coeff (wordMap w) a.elem ≠ 0 →
      ∃ e₁ e₂, w = [e₁, e₂] ∧ IsMove 3 e₁ ∧ IsMove 4 e₂ ∧ e₁.left = M.right x ∧
        e₁.right.1 = insert 3 ((M.right x).1.erase 2) ∧ e₁.right = e₂.left ∧
          e₂.right = M.right y := fun {w} hw hc => by
    obtain ⟨e₁, e₂, rfl, hl, hm, hr, hmv⟩ := exchange_word ha hw hc
    rw [has] at hl
    rw [hat] at hr
    rcases hmv with ⟨m1, m2⟩ | ⟨m1, m2⟩
    · refine ⟨e₁, e₂, rfl, m1, m2, hl, ?_, hm, hr⟩
      rcases move_cases m1 (by omega) with ⟨-, -, e⟩ | ⟨p, -, -⟩
      · rw [e, hl]
      · exact absurd (hl ▸ p) h3
    · have := move_cases m1 (by omega)
      simp [hl, h3, h4] at this
  obtain ⟨w₀, hw₀, hc₀⟩ := a.realisable
  obtain ⟨e₁, e₂, rfl, m1, m2, l1, r1, hmid, r2⟩ := hshape hw₀ hc₀
  rw [kappa_eq_op (w₀ := [e₁, e₂]) fun w hw hc => by
    obtain ⟨f₁, f₂, rfl, n1, n2, k1, s1, hmid', s2⟩ := hshape hw hc
    have e : f₁.right = e₁.right := Subtype.ext (s1.trans r1.symm)
    rw [PureElement.ext (k1.trans l1.symm) e (funext fun v => (n1.1 v).trans (m1.1 v).symm)
        (n1.2.trans m1.2.symm),
      PureElement.ext (hmid'.symm.trans (e.trans hmid)) (s2.trans r2.symm)
        (funext fun v => (n2.1 v).trans (m2.1 v).symm) (n2.2.trans m2.2.symm)]]
  refine op_eq_idem_of_flat h.bimodule h.flat (fun t p q => ?_) (h.reverse x y h2 h3 h4
    (fun t ht => hlow t (by omega)) ?_ e₁ e₂ m1 m2 l1 r1 hmid r2)
  · simp [inputWeight, m1.totalWeight, m2.totalWeight, p, q]
  · have hy3 : 3 ∉ a.stop.1 := hat.symm ▸ (h.preferred y).2.1
    rcases ha.exchange (has.symm ▸ h3) hy3 with ⟨-, -, e⟩ | ⟨p, -, -⟩
    · rw [has, hat] at e
      exact e
    · exact absurd (has ▸ p) h4

/-- Idempotent values on the two exchanges have the idempotent as product. -/
theorem idem_mul_idem_eq (h : IsThirdMinimum M) {x y : M.Gen} {a : DualBasis m k S}
    (he : kappa (DualBasis.retraction m k S) M.op x a y = basisElem (idem (M.left x))) :
    M.left x = M.left y ∧
      (basisElem (idem (M.left x)) * basisElem (idem (M.left y)) :
        SliceAlgebra (m - 2) (k - 1) S₂) = basisElem (idem (M.left x)) := by
  obtain ⟨w, -, -, hop, -, -⟩ := of_coeff_kappa h.bimodule (b := idem (M.left x))
    (by rw [he]; exact Finsupp.single_eq_same.trans_ne one_ne_zero)
  have e := (h.bimodule.outgoing x w y _ hop).2
  refine ⟨e, ?_⟩
  rw [← show M.left x = M.left y from e]
  exact leftIdem_mul_self (X := M) x

/-- The element with weight two has the idempotent as value. -/
theorem kappa_two (h : IsThirdMinimum M) (h6 : 6 ≤ m) (hk : 2 * k = m) :
    ∀ (x : M.Gen) (ξ : DualBasis m k S), IsLegEntry 2 ξ → ξ.start = M.right x →
      ξ.stop = M.right x →
        kappa (DualBasis.retraction m k S) M.op x ξ x = basisElem (idem (M.left x)) := by
  suffices key : ∀ (n : ℕ) (x : M.Gen), k * m ≤ n + ∑ a ∈ (M.right x).1, a →
      ∀ ξ : DualBasis m k S, IsLegEntry 2 ξ → ξ.start = M.right x → ξ.stop = M.right x →
        kappa (DualBasis.retraction m k S) M.op x ξ x = basisElem (idem (M.left x)) from
    fun x => key (k * m) x (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn ξ hξ hξs hξt
  obtain ⟨-, h3, h24⟩ := h.preferred x
  change 2 ∈ (M.right x).1 ∨ 4 ∈ (M.right x).1 at h24
  -- a state to the right of `x`
  have hright : ∀ {a b : ℕ}, b ∈ (M.right x).1 → a ∉ (M.right x).1 → b < a → a ≤ m →
      (2 ∈ insert a ((M.right x).1.erase b) ∨ 4 ∈ insert a ((M.right x).1.erase b)) → a ≠ 3 →
      ∃ (x' : M.Gen) (n' : ℕ), (M.right x').1 = insert a ((M.right x).1.erase b) ∧ n' < n ∧
        k * m ≤ n' + ∑ v ∈ (M.right x').1, v := fun {a b} hb ha hba ham h' ha3 => by
    obtain ⟨x', hx'⟩ := h.exists_gen ⟨insert a ((M.right x).1.erase b),
      Finset.mem_powersetCard.2 ⟨fun t ht => Finset.mem_range.2 (by
        rcases Finset.mem_insert.1 ht with rfl | ht
        · omega
        · exact Nat.lt_succ_of_le ((M.right x).le t (Finset.mem_of_mem_erase ht))),
      by rw [Finset.card_insert_of_notMem (fun e => ha (Finset.mem_of_mem_erase e)),
        Finset.card_erase_add_one hb, (M.right x).card]⟩⟩
      ⟨⟨by omega, by omega⟩, by simp [h3, ha3.symm], h'⟩
    have hval := congrArg Subtype.val hx'
    have hle : ∑ v ∈ (M.right x').1, v ≤ k * m := by
      refine (Finset.sum_le_card_nsmul _ _ m fun v hv => (M.right x').le v hv).trans ?_
      rw [(M.right x').card, smul_eq_mul]
    have hsum : ∑ v ∈ (M.right x').1, v + b = ∑ v ∈ (M.right x).1, v + a := by
      rw [hval, Finset.sum_insert (fun e => ha (Finset.mem_of_mem_erase e)),
        ← Finset.add_sum_erase _ _ hb]
      omega
    exact ⟨x', k * m - ∑ v ∈ (M.right x').1, v, hval, by omega, by omega⟩
  -- a move to the right at another point
  have hstep : ∀ {b : ℕ}, b ∈ (M.right x).1 → b + 1 ∉ (M.right x).1 → b + 1 ≤ m →
      (b + 1 ≠ 3 ∧ b + 1 ≠ 4) → (b + 1 + 1 = 3 → 4 ∈ (M.right x).1) →
      (2 ∈ insert (b + 1) ((M.right x).1.erase b) ∨ 4 ∈ insert (b + 1) ((M.right x).1.erase b)) →
        kappa (DualBasis.retraction m k S) M.op x ξ x = basisElem (idem (M.left x)) :=
    fun {b} hb hb1 hbm hne hnext h' => by
    obtain ⟨x', n', hval, hlt, hle⟩ := hright hb hb1 (by omega) hbm h' hne.1
    obtain ⟨ζ, hζs, hζt, hζ⟩ := exists_twoEntry (by omega) h.legs (M.right x')
      (h.preferred x').2.1 (h.preferred x').2.2
    have hble := (M.right x).le b hb
    obtain ⟨e, el, er, he⟩ := exists_move (S := Finset.Icc 1 m \ S) (x := (M.right x).compl)
      (y := (M.right x').compl) (a := b) (b := b + 1) (t := b + 1)
      (by simp [mem_compl, hb1, hbm]) (by simp [mem_compl, hb])
      (Finset.ext fun v => by
        simp only [Finset.mem_insert, Finset.mem_erase, mem_compl, hval]
        by_cases v1 : v = b + 1
        · subst v1; simp
        by_cases v2 : v = b
        · subst v2; simp [hble]
        simp [v1, v2])
      (Or.inr ⟨rfl, rfl⟩) (Finset.mem_Icc.2 ⟨by omega, hbm⟩)
    exact h.kappa_move_eq (Finset.mem_Icc.2 ⟨by omega, hbm⟩) hne.1 hne.2 he el er hξ hξs hξt hζ
      hζs hζt (fun _ => hb1) hnext (ih n' hlt x' hle ζ hζ hζs hζt)
  by_cases h2 : 2 ∈ (M.right x).1
  · by_cases h4 : 4 ∈ (M.right x).1
    · -- both neighbours
      obtain ⟨b, hb4, hb, hbm, hb1⟩ : ∃ b, 4 ≤ b ∧ b ∈ (M.right x).1 ∧ b + 1 ≤ m ∧
          b + 1 ∉ (M.right x).1 := by
        by_contra hno
        push Not at hno
        have hall : ∀ b, 4 ≤ b → b ≤ m → b ∈ (M.right x).1 := fun b hb hbm => by
          induction b, hb using Nat.le_induction with
          | base => exact h4
          | succ b hb ihb => exact hno b hb (ihb (by omega)) hbm
        have hsub : insert 2 (Finset.Icc 4 m) ⊆ (M.right x).1 :=
          Finset.insert_subset h2 fun b hb => hall b (Finset.mem_Icc.1 hb).1 (Finset.mem_Icc.1 hb).2
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp), Nat.card_Icc, (M.right x).card] at this
        omega
      exact hstep hb hb1 hbm ⟨by omega, by omega⟩ (fun e => by omega) (Or.inl (by simp [h2]; omega))
    · -- the partner is further right
      obtain ⟨y, n', hval, hlt, hle⟩ :=
        hright (a := 4) h2 h4 (by omega) (by omega) (Or.inr (by simp)) (by omega)
      obtain ⟨ζ, hζs, hζt, hζ⟩ := exists_twoEntry (by omega) h.legs (M.right y)
        (h.preferred y).2.1 (h.preferred y).2.2
      obtain ⟨a, has, hat, ha⟩ := exists_oneEntry (by omega) h.legs (M.right x) (M.right y) h3
        (Or.inl ⟨h2, h4, hval⟩)
      obtain ⟨b, hbs, hbt, hb⟩ := exists_oneEntry (by omega) h.legs (M.right y) (M.right x)
        (h.preferred y).2.1 (Or.inr ⟨by simp [hval], by simp [hval], by
          rw [hval]; ext v; by_cases v2 : v = 2 <;> by_cases v4 : v = 4 <;> simp_all⟩)
      have hE := ih n' hlt y hle ζ hζ hζs hζt
      rw [h.kappa_two_eq hζ hζs hζt hb hbs hbt ha has hat] at hE
      have hb' := h.kappa_back hb hbs hbt (by simp [hval]) (by simp [hval])
      rcases h.eq_zero_or_idem (x := x) (y := y) ha.other with e | e
      · rw [e, mul_zero] at hE
        exact absurd hE.symm (Finsupp.single_ne_zero.2 one_ne_zero)
      · obtain ⟨-, e'⟩ := h.idem_mul_idem_eq e
        rw [h.kappa_two_eq hξ hξs hξt ha has hat hb hbs hbt, e, hb', e']
  · have h4 : 4 ∈ (M.right x).1 := h24.resolve_left h2
    by_cases h1 : 1 ∈ (M.right x).1
    · exact hstep h1 h2 (by omega) ⟨by omega, by omega⟩ (fun _ => h4) (Or.inl (by simp))
    by_cases h0 : 0 ∈ (M.right x).1
    · exact hstep h0 h1 (by omega) ⟨by omega, by omega⟩ (fun _ => h4) (Or.inr (by simp [h4]))
    -- nothing further left
    obtain ⟨y, hy⟩ := h.exists_gen ⟨insert 2 ((M.right x).1.erase 4),
      Finset.mem_powersetCard.2 ⟨fun t ht => Finset.mem_range.2 (by
        rcases Finset.mem_insert.1 ht with rfl | ht
        · omega
        · exact Nat.lt_succ_of_le ((M.right x).le t (Finset.mem_of_mem_erase ht))),
      by rw [Finset.card_insert_of_notMem (fun e => h2 (Finset.mem_of_mem_erase e)),
        Finset.card_erase_add_one h4, (M.right x).card]⟩⟩
      ⟨⟨by omega, by omega⟩, by simp [h3], Or.inl (by simp)⟩
    have hval := congrArg Subtype.val hy
    obtain ⟨b, hbs, hbt, hb⟩ := exists_oneEntry (by omega) h.legs (M.right x) (M.right y) h3
      (Or.inr ⟨h4, h2, hval⟩)
    obtain ⟨a, has, hat, ha⟩ := exists_oneEntry (by omega) h.legs (M.right y) (M.right x)
      (h.preferred y).2.1 (Or.inl ⟨by simp [hval], by simp [hval], by
        rw [hval]; ext v; by_cases v2 : v = 2 <;> by_cases v4 : v = 4 <;> simp_all⟩)
    have e1 := h.kappa_back hb hbs hbt h4 h2
    have e2 := h.kappa_base ha has hat (by simp [hval]) (by simp [hval]) fun t ht => by
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp [hval, h0, h1]
    obtain ⟨-, e'⟩ := h.idem_mul_idem_eq e1
    rw [h.kappa_two_eq hξ hξs hξt hb hbs hbt ha has hat, e1, e2, e']

/-- A value on an element at the legs between preferred states is the idempotent. -/
theorem kappa_legEntry (h : IsThirdMinimum M) (h6 : 6 ≤ m) (hk : 2 * k = m) {n : ℕ}
    (hn : n = 1 ∨ n = 2) {x y : M.Gen} {ξ : DualBasis m k S} (hξ : IsLegEntry n ξ)
    (hξs : ξ.start = M.right x) (hξt : ξ.stop = M.right y) :
    kappa (DualBasis.retraction m k S) M.op x ξ y = basisElem (idem (M.left x)) := by
  rcases hn with rfl | rfl
  · have h3 := (h.preferred x).2.1
    have hex := hξ.exchange (hξs.symm ▸ h3) (hξt.symm ▸ (h.preferred y).2.1)
    rw [hξs, hξt] at hex
    obtain ⟨ζ, hζs, hζt, hζ⟩ := exists_twoEntry (by omega) h.legs (M.right x) h3
      (h.preferred x).2.2
    obtain ⟨b, hbs, hbt, hb⟩ := exists_oneEntry (by omega) h.legs (M.right y) (M.right x)
      (h.preferred y).2.1 (by
        rcases hex with ⟨p, q, e⟩ | ⟨p, q, e⟩
        · exact Or.inr ⟨by simp [e], by simp [e], by
            rw [e]; ext v; by_cases v2 : v = 2 <;> by_cases v4 : v = 4 <;> simp_all⟩
        · exact Or.inl ⟨by simp [e], by simp [e], by
            rw [e]; ext v; by_cases v2 : v = 2 <;> by_cases v4 : v = 4 <;> simp_all⟩)
    rcases h.eq_zero_or_idem (x := x) (y := y) hξ.other with e | e
    · have hE := h.kappa_two h6 hk x ζ hζ hζs hζt
      rw [h.kappa_two_eq hζ hζs hζt hξ hξs hξt hb hbs hbt, e, zero_mul] at hE
      exact absurd hE.symm (Finsupp.single_ne_zero.2 one_ne_zero)
    · exact e
  · have hst := stop_eq_of_even (ξ := ξ) (by rw [hξ.left_leg]; exact even_two)
      (by rw [hξ.right_leg]; exact even_two) hξ.other
    obtain rfl : y = x := h.right_injective (hξt.symm.trans (hst.trans hξs))
    exact h.kappa_two h6 hk y ξ hξ hξs hξt

end IsThirdMinimum

/-- A minimum at `3` has what is used of it. -/
theorem isThirdMinimum (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m) (h34 : 3 ∈ S ↔ 4 ∉ S) :
    IsThirdMinimum (reducedMinimumOver m k (minimumPoints 3 S) 3 S) := by
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  obtain ⟨h1, h2, h3⟩ := minimum_laws hcross 3 (by omega) hm S hS h34
  have h4 := minimum_reverseSwap hcross 3 (by omega) hm S hS h34
  have h5 := minimum_hasMoves hcross 3 (by omega) hm S hS h34
  obtain ⟨f, hf⟩ := MinimumStack.exists_eq_minimumOf m k (minimumPoints 3 S) 3 S
  rw [hf] at h1 h2 h3 h4 h5 ⊢
  exact
    { bimodule := h1
      flat := h2
      swap := h3
      reverse := h4
      maslov := fun _ => rfl
      preferred := fun x => x.2
      exists_gen := fun z hz => ⟨⟨z, hz⟩, rfl⟩
      right_injective := fun _ _ e => Subtype.ext e
      legs := h34
      points := fun _ _ => mem_minimumPoints
      move := h5 }

end BorderedKnot.MinimaFirst
