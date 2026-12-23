/-
The values of two minima on the elements at the first two points.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.FirstEntries
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Legs
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.States

/-!
# Two minima on the elements at the first two points

A value of two minima on an element at the first two points is zero or the idempotent.  On the
two elements that exchange the intervals `0` and `2` it is the idempotent, by their one word.
The structure equation makes the value on the element with weight two the product of those on
the two exchanges, and the same at the two ends of an exchange at the next two points or of a
move further right.  So all these values are idempotents, in either order of the minima.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MinimaFirst.IsMinimaPair`: what is used of a product of two minima.

## Main results

* `BorderedKnot.MinimaFirst.IsMinimaPair.kappa_firstEntry`: the values.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra DAOperations Duality PureElement

attribute [local instance] Classical.propDecidable

variable {m k k₂ : ℕ} {S T : Finset ℕ} {X : DAOperations (m - 2 - 2) k₂ T m k S}

/-- Letters whose weights are those of one move at each of two points. -/
theorem exists_moves_of_weight {w : List (PureElement m k S)} (hl : ∀ a ∈ w, a.IsLetter) {u v : ℕ}
    (huv : u ≠ v) (hw : ∀ t, inputWeight w t = if t = u ∨ t = v then 1 else 0) :
    ∃ a b, w = [a, b] ∧ (IsMove u a ∧ IsMove v b ∨ IsMove v a ∧ IsMove u b) := by
  rcases w with _ | ⟨a, r⟩
  · have := hw u
    simp [inputWeight] at this
  obtain ⟨i, hi, h0⟩ := hl a List.mem_cons_self
  have hadd : ∀ t, inputWeight (a :: r) t = a.totalWeight t + inputWeight r t := fun t => by
    simp [inputWeight]
  have hi' : i = u ∨ i = v := by
    by_contra hne
    have := hw i
    rw [hadd, if_neg hne] at this
    omega
  have hwi := hw i
  rw [hadd, if_pos hi'] at hwi
  have hmove : IsMove i a := by
    obtain ⟨a', ha', ha⟩ := eq_singleton_of_weight (w := [a]) (t := i)
      (fun c hc => hl c (by simp_all)) fun t => by
        simp only [inputWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        split_ifs with ht
        · subst ht; omega
        · exact h0 t ht
    obtain rfl : a = a' := by simpa using ha'
    exact ha
  rcases hi' with rfl | rfl
  · obtain ⟨b, rfl, hb⟩ := eq_singleton_of_weight (w := r) (t := v)
      (fun c hc => hl c (List.mem_cons_of_mem _ hc)) fun t => by
        have := hw t
        rw [hadd, hmove.totalWeight] at this
        split_ifs at this ⊢ <;> omega
    exact ⟨a, b, rfl, Or.inl ⟨hmove, hb⟩⟩
  · obtain ⟨b, rfl, hb⟩ := eq_singleton_of_weight (w := r) (t := u)
      (fun c hc => hl c (List.mem_cons_of_mem _ hc)) fun t => by
        have := hw t
        rw [hadd, hmove.totalWeight] at this
        split_ifs at this ⊢ <;> omega
    exact ⟨a, b, rfl, Or.inr ⟨hmove, hb⟩⟩

/-- The pairs of elements that multiply to a given one are among its splittings. -/
theorem cut_ne_zero {η : DualBasis m k S} {q : DualBasis m k S × DualBasis m k S}
    (h1 : q.1.start = η.start) (h2 : q.1.stop = q.2.start) (h3 : q.2.stop = η.stop)
    (h4 : Disjoint q.1.elem.gens q.2.elem.gens)
    (h5 : q.1.elem.gens ∪ q.2.elem.gens = η.elem.gens)
    (h6 : ∀ t, q.1.elem.totalWeight t + q.2.elem.totalWeight t = η.elem.totalWeight t) :
    DualBasis.cut η q ≠ 0 := by
  have hmul : PureElement.mul q.1.elem q.2.elem = some η.elem := by
    rw [PureElement.mul, if_pos ⟨by rw [q.1.right_eq, q.2.left_eq, h2], h4⟩]
    refine Eq.trans ?_ (ofData_self η.elem)
    rw [q.1.left_eq, q.2.right_eq, η.left_eq, η.right_eq, h1, h3, h5]
    congr 1
    funext v
    have e := h6 v
    simp only [totalWeight, ← h5, Finset.mem_union] at e
    have : v ∈ q.1.elem.gens → v ∉ q.2.elem.gens := fun p => Finset.disjoint_left.1 h4 p
    split_ifs at e <;> first | omega | simp_all
  rw [DualBasis.cut_apply, mul_def, mulHom_basisElem, hmul]
  exact Finsupp.single_eq_same.trans_ne one_ne_zero

/-- The idempotent on the left keeps a value. -/
theorem idem_mul_kappa {m₂ k₂ : ℕ} {S₂ : Finset ℕ} {Y : DAOperations m₂ k₂ S₂ m k S}
    (hY : Y.IsDABimodule) (x y : Y.Gen) (ξ : DualBasis m k S) :
    basisElem (idem (Y.left x)) * kappa (DualBasis.retraction m k S) Y.op x ξ y =
      kappa (DualBasis.retraction m k S) Y.op x ξ y := by
  change basisElem (idem (Y.left x)) *
      Finsupp.linearCombination (ZMod 2) (fun w => Y.op x w y) (DualBasis.incl ξ) =
    Finsupp.linearCombination (ZMod 2) (fun w => Y.op x w y) (DualBasis.incl ξ)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ =>
    (mul_smul_comm _ _ _).trans (congrArg _ (hY.idem_mul_op x w y).1)

/-- What the values at the first two points use of a product of two minima at the first four. -/
structure IsMinimaPair (X : DAOperations (m - 2 - 2) k₂ T m k S) : Prop where
  bimodule : X.IsDABimodule
  flat : IsFlatPair X
  maslov : ∀ p, X.maslov p = 0
  twiceCupped : ∀ p, IsTwiceCupped (X.right p).1
  exists_gen : ∀ z : IdemState m k, IsTwiceCupped z.1 → ∃ p, X.right p = z
  right_injective : Function.Injective X.right
  firstLegs : 1 ∈ S ↔ 2 ∉ S
  nextLegs : 3 ∈ S ↔ 4 ∉ S
  points : ∀ t ∈ Finset.Icc 1 (m - 2 - 2), t ∈ T ↔ t + 4 ∈ S
  farMove : ∀ (p q : X.Gen) (t : ℕ) (f : PureElement m k S), IsMove t f → 5 ≤ t →
    f.left = X.right p → f.right = X.right q → X.op p [f] q ≠ 0
  exchange : ∀ (p q : X.Gen) (t t' : ℕ) (e₁ e₂ : PureElement m k S),
    (t = 1 ∧ t' = 2 ∨ t = 2 ∧ t' = 1) → IsMove t e₁ → IsMove t' e₂ → e₁.left = X.right p →
      e₁.right = e₂.left → e₂.right = X.right q → X.op p [e₁, e₂] q ≠ 0
  next : ∀ (p q : X.Gen) (ξ : DualBasis m k S), IsLegEntry 1 ξ → ξ.start = X.right p →
    ξ.stop = X.right q → kappa (DualBasis.retraction m k S) X.op p ξ q ≠ 0

namespace IsMinimaPair

/-- A value that is not zero leads to a state above and has weight at one pair of legs only, or
at none and somewhere else. -/
theorem of_ne_zero (h : IsMinimaPair X) (hm : 4 ≤ m) {x y : X.Gen} {ξ : DualBasis m k S}
    (hx : ξ.start = X.right x)
    (hne : kappa (DualBasis.retraction m k S) X.op x ξ y ≠ 0) :
    ξ.stop = X.right y ∧
      ((∀ t, t ≤ 4 → ξ.elem.totalWeight t = 0) ∧ (∃ t, ξ.elem.totalWeight t ≠ 0) ∨
        ∃ d, (d = 1 ∨ d = 3) ∧ ξ.elem.totalWeight d = ξ.elem.totalWeight (d + 1) ∧
          (ξ.elem.totalWeight d = 1 ∨ ξ.elem.totalWeight d = 2) ∧
          (∀ t, t ≠ d → t ≠ d + 1 → ξ.elem.totalWeight t = 0) ∧ ξ.elem.maslov = -1) := by
  obtain ⟨b, hb⟩ := Duality.exists_coeff_ne_zero hne
  obtain ⟨w, hw, hc, hop, hwt, hdeg⟩ := of_coeff_kappa h.bimodule hb
  refine ⟨Duality.composable_unique hw.1 (hx ▸ h.bimodule.incoming x w y (ne_zero_of_coeff hop)),
    ?_⟩
  obtain ⟨-, ⟨hlow, -⟩ | ⟨d, hd, h1, h2, h3, h4⟩⟩ := weights_of_coeff h.bimodule h.flat h.maslov
    h.points h.firstLegs h.nextLegs hm hop hc
  · simp only [hwt] at hlow
    refine Or.inl ⟨hlow, ?_⟩
    by_contra hz
    push Not at hz
    have e : b = idem b.left := eq_idem_of_weight fun t ht => by
      rw [(h.flat x w y b hop).2.2 t ht, hwt, hz]
    have hξ : ξ.elem.maslov = 0 := by
      have hsum := ξ.elem.neg_maslov_eq
      rw [Finset.sum_eq_zero fun t _ => ?_] at hsum
      · omega
      · have hg : t ∉ ξ.elem.gens := fun hg => by
          have := hz t
          simp [totalWeight, hg] at this
        simp [hz t, hg]
    rw [h.maslov, h.maslov, e, (idem_gradings b.left).1, hξ] at hdeg
    omega
  · simp only [hwt] at h1 h2 h3
    exact Or.inr ⟨d, hd, h1, h2, h3, h4⟩

/-- Weight at the first two points comes with no other. -/
theorem isFirstEntry (h : IsMinimaPair X) (hm : 4 ≤ m) {x y : X.Gen} {ξ : DualBasis m k S}
    (hx : ξ.start = X.right x)
    (hne : kappa (DualBasis.retraction m k S) X.op x ξ y ≠ 0) (h1 : ξ.elem.totalWeight 1 ≠ 0) :
    (ξ.elem.totalWeight 1 = 1 ∨ ξ.elem.totalWeight 1 = 2) ∧
      IsFirstEntry (ξ.elem.totalWeight 1) ξ := by
  obtain ⟨-, ⟨hlow, -⟩ | ⟨d, rfl | rfl, he, ha, h0, hdeg⟩⟩ := h.of_ne_zero hm hx hne
  · exact absurd (hlow 1 (by omega)) h1
  · exact ⟨ha, hdeg, rfl, he.symm, h0⟩
  · exact absurd (h0 1 (by omega) (by omega)) h1

/-- Without weight from `5` on a value is zero or the idempotent. -/
theorem eq_zero_or_idem (h : IsMinimaPair X) {x y : X.Gen} {ξ : DualBasis m k S}
    (hoff : ∀ t, 5 ≤ t → ξ.elem.totalWeight t = 0) :
    kappa (DualBasis.retraction m k S) X.op x ξ y = 0 ∨
      kappa (DualBasis.retraction m k S) X.op x ξ y = basisElem (idem (X.left x)) := by
  have key : ∀ b, coeff (kappa (DualBasis.retraction m k S) X.op x ξ y) b ≠ 0 →
      b = idem (X.left x) := fun b hb => by
    obtain ⟨w, -, -, hop, hwt, -⟩ := of_coeff_kappa h.bimodule hb
    rw [← (h.bimodule.outgoing x w y b hop).1]
    exact eq_idem_of_weight fun t ht => by
      obtain ⟨ht1, -⟩ := Finset.mem_Icc.1 ht
      rw [(h.flat x w y b hop).2.2 t ht, hwt, hoff _ (by omega)]
  have h2 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  rcases h2 (coeff (kappa (DualBasis.retraction m k S) X.op x ξ y) (idem (X.left x))) with e | e
  · refine Or.inl (Finsupp.ext fun b => by_contra fun hb => hb ?_)
    obtain rfl := key b hb
    exact e
  · refine Or.inr (Finsupp.ext fun b => ?_)
    by_cases hb : b = idem (X.left x)
    · subst hb
      exact e.trans Finsupp.single_eq_same.symm
    · exact (by_contra fun hne => hb (key b hne) :
        coeff (kappa (DualBasis.retraction m k S) X.op x ξ y) b = 0).trans
          (Finsupp.single_eq_of_ne hb).symm

/-- An idempotent value joins generators with the same state below. -/
theorem left_eq_of_idem (h : IsMinimaPair X) {x y : X.Gen} {ξ : DualBasis m k S}
    (he : kappa (DualBasis.retraction m k S) X.op x ξ y = basisElem (idem (X.left x))) :
    X.left x = X.left y := by
  obtain ⟨w, -, -, hop, -, -⟩ := of_coeff_kappa h.bimodule (b := idem (X.left x))
    (by rw [he]; exact Finsupp.single_eq_same.trans_ne one_ne_zero)
  exact (h.bimodule.outgoing x w y _ hop).2

/-- The value on an exchange of the intervals `0` and `2` is the idempotent. -/
theorem kappa_firstOne (h : IsMinimaPair X) {x y : X.Gen} {a : DualBasis m k S}
    (ha : IsFirstEntry 1 a) (has : a.start = X.right x) (hat : a.stop = X.right y) :
    kappa (DualBasis.retraction m k S) X.op x a y = basisElem (idem (X.left x)) := by
  have h1 := (h.twiceCupped x).1
  -- the middle state and the order of the moves are forced
  have hshape : ∀ {w}, IsWord a.start w a.stop → coeff (wordMap w) a.elem ≠ 0 →
      ∃ (e₁ e₂ : PureElement m k S) (t t' : ℕ), w = [e₁, e₂] ∧
        (t = 1 ∧ t' = 2 ∧ 0 ∈ (X.right x).1 ∧ e₁.right.1 = insert 1 ((X.right x).1.erase 0) ∨
          t = 2 ∧ t' = 1 ∧ 0 ∉ (X.right x).1 ∧ e₁.right.1 = insert 1 ((X.right x).1.erase 2)) ∧
        IsMove t e₁ ∧ IsMove t' e₂ ∧ e₁.left = X.right x ∧ e₁.right = e₂.left ∧
          e₂.right = X.right y := fun {w} hw hc => by
    obtain ⟨e₁, e₂, rfl, hmv⟩ := exists_moves_of_weight (w := w) (u := 1) (v := 2)
      (forall_isLetter_of_wordMap_ne_zero fun e => hc (by simp [e, coeff_eq])) (by omega)
      fun t => by
        rw [data_of_coeff_wordMap hc]
        split_ifs with ht
        · rcases ht with rfl | rfl
          exacts [ha.first, ha.second]
        · exact ha.other t (by omega) (by omega)
    have hl : e₁.left = X.right x := hw.1.1.trans has
    have hr : e₂.right = X.right y := hw.1.2.2.trans hat
    have hy1 := (h.twiceCupped y).1
    have hex := ha.exchange (has.symm ▸ h1) (hat.symm ▸ hy1)
    rw [has, hat] at hex
    rcases hmv with ⟨m1, m2⟩ | ⟨m1, m2⟩
    · refine ⟨e₁, e₂, 1, 2, rfl, Or.inl ⟨rfl, rfl, ?_⟩, m1, m2, hl, hw.1.2.1.symm, hr⟩
      rcases move_cases m1 le_rfl with ⟨p, -, e⟩ | ⟨p, -, -⟩
      · exact ⟨hl ▸ p, hl ▸ e⟩
      · exact absurd (hl ▸ p) h1
    · refine ⟨e₁, e₂, 2, 1, rfl, Or.inr ⟨rfl, rfl, ?_⟩, m1, m2, hl, hw.1.2.1.symm, hr⟩
      rcases move_cases m1 (by omega) with ⟨p, -, -⟩ | ⟨p, -, e⟩
      · exact absurd (hl ▸ p) h1
      · refine ⟨fun h0 => ?_, hl ▸ e⟩
        rcases hex with ⟨-, q, -⟩ | ⟨-, q, -⟩
        · exact q (hl ▸ p)
        · exact q h0
  obtain ⟨w₀, hw₀, hc₀⟩ := a.realisable
  obtain ⟨e₁, e₂, t, t', rfl, htt, m1, m2, l1, hmid, r2⟩ := hshape hw₀ hc₀
  have hk : kappa (DualBasis.retraction m k S) X.op x a y = X.op x [e₁, e₂] y :=
    kappa_eq_op fun w hw hc => by
      obtain ⟨f₁, f₂, s, s', rfl, hss, n1, n2, k1, hmid', k2⟩ := hshape hw hc
      obtain ⟨es, es', e⟩ : s = t ∧ s' = t' ∧ f₁.right = e₁.right := by
        rcases htt with ⟨rfl, rfl, p, q⟩ | ⟨rfl, rfl, p, q⟩ <;>
          rcases hss with ⟨rfl, rfl, p', q'⟩ | ⟨rfl, rfl, p', q'⟩
        exacts [⟨rfl, rfl, Subtype.ext (q'.trans q.symm)⟩, absurd p p', absurd p' p,
          ⟨rfl, rfl, Subtype.ext (q'.trans q.symm)⟩]
      subst es es'
      rw [PureElement.ext (k1.trans l1.symm) e (funext fun v => (n1.1 v).trans (m1.1 v).symm)
          (n1.2.trans m1.2.symm),
        PureElement.ext (hmid'.symm.trans (e.trans hmid)) (k2.trans r2.symm)
          (funext fun v => (n2.1 v).trans (m2.1 v).symm) (n2.2.trans m2.2.symm)]
  refine (h.eq_zero_or_idem fun v hv => ha.other v (by omega) (by omega)).resolve_left fun e => ?_
  exact h.exchange x y t t' e₁ e₂ (by rcases htt with ⟨p, q, -⟩ | ⟨p, q, -⟩ <;> simp [p, q])
    m1 m2 l1 hmid r2 (hk ▸ e)

/-- The value on the element with weight two is the product of those on the two exchanges. -/
theorem kappa_two_eq (h : IsMinimaPair X) (hm : 4 ≤ m) {x y : X.Gen} {ξ a b : DualBasis m k S}
    (hξ : IsFirstEntry 2 ξ) (hξs : ξ.start = X.right x)
    (ha : IsFirstEntry 1 a) (has : a.start = X.right x) (hat : a.stop = X.right y)
    (hb : IsFirstEntry 1 b) (hbs : b.start = X.right y) (hbt : b.stop = X.right x) :
    kappa (DualBasis.retraction m k S) X.op x ξ x =
      kappa (DualBasis.retraction m k S) X.op x a y *
        kappa (DualBasis.retraction m k S) X.op y b x := by
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_firstPoints h.firstLegs
  have hξt : ξ.stop = X.right x := hξ.stop_eq.trans hξs
  have h1 := (h.twiceCupped x).1
  have hex := ha.exchange (has.symm ▸ h1) (hat.symm ▸ (h.twiceCupped y).1)
  rw [has, hat] at hex
  obtain ⟨η, hηs, hηt, hηg, hηw⟩ := exists_bothFirst (by omega) h.firstLegs (X.right x) h1
    (by tauto)
  have hηtw : ∀ t, η.elem.totalWeight t = if t = 1 ∨ t = 2 then 2 else 0 := fun t => by
    simp [totalWeight, hηg, hηw t]
  have hηm : η.elem.maslov = -2 := by
    have hsum := η.elem.neg_maslov_eq
    rw [hηg, Finset.sum_eq_single d] at hsum
    · simp [hηtw, show d = 1 ∨ d = 2 by omega] at hsum
      omega
    · intro t ht hne
      have : t ≠ u := fun e => (Finset.mem_sdiff.1 (Finset.mem_inter.1 ht).1).2 (e ▸ hu)
      rw [hηtw, if_neg (by omega)]
      rfl
    · exact fun hn => absurd (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2
        ⟨by omega, by omega⟩, hd⟩, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩) hn
  have hdiff : kappa (DualBasis.retraction m k S) X.op x η x = 0 := by
    by_contra hne
    obtain ⟨-, hη⟩ := h.isFirstEntry hm hηs hne (by rw [hηtw, if_pos (Or.inl rfl)]; omega)
    have := hη.maslov
    omega
  have hgξ : ξ.elem.gens = {d} := by
    rw [hξ.gens_eq (Or.inr rfl) (by omega) hdu hd hu, if_pos rfl]
  have hξw : ∀ t, ξ.elem.totalWeight t = η.elem.totalWeight t := fun t => by
    rw [hηtw]
    split_ifs with ht
    · rcases ht with rfl | rfl
      exacts [hξ.first, hξ.second]
    · exact hξ.other t (by omega) (by omega)
  have hderiv : PureElement.deriv d ξ.elem = some η.elem := by
    rw [PureElement.deriv, if_pos (by simp [hgξ])]
    refine Eq.trans ?_ (ofData_self η.elem)
    rw [ξ.left_eq, ξ.right_eq, η.left_eq, η.right_eq, hξs, hξt, hηs, hηt, hηg, hgξ,
      Finset.erase_singleton]
    congr 1
    funext t
    have e := hξw t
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
    refine IsFirstEntry.eq (Or.inr rfl) (by omega) h.firstLegs
      ⟨by omega, ?_, ?_, fun t a b => ?_⟩ hξ ?_ ?_
    · rw [← etw, hηtw, if_pos (Or.inl rfl)]
    · rw [← etw, hηtw, if_pos (Or.inr rfl)]
    · rw [← etw, hηtw, if_neg (by omega)]
    · exact IdemState.compl_injective (by rw [← ζ.left_eq, ← el, η.left_eq, hηs, hξs])
    · exact IdemState.compl_injective (by rw [← ζ.right_eq, ← er, η.right_eq, hηt, hξt])
  have hga : ∀ {q : DualBasis m k S}, IsFirstEntry 1 q → q.elem.gens = ∅ := fun hq => by
    rw [hq.gens_eq (Or.inl rfl) (by omega) hdu hd hu, if_neg (by omega)]
  have hcut : DualBasis.cut η (a, b) ≠ 0 := by
    refine cut_ne_zero (has.trans hηs.symm) (hat.trans hbs.symm) (hbt.trans hηt.symm)
      (by simp [hga ha]) (by simp [hga ha, hga hb, hηg]) fun t => ?_
    rw [hηtw]
    split_ifs with ht
    · rcases ht with rfl | rfl
      · rw [ha.first, hb.first]
      · rw [ha.second, hb.second]
    · rw [ha.other t (by omega) (by omega), hb.other t (by omega) (by omega)]
  have hrel := kappa_structure h.bimodule x x η
  rw [hdiff, map_zero, zero_add, hdual, Finsupp.linearCombination_single, one_smul,
    matMul_eq_sum (X := X) _ {(a, b)} (by simpa using hcut) ?_, Finset.sum_singleton,
    Finset.sum_eq_single y ?_ (by simp)] at hrel
  · exact eq_of_sub_eq_zero (by rw [ZModModule.sub_eq_add]; exact hrel)
  · intro z _ hz
    by_contra hne
    exact hz (h.right_injective
      ((h.of_ne_zero hm has (left_ne_zero_of_mul hne)).1.symm.trans hat))
  · intro q hq z hne
    obtain ⟨e1, e2, e3⟩ := DualBasis.splits_retraction.ends η q (Finsupp.mem_support_iff.2 hq)
    change q.1.start = η.start at e1
    change q.1.stop = q.2.start at e2
    change q.2.stop = η.stop at e3
    rw [DualBasis.cut_apply] at hq
    have htw : ∀ t, η.elem.totalWeight t = q.1.elem.totalWeight t + q.2.elem.totalWeight t :=
      totalWeight_mul (mul_of_coeff hq)
    have hq1 := left_ne_zero_of_mul hne
    have hq2 := right_ne_zero_of_mul hne
    obtain ⟨hstop, hc1⟩ := h.of_ne_zero hm (e1.trans hηs) hq1
    obtain ⟨-, hc2⟩ := h.of_ne_zero hm (e2.symm.trans hstop) hq2
    have hpos : ∀ p : DualBasis m k S, (∀ t, p.elem.totalWeight t ≤ η.elem.totalWeight t) →
        ((∀ t, t ≤ 4 → p.elem.totalWeight t = 0) ∧ (∃ t, p.elem.totalWeight t ≠ 0) ∨
          ∃ d, (d = 1 ∨ d = 3) ∧ p.elem.totalWeight d = p.elem.totalWeight (d + 1) ∧
            (p.elem.totalWeight d = 1 ∨ p.elem.totalWeight d = 2) ∧
            (∀ t, t ≠ d → t ≠ d + 1 → p.elem.totalWeight t = 0) ∧ p.elem.maslov = -1) →
          p.elem.totalWeight 1 ≠ 0 := fun p hle hp => by
      rcases hp with ⟨hlow, t, ht⟩ | ⟨d, rfl | rfl, -, hd', -, -⟩
      · have := hle t
        rw [hηtw] at this
        split_ifs at this with h'
        · exact absurd (hlow t (by omega)) ht
        · omega
      · omega
      · have := hle 3
        rw [hηtw, if_neg (by omega)] at this
        omega
    have p1 := hpos q.1 (fun t => by have := htw t; omega) hc1
    have p2 := hpos q.2 (fun t => by have := htw t; omega) hc2
    have t1 := htw 1
    rw [hηtw, if_pos (Or.inl rfl)] at t1
    obtain ⟨-, l1⟩ := h.isFirstEntry hm (e1.trans hηs) hq1 p1
    obtain ⟨-, l2⟩ := h.isFirstEntry hm (e2.symm.trans hstop) hq2 p2
    rw [show q.1.elem.totalWeight 1 = 1 by omega] at l1
    rw [show q.2.elem.totalWeight 1 = 1 by omega] at l2
    have hzy : q.1.stop = X.right y := by
      have hexq := l1.exchange ((e1.trans hηs).symm ▸ h1) (hstop.symm ▸ (h.twiceCupped z).1)
      rw [e1.trans hηs] at hexq
      refine Subtype.ext ?_
      rcases hexq with ⟨p, -, e⟩ | ⟨p, -, e⟩ <;> rcases hex with ⟨p', q', e'⟩ | ⟨p', q', e'⟩
      · rw [e, e']
      · exact absurd p q'
      · exact absurd p q'
      · rw [e, e']
    rw [Finset.mem_singleton]
    exact Prod.ext (IsFirstEntry.eq (Or.inl rfl) (by omega) h.firstLegs l1 ha
      ((e1.trans hηs).trans has.symm) (hzy.trans hat.symm))
      (IsFirstEntry.eq (Or.inl rfl) (by omega) h.firstLegs l2 hb
        ((e2.symm.trans hzy).trans hbs.symm) ((e3.trans hηt).trans hbt.symm))

/-- The value on the element with weight two is carried along an element without weight two
away from the first two points. -/
theorem kappa_commute (h : IsMinimaPair X) (hm : 4 ≤ m) {x y : X.Gen} {f ξ ζ : DualBasis m k S}
    (hfs : f.start = X.right x) (hft : f.stop = X.right y)
    (hthin : ∀ t, f.elem.totalWeight t ≤ 1) (hf1 : f.elem.totalWeight 1 = 0)
    (hf2 : f.elem.totalWeight 2 = 0) {t₀ : ℕ} (hf0 : f.elem.totalWeight t₀ ≠ 0)
    (hξ : IsFirstEntry 2 ξ) (hξs : ξ.start = X.right x)
    (hζ : IsFirstEntry 2 ζ) (hζs : ζ.start = X.right y)
    (hf : kappa (DualBasis.retraction m k S) X.op x f y ≠ 0)
    (hE : kappa (DualBasis.retraction m k S) X.op x ξ x = basisElem (idem (X.left x))) :
    kappa (DualBasis.retraction m k S) X.op y ζ y = basisElem (idem (X.left y)) := by
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_firstPoints h.firstLegs
  have hξt : ξ.stop = X.right x := hξ.stop_eq.trans hξs
  have hζt : ζ.stop = X.right y := hζ.stop_eq.trans hζs
  have ht0 : t₀ ≠ 1 ∧ t₀ ≠ 2 :=
    ⟨fun e => hf0 (e ▸ hf1), fun e => hf0 (e ▸ hf2)⟩
  obtain ⟨η, hηs, hηt, hηg, hηw⟩ := exists_withFirstTwo (by omega) hdu hd hu
    (h.twiceCupped x).1 (h.twiceCupped y).1
    (by rcases (h.twiceCupped x).2.2 with p | p | p <;> simp [p])
    (e := f.elem) (by rw [f.left_eq, hfs]) (by rw [f.right_eq, hft]) hthin hf1 hf2
  -- no other term of the structure equation
  have hvanish : ∀ q : DualBasis m k S, q.start = X.right x →
      (∀ v, q.elem.totalWeight v = η.elem.totalWeight v) →
        kappa (DualBasis.retraction m k S) X.op x q y = 0 := fun q hq hw => by
    by_contra hne
    obtain ⟨-, hq'⟩ := h.isFirstEntry hm hq hne (by rw [hw, hηw, if_pos (Or.inl rfl)]; omega)
    have := hq'.other t₀ ht0.1 ht0.2
    rw [hw, hηw, if_neg (by omega)] at this
    exact hf0 this
  have hdiff := hvanish η hηs fun _ => rfl
  have hdual : Finsupp.linearCombination (ZMod 2)
      (fun q => kappa (DualBasis.retraction m k S) X.op x q y) (DualBasis.dual η) = 0 := by
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hne := Finsupp.mem_support_iff.1 hq
    rw [DualBasis.dual_apply] at hne
    obtain ⟨j, hj⟩ := exists_deriv_of_coeff hne
    obtain ⟨el, -, etw⟩ := of_deriv_eq_some hj
    beta_reduce
    rw [hvanish q (IdemState.compl_injective (by rw [← q.left_eq, ← el, η.left_eq, hηs]))
      fun v => (etw v).symm, smul_zero]
  have hgf := gens_eq_empty_of_le_one hthin
  have hgξ : ξ.elem.gens = {d} := by
    rw [hξ.gens_eq (Or.inr rfl) (by omega) hdu hd hu, if_pos rfl]
  have hgζ : ζ.elem.gens = {d} := by
    rw [hζ.gens_eq (Or.inr rfl) (by omega) hdu hd hu, if_pos rfl]
  have hsum : ∀ q : DualBasis m k S, IsFirstEntry 2 q → ∀ v,
      q.elem.totalWeight v + f.elem.totalWeight v = η.elem.totalWeight v := fun q hq v => by
    rw [hηw]
    split_ifs with hv
    · rcases hv with rfl | rfl
      · rw [hq.first, hf1]
      · rw [hq.second, hf2]
    · rw [hq.other v (by omega) (by omega), zero_add]
  have hc1 : DualBasis.cut η (ξ, f) ≠ 0 :=
    cut_ne_zero (q := (ξ, f)) (hξs.trans hηs.symm) (hξt.trans hfs.symm) (hft.trans hηt.symm)
      (by simp [hgf]) (by simp [hgf, hgξ, hηg]) (hsum ξ hξ)
  have hc2 : DualBasis.cut η (f, ζ) ≠ 0 :=
    cut_ne_zero (q := (f, ζ)) (hfs.trans hηs.symm) (hft.trans hζs.symm) (hζt.trans hηt.symm)
      (by simp [hgf]) (by simp [hgf, hgζ, hηg]) fun v => (add_comm _ _).trans (hsum ζ hζ v)
  have hpair : (ξ, f) ≠ (f, ζ) := fun e => by
    have h1 := hξ.first
    rw [show ξ = f from congrArg Prod.fst e, hf1] at h1
    omega
  have hrel := kappa_structure h.bimodule x y η
  rw [hdiff, map_zero, zero_add, hdual, zero_add,
    matMul_eq_sum (X := X) _ {(ξ, f), (f, ζ)} (by simpa using ⟨hc1, hc2⟩) ?_,
    Finset.sum_pair hpair, Finset.sum_eq_single x ?_ (by simp),
    Finset.sum_eq_single y ?_ (by simp)] at hrel
  · rw [hE, idem_mul_kappa h.bimodule x y f] at hrel
    rcases h.eq_zero_or_idem (x := y) (y := y) (ξ := ζ)
      (fun v hv => hζ.other v (by omega) (by omega)) with e | e
    · rw [e, mul_zero, add_zero] at hrel
      exact absurd hrel hf
    · exact e
  · intro z _ hz
    by_contra hne
    exact hz (h.right_injective
      ((h.of_ne_zero hm hfs (left_ne_zero_of_mul hne)).1.symm.trans hft))
  · intro z _ hz
    by_contra hne
    exact hz (h.right_injective
      ((h.of_ne_zero hm hξs (left_ne_zero_of_mul hne)).1.symm.trans hξt))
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
    obtain ⟨hstop, -⟩ := h.of_ne_zero hm (e1.trans hηs) hq1
    have hs2 := e2.symm.trans hstop
    have t1 := htw 1
    have tt := htw t₀
    rw [hηw, if_pos (Or.inl rfl)] at t1
    rw [hηw, if_neg (by omega)] at tt
    have hmove : ∀ {q p : DualBasis m k S}, IsFirstEntry 2 p → q.start = f.start →
        q.stop = f.stop → (∀ v, p.elem.totalWeight v + q.elem.totalWeight v =
          η.elem.totalWeight v) → q = f := fun {q p} hp s1 s2 hw => by
      have hqf : ∀ v, q.elem.totalWeight v = f.elem.totalWeight v := fun v => by
        have := hsum p hp v
        have := hw v
        omega
      exact dualBasis_eq s1 s2
        ((gens_eq_empty_of_le_one fun v => by rw [hqf]; exact hthin v).trans hgf.symm) hqf
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hz1 : q.1.elem.totalWeight 1 = 0
    · obtain ⟨-, l2⟩ := h.isFirstEntry hm hs2 hq2 (by omega)
      rw [show q.2.elem.totalWeight 1 = 2 by omega] at l2
      have hst := l2.stop_eq
      refine Or.inr (Prod.ext (hmove l2 ((e1.trans hηs).trans hfs.symm)
        ((e2.trans (hst.symm.trans (e3.trans hηt))).trans hft.symm) fun v => ?_)
        (IsFirstEntry.eq (Or.inr rfl) (by omega) h.firstLegs l2 hζ
          ((hst.symm.trans (e3.trans hηt)).trans hζs.symm) ((e3.trans hηt).trans hζt.symm)))
      rw [htw v, add_comm]
    · obtain ⟨ha, l1⟩ := h.isFirstEntry hm (e1.trans hηs) hq1 hz1
      rcases ha with ha | ha <;> rw [ha] at l1
      · obtain ⟨-, l2⟩ := h.isFirstEntry hm hs2 hq2 (by omega)
        rw [l1.other t₀ ht0.1 ht0.2, l2.other t₀ ht0.1 ht0.2] at tt
        exact absurd tt hf0
      · have hst := l1.stop_eq
        exact Or.inl (Prod.ext (IsFirstEntry.eq (Or.inr rfl) (by omega) h.firstLegs l1 hξ
          ((e1.trans hηs).trans hξs.symm) ((hst.trans (e1.trans hηs)).trans hξt.symm))
          (hmove l1 ((e2.symm.trans (hst.trans (e1.trans hηs))).trans hfs.symm)
            ((e3.trans hηt).trans hft.symm) fun v => (htw v).symm))

/-- A move further right has a value. -/
theorem kappa_farMove (h : IsMinimaPair X) {x y : X.Gen} {f : DualBasis m k S} {t : ℕ}
    (ht : 5 ≤ t) (hw : ∀ v, f.elem.totalWeight v = if v = t then 1 else 0)
    (hfs : f.start = X.right x) (hft : f.stop = X.right y) :
    kappa (DualBasis.retraction m k S) X.op x f y ≠ 0 := by
  have hword : ∀ w, IsWord f.start w f.stop → coeff (wordMap w) f.elem ≠ 0 →
      ∃ a, w = [a] ∧ IsMove t a ∧ a.left = f.start ∧ a.right = f.stop := fun w hw' hc => by
    obtain ⟨a, rfl, ha⟩ := eq_singleton_of_weight
      (forall_isLetter_of_wordMap_ne_zero fun e => hc (by simp [e, coeff_eq]))
      fun v => (data_of_coeff_wordMap hc v).trans (hw v)
    exact ⟨a, rfl, ha, hw'.1.1, hw'.1.2⟩
  obtain ⟨w₀, hw₀, hc₀⟩ := f.realisable
  obtain ⟨a, rfl, ha, hal, har⟩ := hword w₀ hw₀ hc₀
  rw [kappa_eq_op (w₀ := [a]) fun w hw' hc => by
    obtain ⟨b, rfl, hb, hbl, hbr⟩ := hword w hw' hc
    rw [PureElement.ext (hbl.trans hal.symm) (hbr.trans har.symm)
      (funext fun v => (hb.1 v).trans (ha.1 v).symm) (hb.2.trans ha.2.symm)]]
  exact h.farMove x y t a ha ht (hal.trans hfs) (har.trans hft)

/-- The value on the element with weight two is the idempotent. -/
theorem kappa_two (h : IsMinimaPair X) (h6 : 6 ≤ m) (hk : 2 * k = m) (x : X.Gen)
    (ξ : DualBasis m k S) (hξ : IsFirstEntry 2 ξ) (hξs : ξ.start = X.right x) :
    kappa (DualBasis.retraction m k S) X.op x ξ x = basisElem (idem (X.left x)) := by
  -- one of the intervals `0` and `2`
  have single : ∀ (x : X.Gen) (ξ : DualBasis m k S),
      ¬ (0 ∈ (X.right x).1 ∧ 2 ∈ (X.right x).1) → IsFirstEntry 2 ξ → ξ.start = X.right x →
        kappa (DualBasis.retraction m k S) X.op x ξ x = basisElem (idem (X.left x)) := by
    intro x ξ hboth hξ hξs
    obtain ⟨h1, h3, hcup⟩ := h.twiceCupped x
    obtain ⟨b₀, b₂, hb₀, hb₂, h4, hne⟩ : ∃ b₀ b₂, b₀ ∈ (X.right x).1 ∧ b₂ ∉ (X.right x).1 ∧
        4 ∈ (X.right x).1 ∧ (b₀ = 0 ∧ b₂ = 2 ∨ b₀ = 2 ∧ b₂ = 0) := by
      rcases hcup with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
      · exact absurd ⟨p, q⟩ hboth
      · exact ⟨0, 2, p, fun e => hboth ⟨p, e⟩, q, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨2, 0, p, fun e => hboth ⟨e, p⟩, q, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨y, hy⟩ := h.exists_gen ⟨insert b₂ ((X.right x).1.erase b₀),
      Finset.mem_powersetCard.2 ⟨fun t ht => Finset.mem_range.2 (by
        rcases Finset.mem_insert.1 ht with rfl | ht
        · omega
        · exact Nat.lt_succ_of_le ((X.right x).le t (Finset.mem_of_mem_erase ht))),
      by rw [Finset.card_insert_of_notMem (fun e => hb₂ (Finset.mem_of_mem_erase e)),
        Finset.card_erase_add_one hb₀, (X.right x).card]⟩⟩
      (by rcases hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [IsTwiceCupped, h1, h3, h4])
    have hval := congrArg Subtype.val hy
    obtain ⟨a, has, hat, ha⟩ := exists_firstOne (by omega) h.firstLegs (X.right x) (X.right y) h1
      (by rcases hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hb₀, hb₂, hval])
    obtain ⟨b, hbs, hbt, hb⟩ := exists_firstOne (by omega) h.firstLegs (X.right y) (X.right x)
      (h.twiceCupped y).1 (by
        rcases hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨by simp [hval], by simp [hval], by
            rw [hval]; ext v; by_cases v0 : v = 0 <;> by_cases v2 : v = 2 <;> simp_all⟩
        · exact Or.inl ⟨by simp [hval], by simp [hval], by
            rw [hval]; ext v; by_cases v0 : v = 0 <;> by_cases v2 : v = 2 <;> simp_all⟩)
    have ea := h.kappa_firstOne ha has hat
    rw [h.kappa_two_eq (by omega) hξ hξs ha has hat hb hbs hbt, ea, h.kappa_firstOne hb hbs hbt,
      ← h.left_eq_of_idem ea]
    exact leftIdem_mul_self (X := X) x
  by_cases hboth : 0 ∈ (X.right x).1 ∧ 2 ∈ (X.right x).1
  swap
  · exact single x ξ hboth hξ hξs
  -- both: induction on the first free interval from `4` on
  obtain ⟨r, hr4, hrm, hfree, hall⟩ : ∃ r, 4 ≤ r ∧ r ≤ m ∧ r ∉ (X.right x).1 ∧
      ∀ a, 4 ≤ a → a < r → a ∈ (X.right x).1 := by
    have hex : ∃ r, 4 ≤ r ∧ r ∉ (X.right x).1 ∧ r ≤ m := by
      by_contra hno
      push Not at hno
      have hsub : insert 0 (insert 2 (Finset.Icc 4 m)) ⊆ (X.right x).1 :=
        Finset.insert_subset hboth.1 (Finset.insert_subset hboth.2 fun b hb => by
          obtain ⟨p, q⟩ := Finset.mem_Icc.1 hb
          by_contra hb'
          have := hno b p hb'
          omega)
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Nat.card_Icc, (X.right x).card] at this
      omega
    obtain ⟨p, q, s⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, p, s, q, fun a ha hlt => ?_⟩
    by_contra hn
    exact Nat.find_min hex hlt ⟨ha, hn, by omega⟩
  induction r, hr4 using Nat.le_induction generalizing x ξ with
  | base =>
    -- carried by the exchange at the next two points
    obtain ⟨h1, h3, -⟩ := h.twiceCupped x
    obtain ⟨y, hy⟩ := h.exists_gen ⟨insert 4 ((X.right x).1.erase 2),
      Finset.mem_powersetCard.2 ⟨fun t ht => Finset.mem_range.2 (by
        rcases Finset.mem_insert.1 ht with rfl | ht
        · omega
        · exact Nat.lt_succ_of_le ((X.right x).le t (Finset.mem_of_mem_erase ht))),
      by rw [Finset.card_insert_of_notMem (fun e => hfree (Finset.mem_of_mem_erase e)),
        Finset.card_erase_add_one hboth.2, (X.right x).card]⟩⟩
      (by simp [IsTwiceCupped, h1, h3, hboth.1])
    have hval := congrArg Subtype.val hy
    obtain ⟨f, hfs, hft, hf⟩ := exists_oneEntry (by omega) h.nextLegs (X.right y) (X.right x)
      (h.twiceCupped y).2.1 (Or.inr ⟨by simp [hval], by simp [hval], by
        rw [hval]; ext v; by_cases v2 : v = 2 <;> by_cases v4 : v = 4 <;> simp_all⟩)
    obtain ⟨ζ, hζs, -, hζ⟩ := exists_firstTwo (by omega) h.firstLegs (X.right y)
      (h.twiceCupped y).1 (Or.inl (by simp [hval, hboth.1]))
    refine h.kappa_commute (by omega) hfs hft (fun t => ?_) (hf.other 1 (by omega) (by omega))
      (hf.other 2 (by omega) (by omega)) (t₀ := 3) (by rw [hf.left_leg]; omega) hζ hζs hξ hξs
      (h.next y x f hf hfs hft) (single y ζ (by simp [hval]) hζ hζs)
    by_cases t3 : t = 3
    · rw [t3, hf.left_leg]
    by_cases t4 : t = 4
    · rw [t4, hf.right_leg]
    rw [hf.other t t3 t4]
    omega
  | succ r hr4 ih =>
    have hr : r ∈ (X.right x).1 := hall r hr4 (by omega)
    obtain ⟨h1, h3, -⟩ := h.twiceCupped x
    obtain ⟨y, hy⟩ := h.exists_gen ⟨insert (r + 1) ((X.right x).1.erase r),
      Finset.mem_powersetCard.2 ⟨fun t ht => Finset.mem_range.2 (by
        rcases Finset.mem_insert.1 ht with rfl | ht
        · omega
        · exact Nat.lt_succ_of_le ((X.right x).le t (Finset.mem_of_mem_erase ht))),
      by rw [Finset.card_insert_of_notMem (fun e => hfree (Finset.mem_of_mem_erase e)),
        Finset.card_erase_add_one hr, (X.right x).card]⟩⟩
      (by simp [IsTwiceCupped, h1, h3, hboth.1, hboth.2, show r ≠ 0 by omega,
        show ¬ 3 = r + 1 by omega, show ¬ 0 = r by omega, show ¬ 2 = r by omega])
    have hval := congrArg Subtype.val hy
    obtain ⟨ζ, hζs, -, hζ⟩ := exists_firstTwo (by omega) h.firstLegs (X.right y)
      (h.twiceCupped y).1 (Or.inl (by simp [hval, hboth.1, show r ≠ 0 by omega, Ne.symm]))
    obtain ⟨e, el, er, he⟩ := exists_move (S := Finset.Icc 1 m \ S) (x := (X.right y).compl)
      (y := (X.right x).compl) (a := r + 1) (b := r) (t := r + 1)
      (by simp [mem_compl, hval]; omega) (by simp [mem_compl, hval])
      (Finset.ext fun v => by
        simp only [Finset.mem_insert, Finset.mem_erase, mem_compl, hval]
        by_cases v1 : v = r + 1
        · subst v1; simp [hfree, hrm]
        by_cases v2 : v = r
        · subst v2; simp [hr]
        simp [v1, v2])
      (Or.inl ⟨rfl, rfl⟩) (Finset.mem_Icc.2 ⟨by omega, hrm⟩)
    obtain ⟨f, hfs, hft, hfe⟩ := exists_dualBasis (x := X.right y) (y := X.right x) (p := e) el er
      fun v hs => by
        have := hs.two_le
        rw [he.totalWeight] at this
        split_ifs at this <;> omega
    have hfw : ∀ v, f.elem.totalWeight v = if v = r + 1 then 1 else 0 := fun v => by
      rw [hfe, he.totalWeight]
    refine h.kappa_commute (by omega) hfs hft (fun v => by rw [hfw]; split_ifs <;> omega)
      (by rw [hfw, if_neg (by omega)]) (by rw [hfw, if_neg (by omega)]) (t₀ := r + 1)
      (by rw [hfw, if_pos rfl]; omega) hζ hζs hξ hξs
      (h.kappa_farMove (by omega) hfw hfs hft) (ih y ζ hζ hζs ?_ (by omega) ?_ fun a ha hlt => ?_)
    · simp [hval, hboth.1, hboth.2]
      omega
    · simp [hval]
    · have := hall a ha (by omega)
      simp [hval, this]
      omega

/-- A value on an element at the first two points between the states of generators is the
idempotent. -/
theorem kappa_firstEntry (h : IsMinimaPair X) (h6 : 6 ≤ m) (hk : 2 * k = m) {n : ℕ}
    (hn : n = 1 ∨ n = 2) {x y : X.Gen} {ξ : DualBasis m k S} (hξ : IsFirstEntry n ξ)
    (hξs : ξ.start = X.right x) (hξt : ξ.stop = X.right y) :
    kappa (DualBasis.retraction m k S) X.op x ξ y = basisElem (idem (X.left x)) := by
  rcases hn with rfl | rfl
  · exact h.kappa_firstOne hξ hξs hξt
  · obtain rfl : y = x := h.right_injective (hξt.symm.trans (hξ.stop_eq.trans hξs))
    exact h.kappa_two h6 hk y ξ hξ hξs

end IsMinimaPair

end BorderedKnot.MinimaFirst
