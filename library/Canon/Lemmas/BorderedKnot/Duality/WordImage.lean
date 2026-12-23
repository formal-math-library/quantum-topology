/-
The combinations of words that come from the algebra of the complementary states.
-/
import Canon.Lemmas.BorderedKnot.Duality.BarWords
import Canon.Lemmas.BorderedKnot.Duality.Realisable
import Canon.Lemmas.BorderedKnot.Duality.Slice

/-!
# The combinations of words that come from the complementary algebra

A functional on the algebra of the complementary states gives a function of lists: its value at
the product of the partners.  On a piece, the words between two states with given weights at every
point, these are the combinations of the words of the dual basis.  By the Maurer–Cartan equation
the bar differential composes the functional with the differential of the algebra.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.Duality.InPiece`, `BorderedKnot.Duality.IsPiece`: pieces of the two sides.
* `BorderedKnot.Duality.IsImage`: the combinations that come from a functional.

## Main results

* `BorderedKnot.Duality.differential_wordMap`: the differential of a product of partners.
* `BorderedKnot.Duality.spread_incl_apply`: combinations of the words of the dual basis.
-/

namespace BorderedKnot.Duality

open SliceAlgebra PureElement Finsupp DAOperations Coefficients DD

variable {m k : ℕ} {S : Finset ℕ}

/-- A linear map vanishes where it vanishes on all terms. -/
theorem apply_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (L : SliceAlgebra m k S →ₗ[ZMod 2] V) (X : SliceAlgebra m k S)
    (h : ∀ q, coeff X q ≠ 0 → L (basisElem q) = 0) : L X = 0 := by
  classical
  rw [eq_sum_coeff X (T := (toFinsupp X).support) fun a ha => Finsupp.mem_support_iff.2 ha,
    map_sum]
  exact Finset.sum_eq_zero fun a ha => by
    rw [map_smul, h a (Finsupp.mem_support_iff.1 ha), smul_zero]

/-- The product of no partners is one. -/
theorem coeff_wordMap_nil {p : DualElement m k S}
    (h : coeff (wordMap ([] : List (PureElement m k S))) p ≠ 0) : PureElement.idem p.left = p := by
  rw [wordMap, List.map_nil, List.prod_nil, one_def, coeff_eq, map_sum,
    Finsupp.finsetSum_apply] at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [toFinsupp_basisElem] at hs
  obtain rfl : PureElement.idem s = p :=
    by_contra fun hn => hs (Finsupp.single_eq_of_ne (Ne.symm hn))
  rfl

/-- A term of a product with one more partner. -/
theorem exists_of_coeff_wordMap_cons {a : PureElement m k S} {w : List (PureElement m k S)}
    {p : DualElement m k S} (h : coeff (wordMap (a :: w)) p ≠ 0) :
    ∃ u q, a.partner = some u ∧ mul u q = some p ∧ coeff (wordMap w) q ≠ 0 := by
  rw [wordMap_cons] at h
  obtain ⟨u, q, hu, hq, huq⟩ := exists_mul_of_coeff_ne_zero h
  exact ⟨u, q, (coeff_ofOption_eq_one hu).2, huq, hq⟩

/-- The end of a term of a product of partners. -/
theorem right_of_coeff {x z : IdemState m k} {w : List (PureElement m k S)}
    {p : DualElement m k S} (hw : Composable x w z) (h : coeff (wordMap w) p ≠ 0)
    (hl : p.left = x.compl) : p.right = z.compl := by
  induction w generalizing x p with
  | nil =>
    rw [← coeff_wordMap_nil h, show x = z from hw] at *
    exact hl
  | cons a w ih =>
    obtain ⟨u, q, hu, huq, hq⟩ := exists_of_coeff_wordMap_cons h
    obtain ⟨h1, -, -, h3, -, -⟩ := of_mul_eq_some huq
    exact h3.trans (ih hw.2 hq (h1.symm.trans (data_of_partner hu).2.2.1))

/-- The lists with a term between two complements are words between the states. -/
theorem isWord_of_coeff {x z : IdemState m k} {w : List (PureElement m k S)}
    {p : DualElement m k S} (h : coeff (wordMap w) p ≠ 0) (hl : p.left = x.compl)
    (hr : p.right = z.compl) : IsWord x w z := by
  induction w generalizing x p with
  | nil =>
    refine ⟨IdemState.compl_injective ?_, fun a ha => absurd ha List.not_mem_nil⟩
    rw [← hl, ← hr, ← coeff_wordMap_nil h]
    rfl
  | cons a w ih =>
    obtain ⟨u, q, hu, huq, hq⟩ := exists_of_coeff_wordMap_cons h
    obtain ⟨h1, -, h2, h3, -, -⟩ := of_mul_eq_some huq
    obtain ⟨ha, hul, hur, -, -⟩ := data_of_partner hu
    obtain ⟨hc, hs⟩ := ih hq (h1.symm.trans hur) (h3.symm.trans hr)
    refine ⟨⟨IdemState.compl_injective (hul.symm.trans (h2.symm.trans hl)), hc⟩,
      List.forall_mem_cons.2 ⟨fun h0 => ?_, hs⟩⟩
    obtain ⟨t, ht⟩ := exists_totalWeight_ne_zero ha
    rw [size_eq_zero_iff.1 h0] at ht
    exact ht ((idem_gradings a.left).2.2 t)

/-- A product of partners has one term from a given state. -/
theorem eq_of_coeff {w : List (PureElement m k S)} {p q : DualElement m k S}
    (hp : coeff (wordMap w) p ≠ 0) (hq : coeff (wordMap w) q ≠ 0) (h : p.left = q.left) :
    p = q := by
  cases w with
  | nil => rw [← coeff_wordMap_nil hp, ← coeff_wordMap_nil hq, h]
  | cons a w =>
    obtain ⟨o, ho⟩ := exists_wordMap_eq_ofOption a w
    rw [ho] at hp hq
    exact Option.some_injective _ ((coeff_ofOption_eq_one hp).2.symm.trans
      (coeff_ofOption_eq_one hq).2)

/-- A coefficient of a product of partners that is not zero is one. -/
theorem coeff_wordMap_eq_one {w : List (PureElement m k S)} {p : DualElement m k S}
    (h : coeff (wordMap w) p ≠ 0) : coeff (wordMap w) p = 1 :=
  (by decide : ∀ r : ZMod 2, r ≠ 0 → r = 1) _ h

/-- A linear map from a given state sees one term of a product of partners. -/
theorem apply_wordMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (L : DualAlgebra m k S →ₗ[ZMod 2] V) {w : List (PureElement m k S)} {p : DualElement m k S}
    (h : coeff (wordMap w) p ≠ 0) (hL : ∀ q, L (basisElem q) ≠ 0 → q.left = p.left) :
    L (wordMap w) = L (basisElem p) := by
  rw [← sub_eq_zero, ← map_sub]
  refine apply_eq_zero L _ fun q hq => by_contra fun hne => hq ?_
  have hql := hL q hne
  rcases eq_or_ne p q with rfl | hpq
  · simp only [coeff_eq, map_sub, toFinsupp_basisElem, Finsupp.sub_apply, Finsupp.single_eq_same]
    rw [← coeff_eq, coeff_wordMap_eq_one h, sub_self]
  · have hwq : coeff (wordMap w) q = 0 := by_contra fun h' => hpq (eq_of_coeff h h' hql.symm)
    rw [coeff_eq] at hwq
    simp [coeff_eq, hwq, hpq]

/-- The degree of a term: minus the Maslov grading. -/
theorem wordDegree_of_coeff {w : List (PureElement m k S)} {p : DualElement m k S}
    (h : coeff (wordMap w) p ≠ 0) : wordDegree w = -p.maslov := by
  induction w generalizing p with
  | nil =>
    rw [← coeff_wordMap_nil h, (idem_gradings p.left).1]
    simp [wordDegree]
  | cons a w ih =>
    obtain ⟨u, q, hu, huq, hq⟩ := exists_of_coeff_wordMap_cons h
    obtain ⟨ha, -, -, -, hJ⟩ := data_of_partner hu
    have hsum : u.maslov + a.maslov = -1 := by
      have hsplit := Finset.sum_inter_add_sum_sdiff (Finset.Icc 1 m) S
        fun t => (a.totalWeight t : ℤ)
      rw [Finset.inter_comm] at hsplit
      have e : (Finset.Icc 1 m \ S) ∩ Finset.Icc 1 m = Finset.Icc 1 m \ S := by simp
      simp only [PureElement.maslov, totalWeight_partner hu, e, hJ]
      obtain ⟨i, hi, him, ⟨hw, hg⟩ | ⟨hw, hg⟩ | ⟨hw, hg⟩⟩ := ha.shape <;>
      · have hs : ∑ t ∈ Finset.Icc 1 m, (a.totalWeight t : ℤ) = a.totalWeight i :=
          Finset.sum_eq_single i (fun t _ ht => by simp [PureElement.totalWeight, hw, hg, ht])
            (by simp [hi, him])
        have hc : ((Finset.Icc 1 m).filter (a.weight · = 2)).card =
            if a.weight i = 2 then 1 else 0 := by
          split_ifs with h2
          · rw [Finset.card_eq_one]
            refine ⟨i, Finset.ext fun t => ?_⟩
            rcases eq_or_ne t i with rfl | ht <;> simp_all
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro t _
            rcases eq_or_ne t i with rfl | ht <;> simp_all
        simp only [hc, PureElement.totalWeight] at hs hsplit ⊢
        simp [hw, hg] at hs hsplit ⊢
        omega
    simp only [wordDegree, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := ih hq
    rw [maslov_mul huq]
    push_cast
    omega

/-- A list is in the piece of words from `x` to `y` with weights `Z`. -/
def InPiece (x y : IdemState m k) (Z : ℕ → ℕ) (w : List (PureElement m k S)) : Prop :=
  IsWord x w y ∧ inputWeight w = Z

/-- A pure element is in the piece of the complements of `x` and `y` with weights `Z`. -/
def IsPiece (x y : IdemState m k) (Z : ℕ → ℕ) (p : DualElement m k S) : Prop :=
  p.left = x.compl ∧ p.right = y.compl ∧ p.totalWeight = Z

variable {x y : IdemState m k} {Z : ℕ → ℕ}

/-- The lists with a term in a piece are in the piece. -/
theorem IsPiece.inPiece {p : DualElement m k S} (hp : IsPiece x y Z p)
    {w : List (PureElement m k S)} (h : coeff (wordMap w) p ≠ 0) : InPiece x y Z w :=
  ⟨isWord_of_coeff h hp.1 hp.2.1, (funext (data_of_coeff_wordMap h)).trans hp.2.2⟩

/-- The combinations of the lists of a piece. -/
noncomputable def pieceSpace (x y : IdemState m k) (Z : ℕ → ℕ) :
    Submodule (ZMod 2) (List (PureElement m k S) →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {w | InPiece x y Z w}

/-- Membership in the combinations of a piece. -/
theorem mem_pieceSpace {u : List (PureElement m k S) →₀ ZMod 2} :
    u ∈ pieceSpace x y Z ↔ ∀ w, u w ≠ 0 → InPiece x y Z w :=
  ⟨fun h _ hw => h (Finsupp.mem_support_iff.2 hw),
    fun h w hw => h w (Finsupp.mem_support_iff.1 hw)⟩

/-- The bar differential keeps pieces. -/
theorem spread_barD_mem_pieceSpace {u : List (PureElement m k S) →₀ ZMod 2}
    (hu : u ∈ pieceSpace x y Z) : spread (barD mulCoef diffCoef) u ∈ pieceSpace x y Z := by
  refine mem_pieceSpace.2 fun w hw => ?_
  rw [spread_apply, Finsupp.sum_apply] at hw
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨hvw, hvZ⟩ := mem_pieceSpace.1 hu v (Finsupp.mem_support_iff.1 hv)
  have hmem : w ∈ (barD mulCoef diffCoef v).support :=
    Finsupp.mem_support_iff.2 fun e => hne (by simp [e])
  exact ⟨hvw.of_mem_barD hmem, (gradings_of_mem_barD hmem).1.trans hvZ⟩

/-- A combination comes from a functional on the algebra of the complementary states. -/
def IsImage (x y : IdemState m k) (Z : ℕ → ℕ) (u : List (PureElement m k S) →₀ ZMod 2) : Prop :=
  ∃ ψ : DualAlgebra m k S →ₗ[ZMod 2] ZMod 2,
    (∀ p, ψ (basisElem p) ≠ 0 → IsPiece x y Z p) ∧ ∀ w, u w = ψ (wordMap w)

/-- The combinations of a piece that agree there with a functional come from one. -/
theorem isImage_of_apply {u : List (PureElement m k S) →₀ ZMod 2} (hu : u ∈ pieceSpace x y Z)
    (Ψ : DualAlgebra m k S →ₗ[ZMod 2] ZMod 2) (hΨ : ∀ p, Ψ (basisElem p) ≠ 0 → p.left = x.compl)
    (h : ∀ w, InPiece x y Z w → u w = Ψ (wordMap w)) : IsImage x y Z u := by
  classical
  let ψ : DualAlgebra m k S →ₗ[ZMod 2] ZMod 2 :=
    extend fun p => if IsPiece x y Z p then Ψ (basisElem p) else 0
  have hψ : ∀ p, ψ (basisElem p) = if IsPiece x y Z p then Ψ (basisElem p) else 0 := fun p =>
    extend_basisElem _ p
  refine ⟨ψ, fun p hp => ?_, fun w => ?_⟩
  · rw [hψ] at hp
    by_contra hn
    exact hp (if_neg hn)
  · by_cases hw : InPiece x y Z w
    · rw [h w hw, ← sub_eq_zero, ← LinearMap.sub_apply]
      refine apply_eq_zero _ _ fun q hq => ?_
      rw [LinearMap.sub_apply, hψ, sub_eq_zero]
      by_cases h0 : Ψ (basisElem q) = 0
      · simp [h0]
      · rw [if_pos ⟨hΨ q h0, right_of_coeff hw.1.1 hq (hΨ q h0),
          (funext (data_of_coeff_wordMap hq)).symm.trans hw.2⟩]
    · rw [show u w = 0 from by_contra fun e => hw (mem_pieceSpace.1 hu w e)]
      refine (apply_eq_zero _ _ fun q hq => ?_).symm
      rw [hψ]
      exact if_neg fun hp => hw (hp.inPiece hq)

/-- A combination that comes from a functional lies in its piece. -/
theorem IsImage.mem {u : List (PureElement m k S) →₀ ZMod 2} (h : IsImage x y Z u) :
    u ∈ pieceSpace x y Z := by
  obtain ⟨ψ, hψ, hu⟩ := h
  refine mem_pieceSpace.2 fun w hw => by_contra fun hn => hw ?_
  rw [hu]
  exact apply_eq_zero ψ _ fun q hq => by_contra fun hne => hn ((hψ q hne).inPiece hq)

/-- Without weight every combination of the piece comes from a functional. -/
theorem isImage_of_weight_zero {u : List (PureElement m k S) →₀ ZMod 2}
    (hu : u ∈ pieceSpace x y Z) (hZ : ∀ t, Z t = 0) : IsImage x y Z u := by
  refine isImage_of_apply hu (u [] • coeffAt (PureElement.idem x.compl)) (fun p hp => ?_)
    fun w hw => ?_
  · by_contra hn
    refine hp ?_
    simp only [LinearMap.smul_apply, coeffAt_apply, coeff_eq, toFinsupp_basisElem, smul_eq_mul]
    rw [Finsupp.single_eq_of_ne fun e => hn (by rw [← e]; rfl), mul_zero]
  · obtain rfl : w = [] := by
      have h := length_le_listSize hw.1.2
      rw [listSize_eq_sum, Finset.sum_eq_zero fun t _ => by rw [hw.2, hZ]] at h
      exact List.length_eq_zero_iff.1 (by omega)
    have h1 : coeff (1 : DualAlgebra m k S) (PureElement.idem x.compl) = 1 := by
      classical
      rw [one_def, coeff_eq, map_sum, Finsupp.finsetSum_apply,
        Finset.sum_eq_single x.compl (fun s _ hs => ?_) (by simp), toFinsupp_basisElem,
        Finsupp.single_eq_same]
      rw [toFinsupp_basisElem, Finsupp.single_eq_of_ne]
      exact fun e => hs (congrArg PureElement.left e).symm
    simp [wordMap, h1]

/-- The empty list has no bar differential into it or out of it. -/
theorem spread_barD_apply_nil (u : List (PureElement m k S) →₀ ZMod 2) :
    spread (barD mulCoef diffCoef) u [] = 0 := by
  rw [spread_apply, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  cases w with
  | nil => simp [barD, dList, pList]
  | cons a w =>
    simp only [Finsupp.smul_apply]
    rw [barD_cons]
    cases w <;> simp [front, mapDomain_of_notMem_range]

open Classical in
/-- Sums over lists of letters by their first entry. -/
theorem sum_letterLists_succ {M : Type*} [AddCommMonoid M] (N : ℕ)
    (F : List (PureElement m k S) → M) :
    ∑ w ∈ DualBasis.letterLists (N + 1), F w =
      F [] + ∑ a ∈ letters, ∑ w ∈ DualBasis.letterLists N, F (a :: w) := by
  rw [DualBasis.letterLists, Finset.sum_insert (by simp), Finset.sum_image
    (fun p _ q _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2), Finset.sum_product]

/-- The differential of a product of partners: the lists that have the given one in their bar
differential. -/
theorem differential_wordMap : ∀ (v : List (PureElement m k S)) {N : ℕ}, v.length < N →
    ∑ w ∈ DualBasis.letterLists N, barD mulCoef diffCoef w v • wordMap w =
      differential (wordMap v)
  | [], N, _ => by
    have hd : ∀ s, differential (basisElem (PureElement.idem s : DualElement m k S)) = 0 :=
      fun s => by simp [differential_basisElem, PureElement.idem]
    rw [show wordMap ([] : List (PureElement m k S)) = 1 from rfl, one_def, map_sum,
      Finset.sum_eq_zero fun s _ => hd s]
    refine Finset.sum_eq_zero fun w _ => ?_
    have := spread_barD_apply_nil (single w 1)
    rw [spread_single] at this
    rw [this, zero_smul]
  | c :: r, 0, h => absurd h (Nat.not_lt_zero _)
  | c :: r, N + 1, h => by
    classical
    have hr : r.length < N := by simpa using h
    have hnil : barD mulCoef diffCoef ([] : List (PureElement m k S)) = 0 := by
      simp [barD, dList, pList]
    have hfront : ∀ a, ∀ w ∈ DualBasis.letterLists (m := m) (k := k) (S := S) N,
        front mulCoef a w (c :: r) = ∑ b ∈ letters, if w = b :: r then mulCoef a b c else 0 := by
      intro a w hw
      cases w with
      | nil => simp [front]
      | cons b s =>
        rw [Finset.sum_eq_single b (fun e _ he => if_neg fun h => he (List.cons.inj h).1.symm)
          (fun h => absurd (mem_letters.2 ((DualBasis.mem_letterLists.1 hw).2 b
            List.mem_cons_self)) h), front]
        split_ifs with hs
        · rw [(List.cons.inj hs).2]
          exact mapDomain_apply (fun _ _ h => (List.cons.inj h).1) _ c
        · exact mapDomain_of_notMem_range _ _ fun ⟨e, he⟩ =>
            hs (by rw [(List.cons.inj he).2])
    have hval : ∀ a, ∀ w ∈ DualBasis.letterLists (m := m) (k := k) (S := S) N,
        barD mulCoef diffCoef (a :: w) (c :: r) = (if w = r then diffCoef a c else 0) +
          (if a = c then barD mulCoef diffCoef w r else 0) +
            ∑ b ∈ letters, if w = b :: r then mulCoef a b c else 0 := by
      intro a w hw
      rw [barD_cons, Finsupp.add_apply, Finsupp.add_apply, hfront a w hw]
      congr 2
      · split_ifs with hs
        · rw [hs]
          exact mapDomain_apply (fun _ _ h => (List.cons.inj h).1) _ c
        · exact mapDomain_of_notMem_range _ _ fun ⟨e, he⟩ => hs (List.cons.inj he).2
      · split_ifs with hs
        · rw [hs]
          exact mapDomain_apply List.cons_injective _ r
        · exact mapDomain_of_notMem_range _ _ fun ⟨e, he⟩ => hs (List.cons.inj he).1
    have hzero : ∀ v : List (PureElement m k S), v ∉ DualBasis.letterLists N → v.length ≤ N →
        wordMap v = 0 := fun v hv hl => by_contra fun h0 =>
      hv (DualBasis.mem_letterLists.2 ⟨hl, forall_isLetter_of_wordMap_ne_zero h0⟩)
    have h1 : ∀ a, ∑ w ∈ DualBasis.letterLists N,
        (if w = r then diffCoef a c else 0) • (letterMap a * wordMap w) =
          coeff (differential (basisElem a)) c • (letterMap a * wordMap r) := fun a => by
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · rw [hzero r hm hr.le, mul_zero, smul_zero]
    have h3 : ∀ a b, ∑ w ∈ DualBasis.letterLists N,
        (if w = b :: r then mulCoef a b c else 0) • (letterMap a * wordMap w) =
          coeff (basisElem a * basisElem b) c • (letterMap a * (letterMap b * wordMap r)) :=
      fun a b => by
      rw [← wordMap_cons]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', mul_def, mulHom_basisElem]
      split_ifs with hm
      · rfl
      · rw [hzero _ hm (by simpa using hr), map_zero, smul_zero]
    rw [sum_letterLists_succ, hnil, Finsupp.coe_zero, Pi.zero_apply, zero_smul, zero_add]
    calc ∑ a ∈ letters, ∑ w ∈ DualBasis.letterLists N,
          barD mulCoef diffCoef (a :: w) (c :: r) • wordMap (a :: w)
        = ∑ a ∈ letters, (coeff (differential (basisElem a)) c • (letterMap a * wordMap r) +
            (if a = c then letterMap a * differential (wordMap r) else 0) +
            ∑ b ∈ letters,
              coeff (basisElem a * basisElem b) c • (letterMap a * (letterMap b * wordMap r))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_congr rfl fun w hw => by
            rw [hval a w hw, add_smul, add_smul, Finset.sum_smul, wordMap_cons]]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (t := letters),
            h1 a, Finset.sum_congr rfl fun b _ => h3 a b]
          congr 2
          by_cases hac : a = c
          · simp only [if_pos hac, ← differential_wordMap r hr, Finset.mul_sum, mul_smul']
          · simp [hac]
      _ = differential (letterMap c) * wordMap r + letterMap c * differential (wordMap r) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            differential_letterMap c, add_mul, Finset.sum_mul, Finset.sum_mul,
            Finset.sum_product]
          simp only [SliceAlgebra.smul_mul', mul_assoc]
          rw [add_right_comm]
          congr 1
          split_ifs with hc
          · rfl
          · rw [letterMap_of_not_isLetter fun h' => hc (mem_letters.2 h'), zero_mul]
      _ = differential (wordMap (c :: r)) := by rw [wordMap_cons, differential_mul]

/-- The bar differential of a combination that comes from a functional. -/
theorem spread_barD_image {u : List (PureElement m k S) →₀ ZMod 2}
    {ψ : DualAlgebra m k S →ₗ[ZMod 2] ZMod 2} (hu : ∀ w, u w = ψ (wordMap w))
    (v : List (PureElement m k S)) :
    spread (barD mulCoef diffCoef) u v = ψ (differential (wordMap v)) := by
  classical
  set N := u.support.sup List.length + v.length + 1
  have hsub : u.support ⊆ DualBasis.letterLists N := fun w hw => by
    refine DualBasis.mem_letterLists.2 ⟨?_, forall_isLetter_of_wordMap_ne_zero fun h0 => ?_⟩
    · exact (Finset.le_sup (f := List.length) hw).trans (by omega)
    · exact Finsupp.mem_support_iff.1 hw (by rw [hu, h0, map_zero])
  rw [← differential_wordMap v (show v.length < N by omega), map_sum, spread_apply,
    Finsupp.sum_apply, Finsupp.sum_of_support_subset u hsub _ (by simp)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, ← hu, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- A combination of the dual basis with the values of a functional gives its combination of
lists. -/
theorem spread_incl_apply {ψ : DualAlgebra m k S →ₗ[ZMod 2] ZMod 2}
    (hψ : ∀ p, ψ (basisElem p) ≠ 0 → IsPiece x y Z p) {μ : DualBasis m k S →₀ ZMod 2}
    (hμ : ∀ ξ, μ ξ ≠ 0 → IsPiece x y Z ξ.elem)
    (h : ∀ ξ, IsPiece x y Z ξ.elem → μ ξ = ψ (basisElem ξ.elem))
    (w : List (PureElement m k S)) :
    spread DualBasis.incl μ w = ψ (wordMap w) := by
  classical
  rw [spread_apply, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.smul_apply, smul_eq_mul, DualBasis.incl_apply]
  by_cases hw : ∃ p, IsPiece x y Z p ∧ coeff (wordMap w) p ≠ 0
  · obtain ⟨p, hp, hc⟩ := hw
    have hword := (hp.inPiece hc).1
    set ξ₀ : DualBasis m k S := ⟨x, y, p, hp.1, hp.2.1, w, hword, hc⟩
    rw [apply_wordMap ψ hc fun q hq => (hψ q hq).1.trans hp.1.symm, ← h ξ₀ hp,
      Finset.sum_eq_single ξ₀]
    · rw [if_pos hword, coeff_wordMap_eq_one hc, mul_one]
    · intro η hη hne
      have hpη := hμ η (Finsupp.mem_support_iff.1 hη)
      split_ifs with hwη
      · rw [show coeff (wordMap w) η.elem = 0 from by_contra fun e => hne (DualBasis.ext
          (eq_of_coeff e hc (hpη.1.trans hp.1.symm))), mul_zero]
      · exact mul_zero _
    · intro h0
      rw [Finsupp.notMem_support_iff.1 h0, zero_mul]
  · rw [apply_eq_zero ψ _ fun q hq => by_contra fun hne => hw ⟨q, hψ q hne, hq⟩]
    refine Finset.sum_eq_zero fun η hη => ?_
    split_ifs with hwη
    · rw [show coeff (wordMap w) η.elem = 0 from
        by_contra fun e => hw ⟨_, hμ η (Finsupp.mem_support_iff.1 hη), e⟩, mul_zero]
    · exact mul_zero _

end BorderedKnot.Duality
