/-
The words modulo those of the dual basis are acyclic.
-/
import Canon.Lemmas.BorderedKnot.Duality.KoszulAcyclic
import Canon.Lemmas.BorderedKnot.Duality.WordImage

/-!
# The words modulo those of the dual basis are acyclic

A combination of lists, read by their last entries, matches an element of the Koszul complex when
its rows are the values of that element at the products of the partners; the two differentials
then agree.  Lists that end at an idempotent contract the bar construction, and the Koszul complex
is acyclic, so a combination with a matched differential becomes matched after adding a boundary.
By induction on the weight, a combination of a piece whose differential comes from a functional
itself comes from one, up to a boundary.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.exists_isImage_add_barD`: the acyclicity.
-/

namespace BorderedKnot.Duality

open SliceAlgebra PureElement Finsupp DAOperations Coefficients DD

variable {m k : ℕ} {S : Finset ℕ} {x y : IdemState m k} {Z : ℕ → ℕ}

/-- The level of a value: it rises along derivatives and along products with weight. -/
def valueLevel (a : PureElement m k S) : ℕ :=
  (m + 1) * a.size - a.gens.card

/-- A derivative rises in level. -/
theorem valueLevel_lt_of_deriv {a c : PureElement m k S} {j : ℕ} (h : deriv j a = some c) :
    valueLevel a < valueLevel c := by
  obtain ⟨hj, -, -, -, hg⟩ := data_of_deriv h
  have hsize : c.size = a.size := Finset.sum_congr rfl fun t _ => (of_deriv_eq_some h).2.2 t
  have h0 : a.size ≠ 0 := fun h0 => by
    rw [size_eq_zero_iff.1 h0] at hj
    simp [PureElement.idem] at hj
  have := gens_card_lt_size h0
  have := Finset.card_erase_add_one hj
  have : a.size ≤ (m + 1) * a.size := Nat.le_mul_of_pos_left _ m.succ_pos
  simp only [valueLevel, hsize, hg]
  omega

/-- A product with weight in front rises in level. -/
theorem valueLevel_lt_of_mul {a b c : PureElement m k S} (h : mul b a = some c)
    (hb : b.size ≠ 0) : valueLevel a < valueLevel c := by
  have hsize : c.size = b.size + a.size := by
    simp only [PureElement.size, ← Finset.sum_add_distrib, totalWeight_mul h]
  have hcard : ∀ p : PureElement m k S, p.gens.card ≤ m := fun p =>
    (Finset.card_le_card fun _ h => (Finset.mem_inter.1 (p.gens_subset h)).2).trans_eq (by simp)
  have := hcard c
  have : (m + 1) * 1 ≤ (m + 1) * b.size := Nat.mul_le_mul_left _ (by omega)
  simp only [valueLevel, hsize, Nat.mul_add]
  omega

/-- Derivatives only see lower levels. -/
theorem coeff_differential_congr {X Y : SliceAlgebra m k S} {c : PureElement m k S}
    (h : ∀ a, valueLevel a < valueLevel c → coeff X a = coeff Y a) :
    coeff (differential X) c = coeff (differential Y) c := by
  rw [← sub_eq_zero, ← coeffAt_apply, ← coeffAt_apply, ← map_sub, ← map_sub]
  refine apply_eq_zero (coeffAt c ∘ₗ differential) _ fun a ha => by_contra fun hne => ha ?_
  rw [LinearMap.comp_apply, coeffAt_apply] at hne
  obtain ⟨j, hj⟩ := exists_deriv_of_coeff hne
  have := h a (valueLevel_lt_of_deriv hj)
  simp_all [coeff_eq]

/-- Products with weight in front only see lower levels. -/
theorem coeff_basisElem_mul_congr {X Y : SliceAlgebra m k S} {b c : PureElement m k S}
    (hb : b.size ≠ 0) (h : ∀ a, valueLevel a < valueLevel c → coeff X a = coeff Y a) :
    coeff (basisElem b * X) c = coeff (basisElem b * Y) c := by
  rw [← sub_eq_zero, ← coeffAt_apply, ← coeffAt_apply, ← map_sub, mul_def, mul_def, ← map_sub]
  refine apply_eq_zero (coeffAt c ∘ₗ mulHom (basisElem b)) _ fun a ha => by_contra fun hne => ha ?_
  rw [LinearMap.comp_apply, coeffAt_apply, ← mul_def] at hne
  have := h a (valueLevel_lt_of_mul (mul_of_coeff hne) hb)
  simp_all [coeff_eq]

/-- A letter has size. -/
theorem size_ne_zero_of_isLetter {b : PureElement m k S} (hb : b.IsLetter) : b.size ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ := exists_totalWeight_ne_zero hb
  rw [size_eq_zero_iff.1 h0] at ht
  exact ht ((idem_gradings b.left).2.2 t)

/-- The product of no partners and one more. -/
theorem wordMap_append_singleton (w : List (PureElement m k S)) (b : PureElement m k S) :
    wordMap (w ++ [b]) = wordMap w * letterMap b := by
  simp [wordMap]

/-- The blocks are closed under sums. -/
theorem InBlock.add {f g : Koszul m k S} (hf : InBlock x y Z f) (hg : InBlock x y Z g) :
    InBlock x y Z (f + g) := fun p hp => by
  by_cases h : entry f p = 0
  · exact hg p fun e => hp (by rw [entry_add, h, e, add_zero])
  · exact hf p h

/-- An element of a block vanishes at the other states. -/
theorem InBlock.eq_zero_of_left {f : Koszul m k S} (hf : InBlock x y Z f)
    {p : DualElement m k S} (hp : p.left ≠ x.compl) : f (basisElem p) = 0 :=
  toFinsupp.injective (Finsupp.ext fun a => by
    rw [map_zero, Finsupp.zero_apply, ← coeff_eq]
    exact by_contra fun h => hp (hf (p, a) h).left_eq)

/-- The element with given functionals at given values. -/
noncomputable def ofValues (A : Finset (PureElement m k S))
    (ψ : PureElement m k S → DualAlgebra m k S →ₗ[ZMod 2] ZMod 2) : Koszul m k S :=
  ∑ a ∈ A, (ψ a).smulRight (basisElem a)

open Classical in
/-- The coefficients of an element given by functionals. -/
theorem coeff_ofValues (A : Finset (PureElement m k S))
    (ψ : PureElement m k S → DualAlgebra m k S →ₗ[ZMod 2] ZMod 2) (η : DualAlgebra m k S)
    (c : PureElement m k S) :
    coeff (ofValues A ψ η) c = if c ∈ A then ψ c η else 0 := by
  simp [ofValues, LinearMap.sum_apply, coeff_eq, Finsupp.single_apply]

/-- An element given by functionals on the pieces lies in the block. -/
theorem inBlock_ofValues {A : Finset (PureElement m k S)}
    {ψ : PureElement m k S → DualAlgebra m k S →ₗ[ZMod 2] ZMod 2}
    (h : ∀ a ∈ A, ∀ p, ψ a (basisElem p) ≠ 0 → IsBlockPair x y Z (p, a)) :
    InBlock x y Z (ofValues A ψ) := fun p hp => by
  classical
  simp only [entry, coeff_ofValues] at hp
  split_ifs at hp with ha
  · exact h _ ha _ hp
  · exact absurd rfl hp

/-- The rows of a combination of lists are the values of an element of the Koszul complex at the
products of partners. -/
def Matches (l : List (PureElement m k S) →₀ ZMod 2) (f : Koszul m k S) : Prop :=
  l [] = 0 ∧ ∀ w, row w l = f (wordMap w)

/-- The coefficients of a matched combination. -/
theorem Matches.apply {l : List (PureElement m k S) →₀ ZMod 2} {f : Koszul m k S}
    (h : Matches l f) (w : List (PureElement m k S)) (a : PureElement m k S) :
    l (w ++ [a]) = coeff (f (wordMap w)) a := by
  rw [← h.2, coeff_row]

/-- Matched combinations from their coefficients. -/
theorem matches_of_apply {l : List (PureElement m k S) →₀ ZMod 2} {f : Koszul m k S}
    (h0 : l [] = 0) (h : ∀ w a, l (w ++ [a]) = coeff (f (wordMap w)) a) : Matches l f :=
  ⟨h0, fun w => toFinsupp.injective (Finsupp.ext fun a => by
    rw [← coeff_eq, ← coeff_eq, coeff_row, h])⟩

open Classical in
/-- The differentials of matched combinations match. -/
theorem Matches.barD {l : List (PureElement m k S) →₀ ZMod 2} {f : Koszul m k S}
    (h : Matches l f) : Matches (spread (barD mulCoef diffCoef) l) (dKoszul f) := by
  refine matches_of_apply (spread_barD_apply_nil l) fun v c => ?_
  rw [spread_barD_append (letters ∪ l.support.biUnion List.toFinset) l fun u hu b hb =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, List.mem_toFinset.2 hb⟩)]
  rw [spread_barD_image (ψ := coeffAt c ∘ₗ f) fun w => by
      rw [comp_apply, h.apply]; rfl,
    dKoszul_apply]
  simp only [h.2, LinearMap.comp_apply, coeffAt_apply, wordMap_append_singleton]
  simp only [coeff_eq, map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply]
  rw [add_comm ((toFinsupp (f (differential (wordMap v)))) c)]
  refine congrArg _ (Finset.sum_subset Finset.subset_union_left fun b _ hb => ?_).symm
  rw [letterMap_of_not_isLetter fun h => hb (mem_letters.2 h)]
  simp

/-- A combination of lists of words with one more entry. -/
def IsLifted (x y : IdemState m k) (Z : ℕ → ℕ) (l : List (PureElement m k S) →₀ ZMod 2) : Prop :=
  ∀ u, l u ≠ 0 → ∃ w a, u = w ++ [a] ∧ IsWord x w a.left ∧ a.right = y ∧ inputWeight u = Z

/-- Lifted combinations are closed under sums. -/
theorem IsLifted.add {l l' : List (PureElement m k S) →₀ ZMod 2} (h : IsLifted x y Z l)
    (h' : IsLifted x y Z l') : IsLifted x y Z (l + l') := fun u hu => by
  by_cases h0 : l u = 0
  · exact h' u fun e => hu (by simp [h0, e])
  · exact h u h0

/-- The words of a piece are lifted when the weight is not zero. -/
theorem isLifted_of_mem {v : List (PureElement m k S) →₀ ZMod 2} (hv : v ∈ pieceSpace x y Z)
    (hZ : ∃ t, Z t ≠ 0) : IsLifted x y Z v := fun u hu => by
  obtain ⟨hw, hwZ⟩ := mem_pieceSpace.1 hv u hu
  rcases List.eq_nil_or_concat u with rfl | ⟨w, a, rfl⟩
  · obtain ⟨t, ht⟩ := hZ
    exact absurd (congrFun hwZ t).symm ht
  · rw [List.concat_eq_append] at hw hwZ ⊢
    obtain ⟨z, h1, h2, -⟩ := hw.split
    exact ⟨w, a, rfl, h2.1.symm ▸ h1, h2.2, hwZ⟩

/-- The bar differential keeps lifted combinations. -/
theorem IsLifted.barD {l : List (PureElement m k S) →₀ ZMod 2} (h : IsLifted x y Z l) :
    IsLifted x y Z (spread (Coefficients.barD mulCoef diffCoef) l) := by
  classical
  intro u hu
  rw [spread_apply, Finsupp.sum_apply] at hu
  obtain ⟨u₀, hu₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  obtain ⟨w, a, rfl, hw, ha, hZ⟩ := h u₀ (Finsupp.mem_support_iff.1 hu₀)
  have hbar : Coefficients.barD mulCoef diffCoef (w ++ [a]) u ≠ 0 := fun e => hne (by simp [e])
  have hweight := ((gradings_of_mem_barD (Finsupp.mem_support_iff.2 hbar)).1).trans hZ
  rcases List.eq_nil_or_concat u with rfl | ⟨v, c, rfl⟩
  · exact absurd (by simpa using spread_barD_apply_nil (single (w ++ [a]) 1)) hbar
  rw [List.concat_eq_append] at hbar hweight ⊢
  refine ⟨v, c, rfl, ?_⟩
  suffices IsWord x v c.left ∧ c.right = y from ⟨this.1, this.2, hweight⟩
  rw [barD_append_apply w.toFinset w (fun b hb => List.mem_toFinset.2 hb)] at hbar
  by_contra hno
  refine hbar ?_
  rw [Finset.sum_eq_zero fun b _ => ite_eq_right_iff.2 fun e => by_contra fun hm => hno ?_,
    ite_eq_right_iff.2 fun e => by_contra fun hm => hno ?_,
    ite_eq_right_iff.2 fun e => by_contra fun hm => hno ?_, add_zero, add_zero]
  · subst e
    rw [diffCoef, ← coeff_eq] at hm
    obtain ⟨j, hj⟩ := exists_deriv_of_coeff hm
    obtain ⟨h1, h2, -⟩ := of_deriv_eq_some hj
    exact ⟨h1 ▸ hw, h2.trans ha⟩
  · subst e
    exact ⟨hw.of_mem_barD (Finsupp.mem_support_iff.2 hm), ha⟩
  · subst e
    obtain ⟨-, -, h1, h2, -⟩ :=
      of_mul_eq_some (mul_of_mem_mulCoef (Finsupp.mem_support_iff.2 hm))
    obtain ⟨z, hz, hb⟩ := hw.split
    exact ⟨(show c.left = z from h1.trans hb.1.1) ▸ hz, h2.trans ha⟩

open Classical in
/-- The contraction of lifted lists: an idempotent after a word. -/
noncomputable def cap (y : IdemState m k) (u : List (PureElement m k S)) :
    List (PureElement m k S) →₀ ZMod 2 :=
  if ∀ a ∈ u, a.size ≠ 0 then single (u ++ [PureElement.idem y]) 1 else 0

/-- An idempotent at the end of the words of a piece. -/
theorem spread_barD_append_idem {w : List (PureElement m k S)} (hw : IsWord x w y)
    (hne : w ≠ []) :
    barD mulCoef diffCoef (w ++ [PureElement.idem y]) =
      mapDomain (· ++ [PureElement.idem y]) (barD mulCoef diffCoef w) + single w 1 := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w, b, rfl⟩
  · exact absurd rfl hne
  rw [List.concat_eq_append] at hw ⊢
  obtain ⟨z, -, hb⟩ := hw.split
  have hd : diffCoef (PureElement.idem y : PureElement m k S) = 0 := by
    simp [diffCoef, differential_basisElem, PureElement.idem]
  have hbe : mulCoef b (PureElement.idem y) = single b 1 := by
    rw [mulCoef, SliceAlgebra.mul_idem, if_pos (show b.right = y from hb.1.2), ofOption,
      toFinsupp_basisElem]
  rw [List.append_assoc, List.cons_append, List.nil_append, barD_append_pair, hd, hbe]
  simp

/-- The contraction. -/
theorem spread_barD_cap {u w : List (PureElement m k S)} {a : PureElement m k S}
    (hu : u = w ++ [a]) (hw : IsWord x w a.left) (ha : a.right = y) (hweight : inputWeight u = Z)
    (hZ : ∃ t, Z t ≠ 0) :
    spread (barD mulCoef diffCoef) (cap y u) + spread (cap y) (barD mulCoef diffCoef u) =
      single u 1 := by
  classical
  subst hu
  by_cases ha0 : a.size = 0
  · have hid := size_eq_zero_iff.1 ha0
    have hy : a.left = y := by rw [← ha, congrArg PureElement.right hid]; rfl
    rw [hy] at hid hw
    subst hid
    have hwne : w ≠ [] := fun e => by
      obtain ⟨t, ht⟩ := hZ
      rw [← hweight, e] at ht
      simp [inputWeight, (idem_gradings y).2.2 t] at ht
    rw [cap, if_neg fun h => h _ (by simp) ha0, map_zero, zero_add,
      spread_barD_append_idem hw hwne, map_add, spread_mapDomain, spread_single,
      spread_eq_zero (f := fun v => cap y (v ++ [PureElement.idem y]))
        (fun v _ => if_neg fun h => h _ (by simp) ha0), zero_add, cap, if_pos hw.2]
  · have hword : IsWord x (w ++ [a]) y := by
      refine ⟨composable_append_iff.2 ⟨a.left, hw.1, rfl, ha⟩, fun b hb => ?_⟩
      rcases List.mem_append.1 hb with hb | hb
      · exact hw.2 b hb
      · rwa [List.mem_singleton.1 hb]
    rw [cap, if_pos hword.2, spread_single, spread_barD_append_idem hword (by simp),
      spread_congr (f := cap y) (g := fun v => single (v ++ [PureElement.idem y]) 1) fun v hv =>
        if_pos (hword.of_mem_barD hv).2, ← mapDomain_eq_spread, add_right_comm,
      ZModModule.add_self, zero_add]

/-- A lifted cycle is a boundary. -/
theorem IsLifted.exists_eq_barD {l : List (PureElement m k S) →₀ ZMod 2} (h : IsLifted x y Z l)
    (hZ : ∃ t, Z t ≠ 0) (hd : spread (Coefficients.barD mulCoef diffCoef) l = 0) :
    ∃ q, IsLifted x y Z q ∧ spread (Coefficients.barD mulCoef diffCoef) q = l := by
  classical
  refine ⟨spread (cap y) l, fun u hu => ?_, ?_⟩
  · rw [spread_apply, Finsupp.sum_apply] at hu
    obtain ⟨u₀, hu₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨w, a, rfl, hw, ha, hwZ⟩ := h u₀ (Finsupp.mem_support_iff.1 hu₀)
    simp only [Finsupp.smul_apply, smul_eq_mul, cap] at hne
    split_ifs at hne with hall
    · obtain rfl : w ++ [a] ++ [PureElement.idem y] = u :=
        by_contra fun e => hne (by rw [Finsupp.single_eq_of_ne (Ne.symm e), mul_zero])
      refine ⟨w ++ [a], _, rfl, ⟨composable_append_iff.2 ⟨a.left, hw.1, rfl, ha⟩, hall⟩, rfl, ?_⟩
      funext t
      rw [← hwZ, inputWeight_append (w ++ [a]), Pi.add_apply]
      simp [inputWeight, (idem_gradings y).2.2 t]
    · simp at hne
  · conv_rhs => rw [← Finsupp.sum_single l]
    calc spread (Coefficients.barD mulCoef diffCoef) (spread (cap y) l)
        = spread (Coefficients.barD mulCoef diffCoef) (spread (cap y) l) +
            spread (cap y) (spread (Coefficients.barD mulCoef diffCoef) l) := by
          rw [hd, map_zero, add_zero]
      _ = spread (fun u => single u 1) l := by
          rw [spread_spread, spread_spread, ← spread_add]
          refine spread_congr fun u hu => ?_
          obtain ⟨w, a, e, hw, ha, hwZ⟩ := h u (Finsupp.mem_support_iff.1 hu)
          exact spread_barD_cap e hw ha hwZ hZ
      _ = l.sum single := by simp [spread_apply]

/-- The lists of an element of a block. -/
theorem exists_matches_of_inBlock {g : Koszul m k S} (hg : InBlock x y Z g) :
    ∃ r, IsLifted x y Z r ∧ Matches r g := by
  classical
  let F : List (PureElement m k S) → ZMod 2 := fun u =>
    if h : u = [] then 0 else coeff (g (wordMap u.dropLast)) (u.getLast h)
  have hdata : ∀ w a, coeff (g (wordMap w)) a ≠ 0 →
      ∃ p, coeff (wordMap w) p ≠ 0 ∧ IsBlockPair x y Z (p, a) := fun w a h => by
    by_contra hno
    refine h (apply_eq_zero (coeffAt a ∘ₗ g) _ fun q hq => by_contra fun hne => hno ?_)
    exact ⟨q, hq, hg (q, a) hne⟩
  let T : Finset (List (PureElement m k S)) :=
    (DualBasis.letterLists (∑ t ∈ Finset.Icc 1 m, Z t) ×ˢ (block x y Z).image Prod.snd).image
      fun q => q.1 ++ [q.2]
  have hF : ∀ u, F u ≠ 0 → u ∈ T := fun u hu => by
    rcases List.eq_nil_or_concat u with rfl | ⟨w, a, rfl⟩
    · simp [F] at hu
    rw [List.concat_eq_append] at hu ⊢
    simp [F] at hu
    obtain ⟨p, hp, hpa⟩ := hdata w a hu
    refine Finset.mem_image.2 ⟨(w, a), Finset.mem_product.2 ⟨?_,
      Finset.mem_image.2 ⟨(p, a), mem_block.2 hpa, rfl⟩⟩, rfl⟩
    obtain ⟨hlen, hlet⟩ := DualBasis.mem_letterLists.1 (DualBasis.mem_letterLists_of_coeff hp)
    refine DualBasis.mem_letterLists.2 ⟨hlen.trans (Finset.sum_le_sum fun t _ => ?_), hlet⟩
    have := hpa.weight_eq t
    simp only at this
    omega
  refine ⟨Finsupp.onFinset T F hF, fun u hu => ?_,
    matches_of_apply (by simp [F]) fun w a => by simp [F]⟩
  rw [Finsupp.onFinset_apply] at hu
  rcases List.eq_nil_or_concat u with rfl | ⟨w, a, rfl⟩
  · simp [F] at hu
  rw [List.concat_eq_append] at hu ⊢
  simp [F] at hu
  obtain ⟨p, hp, hpa⟩ := hdata w a hu
  refine ⟨w, a, rfl, isWord_of_coeff hp hpa.left_eq hpa.middle, hpa.right_eq, ?_⟩
  funext t
  rw [inputWeight_append, Pi.add_apply, data_of_coeff_wordMap hp t, ← hpa.weight_eq t]
  simp [inputWeight]

/-- An element that vanishes on the products of partners lives on the stuck elements. -/
theorem exists_isStuck {G : Koszul m k S} (hG : InBlock x y Z G) (h0 : ∀ v, G (wordMap v) = 0)
    {p : DualElement m k S} {a : PureElement m k S} (h : entry G (p, a) ≠ 0) :
    ∃ t, IsStuck p t := by
  by_contra hns
  obtain ⟨w, -, hwc⟩ := exists_word_of_not_isStuck (hG _ h).left_eq (hG _ h).middle
    fun t ht => hns ⟨t, ht⟩
  refine h ?_
  rw [entry, ← apply_wordMap G hwc fun q hq => ?_, h0]
  · simp [coeff_eq]
  · rw [(hG _ h).left_eq]
    by_contra hne
    exact hq (hG.eq_zero_of_left hne)

/-- An element on the stuck elements vanishes on the products of partners. -/
theorem apply_wordMap_eq_zero {G : Koszul m k S}
    (h : ∀ p a, entry G (p, a) ≠ 0 → ∃ t, IsStuck p t) (v : List (PureElement m k S)) :
    G (wordMap v) = 0 :=
  apply_eq_zero G _ fun q hq => toFinsupp.injective (Finsupp.ext fun a => by
    rw [map_zero, Finsupp.zero_apply, ← coeff_eq]
    refine by_contra fun hne => ?_
    obtain ⟨t, ht⟩ := h q a hne
    exact not_isStuck_of_coeff_wordMap hq t ht)

/-- The differential keeps the elements that vanish on products of partners. -/
theorem dKoszul_wordMap_eq_zero {j : Koszul m k S} (h : ∀ v, j (wordMap v) = 0)
    (v : List (PureElement m k S)) : dKoszul j (wordMap v) = 0 := by
  rw [dKoszul_apply, h, map_zero, zero_add,
    ← differential_wordMap v (Nat.lt_succ_self v.length), map_sum,
    Finset.sum_eq_zero fun w _ => by rw [map_smul, h, smul_zero], zero_add]
  exact Finset.sum_eq_zero fun b _ => by rw [← wordMap_append_singleton, h, mul_zero]

/-- A cycle that vanishes on the products of partners is the boundary of such an element. -/
theorem exists_correction {F : Koszul m k S} (hF : InBlock x y Z F)
    (h0 : ∀ v, F (wordMap v) = 0) (hd : dKoszul F = 0) :
    ∃ j, InBlock x y Z j ∧ (∀ v, j (wordMap v) = 0) ∧ dKoszul j = F := by
  classical
  suffices ∀ n, ∃ j, InBlock x y Z j ∧ (∀ v, j (wordMap v) = 0) ∧
      ∀ p, entry (F + dKoszul j) p ≠ 0 → n ≤ valueLevel p.2 by
    obtain ⟨j, hj, hj0, hlev⟩ := this ((block (S := S) x y Z).sup (fun p => valueLevel p.2) + 1)
    refine ⟨j, hj, hj0, ext_entry fun p => ?_⟩
    have hz : entry (F + dKoszul j) p = 0 := by_contra fun hne => by
      have := hlev p hne
      have := Finset.le_sup (f := fun p => valueLevel p.2)
        (mem_block.2 ((hF.add hj.dKoszul) p hne))
      omega
    rw [entry_add] at hz
    exact (sub_eq_zero.1 ((ZModModule.sub_eq_add _ _).trans hz)).symm
  intro n
  induction n with
  | zero =>
    exact ⟨0, fun p h => absurd (by simp [entry, coeff_eq]) h, fun v => by simp,
      fun p _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨j, hj, hj0, hlev⟩ := ih
    set G := F + dKoszul j with hGdef
    have hG : InBlock x y Z G := hF.add hj.dKoszul
    have hG0 : ∀ v, G (wordMap v) = 0 := fun v => by
      rw [hGdef, LinearMap.add_apply, h0, dKoszul_wordMap_eq_zero hj0, add_zero]
    have hdG : dKoszul G = 0 := by rw [hGdef, map_add, hd, dKoszul_dKoszul, add_zero]
    have hlow : ∀ η a, valueLevel a < n → coeff (G η) a = 0 := fun η a ha =>
      apply_eq_zero (coeffAt a ∘ₗ G) η fun q _ => by_contra fun hne =>
        absurd (hlev (q, a) hne) (not_le.2 ha)
    set A := ((block (S := S) x y Z).image Prod.snd).filter (valueLevel · = n)
    have hA : ∀ c, valueLevel c = n → c ∉ A → ∀ p, entry G (p, c) = 0 := fun c hc hcA p =>
      by_contra fun hne => hcA (Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨(p, c), mem_block.2 (hG _ hne), rfl⟩, hc⟩)
    have hex : ∀ a ∈ A, ∃ ψ : DualAlgebra m k S →ₗ[ZMod 2] ZMod 2,
        (∀ p, ψ (basisElem p) ≠ 0 → IsBlockPair x y Z (p, a) ∧ ∃ t, IsStuck p t) ∧
          ψ ∘ₗ differential = coeffAt a ∘ₗ G := by
      intro a ha
      obtain ⟨ha', han⟩ := Finset.mem_filter.1 ha
      obtain ⟨⟨p₀, a'⟩, hp₀, rfl⟩ := Finset.mem_image.1 ha'
      refine exists_stuck_primitive (P := fun p => IsBlockPair x y Z (p, a')) (fun {v p q} h => ?_)
        (coeffAt a' ∘ₗ G) (fun p hp => ⟨hG (p, a') hp, exists_isStuck hG hG0 hp⟩) ?_
      · obtain ⟨h1, h2, h3⟩ := of_deriv_eq_some h
        exact ⟨fun ⟨e1, e2, e3, e4⟩ => ⟨h1.trans e1, h2.trans e2, e3, fun t => by rw [h3, e4]⟩,
          fun ⟨e1, e2, e3, e4⟩ => ⟨h1.symm.trans e1, h2.symm.trans e2, e3,
            fun t => by rw [← h3, e4]⟩⟩
      · refine ext_basisElem fun p => ?_
        have h := congrArg (fun X : Koszul m k S => coeff (X (basisElem p)) a') hdG
        simp only [dKoszul_apply, LinearMap.zero_apply, coeff_eq, map_zero, Finsupp.zero_apply,
          map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply] at h
        rw [← coeff_eq, coeff_differential_congr (Y := 0) fun e he =>
            (hlow _ e (han ▸ he)).trans (by simp [coeff_eq]),
          Finset.sum_eq_zero fun b hb => by
            rw [← coeff_eq, coeff_basisElem_mul_congr (Y := 0)
              (size_ne_zero_of_isLetter (mem_letters.1 hb)) fun e he =>
              (hlow _ e (han ▸ he)).trans (by simp [coeff_eq])]
            simp [coeff_eq]] at h
        simpa [coeff_eq] using h
    choose! ψ hψ hψd using hex
    have hJ : InBlock x y Z (ofValues A ψ) := inBlock_ofValues fun a ha p hp => (hψ a ha p hp).1
    have hJ0 : ∀ v, ofValues A ψ (wordMap v) = 0 := apply_wordMap_eq_zero fun p a hpa => by
      simp only [entry, coeff_ofValues] at hpa
      split_ifs at hpa with ha
      · exact (hψ a ha p hpa).2
      · exact absurd rfl hpa
    refine ⟨j + ofValues A ψ, hj.add hJ, fun v => by simp [hj0, hJ0], fun p hp => ?_⟩
    rw [map_add, ← add_assoc, ← hGdef] at hp
    by_contra hlt
    refine hp ?_
    obtain ⟨η, c⟩ := p
    simp only at hlt
    have hrow : ∀ ζ a, valueLevel a < valueLevel c → coeff (ofValues A ψ ζ) a = 0 :=
        fun ζ a ha => by
      rw [coeff_ofValues, if_neg fun hh => ?_]
      have := (Finset.mem_filter.1 hh).2
      omega
    rw [entry_add, entry, entry, dKoszul_apply]
    simp only [coeff_eq, map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply]
    rw [← coeff_eq (differential _), coeff_differential_congr (Y := 0) fun e he =>
        (hrow _ e he).trans (by simp [coeff_eq]),
      Finset.sum_eq_zero fun b hb => by
        rw [← coeff_eq, coeff_basisElem_mul_congr (Y := 0)
          (size_ne_zero_of_isLetter (mem_letters.1 hb)) fun e he =>
          (hrow _ e he).trans (by simp [coeff_eq])]
        simp [coeff_eq],
      ← coeff_eq (ofValues A ψ _), coeff_ofValues, ← coeff_eq]
    have hd0 : coeff (differential (0 : SliceAlgebra m k S)) c = 0 := by simp [coeff_eq]
    rw [hd0, zero_add, add_zero]
    rcases Nat.lt_or_ge (valueLevel c) n with hc | hc
    · rw [hlow _ c hc, if_neg fun hh => by have := (Finset.mem_filter.1 hh).2; omega, add_zero]
    have hc : valueLevel c = n := by omega
    split_ifs with hcA
    · have := LinearMap.congr_fun (hψd c hcA) (basisElem η)
      simp only [LinearMap.comp_apply, coeffAt_apply] at this
      rw [this, ZModModule.add_self]
    · rw [add_zero]
      exact hA c hc hcA η

/-- A combination whose differential is matched becomes matched after adding a boundary. -/
theorem exists_matches_add_barD {l : List (PureElement m k S) →₀ ZMod 2} {f : Koszul m k S}
    (hl : IsLifted x y Z l) (hf : InBlock x y Z f)
    (h : Matches (spread (barD mulCoef diffCoef) l) f) (hZ : ∃ t, Z t ≠ 0) :
    ∃ q g, IsLifted x y Z q ∧ InBlock x y Z g ∧
      Matches (l + spread (barD mulCoef diffCoef) q) g := by
  have h2 := h.barD
  rw [spread_spread_barD] at h2
  have h0 : ∀ v, dKoszul f (wordMap v) = 0 := fun v => by rw [← h2.2, map_zero]
  obtain ⟨j, hj, hj0, hjd⟩ := exists_correction hf.dKoszul h0 (dKoszul_dKoszul f)
  obtain ⟨g, hg, hgd⟩ := exists_eq_dKoszul (hf.add hj)
    (by rw [map_add, hjd, ZModModule.add_self]) hZ
  obtain ⟨r, hr, hrg⟩ := exists_matches_of_inBlock hg
  have hr2 := hrg.barD
  have hcycle : spread (barD mulCoef diffCoef) (l + r) = 0 := Finsupp.ext fun u => by
    rw [map_add, Finsupp.add_apply, Finsupp.zero_apply]
    rcases List.eq_nil_or_concat u with rfl | ⟨w, a, rfl⟩
    · rw [spread_barD_apply_nil, spread_barD_apply_nil, add_zero]
    · rw [List.concat_eq_append, h.apply, hr2.apply, hgd, LinearMap.add_apply, hj0, add_zero,
        ZModModule.add_self]
  obtain ⟨q, hq, hqe⟩ := (hl.add hr).exists_eq_barD hZ hcycle
  exact ⟨q, g, hq, hg, by rwa [hqe, ← add_assoc, ZModModule.add_self, zero_add]⟩

/-- At the lowest level present the bar differential only sees the beginnings. -/
theorem spread_barD_append_of_low {l : List (PureElement m k S) →₀ ZMod 2}
    {c : PureElement m k S} (hs : ∀ u b a, l (u ++ [b] ++ [a]) ≠ 0 → b.size ≠ 0)
    (hlow : ∀ w a, valueLevel a < valueLevel c → l (w ++ [a]) = 0)
    (v : List (PureElement m k S)) :
    spread (barD mulCoef diffCoef) l (v ++ [c]) =
      spread (barD mulCoef diffCoef) (comp c l) v := by
  classical
  rw [spread_barD_append (l.support.biUnion List.toFinset) l fun u hu b hb =>
      Finset.mem_biUnion.2 ⟨u, hu, List.mem_toFinset.2 hb⟩,
    coeff_differential_congr (X := row v l) (Y := 0) fun a ha => by
      rw [coeff_row, hlow v a ha]
      simp [coeff_eq],
    Finset.sum_eq_zero fun b _ => ?_]
  · simp [coeff_eq]
  · by_cases hb : b.size = 0
    · have : row (v ++ [b]) l = 0 := toFinsupp.injective (Finsupp.ext fun a => by
        rw [map_zero, Finsupp.zero_apply, ← coeff_eq, coeff_row]
        exact by_contra fun h => hs v b a h hb)
      simp [this, coeff_eq]
    · rw [coeff_basisElem_mul_congr (X := row (v ++ [b]) l) (Y := 0) hb fun a ha => by
        rw [coeff_row, hlow (v ++ [b]) a ha]
        simp [coeff_eq]]
      simp [coeff_eq]

/-- A combination of a piece whose differential is matched becomes matched after adding a
boundary, if the pieces of less weight are acyclic. -/
theorem exists_matches_of_mem {v : List (PureElement m k S) →₀ ZMod 2} {f : Koszul m k S}
    (IH : ∀ (z : IdemState m k) (Z' : ℕ → ℕ),
      ∑ t ∈ Finset.Icc 1 m, Z' t < ∑ t ∈ Finset.Icc 1 m, Z t →
      ∀ v : List (PureElement m k S) →₀ ZMod 2, v ∈ pieceSpace x z Z' →
        IsImage x z Z' (spread (barD mulCoef diffCoef) v) →
        ∃ u ∈ pieceSpace x z Z', IsImage x z Z' (v + spread (barD mulCoef diffCoef) u))
    (hv : v ∈ pieceSpace x y Z) (hf : InBlock x y Z f)
    (h : Matches (spread (barD mulCoef diffCoef) v) f) (hZ : ∃ t, Z t ≠ 0) :
    ∃ u ∈ pieceSpace x y Z, ∃ g, InBlock x y Z g ∧
      Matches (v + spread (barD mulCoef diffCoef) u) g := by
  classical
  suffices ∀ n, ∃ u ∈ pieceSpace x y Z, ∃ g, InBlock x y Z g ∧
      (∀ p, entry g p ≠ 0 → valueLevel p.2 < n) ∧ ∀ w a, valueLevel a < n →
        DFunLike.coe (v + spread (barD mulCoef diffCoef) u) (w ++ [a]) = coeff (g (wordMap w)) a by
    obtain ⟨u, hu, g, hg, -, hrow⟩ := this ((m + 1) * ∑ t ∈ Finset.Icc 1 m, Z t + 1)
    have hlev : ∀ a : PureElement m k S, (∀ t, a.totalWeight t ≤ Z t) →
        valueLevel a < (m + 1) * ∑ t ∈ Finset.Icc 1 m, Z t + 1 := fun a ha => by
      have : (m + 1) * a.size ≤ (m + 1) * ∑ t ∈ Finset.Icc 1 m, Z t :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun t _ => ha t)
      simp only [valueLevel]
      omega
    have hmem : v + spread (barD mulCoef diffCoef) u ∈ pieceSpace x y Z :=
      add_mem hv (spread_barD_mem_pieceSpace hu)
    refine ⟨u, hu, g, hg, matches_of_apply (by_contra fun h0 => ?_) fun w a => ?_⟩
    · obtain ⟨t, ht⟩ := hZ
      exact ht (congrFun (mem_pieceSpace.1 hmem [] h0).2 t).symm
    · by_cases hla : ∀ t, a.totalWeight t ≤ Z t
      · exact hrow w a (hlev a hla)
      · rw [show DFunLike.coe (v + spread (barD mulCoef diffCoef) u) (w ++ [a]) = 0 from
          by_contra fun h0 =>
          hla fun t => ?_, show coeff (g (wordMap w)) a = 0 from
            apply_eq_zero (coeffAt a ∘ₗ g) _ fun q _ => by_contra fun h0 => hla fun t => ?_]
        · have := (hg (q, a) h0).weight_eq t
          simp only at this
          omega
        · rw [← (mem_pieceSpace.1 hmem _ h0).2, inputWeight_append, Pi.add_apply]
          simp [inputWeight]
  intro n
  induction n with
  | zero =>
    exact ⟨0, zero_mem _, 0, fun p h => absurd (by simp [entry, coeff_eq]) h,
      fun p h => absurd (by simp [entry, coeff_eq]) h, fun w a h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨u, hu, g, hg, hgn, hrow⟩ := ih
    set l := v + spread (barD mulCoef diffCoef) u with hldef
    have hmem : l ∈ pieceSpace x y Z := add_mem hv (spread_barD_mem_pieceSpace hu)
    have hdl : spread (barD mulCoef diffCoef) l = spread (barD mulCoef diffCoef) v := by
      rw [hldef, map_add, spread_spread_barD, add_zero]
    have hlast : ∀ w a, l (w ++ [a]) ≠ 0 → a.right = y ∧ a.size ≠ 0 ∧
        (∀ t, a.totalWeight t ≤ Z t) ∧ InPiece x a.left (fun t => Z t - a.totalWeight t) w := by
      intro w a hwa
      obtain ⟨hword, hwZ⟩ := mem_pieceSpace.1 hmem _ hwa
      obtain ⟨z, h1, ⟨h2, h3⟩, h4⟩ := hword.split
      have hsum : ∀ t, inputWeight w t + a.totalWeight t = Z t := fun t => by
        rw [← hwZ, inputWeight_append]
        simp [inputWeight]
      exact ⟨h3, h4 a List.mem_cons_self, fun t => by have := hsum t; omega, h2.symm ▸ h1,
        funext fun t => by have := hsum t; omega⟩
    set A := (l.support.biUnion List.toFinset).filter fun a => valueLevel a = n ∧ a.right = y ∧
      a.size ≠ 0 ∧ ∀ t, a.totalWeight t ≤ Z t
    have hA : ∀ w a, valueLevel a = n → a ∉ A → l (w ++ [a]) = 0 := fun w a ha haA =>
      by_contra fun hwa => by
        obtain ⟨h1, h2, h3, -⟩ := hlast w a hwa
        exact haA (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, Finsupp.mem_support_iff.2 hwa,
          by simp⟩, ha, h1, h2, h3⟩)
    have hex : ∀ a ∈ A, ∃ ua ∈ pieceSpace x a.left (fun t => Z t - a.totalWeight t),
        ∃ ψ : DualAlgebra m k S →ₗ[ZMod 2] ZMod 2,
          (∀ p, ψ (basisElem p) ≠ 0 →
            IsPiece x a.left (fun t => Z t - a.totalWeight t) p) ∧
          ∀ w, DFunLike.coe (comp a l + spread (barD mulCoef diffCoef) ua) w = ψ (wordMap w) := by
      intro a ha
      obtain ⟨-, han, har, ha0, haZ⟩ := Finset.mem_filter.1 ha
      have hva : comp a l ∈ pieceSpace x a.left (fun t => Z t - a.totalWeight t) :=
        mem_pieceSpace.2 fun w hw => (hlast w a hw).2.2.2
      obtain ⟨t₀, ht₀, ht₀'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha0
      refine IH a.left _ (Finset.sum_lt_sum (fun t _ => Nat.sub_le _ _)
        ⟨t₀, ht₀, by have := haZ t₀; omega⟩) _ hva ?_
      refine isImage_of_apply (spread_barD_mem_pieceSpace hva)
        (coeffAt a ∘ₗ (f + differential ∘ₗ g +
          ∑ b ∈ letters, mulHom (basisElem b) ∘ₗ g ∘ₗ mulHom.flip (letterMap b)))
        (fun p hp => by_contra fun hne => hp ?_) fun w hw => ?_
      · have hgb : ∀ b, g (mulHom (basisElem p) (letterMap b)) = 0 := fun b =>
          apply_eq_zero g _ fun q hq => hg.eq_zero_of_left fun hql => hne ?_
        · simp [LinearMap.sum_apply, hf.eq_zero_of_left hne, hg.eq_zero_of_left hne, hgb,
            coeff_eq]
        · obtain ⟨p', q', hp', -, hmul⟩ := exists_mul_of_coeff_ne_zero (hq : coeff
            (basisElem p * letterMap b) q ≠ 0)
          obtain rfl : p = p' := by_contra fun e => hp' (by
            rw [coeff_eq, toFinsupp_basisElem, Finsupp.single_eq_of_ne (Ne.symm e)])
          exact (of_mul_eq_some hmul).2.2.1.symm.trans hql
      · have heq : spread (barD mulCoef diffCoef) l (w ++ [a]) = coeff (f (wordMap w)) a := by
          rw [hdl, h.apply]
        rw [spread_barD_append (letters ∪ l.support.biUnion List.toFinset) l fun u hu b hb =>
            Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, List.mem_toFinset.2 hb⟩),
          coeff_differential_congr (Y := g (wordMap w)) fun e he => by
            rw [coeff_row, hrow w e (han ▸ he)],
          Finset.sum_congr rfl fun b _ => show coeff (basisElem b * row (w ++ [b]) l) a =
            coeff (basisElem b * g (wordMap w * letterMap b)) a from ?_] at heq
        · simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
            LinearMap.flip_apply, coeffAt_apply, ← mul_def, coeff_eq, map_add, map_sum] at heq ⊢
          rw [← heq, Finset.sum_subset (Finset.subset_union_left (s₁ := letters)
            (s₂ := l.support.biUnion List.toFinset)) fun b _ hb => ?_]
          · abel_nf
            simp [two_smul, ZModModule.add_self]
          · rw [letterMap_of_not_isLetter fun h => hb (mem_letters.2 h)]
            simp
        · by_cases hb0 : b.size = 0
          · have hrow0 : row (w ++ [b]) l = 0 := toFinsupp.injective (Finsupp.ext fun e => by
              rw [map_zero, Finsupp.zero_apply, ← coeff_eq, coeff_row]
              exact by_contra fun hne =>
                (mem_pieceSpace.1 hmem _ hne).1.2 b (by simp) hb0)
            rw [hrow0, letterMap_of_not_isLetter fun h => size_ne_zero_of_isLetter h hb0]
            simp
          · exact coeff_basisElem_mul_congr hb0 fun e he => by
              rw [coeff_row, hrow _ e (han ▸ he), wordMap_append_singleton]
    choose! ua hua ψ hψ hψu using hex
    have hgA : ∀ a ∈ A, mapDomain (· ++ [a]) (ua a) ∈ pieceSpace x y Z := fun a ha => by
      obtain ⟨-, -, har, ha0, haZ⟩ := Finset.mem_filter.1 ha
      refine mem_pieceSpace.2 fun w hw => ?_
      obtain ⟨w', hw', rfl⟩ : ∃ w', ua a w' ≠ 0 ∧ w' ++ [a] = w := by
        by_contra hno
        by_cases hrange : ∃ w', w' ++ [a] = w
        · obtain ⟨w', rfl⟩ := hrange
          exact hno ⟨w', by rwa [mapDomain_apply (List.append_left_injective [a])] at hw, rfl⟩
        · exact hw (mapDomain_of_notMem_range _ _ fun ⟨w', e⟩ => hrange ⟨w', e⟩)
      obtain ⟨hw1, hw2⟩ := mem_pieceSpace.1 (hua a ha) w' hw'
      refine ⟨⟨composable_append_iff.2 ⟨a.left, hw1.1, rfl, har⟩, fun b hb => ?_⟩,
        funext fun t => ?_⟩
      · rcases List.mem_append.1 hb with hb | hb
        · exact hw1.2 b hb
        · rwa [List.mem_singleton.1 hb]
      · rw [inputWeight_append, hw2]
        simp [inputWeight, Nat.sub_add_cancel (haZ t)]
    refine ⟨u + ∑ a ∈ A, mapDomain (· ++ [a]) (ua a), add_mem hu (sum_mem hgA),
      g + ofValues A ψ, hg.add (inBlock_ofValues fun a ha p hp => ?_), fun p hp => ?_,
      fun w c hc => ?_⟩
    · obtain ⟨-, -, har, -, haZ⟩ := Finset.mem_filter.1 ha
      obtain ⟨h1, h2, h3⟩ := hψ a ha p hp
      exact ⟨h1, h2, har, fun t => by rw [h3, Nat.sub_add_cancel (haZ t)]⟩
    · by_cases h0 : entry g p = 0
      · rw [entry_add, h0, zero_add, entry, coeff_ofValues] at hp
        split_ifs at hp with hpA
        · have := (Finset.mem_filter.1 hpA).2.1
          omega
        · exact absurd rfl hp
      · exact Nat.lt_succ_of_lt (hgn p h0)
    · have hterm : ∀ a ∈ A,
          spread (barD mulCoef diffCoef) (mapDomain (· ++ [a]) (ua a)) (w ++ [c]) =
            if a = c then spread (barD mulCoef diffCoef) (ua a) w else 0 := fun a ha => by
        have han := (Finset.mem_filter.1 ha).2.1
        rw [spread_barD_append_of_low (fun u b e hne =>
            (mem_pieceSpace.1 (hgA a ha) _ hne).1.2 b (by simp))
          fun u e he => mapDomain_of_notMem_range _ _ fun ⟨u', e'⟩ => ?_]
        · split_ifs with hac
          · subst hac
            refine congrArg (fun X => spread (barD mulCoef diffCoef) X w) (Finsupp.ext fun z => ?_)
            rw [comp_apply, mapDomain_apply (List.append_left_injective [a])]
          · rw [show comp c (mapDomain (· ++ [a]) (ua a)) = 0 from Finsupp.ext fun z =>
              mapDomain_of_notMem_range _ _ fun ⟨z', e'⟩ =>
                hac (by simpa using List.append_inj_right' e' rfl), map_zero, Finsupp.zero_apply]
        · obtain rfl : a = e := by simpa using List.append_inj_right' e' rfl
          omega
      rw [map_add (spread _) u, ← add_assoc, ← hldef, Finsupp.add_apply, map_sum,
        Finsupp.finsetSum_apply, Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        LinearMap.add_apply, coeff_eq (_ + _), map_add]
      rw [Finsupp.add_apply (toFinsupp _), ← coeff_eq, ← coeff_eq, coeff_ofValues]
      rcases Nat.lt_or_ge (valueLevel c) n with hlt | hge
      · have hcA : c ∉ A := fun hh => by have := (Finset.mem_filter.1 hh).2.1; omega
        rw [if_neg hcA, if_neg hcA, add_zero, add_zero]
        exact hrow w c hlt
      · have hg0 : coeff (g (wordMap w)) c = 0 :=
          apply_eq_zero (coeffAt c ∘ₗ g) _ fun q _ => by_contra fun h0 =>
            absurd (hgn (q, c) h0) (not_lt.2 hge)
        rw [hg0, zero_add]
        split_ifs with hcA
        · rw [← hψu c hcA w]
          rfl
        · rw [add_zero]
          exact hA w c (by omega) hcA

/-- Combinations of a piece with a differential that comes from a functional: up to a boundary
they come from one. -/
theorem exists_isImage_add_barD {v : List (PureElement m k S) →₀ ZMod 2}
    (hv : v ∈ pieceSpace x y Z) (hd : IsImage x y Z (spread (barD mulCoef diffCoef) v)) :
    ∃ u ∈ pieceSpace x y Z, IsImage x y Z (v + spread (barD mulCoef diffCoef) u) := by
  classical
  induction hn : ∑ t ∈ Finset.Icc 1 m, Z t using Nat.strong_induction_on
    generalizing y Z v with
  | _ n ih =>
    by_cases hZ : ∀ t, Z t = 0
    · exact ⟨0, zero_mem _, by simpa using isImage_of_weight_zero hv hZ⟩
    replace hZ : ∃ t, Z t ≠ 0 := not_forall.1 hZ
    obtain ⟨ψ, hψ, hψv⟩ := hd
    let F : Koszul m k S := ofValues letters fun b => ψ ∘ₗ mulHom.flip (letterMap b)
    have hF : ∀ η c, coeff (F η) c = ψ (η * letterMap c) := fun η c => by
      rw [coeff_ofValues]
      split_ifs with hc
      · rfl
      · rw [letterMap_of_not_isLetter fun h => hc (mem_letters.2 h), mul_zero, map_zero]
    have hFb : InBlock x y Z F := by
      refine inBlock_ofValues fun c hc p hp => ?_
      rw [LinearMap.comp_apply, LinearMap.flip_apply, ← mul_def] at hp
      by_contra hno
      refine hp (apply_eq_zero ψ _ fun q hq => by_contra fun hne => hno ?_)
      obtain ⟨p', u, hp', hu, hmul⟩ := exists_mul_of_coeff_ne_zero hq
      obtain rfl : p = p' := by_contra fun e => hp' (by
        rw [coeff_eq, toFinsupp_basisElem, Finsupp.single_eq_of_ne (Ne.symm e)])
      obtain ⟨h1, h2, h3⟩ := hψ q hne
      have hcu := (coeff_ofOption_eq_one hu).2
      obtain ⟨-, hul, hur, -, -⟩ := data_of_partner hcu
      obtain ⟨m1, -, m2, m3, -, -⟩ := of_mul_eq_some hmul
      refine ⟨m2.symm.trans h1, m1.trans hul,
        IdemState.compl_injective ((hur.symm.trans m3.symm).trans h2), fun t => ?_⟩
      rw [← h3, totalWeight_mul hmul, totalWeight_partner hcu]
    have hmatch : Matches (spread (barD mulCoef diffCoef) v) F :=
      matches_of_apply (spread_barD_apply_nil v) fun w c => by
        rw [hψv, hF, wordMap_append_singleton]
    obtain ⟨u₁, hu₁, g, hg, hu₁g⟩ := exists_matches_of_mem
      (fun z Z' hlt v' hv' hd' => ih _ (hn ▸ hlt) hv' hd' rfl) hv hFb hmatch hZ
    let e : PureElement m k S := PureElement.idem y
    have he : e.size = 0 := size_eq_zero_iff.2 rfl
    have hne : ∀ w, v w ≠ 0 → w ≠ [] := fun w hw h0 => by
      obtain ⟨t, ht⟩ := hZ
      rw [← (mem_pieceSpace.1 hv w hw).2, h0] at ht
      exact ht rfl
    have hlv : IsLifted x y Z (mapDomain (· ++ [e]) v) := fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1
        (mapDomain_support (Finsupp.mem_support_iff.2 hz))
      obtain ⟨hw1, hw2⟩ := mem_pieceSpace.1 hv w (Finsupp.mem_support_iff.1 hw)
      refine ⟨w, e, rfl, hw1, rfl, funext fun t => ?_⟩
      rw [inputWeight_append, hw2]
      simp [inputWeight, e, (idem_gradings y).2.2 t]
    have hbar : spread (barD mulCoef diffCoef) (mapDomain (· ++ [e]) v) =
        mapDomain (· ++ [e]) (spread (barD mulCoef diffCoef) v) + v := by
      rw [spread_mapDomain, mapDomain_spread]
      conv_rhs => arg 2; rw [← Finsupp.sum_single v]
      rw [show v.sum single = spread (fun w => single w 1) v by simp [spread_apply], ← spread_add]
      exact spread_congr fun w hw => spread_barD_append_idem
        (mem_pieceSpace.1 hv w (Finsupp.mem_support_iff.1 hw)).1
        (hne w (Finsupp.mem_support_iff.1 hw))
    have hl : IsLifted x y Z (mapDomain (· ++ [e]) v + u₁) := hlv.add (isLifted_of_mem hu₁ hZ)
    have hψe : InBlock x y Z (ofValues {e} fun _ => ψ) := inBlock_ofValues fun c hc p hp => by
      rw [Finset.mem_singleton.1 hc]
      obtain ⟨h1, h2, h3⟩ := hψ p hp
      exact ⟨h1, h2, rfl, fun t => by
        rw [(idem_gradings y).2.2 t, add_zero, congrFun h3 t]⟩
    have hm : Matches (spread (barD mulCoef diffCoef) (mapDomain (· ++ [e]) v + u₁))
        (g + ofValues {e} fun _ => ψ) := by
      refine matches_of_apply (spread_barD_apply_nil _) fun w c => ?_
      rw [map_add, hbar, add_assoc, Finsupp.add_apply, hu₁g.apply, LinearMap.add_apply,
        coeff_eq (_ + _), map_add, Finsupp.add_apply, ← coeff_eq, ← coeff_eq, coeff_ofValues,
        add_comm]
      congr 1
      by_cases hce : c = e
      · subst hce
        rw [mapDomain_apply (List.append_left_injective [e]), hψv, if_pos (by simp)]
      · rw [mapDomain_of_notMem_range _ _ fun ⟨w', e'⟩ =>
          hce (by simpa using (List.append_inj_right' e' rfl).symm), if_neg (by simpa using hce)]
    obtain ⟨q, g', hq, hg', hqg⟩ := exists_matches_add_barD hl (hg.add hψe) hm hZ
    have hqe : comp e q ∈ pieceSpace x y Z := mem_pieceSpace.2 fun w hw => by
      obtain ⟨w', a, e', hw', -, hwZ⟩ := hq _ hw
      obtain ⟨rfl, ha⟩ := List.append_inj' e' rfl
      obtain rfl : e = a := by simpa using ha
      refine ⟨hw', funext fun t => ?_⟩
      rw [← hwZ, inputWeight_append, Pi.add_apply]
      simp [inputWeight, e, (idem_gradings y).2.2 t]
    refine ⟨comp e q, hqe, isImage_of_apply (add_mem hv (spread_barD_mem_pieceSpace hqe))
      (coeffAt e ∘ₗ g') (fun p hp => by_contra fun hne' => hp (by
        simp [hg'.eq_zero_of_left hne', coeff_eq])) fun w _ => ?_⟩
    rw [LinearMap.comp_apply, coeffAt_apply, ← hqg.apply]
    simp only [Finsupp.add_apply]
    rw [mapDomain_apply (List.append_left_injective [e]),
      show u₁ (w ++ [e]) = 0 from by_contra fun h0 =>
        (mem_pieceSpace.1 hu₁ _ h0).1.2 e (by simp) he,
      spread_barD_append_of_low (fun z b a hne' => ?_) fun z a ha => ?_, add_zero]
    · obtain ⟨w', a', e', hw', -, -⟩ := hq _ hne'
      obtain ⟨rfl, -⟩ := List.append_inj' e' rfl
      exact hw'.2 b (by simp)
    · exact absurd ha (by simp [valueLevel, he])

end BorderedKnot.Duality
