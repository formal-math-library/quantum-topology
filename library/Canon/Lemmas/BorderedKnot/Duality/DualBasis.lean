/-
The realisable dual basis of the words of a slice algebra.
-/
import Canon.Lemmas.BorderedKnot.Duality.KoszulComplex

/-!
# The realisable dual basis

A word maps to the product of the partners of its entries.  A pure element of the algebra of the
complementary states is realisable if it is such a product; not every one is, for a variable at a
point outside `S` vanishes where both intervals at the point are free.  The duals of the
realisable elements sit in the words: an element goes to the sum of the words that map to it.
Their differential and their splittings are those of the algebra, read backwards.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.Duality.wordMap`: the product of the partners.
* `BorderedKnot.Duality.DualBasis`: the realisable elements between two states.
* `BorderedKnot.Duality.DualBasis.incl`, `BorderedKnot.Duality.DualBasis.dual`,
  `BorderedKnot.Duality.DualBasis.cut`: words, differential and splittings.
* `BorderedKnot.Duality.DualBasis.weight`, `BorderedKnot.Duality.DualBasis.degree`: gradings.
-/

namespace BorderedKnot.Duality

open SliceAlgebra PureElement Finsupp DAOperations

variable {m k : ℕ} {S : Finset ℕ}

/-- The product of the partners of the entries of a list. -/
noncomputable def wordMap (w : List (PureElement m k S)) : DualAlgebra m k S :=
  (w.map letterMap).prod

/-- The product of the partners of a list with a first entry. -/
@[simp]
theorem wordMap_cons (a : PureElement m k S) (w : List (PureElement m k S)) :
    wordMap (a :: w) = letterMap a * wordMap w := by
  simp [wordMap]

/-- The product of the partners of two lists. -/
theorem wordMap_append (u v : List (PureElement m k S)) :
    wordMap (u ++ v) = wordMap u * wordMap v := by
  simp [wordMap]

/-- A list with a product that is not zero consists of letters. -/
theorem forall_isLetter_of_wordMap_ne_zero {w : List (PureElement m k S)} (h : wordMap w ≠ 0) :
    ∀ a ∈ w, a.IsLetter := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [wordMap_cons] at h
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact by_contra fun hn => left_ne_zero_of_mul h (letterMap_of_not_isLetter hn)
    · exact ih (right_ne_zero_of_mul h) b hb

/-- A term of a product of partners: the weights at every point and the degrees agree. -/
theorem data_of_coeff_wordMap {w : List (PureElement m k S)} {p : DualElement m k S}
    (h : coeff (wordMap w) p ≠ 0) : ∀ t, inputWeight w t = p.totalWeight t := by
  induction w generalizing p with
  | nil =>
    intro t
    rw [wordMap, List.map_nil, List.prod_nil, one_def, coeff_eq, map_sum,
      Finsupp.finsetSum_apply] at h
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [toFinsupp_basisElem] at hs
    obtain rfl : PureElement.idem s = p :=
      by_contra fun hn => hs (Finsupp.single_eq_of_ne (Ne.symm hn))
    simp [inputWeight, (idem_gradings s).2.2 t]
  | cons a w ih =>
    intro t
    rw [wordMap_cons] at h
    obtain ⟨u, v, hu, hv, huv⟩ := exists_mul_of_coeff_ne_zero h
    rw [totalWeight_mul huv, ← ih hv t]
    rw [letterMap] at hu
    cases ha : a.partner with
    | none => simp [ha, ofOption, coeff_eq] at hu
    | some u' =>
      rw [ha] at hu
      obtain rfl : u' = u := Option.some_injective _ (coeff_ofOption_eq_one hu).2
      simp [inputWeight, totalWeight_partner ha]

/-- A realisable pure element of the algebra of the complementary states, between the complements
of two states. -/
structure DualBasis (m k : ℕ) (S : Finset ℕ) where
  /-- The state at which its words start. -/
  start : IdemState m k
  /-- The state at which they end. -/
  stop : IdemState m k
  /-- The pure element. -/
  elem : DualElement m k S
  left_eq : elem.left = start.compl
  right_eq : elem.right = stop.compl
  realisable : ∃ w, IsWord start w stop ∧ coeff (wordMap w) elem ≠ 0

namespace DualBasis

/-- An element of the dual basis is determined by its pure element. -/
theorem ext {ξ η : DualBasis m k S} (h : ξ.elem = η.elem) : ξ = η := by
  obtain ⟨x, y, p, hl, hr, hp⟩ := ξ
  obtain ⟨x', y', p', hl', hr', hp'⟩ := η
  simp only at h
  subst h
  obtain rfl := IdemState.compl_injective (hl.symm.trans hl')
  obtain rfl := IdemState.compl_injective (hr.symm.trans hr')
  rfl

/-- The weights of an element of the dual basis. -/
def weight (ξ : DualBasis m k S) : ℕ → ℕ :=
  ξ.elem.totalWeight

/-- The degree of its words. -/
def degree (ξ : DualBasis m k S) : ℤ :=
  -ξ.elem.maslov

/-- Finitely many elements have weights below a bound. -/
theorem finite_setOf_weight_le (Z : ℕ → ℕ) :
    {η : DualBasis m k S | ∀ t, η.weight t ≤ Z t}.Finite := by
  refine Set.Finite.of_finite_image (f := DualBasis.elem) ?_ fun _ _ _ _ h => DualBasis.ext h
  refine (PureElement.finite_setOf_weight_le (∑ t ∈ Finset.range (m + 1), Z t)).subset ?_
  rintro p ⟨η, hη, rfl⟩ t
  rcases le_or_gt t m with ht | ht
  · refine le_trans ((Nat.le_add_right _ _).trans (hη t)) ?_
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  · simp [η.elem.support t (Or.inr ht)]

/-- The elements with weights below a bound. -/
noncomputable def below (Z : ℕ → ℕ) : Finset (DualBasis m k S) :=
  (finite_setOf_weight_le Z).toFinset

/-- The differential of the dual basis: the elements whose derivative contains the given one. -/
noncomputable def dual (ξ : DualBasis m k S) : DualBasis m k S →₀ ZMod 2 :=
  Finsupp.onFinset (below ξ.weight) (fun η => coeff (differential (basisElem η.elem)) ξ.elem)
    fun η h => (Set.Finite.mem_toFinset _).2 fun t => by
      obtain ⟨j, hj⟩ := exists_deriv_of_coeff h
      exact ((of_deriv_eq_some hj).2.2 t).ge

/-- The coefficients of the differential. -/
theorem dual_apply (ξ η : DualBasis m k S) :
    dual ξ η = coeff (differential (basisElem η.elem)) ξ.elem :=
  rfl

/-- The splittings of an element: the pairs whose product contains it. -/
noncomputable def cut (ξ : DualBasis m k S) : DualBasis m k S × DualBasis m k S →₀ ZMod 2 :=
  Finsupp.onFinset (below ξ.weight ×ˢ below ξ.weight)
    (fun q => coeff (basisElem q.1.elem * basisElem q.2.elem) ξ.elem) fun q h => by
      have := totalWeight_mul (mul_of_coeff h)
      refine Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 fun t => ?_,
        (Set.Finite.mem_toFinset _).2 fun t => ?_⟩ <;>
      · simp only [weight, this]
        omega

/-- The coefficients of the splittings. -/
theorem cut_apply (ξ : DualBasis m k S) (q : DualBasis m k S × DualBasis m k S) :
    cut ξ q = coeff (basisElem q.1.elem * basisElem q.2.elem) ξ.elem :=
  rfl

open Classical in
/-- The lists of letters up to a length. -/
noncomputable def letterLists : ℕ → Finset (List (PureElement m k S))
  | 0 => {[]}
  | n + 1 => insert [] ((letters ×ˢ letterLists n).image fun q => q.1 :: q.2)

/-- Membership in the lists of letters. -/
theorem mem_letterLists {n : ℕ} {w : List (PureElement m k S)} :
    w ∈ letterLists n ↔ w.length ≤ n ∧ ∀ a ∈ w, a.IsLetter := by
  classical
  induction n generalizing w with
  | zero => cases w <;> simp [letterLists]
  | succ n ih =>
    cases w with
    | nil => simp [letterLists]
    | cons a w =>
      simp [letterLists, ih, mem_letters, and_left_comm, and_assoc]

/-- The length of a list with a term in an element is bounded by the weight of the element. -/
theorem mem_letterLists_of_coeff {w : List (PureElement m k S)} {p : DualElement m k S}
    (h : coeff (wordMap w) p ≠ 0) :
    w ∈ letterLists (∑ t ∈ Finset.Icc 1 m, p.totalWeight t) := by
  have hl := forall_isLetter_of_wordMap_ne_zero (w := w) fun h0 => h (by simp [h0, coeff_eq])
  refine mem_letterLists.2 ⟨?_, hl⟩
  rw [← Finset.sum_congr rfl fun t _ => data_of_coeff_wordMap h t, ← listSize_eq_sum]
  refine length_le_listSize fun a ha h0 => ?_
  obtain ⟨t, ht⟩ := exists_totalWeight_ne_zero (hl a ha)
  rw [size_eq_zero_iff.1 h0] at ht
  exact ht ((idem_gradings a.left).2.2 t)

open Classical in
/-- The words of an element of the dual basis. -/
noncomputable def incl (ξ : DualBasis m k S) : List (PureElement m k S) →₀ ZMod 2 :=
  Finsupp.onFinset (letterLists (∑ t ∈ Finset.Icc 1 m, ξ.weight t))
    (fun w => if IsWord ξ.start w ξ.stop then coeff (wordMap w) ξ.elem else 0) fun w h => by
      split_ifs at h with hw
      · exact mem_letterLists_of_coeff h
      · exact absurd rfl h

open Classical in
/-- The coefficients of the words. -/
theorem incl_apply (ξ : DualBasis m k S) (w : List (PureElement m k S)) :
    incl ξ w = if IsWord ξ.start w ξ.stop then coeff (wordMap w) ξ.elem else 0 :=
  rfl

end DualBasis

end BorderedKnot.Duality
