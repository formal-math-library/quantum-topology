/-
The Koszul complex of two slice algebras with complementary states.
-/
import Canon.Lemmas.BorderedKnot.Duality.CanonicalDD
import Canon.Lemmas.BorderedKnot.Duality.Words
import Canon.Lemmas.BorderedKnot.OperationsBridge

/-!
# The Koszul complex of two slice algebras with complementary states

An element of the Koszul complex is a linear map from the algebra of the complementary states to
the algebra of the slice.  Its differential adds to the differentials of the two algebras one term
for each letter: multiply the argument by the partner and the value by the letter.  It squares to
zero by the Maurer–Cartan equation.  On the pairs of pure elements with given ends and given
weight, a block, it is a matrix with one entry for each derivative and each letter.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.dKoszul_dKoszul`: the square of the differential.
* `BorderedKnot.Duality.entry_dKoszul`, `BorderedKnot.Duality.kernel_cases`: the matrix.
* `BorderedKnot.Duality.InBlock.dKoszul`: blocks are subcomplexes.
-/

namespace BorderedKnot.Duality

open SliceAlgebra PureElement

variable {m k : ℕ} {S : Finset ℕ}

/-- The pure elements of the algebra of the complementary states. -/
abbrev DualElement (m k : ℕ) (S : Finset ℕ) : Type :=
  PureElement m (m + 1 - k) (Finset.Icc 1 m \ S)

/-- The algebra of the complementary states. -/
abbrev DualAlgebra (m k : ℕ) (S : Finset ℕ) : Type :=
  SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)

/-- The elements of the Koszul complex. -/
abbrev Koszul (m k : ℕ) (S : Finset ℕ) : Type :=
  DualAlgebra m k S →ₗ[ZMod 2] SliceAlgebra m k S

/-- The differential of the Koszul complex. -/
noncomputable def dKoszul : Koszul m k S →ₗ[ZMod 2] Koszul m k S where
  toFun f := differential ∘ₗ f + f ∘ₗ differential +
    ∑ b ∈ letters, mulHom (basisElem b) ∘ₗ f ∘ₗ mulHom.flip (letterMap b)
  map_add' f g := by
    simp only [LinearMap.comp_add, LinearMap.add_comp, Finset.sum_add_distrib]
    abel
  map_smul' r f := by
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply, smul_add,
      Finset.smul_sum]

/-- The differential applied to an argument. -/
theorem dKoszul_apply (f : Koszul m k S) (η : DualAlgebra m k S) :
    dKoszul f η = differential (f η) + f (differential η) +
      ∑ b ∈ letters, basisElem b * f (η * letterMap b) := by
  simp [dKoszul, mul_def, LinearMap.sum_apply]

/-- An element is the sum of its terms over any set that holds them. -/
theorem eq_sum_coeff (X : SliceAlgebra m k S) {T : Finset (PureElement m k S)}
    (h : ∀ a, coeff X a ≠ 0 → a ∈ T) : X = ∑ a ∈ T, coeff X a • basisElem a := by
  refine toFinsupp.injective ?_
  simp only [map_sum, map_smul, toFinsupp_basisElem, Finsupp.smul_single, smul_eq_mul, mul_one,
    coeff_eq]
  refine Eq.trans ?_ (Finset.sum_subset (s₁ := (toFinsupp X).support)
    (fun a ha => h a (Finsupp.mem_support_iff.1 ha)) fun a _ ha => by
      rw [Finsupp.notMem_support_iff.1 ha, Finsupp.single_zero])
  exact (Finsupp.sum_single _).symm

/-- The differential of the Koszul complex squares to zero. -/
theorem dKoszul_dKoszul (f : Koszul m k S) : dKoszul (dKoszul f) = 0 := by
  classical
  refine LinearMap.ext fun η => ?_
  simp only [dKoszul_apply, map_add, map_sum, differential_differential, differential_mul,
    LinearMap.zero_apply, zero_add, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, map_zero, add_zero]
  -- what is left after the terms that occur twice
  suffices h : ∑ b ∈ letters, differential (basisElem b) * f (η * letterMap b) +
      ∑ c ∈ letters, basisElem c * f (η * differential (letterMap c)) +
      ∑ c ∈ letters, ∑ b ∈ letters, basisElem c * (basisElem b * f (η * letterMap c * letterMap b))
        = 0 by
    rw [← h, ← sub_eq_zero]
    simp only [sub_eq_add_neg, ZModModule.neg_eq_self]
    abel_nf
    simp [two_smul, ZModModule.add_self]
  set T : Finset (PureElement m k S) := letters ∪
    letters.biUnion (fun b => (toFinsupp (differential (basisElem b))).support) ∪
    (letters ×ˢ letters).biUnion (fun p => (toFinsupp (basisElem p.1 * basisElem p.2)).support)
    with hT
  have h1 : ∀ b ∈ letters, ∀ a, coeff (differential (basisElem b)) a ≠ 0 → a ∈ T :=
    fun b hb a ha => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨b, hb, Finsupp.mem_support_iff.2 ha⟩))
  have h2 : ∀ p ∈ letters ×ˢ letters, ∀ a, coeff (basisElem p.1 * basisElem p.2) a ≠ 0 → a ∈ T :=
    fun p hp a ha => Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨p, hp, Finsupp.mem_support_iff.2 ha⟩)
  have hzero : ∑ a ∈ T, basisElem a * f (η * (differential (letterMap a) +
      (∑ b ∈ letters, coeff (differential (basisElem b)) a • letterMap b +
        ∑ p ∈ letters ×ˢ letters,
          coeff (basisElem p.1 * basisElem p.2) a • (letterMap p.1 * letterMap p.2)))) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      rw [← differential_letterMap, ZModModule.add_self, mul_zero, map_zero, mul_zero]
  rw [← hzero]
  have hsm : ∀ (r : ZMod 2) (u : SliceAlgebra m k S) (v : SliceAlgebra m k S),
      u * (r • v) = (r • u) * v := fun r u v => by
    simp only [mul_def, map_smul, LinearMap.smul_apply]
  have hsm' : ∀ (r : ZMod 2) (u v : DualAlgebra m k S), u * (r • v) = r • (u * v) := fun r u v => by
    simp only [mul_def, map_smul]
  simp only [mul_add, map_add, Finset.sum_add_distrib, Finset.mul_sum, map_sum, hsm', map_smul,
    hsm]
  rw [add_comm (∑ b ∈ letters, differential (basisElem b) * f (η * letterMap b)), add_assoc]
  refine congr_arg₂ (· + ·) (Finset.sum_subset (Finset.subset_union_left.trans
    Finset.subset_union_left) fun a _ ha => ?_) (congr_arg₂ (· + ·) ?_ ?_)
  · rw [letterMap_of_not_isLetter fun h => ha (mem_letters.2 h), map_zero, mul_zero, map_zero,
      mul_zero]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    conv_lhs => rw [eq_sum_coeff _ (h1 b hb), Finset.sum_mul]
  · rw [Finset.sum_comm (s := T), Finset.sum_product]
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
    rw [← mul_assoc, mul_assoc η]
    conv_lhs => rw [eq_sum_coeff _ (h2 (b, c) (Finset.mem_product.2 ⟨hb, hc⟩)), Finset.sum_mul]

/-- The coefficient of `f` at a pair. -/
noncomputable def entry (f : Koszul m k S) (p : DualElement m k S × PureElement m k S) : ZMod 2 :=
  coeff (f (basisElem p.1)) p.2

/-- Entries add up. -/
theorem entry_add (f g : Koszul m k S) (p : DualElement m k S × PureElement m k S) :
    entry (f + g) p = entry f p + entry g p := by
  simp [entry, coeff_eq]

/-- Entries commute with scalars. -/
theorem entry_smul (r : ZMod 2) (f : Koszul m k S) (p : DualElement m k S × PureElement m k S) :
    entry (r • f) p = r * entry f p := by
  simp [entry, coeff_eq]

/-- Entries commute with sums. -/
theorem entry_sum {ι : Type*} (s : Finset ι) (f : ι → Koszul m k S)
    (p : DualElement m k S × PureElement m k S) :
    entry (∑ i ∈ s, f i) p = ∑ i ∈ s, entry (f i) p := by
  simp [entry, coeff_eq, LinearMap.sum_apply, Finsupp.finsetSum_apply]

/-- Elements with the same entries are equal. -/
theorem ext_entry {f g : Koszul m k S} (h : ∀ p, entry f p = entry g p) : f = g :=
  ext_basisElem fun η => toFinsupp.injective (Finsupp.ext fun a => h (η, a))

/-- A pair of pure elements of the block of words from `x` to `y` of weight `Z`. -/
structure IsBlockPair (x y : IdemState m k) (Z : ℕ → ℕ)
    (p : DualElement m k S × PureElement m k S) : Prop where
  left_eq : p.1.left = x.compl
  middle : p.1.right = p.2.left.compl
  right_eq : p.2.right = y
  weight_eq : ∀ t, p.1.totalWeight t + p.2.totalWeight t = Z t

variable {x y : IdemState m k} {Z : ℕ → ℕ}

/-- A block is finite. -/
theorem finite_setOf_isBlockPair (x y : IdemState m k) (Z : ℕ → ℕ) :
    {p : DualElement m k S × PureElement m k S | IsBlockPair x y Z p}.Finite := by
  refine ((finite_setOf_weight_le (∑ t ∈ Finset.range (m + 1), Z t)).prod
    (finite_setOf_weight_le (∑ t ∈ Finset.range (m + 1), Z t))).subset fun p hp => ?_
  refine Set.mem_prod.2 ⟨fun t => ?_, fun t => ?_⟩
  all_goals
    rcases le_or_gt t m with ht | ht
    · have h1 := hp.weight_eq t
      have h2 : Z t ≤ ∑ t ∈ Finset.range (m + 1), Z t :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      simp only [PureElement.totalWeight] at h1
      omega
    · simp [p.1.support t (Or.inr ht), p.2.support t (Or.inr ht)]

/-- The pairs of a block. -/
noncomputable def block (x y : IdemState m k) (Z : ℕ → ℕ) :
    Finset (DualElement m k S × PureElement m k S) :=
  (finite_setOf_isBlockPair x y Z).toFinset

/-- Membership in a block. -/
theorem mem_block {p : DualElement m k S × PureElement m k S} :
    p ∈ block x y Z ↔ IsBlockPair x y Z p :=
  Set.Finite.mem_toFinset _

/-- The entries of `f` lie in one block. -/
def InBlock (x y : IdemState m k) (Z : ℕ → ℕ) (f : Koszul m k S) : Prop :=
  ∀ p, entry f p ≠ 0 → IsBlockPair x y Z p

open Classical in
/-- The element with the one entry at `q`. -/
noncomputable def unit (q : DualElement m k S × PureElement m k S) : Koszul m k S :=
  extend fun η => if η = q.1 then basisElem q.2 else 0

/-- The values of a unit element. -/
theorem unit_apply (q : DualElement m k S × PureElement m k S) (X : DualAlgebra m k S) :
    unit q X = coeff X q.1 • basisElem q.2 := by
  classical
  induction X using induction_linear with
  | zero => simp [coeff_eq]
  | add a b ha hb => simp only [map_add, ha, hb, coeff_eq, Finsupp.add_apply, add_smul]
  | single η r =>
    simp only [unit, map_smul, extend_basisElem, coeff_eq, toFinsupp_basisElem, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    by_cases h : η = q.1 <;> simp [h]

open Classical in
/-- The entries of a unit element. -/
theorem entry_unit (q p : DualElement m k S × PureElement m k S) :
    entry (unit q) p = if q = p then 1 else 0 := by
  simp only [entry, unit_apply, coeff_eq, map_smul, toFinsupp_basisElem, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : q.2 = p.2 <;>
    simp_all [Prod.ext_iff, eq_comm (a := p.1)]

/-- An element of a block as a combination of units. -/
theorem InBlock.eq_sum_unit {f : Koszul m k S} (hf : InBlock x y Z f) :
    f = ∑ q ∈ block x y Z, entry f q • unit q := by
  classical
  refine ext_entry fun p => ?_
  simp only [entry_sum, entry_smul, entry_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact by_contra fun h' => h (mem_block.2 (hf p h'))

/-- The matrix of the differential. -/
noncomputable def kernel (q p : DualElement m k S × PureElement m k S) : ZMod 2 :=
  entry (dKoszul (unit q)) p

/-- An entry of the differential through the matrix. -/
theorem entry_dKoszul {f : Koszul m k S} (hf : InBlock x y Z f)
    (p : DualElement m k S × PureElement m k S) :
    entry (dKoszul f) p = ∑ q ∈ block x y Z, entry f q * kernel q p := by
  conv_lhs => rw [hf.eq_sum_unit]
  simp only [map_sum, map_smul, entry_sum, entry_smul, kernel]

open Classical in
/-- The matrix by derivatives and letters. -/
theorem kernel_eq (q p : DualElement m k S × PureElement m k S) :
    kernel q p = (if p.1 = q.1 then coeff (differential (basisElem q.2)) p.2 else 0) +
      (if q.2 = p.2 then coeff (differential (basisElem p.1)) q.1 else 0) +
      ∑ b ∈ letters, coeff (basisElem p.1 * letterMap b) q.1 *
        coeff (basisElem b * basisElem q.2) p.2 := by
  simp only [kernel, entry, dKoszul_apply, unit_apply, map_smul, coeff_eq, toFinsupp_basisElem,
    map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Finsupp.single_apply, mul_def]
  congr 2
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

/-- A pair of derivatives of the same element with the same value has the same position. -/
theorem deriv_unique {a a' : PureElement m k S} {i j : ℕ} (hi : deriv i a = some a')
    (hj : deriv j a = some a') : i = j := by
  unfold deriv at hi hj
  split at hi
  · rename_i hia
    split at hj
    · rename_i hja
      have h := (data_of_ofData hi).2.2.2.symm.trans (data_of_ofData hj).2.2.2
      by_contra hne
      have := Finset.notMem_erase i a.gens
      rw [h] at this
      exact this (Finset.mem_erase.2 ⟨hne, hia⟩)
    · cases hj
  · cases hi

/-- A derivative is another element. -/
theorem deriv_ne {a a' : PureElement m k S} {j : ℕ} (h : deriv j a = some a') : a' ≠ a := by
  rintro rfl
  unfold deriv at h
  split at h
  · rename_i hj
    have := Finset.notMem_erase j a'.gens
    rw [← (data_of_ofData h).2.2.2] at this
    exact this hj
  · cases h

open Classical in
/-- A coefficient of a derivative. -/
theorem coeff_differential_of_deriv {a a' : PureElement m k S} {j : ℕ}
    (h : deriv j a = some a') : coeff (differential (basisElem a)) a' = 1 := by
  have hj : j ∈ a.gens := by
    by_contra hj
    simp [deriv, hj] at h
  rw [differential_basisElem, coeff_eq, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single j (fun i _ hne => ?_) (fun h' => absurd hj h'), h, ofOption,
    toFinsupp_basisElem, Finsupp.single_eq_same]
  refine by_contra fun h' => hne ?_
  rw [← coeff_eq] at h'
  exact deriv_unique (coeff_ofOption_eq_one h').2 h

/-- A coefficient of the differential that is not zero is a derivative. -/
theorem exists_deriv_of_coeff {a a' : PureElement m k S}
    (h : coeff (differential (basisElem a)) a' ≠ 0) : ∃ j, deriv j a = some a' := by
  rw [differential_basisElem, coeff_eq, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← coeff_eq] at hj
  exact ⟨j, (coeff_ofOption_eq_one hj).2⟩

/-- A coefficient of a product of two pure elements. -/
theorem mul_of_coeff {a b c : PureElement m k S}
    (h : coeff (basisElem a * basisElem b) c ≠ 0) : mul a b = some c := by
  rw [mul_def, mulHom_basisElem] at h
  exact (coeff_ofOption_eq_one h).2

/-- The left factor of a product is determined by the right one. -/
theorem mul_right_cancel {a b b' c : PureElement m k S} (h : mul b a = some c)
    (h' : mul b' a = some c) : b = b' := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := of_mul_eq_some h
  obtain ⟨h1', h2', h3', -, h5', h6'⟩ := of_mul_eq_some h'
  refine PureElement.ext (h3.symm.trans h3') (h1.trans h1'.symm) (funext fun t => ?_) ?_
  · have := congrFun (h5.symm.trans h5') t
    omega
  · rw [← Finset.union_sdiff_cancel_right h2, ← h6, h6', Finset.union_sdiff_cancel_right h2']

/-- A letter has weight. -/
theorem exists_totalWeight_ne_zero {b : PureElement m k S} (hb : b.IsLetter) :
    ∃ t, b.totalWeight t ≠ 0 := by
  obtain ⟨i, hi, -⟩ := hb
  exact ⟨i, by omega⟩

/-- A product with a letter changes the weights. -/
theorem totalWeight_ne_of_mul {a b c : PureElement m k S} (hb : b.IsLetter)
    (h : mul b a = some c) : c.totalWeight ≠ a.totalWeight := fun e => by
  obtain ⟨t, ht⟩ := exists_totalWeight_ne_zero hb
  have := totalWeight_mul h t
  rw [e] at this
  omega

open Classical in
/-- The entries of the matrix that are not zero: a derivative on either side or a letter. -/
theorem kernel_cases {q p : DualElement m k S × PureElement m k S} (h : kernel q p ≠ 0) :
    (p.1 = q.1 ∧ ∃ j, deriv j q.2 = some p.2) ∨ (q.2 = p.2 ∧ ∃ j, deriv j p.1 = some q.1) ∨
      ∃ b u, b.IsLetter ∧ b.partner = some u ∧ mul p.1 u = some q.1 ∧
        mul b q.2 = some p.2 := by
  rw [kernel_eq] at h
  by_contra hno
  simp only [not_or] at hno
  refine h ?_
  have e1 : ∀ {c : Prop} [Decidable c] {v : ZMod 2}, (c → v = 0) → (if c then v else 0) = 0 :=
    fun hv => ite_eq_right_iff.2 hv
  rw [e1 fun he => by_contra fun h' => hno.1 ⟨he, exists_deriv_of_coeff h'⟩,
    e1 fun he => by_contra fun h' => hno.2.1 ⟨he, exists_deriv_of_coeff h'⟩, zero_add, zero_add]
  refine Finset.sum_eq_zero fun b hb => by_contra fun h' => ?_
  have h1 := left_ne_zero_of_mul h'
  rw [letterMap] at h1
  cases hu : b.partner with
  | none => simp [hu, ofOption, coeff_eq] at h1
  | some u =>
    rw [hu, ofOption] at h1
    exact hno.2.2 ⟨b, u, mem_letters.1 hb, hu, mul_of_coeff h1,
      mul_of_coeff (right_ne_zero_of_mul h')⟩

/-- The entry at a derivative of the value. -/
theorem kernel_deriv {η : DualElement m k S} {a a' : PureElement m k S} {j : ℕ}
    (h : deriv j a' = some a) : kernel (η, a') (η, a) = 1 := by
  rw [kernel_eq, if_pos rfl, if_neg fun e => deriv_ne h e.symm, coeff_differential_of_deriv h,
    add_zero]
  refine add_eq_left.2 (Finset.sum_eq_zero fun b hb => by_contra fun h' => ?_)
  exact totalWeight_ne_of_mul (mem_letters.1 hb) (mul_of_coeff (right_ne_zero_of_mul h'))
    (funext fun t => (of_deriv_eq_some h).2.2 t)

/-- The entry at a derivative of the argument. -/
theorem kernel_deriv' {η η' : DualElement m k S} {a : PureElement m k S} {j : ℕ}
    (h : deriv j η = some η') : kernel (η', a) (η, a) = 1 := by
  rw [kernel_eq, if_neg fun e => deriv_ne h e.symm, if_pos rfl, coeff_differential_of_deriv h,
    zero_add]
  refine add_eq_left.2 (Finset.sum_eq_zero fun b hb => by_contra fun h' => ?_)
  exact totalWeight_ne_of_mul (mem_letters.1 hb) (mul_of_coeff (right_ne_zero_of_mul h')) rfl

/-- The entry at a letter. -/
theorem kernel_mul {η η' : DualElement m k S} {a a' b : PureElement m k S}
    {u : DualElement m k S} (hb : b.IsLetter) (hu : b.partner = some u)
    (h1 : mul η u = some η') (h2 : mul b a' = some a) : kernel (η', a') (η, a) = 1 := by
  have hne := totalWeight_ne_of_mul hb h2
  have ha : a ≠ a' := fun e => hne (by rw [e])
  have hη : η ≠ η' := fun e => by
    obtain ⟨t, ht⟩ := exists_totalWeight_ne_zero hb
    have := totalWeight_mul h1 t
    rw [totalWeight_partner hu, e] at this
    omega
  rw [kernel_eq, if_neg hη, if_neg (Ne.symm ha), zero_add, zero_add,
    Finset.sum_eq_single b (fun c hc hne' => ?_) (fun h => absurd (mem_letters.2 hb) h), letterMap,
    hu, ofOption, mul_def, mul_def, mulHom_basisElem, mulHom_basisElem, h1, h2, ofOption, ofOption,
    coeff_eq, coeff_eq, toFinsupp_basisElem, toFinsupp_basisElem, Finsupp.single_eq_same,
    Finsupp.single_eq_same, one_mul]
  refine by_contra fun h' => hne' ?_
  exact mul_right_cancel (mul_of_coeff (right_ne_zero_of_mul h')) h2

/-- The matrix stays in blocks. -/
theorem IsBlockPair.of_kernel {q p : DualElement m k S × PureElement m k S}
    (hq : IsBlockPair x y Z q) (h : kernel q p ≠ 0) : IsBlockPair x y Z p := by
  obtain ⟨q1, q2, q3, q4⟩ := hq
  rcases kernel_cases h with ⟨e, j, hj⟩ | ⟨e, j, hj⟩ | ⟨b, u, -, hu, h1, h2⟩
  · obtain ⟨a, b, c⟩ := of_deriv_eq_some hj
    exact ⟨e ▸ q1, by rw [e, q2, a], b.trans q3, fun t => by rw [e, c t, q4 t]⟩
  · obtain ⟨a, b, c⟩ := of_deriv_eq_some hj
    exact ⟨a ▸ q1, by rw [← b, q2, e], e ▸ q3, fun t => by rw [← c t, ← e, q4 t]⟩
  · obtain ⟨r1, -, r2, r3, -, -⟩ := of_mul_eq_some h1
    obtain ⟨s1, -, s2, s3, -, -⟩ := of_mul_eq_some h2
    obtain ⟨-, ul, -, -, -⟩ := data_of_partner hu
    exact ⟨r2 ▸ q1, by rw [r1, ul, s2], s3.trans q3, fun t => by
      rw [← q4 t, totalWeight_mul h1, totalWeight_mul h2, totalWeight_partner hu]
      omega⟩

/-- Blocks are subcomplexes. -/
theorem InBlock.dKoszul {f : Koszul m k S} (hf : InBlock x y Z f) :
    InBlock x y Z (Duality.dKoszul f) := fun p hp => by
  rw [entry_dKoszul hf] at hp
  obtain ⟨q, hq, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  exact (mem_block.1 hq).of_kernel (right_ne_zero_of_mul h)

end BorderedKnot.Duality
