import Canon.Lemmas.ClassicalLanglands.Koszul.Complete.Combinations
import Canon.Lemmas.ClassicalLanglands.Koszul.Slope.Generators
import Canon.Lemmas.ClassicalLanglands.Koszul.Slope.Products

/-!
# The slope filtration is good

Let the variables of a polynomial ring act on a filtered module as partners of some of the operators
and as the other operators. If high powers of the symbols of the first operators are combinations of
the other symbols and of higher powers, then the slope filtration is good.

## Main results

* `Ideal.exists_span_pow_le`: a criterion for the assumption on the symbols.
* `Koszul.IsSymbol.exists_isGood_slope`: the slope filtration is good.
-/

open MvPolynomial

namespace Ideal

variable {S : Type*} [CommRing S]

/-- Powers of an ideal that consists of elements of a smaller ideal, squares and a third ideal. -/
theorem pow_succ_le_of_le {A B J N : Ideal S} (hB : B ≤ J) (hN : N ≤ J)
    (h : A ≤ B ⊔ J ^ 2 ⊔ N) (k : ℕ) : A ^ (k + 1) ≤ B * J ^ k ⊔ J ^ (k + 2) ⊔ N ^ (k + 1) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h₁ : B ⊔ J ^ 2 ⊔ N ≤ J := sup_le (sup_le hB (Ideal.pow_le_self two_ne_zero)) hN
    rw [pow_succ]
    refine (Ideal.mul_mono ih h).trans ?_
    rw [Ideal.sup_mul, Ideal.sup_mul]
    refine sup_le (sup_le ?_ ?_) ?_
    · refine le_sup_of_le_left (le_sup_of_le_left ?_)
      rw [mul_assoc, pow_succ]
      exact Ideal.mul_mono_right (Ideal.mul_mono_right h₁)
    · refine le_sup_of_le_left (le_sup_of_le_right ?_)
      rw [pow_succ J (k + 2)]
      exact Ideal.mul_mono_right h₁
    · rw [Ideal.mul_sup, Ideal.mul_sup]
      refine sup_le_sup (sup_le_sup ?_ ?_) (pow_succ N (k + 1)).ge
      · rw [mul_comm]
        exact Ideal.mul_mono_right (Ideal.pow_right_mono hN _)
      · rw [pow_add J (k + 1) 2]
        exact Ideal.mul_mono_left (Ideal.pow_right_mono hN _)

/-- Elements that are combinations of other elements, of squares and of nilpotent elements have
powers of this kind. -/
theorem exists_span_pow_le {n : ℕ} {η : Fin n → S} {κ : Fin n → ℕ} {H : Finset (Fin n)}
    {I : Ideal S} (e : Fin n → Fin n → S)
    (he : ∀ i ∈ H, ∀ j ∈ H, κ j ≤ κ i → e i j ∈ Ideal.span (Set.range η))
    (hη : ∀ i ∈ H, η i + ∑ j, η j * e i j ∈ I.radical) :
    ∃ r, Ideal.span (η '' H) ^ (r + 1) ≤ Ideal.span (η '' Hᶜ) * Ideal.span (Set.range η) ^ r ⊔
      Ideal.span (Set.range η) ^ (r + 2) ⊔ I := by
  set J := Ideal.span (Set.range η)
  set B := Ideal.span (η '' Hᶜ)
  have hJ (i) : η i ∈ J := Ideal.subset_span (Set.mem_range_self i)
  have hBJ : B ≤ J := Ideal.span_mono (Set.image_subset_range _ _)
  obtain ⟨C, hC⟩ := (Set.finite_range κ).bddAbove
  have h₁ (k : ℕ) (i) (hi : i ∈ H) (hk : C < κ i + k) : η i ∈ B ⊔ J ^ 2 ⊔ I.radical := by
    induction k generalizing i with
    | zero => exact absurd (hC ⟨i, rfl⟩) (by simpa using hk)
    | succ k ih =>
      have h₂ : ∑ j, η j * e i j ∈ B ⊔ J ^ 2 ⊔ I.radical := Ideal.sum_mem _ fun j _ => by
        by_cases hj : j ∈ H
        · obtain hij | hij := le_or_gt (κ j) (κ i)
          · refine Ideal.mem_sup_left (Ideal.mem_sup_right ?_)
            rw [pow_two]
            exact Ideal.mul_mem_mul (hJ j) (he i hi j hj hij)
          · exact Ideal.mul_mem_right _ _ (ih j hj (by lia))
        · exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_left (Ideal.mem_sup_left
            (Ideal.subset_span ⟨j, hj, rfl⟩)))
      exact (Submodule.add_mem_iff_left _ h₂).1 (Ideal.mem_sup_right (hη i hi))
  choose! u hu s hs hus using fun i (hi : i ∈ H) => Submodule.mem_sup.1 (h₁ (C + 1) i hi (by lia))
  have hsJ (i) (hi : i ∈ H) : s i ∈ J := by
    have h₂ : u i ∈ J := sup_le hBJ (Ideal.pow_le_self two_ne_zero) (hu i hi)
    exact (Submodule.add_mem_iff_right _ h₂).1 (hus i hi ▸ hJ i)
  obtain ⟨r, hr⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := Ideal.span (s '' H)) (J := I)
    (Ideal.span_le.2 (Set.image_subset_iff.2 hs)) (Submodule.fg_span (H.finite_toSet.image s))
  refine ⟨r, (Ideal.pow_succ_le_of_le (N := Ideal.span (s '' H)) hBJ
    (Ideal.span_le.2 (Set.image_subset_iff.2 hsJ)) ?_ r).trans (sup_le_sup le_rfl
      ((Ideal.pow_le_pow_right r.le_succ).trans hr))⟩
  refine Ideal.span_le.2 (Set.image_subset_iff.2 fun i hi => ?_)
  rw [Set.mem_preimage, ← hus i hi]
  exact add_mem (Ideal.mem_sup_left (hu i hi))
    (Ideal.mem_sup_right (Ideal.subset_span ⟨i, hi, rfl⟩))

end Ideal

namespace Koszul

variable {n : ℕ} {A P M S G : Type*} [CommRing A] [CommRing P] [CommRing S] [Algebra A S]
  [AddCommGroup M] [Module A M] [Module P M] [AddCommGroup G] [Module S G] {x : Fin n → P}
  {v : Fin n → M →+ M} {κ : Fin n → ℕ} {η θ : Fin n → S} {K : ℤ → AddSubgroup M}
  {𝒢 : ℤ → AddSubgroup G} {σ : ℤ → M → G}

/-- **The slope filtration is good** for the action of the polynomial ring by partners of the
operators in `H` and by the other operators. -/
theorem IsSymbol.exists_isGood_slope [Module (MvPolynomial (Fin n) A) M]
    (h : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ) (hp : IsPartner A v κ θ K σ)
    (hv : ∀ i j a, x i • v j a = v j (x i • a) + if i = j then a else 0)
    (hx : ∀ i (r : A) (a : M), x i • r • a = r • x i • a) {H : Finset (Fin n)}
    (hH : ∃ r, Ideal.span (η '' H) ^ (r + 1) ≤ Ideal.span (η '' Hᶜ) *
      Ideal.span (Set.range η) ^ r ⊔ Ideal.span (Set.range η) ^ (r + 2) ⊔ Module.annihilator S G)
    (hθ : Module.Finite (Algebra.adjoin A (θ '' H))
      (G ⧸ Ideal.span (Set.range η) • (⊤ : Submodule S G)))
    (hC : ∀ (r : A) (a : M), (C r : MvPolynomial (Fin n) A) • a = r • a)
    (hXH : ∀ i ∈ H, ∀ a : M, (X i : MvPolynomial (Fin n) A) • a = v i a)
    (hX : ∀ i ∉ H, ∀ a : M, (X i : MvPolynomial (Fin n) A) • a = x i • a) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, IsGood A
      (fun i => if i ∈ H then (q * (κ i + 1) : ℤ) else -(q * κ i + 1)) (slope x κ K q) := by
  classical
  obtain ⟨r, hr⟩ := hH
  obtain ⟨Y, hY, hYN⟩ := h.exists_finset_induction hp hθ
  refine ⟨r + 2, fun q hq => ?_⟩
  set β : Fin n → ℤ := fun i => if i ∈ H then (q * (κ i + 1) : ℤ) else -(q * κ i + 1) with hβ
  let B : Finset (Multiset (Fin n)) := (r • Finset.univ.val : Multiset (Fin n)).powerset.toFinset
  let E : Finset (M × ℤ) := (B ×ˢ Y).image fun e =>
    ((e.1.map x).prod • e.2.1, q * e.2.2 - fall κ q e.1)
  let T (m : ℤ) : AddSubgroup M := combinations A β E m ⊔ slope x κ K q (m - 1)
  have hFT {m m' : ℤ} {z : M} (hz : z ∈ slope x κ K q m) (hm : m ≤ m' - 1) : z ∈ T m' :=
    AddSubgroup.mem_sup_right (h.slope_mono q hm hz)
  have hXF (m i) (z) (hz : z ∈ slope x κ K q m) :
      (X i : MvPolynomial (Fin n) A) • z ∈ slope x κ K q (m + β i) := by
    by_cases hi : i ∈ H
    · rw [hXH i hi, hβ]
      simpa [hi] using h.apply_mem_slope hp hv (by lia) i hz
    · rw [hX i hi, hβ]
      simpa [hi, sub_eq_add_neg] using h.smul_mem_slope i hz
  have hPT {m d : ℤ} {z : M} {Q : MvPolynomial (Fin n) A} (hQ : IsWeightedHomogeneous β Q d)
      (hQF : ∀ m, ∀ z ∈ slope x κ K q m, Q • z ∈ slope x κ K q (m + d)) (hz : z ∈ T m) :
      Q • z ∈ T (m + d) := by
    obtain ⟨y, hy, w, hw, rfl⟩ := AddSubgroup.mem_sup.1 hz
    rw [smul_add]
    refine AddSubgroup.add_mem_sup (smul_mem_combinations hQ hy) ?_
    rw [← sub_add_eq_add_sub]
    exact hQF _ w hw
  have hB (s : Multiset (Fin n)) (hs : s.card ≤ r) : s ∈ B := by
    rw [Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
    intro i
    rw [Multiset.count_nsmul, Multiset.count_univ, mul_one]
    exact (Multiset.count_le_card i s).trans hs
  -- products of few operators
  have h₁ (s : Multiset (Fin n)) (hs : s ∈ B) (j) (y) (hy : y ∈ K j) :
      (s.map x).prod • y ∈ T (q * j - fall κ q s) := by
    let N (j : ℤ) : AddSubgroup M := ⨅ s ∈ B, (T (q * j - fall κ q s)).comap
      (DistribSMul.toAddMonoidHom M (s.map x).prod)
    have hN (j y) : y ∈ N j ↔ ∀ s ∈ B, (s.map x).prod • y ∈ T (q * j - fall κ q s) := by
      simp [N, AddSubgroup.mem_iInf]
    refine (hN j y).1 (hYN N (fun e he => (hN _ _).2 fun s hs => ?_)
      (fun j y hy => (hN _ _).2 fun s hs => ?_) (fun j i y hy => (hN _ _).2 fun s hs => ?_)
      (fun j i hi y hy hy' => (hN _ _).2 fun s hs => ?_)
      (fun j a y hy hy' => (hN _ _).2 fun s hs => ?_) j hy) s hs
    · refine AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨_, Finset.mem_image.2
        ⟨(s, e), Finset.mem_product.2 ⟨hs, he⟩, rfl⟩, 1, ?_, one_smul _ _⟩)
      simpa using isWeightedHomogeneous_one A β
    · exact hFT (h.prod_smul_mem_slope s (h.mem_slope_of_mem q hy)) (by rw [mul_sub_one]; lia)
    · exact hFT (h.prod_smul_mem_slope s (h.smul_mem_slope i (h.mem_slope_of_mem q hy)))
        (by rw [mul_add]; lia)
    · have h₁ := hPT (isWeightedHomogeneous_X A β i) (fun m => hXF m i) ((hN _ _).1 hy' s hs)
      have h₂ : q * (j + κ i + 1) - fall κ q s = q * j - fall κ q s + β i := by
        rw [hβ]
        simp only [hi, if_true]
        ring
      have h₃ := hFT (m' := q * (j + κ i + 1) - fall κ q s) (h.prod_smul_sub_mem_slope hv q s i hy)
        (by rw [mul_add, mul_add]; lia)
      rw [hXH i hi, ← h₂] at h₁
      simpa using add_mem h₁ h₃
    · have h₁ := hPT (isWeightedHomogeneous_C β a) (fun m z hz => by
        rw [hC, add_zero]
        exact h.smul_mem_slope_of_mem hp hx a hz) ((hN _ _).1 hy' s hs)
      rwa [hC, add_zero, ← prod_smul_smul_comm hx] at h₁
  have h₂ (s : Multiset (Fin n)) (hs : (s.filter (· ∈ H)).card ≤ r) (j) (y) (hy : y ∈ K j) :
      (s.map x).prod • y ∈ T (q * j - fall κ q s) := by
    have h₂ (t : Multiset (Fin n)) (ht : ∀ i ∈ t, i ∉ H) {m : ℤ} {z : M} (hz : z ∈ T m) :
        (t.map x).prod • z ∈ T (m - fall κ q t) := by
      induction t using Multiset.induction_on with
      | empty => simpa [fall] using hz
      | cons i t ih =>
        have hi := ht i (by simp)
        have h₃ := hPT (isWeightedHomogeneous_X A β i) (fun m => hXF m i)
          (ih fun j hj => ht j (by simp [hj]))
        rw [hX i hi, hβ] at h₃
        simp only [hi, if_false] at h₃
        rwa [Multiset.map_cons, Multiset.prod_cons, mul_smul, fall_cons, ← sub_sub, sub_eq_add_neg]
    have h₃ := h₂ (s.filter (· ∉ H)) (by simp) (h₁ _ (hB _ hs) j y hy)
    rwa [← mul_smul, ← Multiset.prod_add, ← Multiset.map_add, add_comm (s.filter (· ∉ H)), sub_sub,
      ← fall_add, Multiset.filter_add_not] at h₃
  have h₃ (k : ℕ) (s : Multiset (Fin n)) (hs : (s.filter (· ∈ H)).card ≤ k) (j) (y) (hy : y ∈ K j) :
      (s.map x).prod • y ∈ T (q * j - fall κ q s) := by
    induction k generalizing s j y with
    | zero => exact h₂ s (hs.trans r.zero_le) j y hy
    | succ k ih =>
      obtain hsr | hsr := le_or_gt (s.filter (· ∈ H)).card r
      · exact h₂ s hsr j y hy
      obtain ⟨γ, hγ⟩ := Multiset.card_pos_iff_exists_mem.1
        (Multiset.card_powersetCard (r + 1) (s.filter (· ∈ H)) ▸ Nat.choose_pos hsr)
      obtain ⟨hγ, hγr⟩ := Multiset.mem_powersetCard.1 hγ
      obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 (hγ.trans (Multiset.filter_le _ _))
      have hγH (i) (hi : i ∈ γ) : i ∈ H := (Multiset.mem_filter.1 (Multiset.mem_of_le hγ hi)).2
      rw [Multiset.filter_add, Multiset.card_add, Multiset.filter_eq_self.2 hγH, hγr] at hs
      have h₄ := h.prod_smul_mem_sup hr hγH hγr (p := j - (γ.map κ).sum) (by simpa using hy)
      rw [add_comm γ t, Multiset.map_add, Multiset.prod_add, mul_smul]
      refine (sup_le (sup_le ((AddSubgroup.closure_le _).2 ?_) fun w hw => ?_) fun w hw => ?_ :
        _ ≤ (T (q * j - fall κ q (t + γ))).comap
          (DistribSMul.toAddMonoidHom M (t.map x).prod)) h₄
      · rintro _ ⟨i, hi, w, hw, rfl⟩
        change (t.map x).prod • x i • w ∈ T _
        rw [← mul_smul]
        refine (powers_le_of_forall fun δ hδ y hy => ?_ : _ ≤ (T (q * j - fall κ q (t + γ))).comap
          (DistribSMul.toAddMonoidHom M ((t.map x).prod * x i))) hw
        have h₅ := ih (i ::ₘ (t + δ)) (by
          rw [Multiset.filter_cons_of_neg _ hi, Multiset.filter_add, Multiset.card_add]
          have := hδ ▸ Multiset.card_le_card (Multiset.filter_le (· ∈ H) δ)
          lia) _ y hy
        have h₆ : q * (j - (γ.map κ).sum + κ i + (δ.map κ).sum) - fall κ q (i ::ₘ (t + δ)) =
            q * j - fall κ q (t + γ) := by
          rw [fall_cons, fall_add, fall_add, fall, fall, fall, hγr, hδ]
          push_cast
          ring
        rw [h₆, Multiset.map_cons, Multiset.prod_cons, Multiset.map_add, Multiset.prod_add,
          ← mul_assoc, mul_smul, mul_comm (x i)] at h₅
        exact h₅
      · have h₅ := h.prod_smul_mem_slope t (h.mem_slope (q := q)
          (m := q * (j - (γ.map κ).sum) - (r + 2)) hw (by simp))
        refine hFT h₅ ?_
        rw [fall_add, fall, fall, hγr, mul_sub]
        lia
      · refine hFT (h.prod_smul_mem_slope t (h.mem_slope_of_mem q hw)) ?_
        rw [fall_add, fall, fall, hγr, mul_sub, mul_sub]
        lia
  refine isGood_of_le_combinations (E := E) (h.slope_mono q) (fun z => ?_) (fun m a z hz => ?_) hXF
    (fun e he => ?_) fun m => ?_
  · obtain ⟨j, hj⟩ := h.exists_mem z
    exact ⟨_, h.mem_slope_of_mem q hj⟩
  · exact hC a z ▸ h.smul_mem_slope_of_mem hp hx a hz
  · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    exact h.prod_smul_mem_slope _ (h.mem_slope_of_mem q (hY _ (Finset.mem_product.1 he').2))
  · refine slope_le_of_forall fun s j hj y hy => ?_
    obtain hj | hj := hj.eq_or_lt
    · exact hj ▸ h₃ _ s le_rfl j y hy
    · exact hFT (h.prod_smul_mem_slope s (h.mem_slope_of_mem q hy)) (by lia)

end Koszul
