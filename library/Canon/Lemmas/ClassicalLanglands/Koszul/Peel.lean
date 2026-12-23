/-
Removing one operator from a Koszul complex.
-/
import Canon.Lemmas.ClassicalLanglands.Koszul.ExactAt

/-!
# Removing one operator from a Koszul complex

If one of the operators of a Koszul complex is injective, then the cohomology is that of the other
operators on its cokernel, one degree lower.  If it is surjective, then the cohomology is that of
the other operators on its kernel.

## Main results

* `Koszul.isExactAt_insert_iff_of_injective`
* `Koszul.isExactAt_insert_iff_of_surjective`
-/

namespace Koszul

open CochainComplex

variable {n : ℕ} {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {f : Fin n → Module.End R M} {f' : Fin n → Module.End R N} {s : Finset (Fin n)}
  {i : Fin n}

/-- The differential only uses smaller sets. -/
theorem deriv_congr {a b : Finset (Fin n) → M} {t : Finset (Fin n)}
    (h : ∀ j ∈ t, a (t.erase j) = b (t.erase j)) : deriv f a t = deriv f b t := by
  simp only [deriv_apply]
  exact Finset.sum_congr rfl fun j hj => by rw [h j hj]

/-- The square of the differential vanishes where the operators commute. -/
theorem deriv_deriv_of_commute (hc : ∀ j ∈ s, ∀ k ∈ s, Commute (f j) (f k))
    (a : Finset (Fin n) → M) {t : Finset (Fin n)} (ht : t ⊆ s) : deriv f (deriv f a) t = 0 := by
  let f₀ (j : Fin n) : Module.End R M := if j ∈ s then f j else 0
  have h1 (b : Finset (Fin n) → M) {t : Finset (Fin n)} (ht : t ⊆ s) :
      deriv f b t = deriv f₀ b t := by
    simp only [deriv_apply, f₀]
    exact Finset.sum_congr rfl fun j hj => by rw [if_pos (ht hj)]
  have h2 (j k : Fin n) : Commute (f₀ j) (f₀ k) := by
    simp only [f₀]
    split_ifs with hj hk
    · exact hc j hj k hk
    · exact Commute.zero_right _
    · exact Commute.zero_left _
    · exact Commute.zero_left _
  rw [h1 _ ht, deriv_congr (b := deriv f₀ a) fun j _ => h1 a ((t.erase_subset j).trans ht)]
  exact congrFun (deriv_deriv h2 a) t

/-- Linear maps which respect the operators respect the differentials. -/
theorem map_deriv {g : M →ₗ[R] N} {t : Finset (Fin n)} (h : ∀ j ∈ t, f' j ∘ₗ g = g ∘ₗ f j)
    (a : Finset (Fin n) → M) : g (deriv f a t) = deriv f' (g ∘ a) t := by
  simp only [deriv_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun j hj => congrArg _ (LinearMap.congr_fun (h j hj) _).symm

/-- The contraction on the sets without `i`. -/
theorem contract_of_notMem {a : Finset (Fin n) → M} {t : Finset (Fin n)} (hi : i ∉ t) :
    contract (R := R) i a t = koszulSign (insert i t) i • a (insert i t) := by
  rw [contract_apply, if_neg hi]

/-- A cochain with given contraction and given values off the sets with `i`. -/
theorem exists_contract_eq (i : Fin n) (e b : Finset (Fin n) → M) :
    ∃ a : Finset (Fin n) → M, ∀ t, i ∉ t → contract (R := R) i a t = e t ∧ a t = b t ∧
      a (insert i t) = koszulSign (insert i t) i • e t := by
  refine ⟨fun t => if i ∈ t then koszulSign t i • e (t.erase i) else b t, fun t ht => ?_⟩
  rw [contract_of_notMem ht]
  simp [ht, smul_smul, koszulSign_mul_self]

/-- A cocycle of a Koszul complex with an injective operator is a coboundary if and only if its
contraction is one on the cokernel. -/
theorem exists_deriv_eq_iff_of_injective (hi : i ∉ s)
    (hc : ∀ j ∈ insert i s, ∀ k ∈ insert i s, Commute (f j) (f k)) (hf : Function.Injective (f i))
    {g : M →ₗ[R] N} (hg : Function.Surjective g) (hfg : LinearMap.ker g = LinearMap.range (f i))
    (hff' : ∀ j ∈ s, f' j ∘ₗ g = g ∘ₗ f j) {a : Finset (Fin n) → M}
    (ha : ∀ t ⊆ insert i s, deriv f a t = 0) :
    (∃ c : Finset (Fin n) → M, ∀ t ⊆ insert i s, deriv f c t = a t) ↔
      ∃ c : Finset (Fin n) → N, ∀ t ⊆ s, deriv f' c t = g (contract (R := R) i a t) := by
  have hit {t : Finset (Fin n)} (ht : t ⊆ s) : i ∉ t := fun h => hi (ht h)
  have hts {t : Finset (Fin n)} (ht : t ⊆ s) : insert i t ⊆ insert i s :=
    Finset.insert_subset_insert i ht
  constructor
  · rintro ⟨c, hca⟩
    refine ⟨-(g ∘ contract (R := R) i c), fun t ht => ?_⟩
    have h1 := deriv_contract_add f i c t
    have h2 : g (f i (c t)) = 0 := LinearMap.mem_ker.1 (hfg ▸ LinearMap.mem_range_self (f i) _)
    rw [contract_of_notMem (hit ht) (a := deriv f c), hca _ (hts ht),
      ← contract_of_notMem (R := R) (hit ht)] at h1
    rw [map_neg, Pi.neg_apply, ← map_deriv fun j hj => hff' j (ht hj), neg_eq_iff_add_eq_zero,
      ← map_add, h1, h2]
  · rintro ⟨c, hca⟩
    choose e he using fun t => hg (c t)
    have h1 (t : Finset (Fin n)) : ∃ b, t ⊆ s → f i b = contract (R := R) i a t - deriv f e t := by
      by_cases ht : t ⊆ s
      · have h2 : contract (R := R) i a t - deriv f e t ∈ LinearMap.range (f i) := by
          rw [← hfg, LinearMap.mem_ker, map_sub, map_deriv fun j hj => hff' j (ht hj),
            show g ∘ e = c from funext he, hca t ht, sub_self]
        exact h2.imp fun b hb _ => hb
      · exact ⟨0, fun h => (ht h).elim⟩
    choose b hb using h1
    obtain ⟨c, hc1⟩ := exists_contract_eq (R := R) i (-e) b
    have h2 {t : Finset (Fin n)} (ht : t ⊆ s) :
        contract (R := R) i (deriv f c) t = contract (R := R) i a t := by
      have h3 := deriv_contract_add f i c t
      rw [deriv_congr (b := -e) fun j _ => (hc1 _ (hit ((t.erase_subset j).trans ht))).1, map_neg,
        Pi.neg_apply, (hc1 t (hit ht)).2.1, hb t ht, neg_add_eq_iff_eq_add, add_sub_cancel] at h3
      exact h3
    refine ⟨c, fun t ht => ?_⟩
    by_cases hit' : i ∈ t
    · have h3 := h2 (t := t.erase i) (Finset.subset_insert_iff.1 ht)
      rw [contract_of_notMem (Finset.notMem_erase i t),
        contract_of_notMem (Finset.notMem_erase i t), Finset.insert_erase hit'] at h3
      have h4 := congrArg (koszulSign t i • ·) h3
      simpa [smul_smul, koszulSign_mul_self] using h4
    · have hts' : t ⊆ s := (Finset.subset_insert_iff_of_notMem hit').1 ht
      refine hf ?_
      rw [← deriv_contract_add f i, ← deriv_contract_add f i, contract_of_notMem hit',
        contract_of_notMem hit', deriv_deriv_of_commute hc _ (hts hts'), ha _ (hts hts')]
      exact congrArg (· + _) (deriv_congr fun j _ => h2 ((t.erase_subset j).trans hts'))

/-- **Removing an injective operator.** -/
theorem isExactAt_insert_iff_of_injective (hi : i ∉ s)
    (hc : ∀ j ∈ insert i s, ∀ k ∈ insert i s, Commute (f j) (f k)) (hf : Function.Injective (f i))
    {g : M →ₗ[R] N} (hg : Function.Surjective g) (hfg : LinearMap.ker g = LinearMap.range (f i))
    (hff' : ∀ j ∈ s, f' j ∘ₗ g = g ∘ₗ f j) (p : ℕ) :
    IsExactAt f (insert i s) (p + 1) ↔ IsExactAt f' s p := by
  have hit {t : Finset (Fin n)} (ht : t ⊆ s) : i ∉ t := fun h => hi (ht h)
  have hts {t : Finset (Fin n)} (ht : t ⊆ s) : insert i t ⊆ insert i s :=
    Finset.insert_subset_insert i ht
  refine ⟨fun h a ha ha' => ?_, fun h a ha ha' => ?_⟩
  · have h1 (t : Finset (Fin n)) : ∃ e, g e = a t ∧ (a t = 0 → e = 0) := by
      by_cases h0 : a t = 0
      · exact ⟨0, by rw [h0, map_zero], fun _ => rfl⟩
      · exact (hg (a t)).imp fun e he => ⟨he, fun h => (h0 h).elim⟩
    choose e he he0 using h1
    have h2 (t : Finset (Fin n)) : ∃ b, (t ⊆ s → f i b = deriv f e t) ∧
        (deriv f e t = 0 → b = 0) := by
      by_cases h0 : deriv f e t = 0
      · exact ⟨0, fun _ => by rw [h0, map_zero], fun _ => rfl⟩
      by_cases ht : t ⊆ s
      · have h2 : deriv f e t ∈ LinearMap.range (f i) := by
          rw [← hfg, LinearMap.mem_ker, map_deriv fun j hj => hff' j (ht hj),
            show g ∘ e = a from funext he, ha' t ht]
        exact h2.imp fun b hb => ⟨fun _ => hb, fun h => (h0 h).elim⟩
      · exact ⟨0, fun h => (ht h).elim, fun _ => rfl⟩
    choose b hb hb0 using h2
    obtain ⟨c, hc1⟩ := exists_contract_eq (R := R) i e b
    have h3 {t : Finset (Fin n)} (ht : t ⊆ s) : contract (R := R) i (deriv f c) t = 0 := by
      have h3 := deriv_contract_add f i c t
      rw [deriv_congr (b := e) fun j _ => (hc1 _ (hit ((t.erase_subset j).trans ht))).1,
        (hc1 t (hit ht)).2.1, hb t ht, add_eq_left] at h3
      exact h3
    have h4 (t) (ht : t ⊆ insert i s) : deriv f c t = 0 := by
      by_cases hit' : i ∈ t
      · have h4 := h3 (t := t.erase i) (Finset.subset_insert_iff.1 ht)
        rw [contract_of_notMem (Finset.notMem_erase i t), Finset.insert_erase hit'] at h4
        have h5 := congrArg (koszulSign t i • ·) h4
        simpa [smul_smul, koszulSign_mul_self] using h5
      · have hts' : t ⊆ s := (Finset.subset_insert_iff_of_notMem hit').1 ht
        refine hf ?_
        rw [← deriv_contract_add f i, contract_of_notMem hit', deriv_deriv_of_commute hc _
          (hts hts'), smul_zero, add_zero, map_zero, deriv_congr (b := 0) fun j _ =>
            h3 ((t.erase_subset j).trans hts'), map_zero, Pi.zero_apply]
    have h5 (t) (ht : t ⊆ insert i s) (htp : t.card ≠ p + 1) : c t = 0 := by
      by_cases hit' : i ∈ t
      · have h5 := (hc1 (t.erase i) (Finset.notMem_erase i t)).2.2
        rw [Finset.insert_erase hit'] at h5
        rw [h5, he0 _ (ha _ (Finset.subset_insert_iff.1 ht) fun h6 => htp ?_), smul_zero]
        rw [← h6, Finset.card_erase_add_one hit']
      · have hts' : t ⊆ s := (Finset.subset_insert_iff_of_notMem hit').1 ht
        rw [(hc1 t hit').2.1, hb0 t]
        rw [deriv_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [he0 _ (ha _ ((t.erase_subset j).trans hts') fun h6 => htp ?_), map_zero, smul_zero]
        rw [← h6, Finset.card_erase_add_one hj]
    obtain ⟨c', hc'⟩ := (exists_deriv_eq_iff_of_injective hi hc hf hg hfg hff' h4).1 (h c h5 h4)
    exact ⟨c', fun t ht => (hc' t ht).trans ((congrArg g (hc1 t (hit ht)).1).trans (he t))⟩
  · refine (exists_deriv_eq_iff_of_injective hi hc hf hg hfg hff' ha').2
      (h (g ∘ contract (R := R) i a) (fun t ht htp => ?_) fun t ht => ?_)
    · rw [Function.comp_apply, contract_of_notMem (hit ht), ha _ (hts ht) (by
        rw [Finset.card_insert_of_notMem (hit ht)]; omega), smul_zero, map_zero]
    · have h1 := deriv_contract_add f i a t
      rw [contract_of_notMem (R := R) (hit ht) (a := deriv f a), ha' _ (hts ht), smul_zero,
        add_zero] at h1
      rw [← map_deriv fun j hj => hff' j (ht hj), h1]
      exact LinearMap.mem_ker.1 (hfg ▸ LinearMap.mem_range_self (f i) _)

/-- A Koszul complex with an injective operator is exact in the degree zero. -/
theorem isExactAt_insert_zero (hf : Function.Injective (f i)) :
    IsExactAt f (insert i s) 0 := by
  intro a ha ha'
  have h1 : a ∅ = 0 := by
    have h2 := ha' {i} (by simp)
    rw [deriv_apply, Finset.sum_singleton, Finset.erase_singleton] at h2
    have h3 := congrArg (koszulSign {i} i • ·) h2
    simp only [smul_smul, koszulSign_mul_self, one_smul, smul_zero] at h3
    exact hf (h3.trans (map_zero _).symm)
  refine ⟨0, fun t ht => ?_⟩
  rw [map_zero, Pi.zero_apply]
  obtain rfl | h2 := t.eq_empty_or_nonempty
  · exact h1.symm
  · exact (ha t ht (Finset.card_pos.2 h2).ne').symm

/-- A cochain has the contraction of a coboundary. -/
private theorem exists_contract_deriv_eq (hf : Function.Surjective (f i))
    (a : Finset (Fin n) → M) : ∃ e : Finset (Fin n) → M, (∀ t, a (insert i t) = 0 → e t = 0) ∧
      ∀ t, i ∉ t → contract (R := R) i (deriv f e) t = contract (R := R) i a t := by
  have h1 (t : Finset (Fin n)) : ∃ e, f i e = contract (R := R) i a t ∧
      (contract (R := R) i a t = 0 → e = 0) := by
    by_cases h0 : contract (R := R) i a t = 0
    · exact ⟨0, by rw [h0, map_zero], fun _ => rfl⟩
    · exact (hf _).imp fun e he => ⟨he, fun h => (h0 h).elim⟩
  choose e he he0 using h1
  refine ⟨e, fun t ht => he0 t ?_, fun t ht => ?_⟩
  · rw [contract_apply, ht, smul_zero, ite_self]
  · have h2 (t : Finset (Fin n)) : contract (R := R) i e t = 0 := by
      rw [contract_apply]
      split_ifs with h
      · rfl
      · rw [he0 _ (by rw [contract_apply, if_pos (Finset.mem_insert_self i t)]), smul_zero]
    have h3 := deriv_contract_add f i e t
    rwa [deriv_congr (b := 0) fun j _ => h2 _, map_zero, Pi.zero_apply, zero_add, he] at h3

/-- Cochains with values in the kernel of an operator. -/
private theorem exists_deriv_eq_map {g : N →ₗ[R] M} (hg : ∀ x, f i (g x) = 0)
    (hff' : ∀ j ∈ s, f j ∘ₗ g = g ∘ₗ f' j) (hi : i ∉ s) (c : Finset (Fin n) → N) :
    ∃ a : Finset (Fin n) → M, (∀ t ⊆ s, a t = g (c t) ∧ deriv f a t = g (deriv f' c t)) ∧
      ∀ t, i ∈ t → a t = 0 ∧ deriv f a t = 0 := by
  refine ⟨fun t => if i ∈ t then 0 else g (c t), fun t ht => ⟨if_neg fun h => hi (ht h), ?_⟩,
    fun t ht => ⟨if_pos ht, ?_⟩⟩
  · rw [map_deriv fun j hj => hff' j (ht hj)]
    exact deriv_congr fun j _ => if_neg fun h => hi (ht (Finset.mem_of_mem_erase h))
  · rw [deriv_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain rfl | hji := eq_or_ne j i
    · rw [if_neg (Finset.notMem_erase j t), hg, smul_zero]
    · rw [if_pos (Finset.mem_erase.2 ⟨hji.symm, ht⟩), map_zero, smul_zero]

/-- **Removing a surjective operator.** -/
theorem isExactAt_insert_iff_of_surjective (hi : i ∉ s)
    (hc : ∀ j ∈ insert i s, ∀ k ∈ insert i s, Commute (f j) (f k)) (hf : Function.Surjective (f i))
    {g : N →ₗ[R] M} (hg : Function.Injective g) (hfg : LinearMap.range g = LinearMap.ker (f i))
    (hff' : ∀ j ∈ s, f j ∘ₗ g = g ∘ₗ f' j) (p : ℕ) :
    IsExactAt f (insert i s) p ↔ IsExactAt f' s p := by
  have hit {t : Finset (Fin n)} (ht : t ⊆ s) : i ∉ t := fun h => hi (ht h)
  have hts {t : Finset (Fin n)} (ht : t ⊆ s) : insert i t ⊆ insert i s :=
    Finset.insert_subset_insert i ht
  have hgf (x : N) : f i (g x) = 0 := LinearMap.mem_ker.1 (hfg ▸ LinearMap.mem_range_self g x)
  -- Every cochain is, up to a coboundary, one with values in the kernel.
  have h1 (a : Finset (Fin n) → M) (ha : ∀ t ⊆ s, deriv f a (insert i t) = 0) :
      ∃ (e : Finset (Fin n) → M) (b : Finset (Fin n) → N), (∀ t, a (insert i t) = 0 → e t = 0) ∧
        (∀ t ⊆ s, g (b t) = a t - deriv f e t) ∧
        ∀ t, i ∈ t → a t - deriv f e t = 0 := by
    obtain ⟨e, he, he'⟩ := exists_contract_deriv_eq (R := R) hf a
    have h2 (t) (ht : i ∉ t) : contract (R := R) i (a - deriv f e) t = 0 := by
      rw [map_sub, Pi.sub_apply, he' t ht, sub_self]
    have h3 (t : Finset (Fin n)) : ∃ b, t ⊆ s → g b = a t - deriv f e t := by
      by_cases ht : t ⊆ s
      · have h3 : a t - deriv f e t ∈ LinearMap.range g := by
          have h4 := deriv_contract_add f i (a - deriv f e) t
          rw [deriv_congr (b := 0) fun j _ => h2 _ (hit ((t.erase_subset j).trans ht)), map_zero,
            Pi.zero_apply, zero_add, contract_of_notMem (hit ht), map_sub, Pi.sub_apply,
            ha t ht, deriv_deriv_of_commute hc _ (hts ht), sub_self, smul_zero] at h4
          rw [hfg, LinearMap.mem_ker]
          exact h4.symm
        exact h3.imp fun b hb _ => hb
      · exact ⟨0, fun h => (ht h).elim⟩
    choose b hb using h3
    refine ⟨e, b, he, hb, fun t ht => ?_⟩
    have h4 := h2 (t.erase i) (Finset.notMem_erase i t)
    rw [contract_of_notMem (Finset.notMem_erase i t), Finset.insert_erase ht] at h4
    have h5 := congrArg (koszulSign t i • ·) h4
    simpa [smul_smul, koszulSign_mul_self] using h5
  refine ⟨fun h a ha ha' => ?_, fun h a ha ha' => ?_⟩
  · obtain ⟨b, hb, hb'⟩ := exists_deriv_eq_map hgf hff' hi a
    have h2 (t) (ht : t ⊆ insert i s) (htp : t.card ≠ p) : b t = 0 := by
      by_cases hit' : i ∈ t
      · exact (hb' t hit').1
      · have hts' : t ⊆ s := (Finset.subset_insert_iff_of_notMem hit').1 ht
        rw [(hb t hts').1, ha t hts' htp, map_zero]
    have h3 (t) (ht : t ⊆ insert i s) : deriv f b t = 0 := by
      by_cases hit' : i ∈ t
      · exact (hb' t hit').2
      · have hts' : t ⊆ s := (Finset.subset_insert_iff_of_notMem hit').1 ht
        rw [(hb t hts').2, ha' t hts', map_zero]
    obtain ⟨c, hc'⟩ := h b h2 h3
    obtain ⟨e, c', -, hc1, -⟩ := h1 c fun t ht => (hc' _ (hts ht)).trans
      (hb' _ (Finset.mem_insert_self i t)).1
    refine ⟨c', fun t ht => hg ?_⟩
    rw [map_deriv fun j hj => hff' j (ht hj), deriv_congr (b := c - deriv f e) fun j _ =>
      hc1 _ ((t.erase_subset j).trans ht), map_sub, Pi.sub_apply, deriv_deriv_of_commute hc _
        (ht.trans (Finset.subset_insert i s)), sub_zero,
        hc' t (ht.trans (Finset.subset_insert i s)), (hb t ht).1]
  · obtain ⟨e, b, he, hb, hb'⟩ := h1 a fun t ht => ha' _ (hts ht)
    have h2 (t) (ht : t ⊆ s) (htp : t.card ≠ p) : b t = 0 := hg <| by
      rw [hb t ht, ha t (ht.trans (Finset.subset_insert i s)) htp, map_zero, zero_sub,
        neg_eq_zero, deriv_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [he _ (ha _ (hts ((t.erase_subset j).trans ht)) ?_), map_zero, smul_zero]
      rwa [Finset.card_insert_of_notMem fun h => hit ht (Finset.mem_of_mem_erase h),
        Finset.card_erase_add_one hj]
    have h3 (t) (ht : t ⊆ s) : deriv f' b t = 0 := hg <| by
      rw [map_deriv fun j hj => hff' j (ht hj), deriv_congr (b := a - deriv f e) fun j _ =>
        hb _ ((t.erase_subset j).trans ht), map_sub, Pi.sub_apply, deriv_deriv_of_commute hc _
          (ht.trans (Finset.subset_insert i s)), sub_zero,
          ha' t (ht.trans (Finset.subset_insert i s)), map_zero]
    obtain ⟨c, hc'⟩ := h b h2 h3
    obtain ⟨c', hc1, hc2⟩ := exists_deriv_eq_map hgf hff' hi c
    refine ⟨c' + e, fun t ht => ?_⟩
    rw [map_add, Pi.add_apply]
    by_cases hit' : i ∈ t
    · rw [(hc2 t hit').2, zero_add, ← sub_eq_zero.1 (hb' t hit')]
    · have hts' : t ⊆ s := (Finset.subset_insert_iff_of_notMem hit').1 ht
      rw [(hc1 t hts').2, hc' t hts', hb t hts', sub_add_cancel]

end Koszul
