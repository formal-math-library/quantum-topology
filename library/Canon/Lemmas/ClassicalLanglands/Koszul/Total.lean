import Canon.Lemmas.ClassicalLanglands.Koszul.Peel

/-!
# Koszul complexes of operators on a complex

The cochains of the Koszul complex of operators `f i`, `i ∈ s`, with values in a module with a
differential `δ` that commutes with the operators form a total complex.  If the module is graded,
such as the direct sum of a complex, the total complex is graded, too.

## Main definitions and results

* `Koszul.total`: the total differential.
* `Koszul.IsTotallyExact`, `Koszul.IsTotallyExactAt`: exactness, also in one total degree.
* `Koszul.isTotallyExactAt_insert_iff`: injective operators pass to their cokernel.
* `Koszul.isTotallyExactAt_of_isExactAt`: exactness from that of the cohomology.
* `Koszul.isTotallyExactAt_iff_isExactAt`: the total complex if the cohomology of the module has
  Koszul cohomology in one degree only.
-/

namespace Koszul

open CochainComplex

variable {n : ℕ} {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- The total differential of the cochains with values in a module with a differential. -/
def total (δ : Module.End R M) (f : Fin n → Module.End R M) : Module.End R (Finset (Fin n) → M) :=
  deriv f + LinearMap.pi fun t => (-1 : ℤ) ^ t.card • (δ ∘ₗ LinearMap.proj t)

theorem total_apply (δ : Module.End R M) (f : Fin n → Module.End R M) (a : Finset (Fin n) → M)
    (t : Finset (Fin n)) : total δ f a t = deriv f a t + (-1 : ℤ) ^ t.card • δ (a t) := by
  simp [total]

/-- The total complex of the operators `f i`, `i ∈ s`, is exact. -/
def IsTotallyExact (δ : Module.End R M) (f : Fin n → Module.End R M) (s : Finset (Fin n)) : Prop :=
  ∀ a : Finset (Fin n) → M, (∀ t ⊆ s, total δ f a t = 0) →
    ∃ c : Finset (Fin n) → M, ∀ t ⊆ s, total δ f c t = a t

variable {δ : Module.End R M} {δ' : Module.End R N} {f : Fin n → Module.End R M}
  {f' : Fin n → Module.End R N} {s : Finset (Fin n)} {i : Fin n}

/-- The total differential only uses smaller sets. -/
theorem total_congr {a b : Finset (Fin n) → M} {t : Finset (Fin n)} (h : ∀ u ⊆ t, a u = b u) :
    total δ f a t = total δ f b t := by
  rw [total_apply, total_apply, h t subset_rfl, deriv_congr fun j _ => h _ (t.erase_subset j)]

/-- The square of the total differential vanishes. -/
theorem total_total (hc : ∀ j ∈ s, ∀ k ∈ s, Commute (f j) (f k)) (hδ : δ ∘ₗ δ = 0)
    (hcδ : ∀ j ∈ s, Commute δ (f j)) (a : Finset (Fin n) → M) {t : Finset (Fin n)} (ht : t ⊆ s) :
    total δ f (total δ f a) t = 0 := by
  have h1 : deriv f (fun u => (-1 : ℤ) ^ u.card • δ (a u)) t =
      -((-1 : ℤ) ^ t.card • δ (deriv f a t)) := by
    simp only [deriv_apply, map_sum, map_zsmul, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.card_erase_add_one hj, pow_succ, mul_neg_one, neg_smul, neg_neg, smul_comm]
    exact congrArg _ (congrArg _ (LinearMap.congr_fun (hcδ j (ht hj)) _).symm)
  have h2 : total δ f a = deriv f a + fun u => (-1 : ℤ) ^ u.card • δ (a u) :=
    funext (total_apply δ f a)
  rw [total_apply, h2, map_add, Pi.add_apply, Pi.add_apply, deriv_deriv_of_commute hc a ht, h1,
    map_add, map_zsmul, show δ (δ (a t)) = 0 from LinearMap.congr_fun hδ _, smul_zero, add_zero,
    zero_add, neg_add_cancel]

/-- The operators act on the cohomology of the total complex as zero. -/
theorem total_contract_add (i : Fin n) (a : Finset (Fin n) → M) (t : Finset (Fin n)) :
    total δ f (contract (R := R) i a) t + contract (R := R) i (total δ f a) t = f i (a t) := by
  have h2 : total δ f a = deriv f a + fun u => (-1 : ℤ) ^ u.card • δ (a u) :=
    funext (total_apply δ f a)
  have h1 : (-1 : ℤ) ^ t.card • δ (contract (R := R) i a t) +
      contract (R := R) i (fun u => (-1 : ℤ) ^ u.card • δ (a u)) t = 0 := by
    rw [contract_apply, contract_apply]
    split_ifs with hi
    · simp
    · rw [Finset.card_insert_of_notMem hi, map_zsmul, pow_succ, mul_neg_one, neg_smul, smul_neg,
        smul_comm, add_neg_cancel]
  rw [total_apply, h2, map_add, Pi.add_apply, add_add_add_comm, h1, add_zero, deriv_contract_add]

/-- Linear maps which respect the operators and the differentials respect the total ones. -/
theorem map_total {g : M →ₗ[R] N} {t : Finset (Fin n)} (h : ∀ j ∈ t, f' j ∘ₗ g = g ∘ₗ f j)
    (hδ : δ' ∘ₗ g = g ∘ₗ δ) (a : Finset (Fin n) → M) :
    g (total δ f a t) = total δ' f' (g ∘ a) t := by
  rw [total_apply, total_apply, map_add, map_deriv h, map_zsmul]
  exact congrArg (_ + _ • ·) (LinearMap.congr_fun hδ _).symm

/-- Projections to the terms of a complex on which operators act. -/
structure IsGrading (δ : Module.End R M) (f : Fin n → Module.End R M) (π : ℤ → Module.End R M) :
    Prop where
  proj_proj (j : ℤ) (x : M) : π j (π j x) = π j x
  proj_op (j : ℤ) (i : Fin n) (x : M) : π j (f i x) = f i (π j x)
  proj_diff (j : ℤ) (x : M) : π (j + 1) (δ x) = δ (π j x)

/-- The part of one total degree of a cochain. -/
def totalPart (π : ℤ → Module.End R M) (m : ℤ) : Module.End R (Finset (Fin n) → M) :=
  LinearMap.pi fun t => π (m - t.card) ∘ₗ LinearMap.proj t

theorem totalPart_apply (π : ℤ → Module.End R M) (m : ℤ) (a : Finset (Fin n) → M)
    (t : Finset (Fin n)) : totalPart π m a t = π (m - t.card) (a t) :=
  rfl

/-- The total complex of the operators `f i`, `i ∈ s`, is exact in the total degree `m`. -/
def IsTotallyExactAt (δ : Module.End R M) (f : Fin n → Module.End R M) (π : ℤ → Module.End R M)
    (s : Finset (Fin n)) (m : ℤ) : Prop :=
  ∀ a : Finset (Fin n) → M, (∀ t ⊆ s, total δ f a t = 0) →
    ∃ c : Finset (Fin n) → M, ∀ t ⊆ s, total δ f c t = totalPart π m a t

variable {π : ℤ → Module.End R M} {π' : ℤ → Module.End R N}

theorem IsGrading.total_totalPart (h : IsGrading δ f π) (m : ℤ) (a : Finset (Fin n) → M) :
    total δ f (totalPart π m a) = totalPart π (m + 1) (total δ f a) := by
  funext t
  rw [totalPart_apply, total_apply, total_apply, map_add, map_zsmul, deriv_apply, deriv_apply,
    map_sum, add_sub_right_comm, h.proj_diff]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
  have h1 := Finset.card_erase_add_one hi
  rw [map_zsmul, h.proj_op, totalPart_apply]
  congr 4
  omega

section Insert

variable (hi : i ∉ s) (hc : ∀ j ∈ insert i s, ∀ k ∈ insert i s, Commute (f j) (f k))
  (hδ : δ ∘ₗ δ = 0) (hcδ : ∀ j ∈ insert i s, Commute δ (f j)) (hf : Function.Injective (f i))
  {g : M →ₗ[R] N} (hg : Function.Surjective g) (hfg : LinearMap.ker g = LinearMap.range (f i))
  (hff' : ∀ j ∈ s, f' j ∘ₗ g = g ∘ₗ f j) (hδδ' : δ' ∘ₗ g = g ∘ₗ δ)

include hi hc hδ hcδ hf hg hfg hff' hδδ'

/-- A cocycle of a total complex with an injective operator is a coboundary if its contraction is
one on the cokernel. -/
theorem exists_total_eq_iff {a : Finset (Fin n) → M} (ha : ∀ t ⊆ insert i s, total δ f a t = 0) :
    (∃ c : Finset (Fin n) → M, ∀ t ⊆ insert i s, total δ f c t = a t) ↔
      ∃ c : Finset (Fin n) → N, ∀ t ⊆ s, total δ' f' c t = g (contract (R := R) i a t) := by
  have hit {t : Finset (Fin n)} (ht : t ⊆ s) : i ∉ t := fun h => hi (ht h)
  have hts {t : Finset (Fin n)} (ht : t ⊆ s) := Finset.insert_subset_insert i ht
  have hgt {t : Finset (Fin n)} (ht : t ⊆ s) (b : Finset (Fin n) → M) :
      g (total δ f b t) = total δ' f' (g ∘ b) t := map_total (fun j hj => hff' j (ht hj)) hδδ' b
  constructor
  · rintro ⟨c, hca⟩
    refine ⟨-(g ∘ contract (R := R) i c), fun t ht => ?_⟩
    have h1 := total_contract_add (δ := δ) (f := f) i c t
    have h2 : g (f i (c t)) = 0 := LinearMap.mem_ker.1 (hfg ▸ LinearMap.mem_range_self (f i) _)
    rw [contract_of_notMem (hit ht) (a := total δ f c), hca _ (hts ht),
      ← contract_of_notMem (R := R) (hit ht)] at h1
    rw [map_neg, Pi.neg_apply, ← hgt ht, neg_eq_iff_add_eq_zero, ← map_add, h1, h2]
  · rintro ⟨c, hca⟩
    choose e he using fun t => hg (c t)
    have h1 (t : Finset (Fin n)) :
        ∃ b, t ⊆ s → f i b = contract (R := R) i a t - total δ f e t := by
      by_cases ht : t ⊆ s
      · have h2 : contract (R := R) i a t - total δ f e t ∈ LinearMap.range (f i) := by
          rw [← hfg, LinearMap.mem_ker, map_sub, hgt ht, show g ∘ e = c from funext he, hca t ht]
          exact sub_self _
        exact h2.imp fun b hb _ => hb
      · exact ⟨0, fun h => (ht h).elim⟩
    choose b hb using h1
    obtain ⟨c, hc1⟩ := exists_contract_eq (R := R) i (-e) b
    have h2 {t : Finset (Fin n)} (ht : t ⊆ s) :
        contract (R := R) i (total δ f c) t = contract (R := R) i a t := by
      have h3 := total_contract_add (δ := δ) (f := f) i c t
      rw [total_congr (b := -e) fun u hu => (hc1 _ (hit (hu.trans ht))).1, map_neg, Pi.neg_apply,
        (hc1 t (hit ht)).2.1, hb t ht, neg_add_eq_iff_eq_add, add_sub_cancel] at h3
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
      rw [← total_contract_add (δ := δ) i, ← total_contract_add (δ := δ) i, contract_of_notMem hit',
        contract_of_notMem hit', total_total hc hδ hcδ _ (hts hts'), ha _ (hts hts')]
      exact congrArg (· + _) (total_congr fun u hu => h2 (hu.trans hts'))

/-- The cocycles on the cokernel are contractions. -/
theorem exists_contract_total_eq {b : Finset (Fin n) → N} (hb : ∀ t ⊆ s, total δ' f' b t = 0) :
    ∃ a : Finset (Fin n) → M, (∀ t ⊆ insert i s, total δ f a t = 0) ∧
      ∀ t ⊆ s, g (contract (R := R) i a t) = b t := by
  have hit {t : Finset (Fin n)} (ht : t ⊆ s) : i ∉ t := fun h => hi (ht h)
  have hts {t : Finset (Fin n)} (ht : t ⊆ s) := Finset.insert_subset_insert i ht
  choose e he using fun t => hg (b t)
  have h1 (t : Finset (Fin n)) : ∃ x, t ⊆ s → f i x = total δ f e t := by
    by_cases ht : t ⊆ s
    · have h2 : total δ f e t ∈ LinearMap.range (f i) := by
        rw [← hfg, LinearMap.mem_ker, map_total (fun j hj => hff' j (ht hj)) hδδ',
          show g ∘ e = b from funext he, hb t ht]
      exact h2.imp fun b hb _ => hb
    · exact ⟨0, fun h => (ht h).elim⟩
  choose x hx using h1
  obtain ⟨a, ha⟩ := exists_contract_eq (R := R) i e x
  have h2 {t : Finset (Fin n)} (ht : t ⊆ s) : contract (R := R) i (total δ f a) t = 0 := by
    have h3 := total_contract_add (δ := δ) (f := f) i a t
    rwa [total_congr (b := e) fun u hu => (ha _ (hit (hu.trans ht))).1, (ha t (hit ht)).2.1,
      hx t ht, add_eq_left] at h3
  refine ⟨a, fun t ht => ?_, fun t ht => by rw [(ha t (hit ht)).1, he]⟩
  by_cases hit' : i ∈ t
  · have h3 := h2 (t := t.erase i) (Finset.subset_insert_iff.1 ht)
    rw [contract_of_notMem (Finset.notMem_erase i t), Finset.insert_erase hit'] at h3
    have h4 := congrArg (koszulSign t i • ·) h3
    simpa [smul_smul, koszulSign_mul_self] using h4
  · have hts' : t ⊆ s := (Finset.subset_insert_iff_of_notMem hit').1 ht
    refine hf ?_
    rw [map_zero, ← total_contract_add (δ := δ) i, contract_of_notMem hit',
      total_total hc hδ hcδ _ (hts hts'), smul_zero, add_zero,
      total_congr (b := 0) fun u hu => h2 (hu.trans hts'), map_zero, Pi.zero_apply]

/-- **Adding an injective operator** raises the total degree by one. -/
theorem isTotallyExactAt_insert_iff (hπ : IsGrading δ f π) (hππ' : ∀ j, π' j ∘ₗ g = g ∘ₗ π j)
    (m : ℤ) : IsTotallyExactAt δ f π (insert i s) (m + 1) ↔ IsTotallyExactAt δ' f' π' s m := by
  have h0 {a : Finset (Fin n) → M} (ha : ∀ t ⊆ insert i s, total δ f a t = 0) (t)
      (ht : t ⊆ insert i s) : total δ f (totalPart π (m + 1) a) t = 0 := by
    rw [hπ.total_totalPart, totalPart_apply, ha t ht, map_zero]
  have h1 {t : Finset (Fin n)} (ht : t ⊆ s) (a : Finset (Fin n) → M) :
      g (contract (R := R) i (totalPart π (m + 1) a) t) =
        totalPart π' m (fun t => g (contract (R := R) i a t)) t := by
    have hit : i ∉ t := fun h => hi (ht h)
    rw [totalPart_apply, contract_of_notMem hit, contract_of_notMem hit, map_zsmul, map_zsmul,
      map_zsmul, totalPart_apply, Finset.card_insert_of_notMem hit]
    have h2 := LinearMap.congr_fun (hππ' (m - t.card)) (a (insert i t))
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h2
    rw [h2]
    congr 4
    push_cast
    omega
  have h2 {a : Finset (Fin n) → M} (ha : ∀ t ⊆ insert i s, total δ f a t = 0) :=
    exists_total_eq_iff hi hc hδ hcδ hf hg hfg hff' hδδ' (h0 ha)
  constructor
  · intro h b hb
    obtain ⟨a, ha, hab⟩ := exists_contract_total_eq hi hc hδ hcδ hf hg hfg hff' hδδ' hb
    obtain ⟨c, hc⟩ := (h2 ha).1 (h a ha)
    exact ⟨c, fun t ht => by rw [hc t ht, h1 ht, totalPart_apply, totalPart_apply, hab t ht]⟩
  · intro h a ha
    refine (h2 ha).2 ?_
    have h3 (t) (ht : t ⊆ s) : total δ' f' (fun t => g (contract (R := R) i a t)) t = 0 := by
      have h4 := congrArg g (total_contract_add (δ := δ) (f := f) i a t)
      have h5 : g (f i (a t)) = 0 := LinearMap.mem_ker.1 (hfg ▸ LinearMap.mem_range_self (f i) _)
      rw [h5, contract_of_notMem (fun h => hi (ht h)), ha _ (Finset.insert_subset_insert i ht),
        smul_zero, add_zero, map_total (fun j hj => hff' j (ht hj)) hδδ'] at h4
      exact h4
    obtain ⟨c, hc⟩ := h _ h3
    exact ⟨c, fun t ht => by rw [hc t ht, h1 ht]⟩

end Insert

section Cohomology

variable {H : ℤ → Type*} [∀ q, AddCommGroup (H q)] [∀ q, Module R (H q)]
  {h : ∀ q, Fin n → Module.End R (H q)} {ρ : ∀ q, LinearMap.ker δ →ₗ[R] H q}
  (hπ : IsGrading δ f π) (hcδ : ∀ i, Commute δ (f i))
  (hker : ∀ q x, ρ q x = 0 ↔ ∃ y, δ y = π q x)
  (hfh : ∀ q i (x y : LinearMap.ker δ), f i x = y → h q i (ρ q x) = ρ q y)

include hcδ hker hfh

/-- The differential of the cochains with values in the cohomology. -/
theorem deriv_comp_eq_iff_proj (q : ℤ) (a : Finset (Fin n) → LinearMap.ker δ) (t : Finset (Fin n))
    (x : LinearMap.ker δ) : deriv (h q) (ρ q ∘ a) t = ρ q x ↔
      ∃ y, δ y = π q (deriv f (fun u => (a u : M)) t - x) := by
  let F (i : Fin n) : Module.End R (LinearMap.ker δ) := (f i).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    exact (LinearMap.congr_fun (hcδ i) x).trans ((congrArg (f i) hx).trans (map_zero _))
  have h1 : ρ q (deriv F a t) = deriv (h q) (ρ q ∘ a) t :=
    map_deriv (fun j _ => LinearMap.ext fun x => hfh q j x _ rfl) a
  have h2 : (deriv F a t : M) = deriv f (fun u => (a u : M)) t :=
    map_deriv (g := (LinearMap.ker δ).subtype) (fun _ _ => rfl) a
  rw [← h1, ← sub_eq_zero, ← map_sub, hker, Submodule.coe_sub, h2]

include hπ

/-- **Exactness of the Koszul complex of the cohomology in one degree**, with cochains of the total
complex. -/
theorem isExactAt_iff_exists_totalPart (hρ : ∀ q, Function.Surjective (ρ q)) (q : ℤ) (p : ℕ) :
    IsExactAt (h q) Finset.univ p ↔ ∀ a : Finset (Fin n) → M, (∀ t, t.card < p → a t = 0) →
      (∀ t, t.card < p + 2 → total δ f a t = 0) → ∃ c : Finset (Fin n) → M,
        (∀ t, t.card + 1 < p → c t = 0) ∧
          ∀ t, t.card < p + 1 → total δ f c t = totalPart π (q + p) a t := by
  have hd {a b : Finset (Fin n) → M} {t : Finset (Fin n)}
      (h : ∀ u, u.card + 1 = t.card → a u = b u) : deriv f a t = deriv f b t :=
    deriv_congr fun j hj => h _ (Finset.card_erase_add_one hj)
  have hd0 {a : Finset (Fin n) → M} {t : Finset (Fin n)}
      (h : ∀ u, u.card + 1 = t.card → a u = 0) : deriv f a t = 0 :=
    (hd h).trans (congrFun (map_zero (deriv f)) t)
  have ht (a : Finset (Fin n) → M) (t : Finset (Fin n)) :
      total δ f a t = deriv f a t + δ ((-1 : ℤ) ^ t.card • a t) := by rw [total_apply, map_zsmul]
  have hs (m : ℕ) (x : M) : (-1 : ℤ) ^ m • (-1 : ℤ) ^ m • x = x := by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have hπd (x : M) : π q (δ x) = δ (π (q - 1) x) := by rw [← hπ.proj_diff, sub_add_cancel]
  have hπf (a : Finset (Fin n) → M) (t : Finset (Fin n)) :
      deriv f (fun u => π q (a u)) t = π q (deriv f a t) :=
    (map_deriv (fun j _ => LinearMap.ext fun x => (hπ.proj_op q j x).symm) a).symm
  have key := deriv_comp_eq_iff_proj hcδ hker hfh q
  constructor
  · intro h a ha ha'
    have h1 (t : Finset (Fin n)) (htq : t.card = p) : a t ∈ LinearMap.ker δ := by
      have h2 := ha' t (by omega)
      rw [ht, hd0 fun u hu => ha u (by omega), zero_add] at h2
      exact hs t.card (a t) ▸ zsmul_mem (LinearMap.mem_ker.2 h2) _
    let b (t : Finset (Fin n)) : LinearMap.ker δ := if h : t.card = p then ⟨a t, h1 t h⟩ else 0
    have hb (t : Finset (Fin n)) (h : t.card = p) : (b t : M) = a t := by simp only [b, dif_pos h]
    have hb' (t : Finset (Fin n)) (h : t.card ≠ p) : b t = 0 := dif_neg h
    obtain ⟨c, hc⟩ := h (ρ q ∘ b) (fun t _ h => by rw [Function.comp_apply, hb' t h, map_zero])
      fun t _ => by
        rw [← map_zero (ρ q), key]
        by_cases htq : t.card = p + 1
        · refine ⟨-π (q - 1) ((-1 : ℤ) ^ t.card • a t), ?_⟩
          rw [hd (b := a) fun u hu => hb u (by omega), map_neg, Submodule.coe_zero, sub_zero,
            ← hπd, neg_eq_iff_add_eq_zero, ← map_add, add_comm, ← ht, ha' t (by omega), map_zero]
        · refine ⟨0, ?_⟩
          rw [hd0 fun u hu => by rw [hb' u (by omega)]; rfl, map_zero, Submodule.coe_zero, sub_zero,
            map_zero]
    choose e he using fun t => hρ q (c t)
    obtain rfl : ρ q ∘ e = c := funext he
    choose y hy using fun t => (key _ _ _).1 (hc t (Finset.subset_univ t))
    refine ⟨fun t => if t.card = p then -((-1 : ℤ) ^ t.card • y t) else
      if t.card + 1 = p then π q (e t) else 0,
        fun t h => (if_neg (by omega)).trans (if_neg (by omega)), fun t h => ?_⟩
    rw [ht, totalPart_apply]
    obtain h | h := (Nat.lt_succ_iff.1 h).eq_or_lt
    · rw [hd (b := fun u => π q (e u)) fun u hu => (if_neg (by omega)).trans (if_pos (by omega)),
        if_pos h, smul_neg, hs, map_neg, hy, hb t h, hπf, map_sub, neg_sub, add_sub_cancel, h,
        add_sub_cancel_right]
    · rw [hd0 fun u hu => (if_neg (by omega)).trans (if_neg (by omega)), if_neg h.ne, ha t h,
        map_zsmul, map_zero, zero_add]
      split_ifs
      · rw [← hπ.proj_diff, LinearMap.mem_ker.1 (e t).2, map_zero, smul_zero]
      · rw [map_zero, smul_zero]
  · intro h a ha ha'
    have h1 (t : Finset (Fin n)) : ∃ b, ρ q b = a t ∧ (t.card ≠ p → b = 0) := by
      by_cases htq : t.card = p
      · exact (hρ q (a t)).imp fun b hb => ⟨hb, fun h => (h htq).elim⟩
      · exact ⟨0, by rw [map_zero, ha t (Finset.subset_univ t) htq], fun _ => rfl⟩
    choose b hb hb' using h1
    obtain rfl : ρ q ∘ b = a := funext hb
    choose y hy using fun t =>
      (key b t 0).1 ((ha' t (Finset.subset_univ t)).trans (map_zero (ρ q)).symm)
    obtain ⟨c, hc, hc'⟩ := h
      (fun t => if t.card = p + 1 then -((-1 : ℤ) ^ t.card • y t) else π q (b t))
      (fun t h => (if_neg (by omega)).trans (by rw [hb' t h.ne]; exact map_zero _)) fun t h => by
        rw [ht]
        obtain h | h := (Nat.lt_succ_iff.1 h).eq_or_lt
        · rw [hd (b := fun u => π q (b u)) fun u hu => if_neg (by omega), if_pos h, smul_neg, hs,
            map_neg, hy, Submodule.coe_zero, sub_zero, hπf, add_neg_cancel]
        · rw [hd0 fun u hu => (if_neg (by omega)).trans
            (by rw [hb' u (by omega)]; exact map_zero _), if_neg h.ne, map_zsmul, ← hπ.proj_diff,
            LinearMap.mem_ker.1 (b t).2, map_zero, smul_zero, add_zero]
    have h2 (t : Finset (Fin n)) (htq : t.card + 1 = p) : c t ∈ LinearMap.ker δ := by
      have h2 := hc' t (by omega)
      rw [ht, hd0 fun u hu => hc u (by omega), zero_add, totalPart_apply, if_neg (by omega),
        hb' t (by omega), Submodule.coe_zero, map_zero, map_zero] at h2
      exact hs t.card (c t) ▸ zsmul_mem (LinearMap.mem_ker.2 h2) _
    let e (t : Finset (Fin n)) : LinearMap.ker δ := if h : t.card + 1 = p then ⟨c t, h2 t h⟩ else 0
    have he (t : Finset (Fin n)) (h : t.card + 1 = p) : (e t : M) = c t := by
      simp only [e, dif_pos h]
    refine ⟨ρ q ∘ e, fun t _ => (key _ _ _).2 ?_⟩
    by_cases htq : t.card = p
    · have h3 := hc' t (by omega)
      rw [ht, totalPart_apply, if_neg (by omega), htq, add_sub_cancel_right, hπ.proj_proj] at h3
      refine ⟨-π (q - 1) ((-1 : ℤ) ^ p • c t), ?_⟩
      rw [hd (b := c) fun u hu => he u (by omega), map_neg, ← hπd, map_sub, ← hπ.proj_proj q (b t),
        ← h3, map_add, sub_add_cancel_left]
    · refine ⟨0, ?_⟩
      rw [hd0 fun u hu => congrArg Subtype.val (dif_neg (by omega)), hb' t htq]
      simp

/-- **The total complex is exact in a degree** if the Koszul complexes of the cohomology are exact
in all bidegrees of this total degree. -/
theorem isTotallyExactAt_of_isExactAt (hc : ∀ i j, Commute (f i) (f j)) (hδ : δ ∘ₗ δ = 0)
    (hρ : ∀ q, Function.Surjective (ρ q)) {m : ℤ}
    (hp : ∀ p : ℕ, IsExactAt (h (m - p)) Finset.univ p) :
    IsTotallyExactAt δ f π Finset.univ m := by
  intro a ha
  have h0 (a : Finset (Fin n) → M) : total δ f (total δ f a) = 0 := funext fun t =>
    total_total (fun i _ j _ => hc i j) hδ (fun i _ => hcδ i) a (Finset.subset_univ t)
  have hP (m : ℤ) (a : Finset (Fin n) → M) : totalPart π m (totalPart π m a) = totalPart π m a :=
    funext fun t => hπ.proj_proj _ _
  have hT (a : Finset (Fin n) → M) :
      total δ f (totalPart π (m - 1) a) = totalPart π m (total δ f a) := by
    rw [hπ.total_totalPart, sub_add_cancel]
  have h1 (k : ℕ) : ∃ b, totalPart π (m - 1) b = b ∧
      ∀ t, t.card < k → total δ f b t = totalPart π m a t := by
    induction k with
    | zero => exact ⟨0, map_zero _, fun t ht => (Nat.not_lt_zero _ ht).elim⟩
    | succ k ih =>
      obtain ⟨b, hb, hb'⟩ := ih
      have hq := isExactAt_iff_exists_totalPart hπ hcδ hker hfh hρ (m - k) k
      rw [sub_add_cancel] at hq
      obtain ⟨v, -, hv⟩ := hq.1 (hp k) (totalPart π m a - total δ f b)
        (fun t ht => by rw [Pi.sub_apply, hb' t ht, sub_self]) fun t _ => by
          rw [map_sub, h0, sub_zero, hπ.total_totalPart, totalPart_apply, ha t t.subset_univ,
            map_zero]
      refine ⟨b + totalPart π (m - 1) v, by rw [map_add, hb, hP], fun t ht => ?_⟩
      rw [map_add, hT, Pi.add_apply, totalPart_apply _ _ (total δ f v), hv t ht,
        ← totalPart_apply, hP, map_sub, hP, ← hT, hb, Pi.sub_apply, add_sub_cancel]
  obtain ⟨b, -, hb⟩ := h1 (n + 1)
  exact ⟨b, fun t _ => hb t (by have := t.card_le_univ; rw [Fintype.card_fin] at this; omega)⟩

/-- **The total complex if the cohomology has Koszul cohomology in one degree only**, or if it has
none in other degrees. -/
theorem isTotallyExactAt_iff_isExactAt (hc : ∀ i j, Commute (f i) (f j)) (hδ : δ ∘ₗ δ = 0)
    (hρ : ∀ q, Function.Surjective (ρ q)) {c : ℕ} (m : ℤ)
    (hp : ∀ q ≠ m - c, ∀ p ≠ c, IsExactAt (h q) Finset.univ p) :
    IsTotallyExactAt δ f π Finset.univ m ↔ IsExactAt (h (m - c)) Finset.univ c := by
  have hq (m : ℤ) (p : ℕ) := isExactAt_iff_exists_totalPart hπ hcδ hker hfh hρ (m - p) p
  simp only [sub_add_cancel] at hq
  have h0 (a : Finset (Fin n) → M) : total δ f (total δ f a) = 0 := funext fun t =>
    total_total (fun i _ j _ => hc i j) hδ (fun i _ => hcδ i) a (Finset.subset_univ t)
  have hP (m : ℤ) (a : Finset (Fin n) → M) : totalPart π m (totalPart π m a) = totalPart π m a :=
    funext fun t => hπ.proj_proj _ _
  have hT (m : ℤ) (a : Finset (Fin n) → M) :
      total δ f (totalPart π (m - 1) a) = totalPart π m (total δ f a) := by
    rw [hπ.total_totalPart, sub_add_cancel]
  constructor
  · intro hex
    refine (hq m c).2 fun a ha ha' => ?_
    have h1 (k : ℕ) : ∃ w : Finset (Fin n) → M, (∀ t, t.card < c + 1 → w t = 0) ∧
        totalPart π m w = w ∧ ∀ t, t.card < c + 2 + k → total δ f (totalPart π m a - w) t = 0 := by
      induction k with
      | zero =>
        refine ⟨0, fun _ _ => rfl, map_zero _, fun t ht => ?_⟩
        rw [sub_zero, hπ.total_totalPart, totalPart_apply, ha' t ht, map_zero]
      | succ k ih =>
        obtain ⟨w, hw, hw', hw''⟩ := ih
        obtain ⟨v, hv, hv'⟩ := (hq (m + 1) (c + 2 + k)).1 (hp _ (by omega) _ (by omega))
          (total δ f (totalPart π m a - w)) hw'' fun t _ => congrFun (h0 _) t
        refine ⟨w + totalPart π m v, fun t ht => ?_, by rw [map_add, hw', hP], fun t ht => ?_⟩
        · rw [Pi.add_apply, hw t ht, totalPart_apply, hv t (by omega), map_zero, add_zero]
        · have h2 : totalPart π (m + 1) (total δ f (totalPart π m a - w)) =
              total δ f (totalPart π m a - w) := by
            rw [← hπ.total_totalPart, map_sub, hP, hw']
          rw [← sub_sub, map_sub, Pi.sub_apply, hπ.total_totalPart, totalPart_apply,
            hv' t (by omega), ← totalPart_apply, hP, h2, sub_self]
    obtain ⟨w, hw, hw', hw''⟩ := h1 n
    obtain ⟨b, hb⟩ := hex (totalPart π m a - w) fun t _ =>
      hw'' t ((t.card_le_univ.trans_eq (Fintype.card_fin n)).trans_lt (by omega))
    have h2 (q : ℕ) (hqc : q ≤ c - 1) : ∃ b : Finset (Fin n) → M, (∀ t, t.card < q → b t = 0) ∧
        totalPart π (m - 1) b = b ∧ ∀ t, t.card < c + 1 → total δ f b t = totalPart π m a t := by
      induction q with
      | zero =>
        refine ⟨totalPart π (m - 1) b, fun t ht => (Nat.not_lt_zero _ ht).elim, hP _ _,
          fun t ht => ?_⟩
        rw [hT, totalPart_apply, hb t (Finset.subset_univ t), ← totalPart_apply, hP, map_sub, hP,
          hw', Pi.sub_apply, hw t ht, sub_zero]
      | succ q ih =>
        obtain ⟨b, hb, hbP, hb'⟩ := ih (by omega)
        obtain ⟨v, -, hv⟩ := (hq (m - 1) q).1 (hp _ (by omega) q (by omega)) b hb fun t ht => by
          rw [hb' t (by omega), totalPart_apply, ha t (by omega), map_zero]
        refine ⟨b - total δ f (totalPart π (m - 1 - 1) v), fun t ht => ?_, ?_, fun t ht => ?_⟩
        · rw [Pi.sub_apply, hT, totalPart_apply, hv t ht, ← totalPart_apply, hP, hbP, sub_self]
        · rw [map_sub, hbP, hT, hP]
        · rw [map_sub, h0, sub_zero, hb' t ht]
    obtain ⟨b, hb, -, hb'⟩ := h2 (c - 1) le_rfl
    exact ⟨b, fun t ht => hb t (by omega), hb'⟩
  · intro hex
    refine isTotallyExactAt_of_isExactAt hπ hcδ hker hfh hc hδ hρ fun k => ?_
    obtain rfl | hk := eq_or_ne k c
    · exact hex
    · exact hp _ (by omega) k hk

end Cohomology

section Ungraded

theorem isGrading_one : IsGrading δ f 1 where
  proj_proj _ _ := rfl
  proj_op _ _ _ := rfl
  proj_diff _ _ := rfl

/-- **Adding an injective operator.** -/
theorem IsTotallyExact.insert (h : IsTotallyExact δ' f' s) (hi : i ∉ s)
    (hc : ∀ j ∈ insert i s, ∀ k ∈ insert i s, Commute (f j) (f k)) (hδ : δ ∘ₗ δ = 0)
    (hcδ : ∀ j ∈ insert i s, Commute δ (f j)) (hf : Function.Injective (f i))
    {g : M →ₗ[R] N} (hg : Function.Surjective g) (hfg : LinearMap.ker g = LinearMap.range (f i))
    (hff' : ∀ j ∈ s, f' j ∘ₗ g = g ∘ₗ f j) (hδδ' : δ' ∘ₗ g = g ∘ₗ δ) :
    IsTotallyExact δ f (insert i s) :=
  (isTotallyExactAt_insert_iff (π' := 1) hi hc hδ hcδ hf hg hfg hff' hδδ' isGrading_one
    (fun _ => rfl) 0).2 h

/-- **The Koszul complexes of the cohomology** of a module with exact total complex: if they are
exact in all degrees but one, they are exact in this degree. -/
theorem IsTotallyExact.isExactAt (h : IsTotallyExact δ f Finset.univ)
    (hc : ∀ i j, Commute (f i) (f j)) (hδ : δ ∘ₗ δ = 0) (hcδ : ∀ i, Commute δ (f i))
    {π : LinearMap.ker δ →ₗ[R] N} (hπ : Function.Surjective π)
    (hker : ∀ x, π x = 0 ↔ ∃ y, δ y = x) (hff' : ∀ i (x y : LinearMap.ker δ), f i x = y →
      f' i (π x) = π y) {c : ℕ} (hp : ∀ p ≠ c, IsExactAt f' Finset.univ p) :
    IsExactAt f' Finset.univ c :=
  (isTotallyExactAt_iff_isExactAt (H := fun _ => N) (h := fun _ => f') (ρ := fun _ => π)
    isGrading_one hcδ (fun _ => hker) (fun _ => hff') hc hδ (fun _ => hπ) 0 fun _ _ => hp).1 h

end Ungraded

end Koszul
