import Canon.Lemmas.ClassicalLanglands.Koszul.Reindex
import Canon.Lemmas.ClassicalLanglands.Koszul.Total
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Total Koszul complexes and regular sequences of operators

Let some of the operators of a total Koszul complex be regular in every order. Then the cohomology
is that of the other operators on the quotient by the images of the regular ones, in degrees lower
by their number. On cochains this is the restriction to the sets of operators that contain the
regular ones.

## Main definition and results

* `Koszul.restrictCochain`: the restriction.
* `Koszul.restrictCochain_quotient`: it is bijective on cohomology.
* `Koszul.isTotallyExactAt_map_iff`: exactness for subfamilies.
* `Koszul.isTotallyExactAt_compl_iff`: exactness for quotients.
-/

universe u v

namespace Koszul

open CochainComplex

section Reindex

variable {m n : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (σ : Fin m ↪o Fin n)
  {δ : Module.End R M} {π : ℤ → Module.End R M}

/-- Increasing maps of indices respect the total differentials. -/
theorem total_map (f : Fin n → Module.End R M) (a : Finset (Fin n) → M) (t : Finset (Fin m)) :
    total δ f a (t.map σ.toEmbedding) =
      total δ (f ∘ σ) (fun t => a (t.map σ.toEmbedding)) t := by
  rw [total_apply, total_apply, deriv_map, Finset.card_map]

/-- **Total Koszul complexes of subfamilies.** -/
theorem isTotallyExactAt_map_iff (f : Fin n → Module.End R M) (s : Finset (Fin m)) (q : ℤ) :
    IsTotallyExactAt δ f π (s.map σ.toEmbedding) q ↔ IsTotallyExactAt δ (f ∘ σ) π s q := by
  let ρ (a : Finset (Fin m) → M) (t : Finset (Fin n)) : M := a (Finset.univ.filter (σ · ∈ t))
  have hρ (a : Finset (Fin m) → M) : (fun t => ρ a (t.map σ.toEmbedding)) = a :=
    funext fun t => congrArg a (by ext; simp)
  have hp (a : Finset (Fin n) → M) (t : Finset (Fin m)) : totalPart π q a (t.map σ.toEmbedding) =
      totalPart π q (fun t => a (t.map σ.toEmbedding)) t := by
    rw [totalPart_apply, totalPart_apply, Finset.card_map]
  refine ⟨fun h a ha => ?_, fun h a ha => ?_⟩
  · obtain ⟨c, hc⟩ := h (ρ a) fun t ht => by
      obtain ⟨t, ht', rfl⟩ := Finset.subset_map_iff.1 ht
      rw [total_map, hρ, ha t ht']
    refine ⟨fun t => c (t.map σ.toEmbedding), fun t ht => ?_⟩
    rw [← total_map, hc _ (Finset.map_subset_map.2 ht), hp, hρ]
  · obtain ⟨c, hc⟩ := h (fun t => a (t.map σ.toEmbedding)) fun t ht => by
      rw [← total_map, ha _ (Finset.map_subset_map.2 ht)]
    refine ⟨ρ c, fun t ht => ?_⟩
    obtain ⟨t, ht', rfl⟩ := Finset.subset_map_iff.1 ht
    rw [total_map, hρ, hc t ht', hp]

end Reindex

variable {n : ℕ} {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {δ : Module.End R M} {f : Fin n → Module.End R M} {π : ℤ → Module.End R M}

/-- Isomorphic Koszul complexes. -/
theorem isExactAt_iff_of_bijective {s : Finset (Fin n)} {N : Type*} [AddCommGroup N] [Module R N]
    {f' : Fin n → Module.End R N} {g : M →ₗ[R] N} (hg : Function.Bijective g)
    (hff' : ∀ j ∈ s, f' j ∘ₗ g = g ∘ₗ f j) (p : ℕ) : IsExactAt f s p ↔ IsExactAt f' s p := by
  have h1 (a : Finset (Fin n) → M) {t : Finset (Fin n)} (ht : t ⊆ s) :
      g (deriv f a t) = deriv f' (g ∘ a) t := map_deriv (fun j hj => hff' j (ht hj)) a
  have h2 (a : Finset (Fin n) → N) : ∃ b, g ∘ b = a :=
    ⟨fun t => (hg.2 (a t)).choose, funext fun t => (hg.2 (a t)).choose_spec⟩
  refine ⟨fun h a ha ha' => ?_, fun h a ha ha' => ?_⟩
  · obtain ⟨a, rfl⟩ := h2 a
    obtain ⟨c, hc⟩ := h a (fun t ht htp => hg.1 ((ha t ht htp).trans (map_zero g).symm))
      fun t ht => hg.1 (by rw [h1 a ht, ha' t ht, map_zero])
    exact ⟨g ∘ c, fun t ht => by rw [← h1 c ht, hc t ht, Function.comp_apply]⟩
  · obtain ⟨c, hc⟩ := h (g ∘ a) (fun t ht htp => (congrArg g (ha t ht htp)).trans (map_zero g))
      fun t ht => by rw [← h1 a ht, ha' t ht, map_zero]
    obtain ⟨c, rfl⟩ := h2 c
    exact ⟨c, fun t ht => hg.1 (by rw [h1 c ht, hc t ht, Function.comp_apply])⟩

/-- Isomorphic total complexes. -/
theorem isTotallyExactAt_iff_of_bijective {s : Finset (Fin n)} {N : Type*} [AddCommGroup N]
    [Module R N] {δ' : Module.End R N} {f' : Fin n → Module.End R N} {π' : ℤ → Module.End R N}
    {g : M →ₗ[R] N} (hg : Function.Bijective g) (hff' : ∀ j ∈ s, f' j ∘ₗ g = g ∘ₗ f j)
    (hδδ' : δ' ∘ₗ g = g ∘ₗ δ) (hππ' : ∀ j, π' j ∘ₗ g = g ∘ₗ π j) (m : ℤ) :
    IsTotallyExactAt δ f π s m ↔ IsTotallyExactAt δ' f' π' s m := by
  have h1 (a : Finset (Fin n) → M) {t : Finset (Fin n)} (ht : t ⊆ s) :
      g (total δ f a t) = total δ' f' (g ∘ a) t := map_total (fun j hj => hff' j (ht hj)) hδδ' a
  have h2 (a : Finset (Fin n) → M) (t : Finset (Fin n)) :
      g (totalPart π m a t) = totalPart π' m (g ∘ a) t := (LinearMap.congr_fun (hππ' _) _).symm
  have h3 (a : Finset (Fin n) → N) : ∃ b, g ∘ b = a :=
    ⟨fun t => (hg.2 (a t)).choose, funext fun t => (hg.2 (a t)).choose_spec⟩
  refine ⟨fun h a ha => ?_, fun h a ha => ?_⟩
  · obtain ⟨a, rfl⟩ := h3 a
    obtain ⟨c, hc⟩ := h a fun t ht => hg.1 (by rw [h1 a ht, ha t ht, map_zero])
    exact ⟨g ∘ c, fun t ht => by rw [← h1 c ht, hc t ht, h2]⟩
  · obtain ⟨c, hc⟩ := h (g ∘ a) fun t ht => by rw [← h1 a ht, ha t ht, map_zero]
    obtain ⟨c, rfl⟩ := h3 c
    exact ⟨c, fun t ht => hg.1 (by rw [h1 c ht, hc t ht, h2])⟩

/-- The sum of the images of operators. -/
def imageSum (f : Fin n → Module.End R M) (s : Finset (Fin n)) : Submodule R M :=
  ⨆ i ∈ s, LinearMap.range (f i)

theorem mem_imageSum_iff {s : Finset (Fin n)} {x : M} :
    x ∈ imageSum f s ↔ ∃ b : Fin n → M, ∑ i ∈ s, f i (b i) = x := by
  refine (Submodule.mem_iSup_finset_iff_exists_sum _ _).trans ⟨fun ⟨μ, hμ⟩ => ?_, fun ⟨b, hb⟩ =>
    ⟨fun i => ⟨f i (b i), LinearMap.mem_range_self _ _⟩, hb⟩⟩
  choose b hb using fun i => (μ i).2
  exact ⟨b, (Finset.sum_congr rfl fun i _ => hb i).trans hμ⟩

/-- Operators which commute with others respect the sum of their images. -/
theorem imageSum_le_comap {h : Module.End R M} (hh : ∀ i, Commute h (f i)) (s : Finset (Fin n)) :
    imageSum f s ≤ (imageSum f s).comap h := by
  refine iSup₂_le fun i hi => ?_
  rintro _ ⟨x, rfl⟩
  exact le_iSup₂ (f := fun i (_ : i ∈ s) => LinearMap.range (f i)) i hi
    ⟨h x, (LinearMap.congr_fun (hh i) x).symm⟩

/-- The restriction of a cochain of all operators to the operators off `s`, with values in a
quotient: the values on the sets that contain `s`. -/
def restrictCochain {N : Type*} [AddCommGroup N] (s : Finset (Fin n)) (g : M → N)
    (a : Finset (Fin n) → M) (t : Finset (Fin n)) : N :=
  (∏ i ∈ s, koszulSign t i) • g (a (t ∪ s))

/-- Restricting to one more operator is a contraction, up to a sign. -/
theorem exists_contract_restrictCochain {M' N : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N] [Module R N] {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) (h : M →ₗ[R] M')
    (g : M' →ₗ[R] N) : ∃ ε : ℤ, ε * ε = 1 ∧ ∀ a t, i ∉ t →
      g (contract (R := R) i (restrictCochain s h a) t) =
        ε • restrictCochain (insert i s) (g ∘ₗ h) a t := by
  refine ⟨∏ j ∈ s, if i < j then -1 else 1, ?_, fun a t ht => ?_⟩
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => by split_ifs <;> rfl
  · have h1 (j : Fin n) :
        koszulSign (insert i t) j = (if i < j then -1 else 1) * koszulSign t j := by
      rw [koszulSign, koszulSign, Finset.filter_insert]
      split_ifs with hij
      · rw [Finset.card_insert_of_notMem (by simp [ht]), pow_succ, mul_comm]
      · rw [one_mul]
    rw [contract_of_notMem ht, restrictCochain, restrictCochain, Finset.prod_insert hi,
      Finset.insert_union, Finset.union_insert]
    simp only [h1, Finset.prod_mul_distrib, lt_irrefl, if_false, one_mul, map_zsmul, smul_smul]
    congr 1
    ring

/-- **The quotient by the images of regular operators**, with cochains: restriction is bijective on
the cohomology of the total complexes. -/
theorem restrictCochain_quotient (hc : ∀ i j, Commute (f i) (f j)) (hδ : δ ∘ₗ δ = 0)
    (hcδ : ∀ i, Commute δ (f i)) {s : Finset (Fin n)}
    (hs : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ x, f i x ∈ imageSum f t → x ∈ imageSum f t)
    {N : Type v} [AddCommGroup N] [Module R N] {δ' : Module.End R N} {f' : Fin n → Module.End R N}
    {g : M →ₗ[R] N} (hg : Function.Surjective g) (hker : LinearMap.ker g = imageSum f s)
    (hff' : ∀ j ∉ s, f' j ∘ₗ g = g ∘ₗ f j) (hδδ' : δ' ∘ₗ g = g ∘ₗ δ) :
    (∀ a, total δ f a = 0 → ∀ t ⊆ sᶜ, total δ' f' (restrictCochain s g a) t = 0) ∧
      (∀ b, (∀ t ⊆ sᶜ, total δ' f' b t = 0) →
        ∃ a, total δ f a = 0 ∧ ∀ t ⊆ sᶜ, restrictCochain s g a t = b t) ∧
      ∀ a, total δ f a = 0 → ((∃ c, total δ f c = a) ↔
        ∃ c, ∀ t ⊆ sᶜ, total δ' f' c t = restrictCochain s g a t) := by
  induction s using Finset.induction_on generalizing N with
  | empty =>
    have hinj : Function.Injective g := LinearMap.ker_eq_bot.1 (hker.trans (by simp [imageSum]))
    have h0 (a : Finset (Fin n) → M) : restrictCochain ∅ g a = g ∘ a := by
      funext t
      simp [restrictCochain]
    have h1 (a : Finset (Fin n) → M) (t : Finset (Fin n)) :
        g (total δ f a t) = total δ' f' (g ∘ a) t :=
      map_total (fun j _ => hff' j (Finset.notMem_empty j)) hδδ' a
    have h2 (b : Finset (Fin n) → N) : ∃ a, g ∘ a = b :=
      ⟨fun t => (hg (b t)).choose, funext fun t => (hg (b t)).choose_spec⟩
    refine ⟨fun a ha t _ => ?_, fun b hb => ?_, fun a ha => ⟨?_, ?_⟩⟩
    · rw [h0, ← h1, ha, Pi.zero_apply, map_zero]
    · obtain ⟨a, rfl⟩ := h2 b
      exact ⟨a, funext fun t => hinj (by rw [h1, hb t (by simp), Pi.zero_apply, map_zero]),
        fun t _ => congrFun (h0 a) t⟩
    · rintro ⟨c, rfl⟩
      exact ⟨g ∘ c, fun t _ => by rw [← h1, h0, Function.comp_apply]⟩
    · rintro ⟨c, hc⟩
      obtain ⟨c, rfl⟩ := h2 c
      exact ⟨c, funext fun t => hinj (by rw [h1, hc t (by simp), h0, Function.comp_apply])⟩
  | insert i s hi ih =>
    let J := imageSum f s
    let q (h : Module.End R M) (hh : ∀ i, Commute h (f i)) : Module.End R (M ⧸ J) :=
      J.mapQ J h (imageSum_le_comap hh s)
    obtain ⟨h1, h2, h3⟩ := ih (N := M ⧸ J) (fun i hi t ht => hs i (Finset.mem_insert_of_mem hi) t
      (ht.trans (Finset.subset_insert _ s))) (δ' := q δ hcδ) (f' := fun i => q (f i) (hc i))
      (g := J.mkQ) J.mkQ_surjective J.ker_mkQ (fun j _ => rfl) rfl
    have hJ : J ≤ LinearMap.ker g := hker.ge.trans' (by
      exact biSup_mono fun j hj => Finset.mem_insert_of_mem hj)
    have hcompl : sᶜ = insert i (insert i s)ᶜ := by
      ext j
      by_cases hj : j = i <;> simp [hj, hi]
    have hit {t : Finset (Fin n)} (ht : t ⊆ (insert i s)ᶜ) : i ∉ t := fun h => by
      simpa using ht h
    have hq {h h' : Module.End R M} (hh : ∀ i, Commute h (f i)) (hh' : ∀ i, Commute h' (f i))
        (H : Commute h h') : Commute (q h hh) (q h' hh') :=
      J.linearMap_qext (LinearMap.ext fun x => congrArg J.mkQ (LinearMap.congr_fun H x))
    have hq' {h : Module.End R M} (hh : ∀ i, Commute h (f i)) {h' : Module.End R N}
        (H : h' ∘ₗ g = g ∘ₗ h) : h' ∘ₗ J.liftQ g hJ = J.liftQ g hJ ∘ₗ q h hh :=
      J.linearMap_qext H
    have hinj : Function.Injective (q (f i) (hc i)) := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨x, rfl⟩ := J.mkQ_surjective x
      exact (Submodule.Quotient.mk_eq_zero _).2 (hs i (Finset.mem_insert_self i s) s
        (Finset.subset_insert i s) hi x ((Submodule.Quotient.mk_eq_zero _).1 hx))
    have hker' : LinearMap.ker (J.liftQ g hJ) = LinearMap.range (q (f i) (hc i)) := by
      have h3 : (J.map J.mkQ : Submodule R (M ⧸ J)) = ⊥ := by simp
      rw [Submodule.ker_liftQ, hker, imageSum, Finset.iSup_insert, Submodule.map_sup]
      refine (congrArg (_ ⊔ ·) h3).trans ((sup_bot_eq _).trans ?_)
      exact (LinearMap.range_comp _ _).symm.trans
        (LinearMap.range_comp_of_range_eq_top (q (f i) (hc i)) J.range_mkQ)
    let g' := J.liftQ g hJ
    have hg' : Function.Surjective g' := fun y => (hg y).imp' J.mkQ fun x hx => hx
    have hc' (j : Fin n) (_ : j ∈ insert i (insert i s)ᶜ) (k : Fin n)
        (_ : k ∈ insert i (insert i s)ᶜ) : Commute (q (f j) (hc j)) (q (f k) (hc k)) :=
      hq (hc j) (hc k) (hc j k)
    have hδ₁ : q δ hcδ ∘ₗ q δ hcδ = 0 :=
      J.linearMap_qext (LinearMap.ext fun x => congrArg J.mkQ (LinearMap.congr_fun hδ x))
    have hcδ' (j : Fin n) (_ : j ∈ insert i (insert i s)ᶜ) :
        Commute (q δ hcδ) (q (f j) (hc j)) := hq hcδ (hc j) (hcδ j)
    have hff₁ (j : Fin n) (hj : j ∈ (insert i s)ᶜ) : f' j ∘ₗ g' = g' ∘ₗ q (f j) (hc j) :=
      hq' (hc j) (hff' j (Finset.mem_compl.1 hj))
    have hδδ₁ : δ' ∘ₗ g' = g' ∘ₗ q δ hcδ := hq' hcδ hδδ'
    obtain ⟨ε, hε, hκ⟩ := exists_contract_restrictCochain hi J.mkQ g'
    have hκ' (a : Finset (Fin n) → M) {t : Finset (Fin n)} (ht : t ⊆ (insert i s)ᶜ) :
        restrictCochain (insert i s) g a t =
          ε • g' (contract (R := R) i (restrictCochain s J.mkQ a) t) := by
      rw [hκ a t (hit ht), smul_smul, hε, one_smul, J.liftQ_mkQ]
    have hi' : i ∉ (insert i s)ᶜ := by simp
    rw [hcompl] at h1 h2 h3
    refine ⟨fun a ha t ht => ?_, fun b hb => ?_, fun a ha => (h3 a ha).trans
      ((exists_total_eq_iff hi' hc' hδ₁ hcδ' hinj hg' hker' hff₁ hδδ₁ (h1 a ha)).trans ?_)⟩
    · have h4 := congrArg g' (total_contract_add (δ := q δ hcδ) (f := fun i => q (f i) (hc i)) i
        (restrictCochain s J.mkQ a) t)
      have h5 (x : M ⧸ J) : g' (q (f i) (hc i) x) = 0 :=
        LinearMap.mem_ker.1 (hker' ▸ LinearMap.mem_range_self (q (f i) (hc i)) x)
      rw [h5, contract_of_notMem (hit ht), h1 a ha _ (Finset.insert_subset_insert i ht),
        smul_zero, add_zero, map_total (fun j hj => hff₁ j (ht hj)) hδδ₁] at h4
      rw [total_congr (b := ε • (g' ∘ contract (R := R) i (restrictCochain s J.mkQ a)))
        fun u hu => hκ' a (hu.trans ht), map_zsmul, Pi.smul_apply, h4, smul_zero]
    · obtain ⟨a₁, ha₁, hab⟩ := exists_contract_total_eq hi' hc' hδ₁ hcδ' hinj hg' hker' hff₁ hδδ₁
        (b := ε • b) fun t ht => by rw [map_zsmul, Pi.smul_apply, hb t ht, smul_zero]
      obtain ⟨a, ha, haa⟩ := h2 a₁ ha₁
      exact ⟨a, ha, fun t ht => by
        rw [hκ' a ht, contract_of_notMem (hit ht), haa _ (Finset.insert_subset_insert i ht),
          ← contract_of_notMem (R := R) (hit ht), hab t ht, Pi.smul_apply, smul_smul, hε, one_smul]⟩
    · exact ⟨fun ⟨c, hc⟩ => ⟨ε • c, fun t ht => by
          rw [map_zsmul, Pi.smul_apply, hc t ht, hκ' a ht]⟩,
        fun ⟨c, hc⟩ => ⟨ε • c, fun t ht => by
          rw [map_zsmul, Pi.smul_apply, hc t ht, hκ' a ht, smul_smul, hε, one_smul]⟩⟩

/-- **The quotient by the images of regular operators.** -/
theorem isTotallyExactAt_compl_iff (hπ : IsGrading δ f π) (hc : ∀ i j, Commute (f i) (f j))
    (hδ : δ ∘ₗ δ = 0) (hcδ : ∀ i, Commute δ (f i)) {s : Finset (Fin n)}
    (hs : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ x, f i x ∈ imageSum f t → x ∈ imageSum f t)
    {N : Type v} [AddCommGroup N] [Module R N] {δ' : Module.End R N} {f' : Fin n → Module.End R N}
    {π' : ℤ → Module.End R N} {g : M →ₗ[R] N} (hg : Function.Surjective g)
    (hker : LinearMap.ker g = imageSum f s) (hff' : ∀ j ∉ s, f' j ∘ₗ g = g ∘ₗ f j)
    (hδδ' : δ' ∘ₗ g = g ∘ₗ δ) (hππ' : ∀ j, π' j ∘ₗ g = g ∘ₗ π j) (m : ℤ) :
    IsTotallyExactAt δ f π Finset.univ (m + s.card) ↔ IsTotallyExactAt δ' f' π' sᶜ m := by
  obtain ⟨h1, h2, h3⟩ := restrictCochain_quotient hc hδ hcδ hs hg hker hff' hδδ'
  have h4 {a : Finset (Fin n) → M} (ha : total δ f a = 0) :
      (∃ c, total δ f c = totalPart π (m + s.card) a) ↔
        ∃ c, ∀ t ⊆ sᶜ, total δ' f' c t = totalPart π' m (restrictCochain s g a) t := by
    refine (h3 _ (by rw [hπ.total_totalPart, ha, map_zero])).trans (exists_congr fun c =>
      forall₂_congr fun t ht => Eq.congr_right ?_)
    have hts : (t ∪ s).card = t.card + s.card :=
      Finset.card_union_of_disjoint (Finset.subset_compl_iff_disjoint_right.1 ht)
    rw [totalPart_apply, restrictCochain, restrictCochain, map_zsmul, totalPart_apply, hts,
      Nat.cast_add, add_sub_add_right_eq_sub]
    exact congrArg _ (LinearMap.congr_fun (hππ' _) _).symm
  refine ⟨fun h b hb => ?_, fun h a ha => ?_⟩
  · obtain ⟨a, ha, hab⟩ := h2 b hb
    obtain ⟨c, hc⟩ := (h4 ha).1 ((h a fun t _ => congrFun ha t).imp fun c hc =>
      funext fun t => hc t t.subset_univ)
    exact ⟨c, fun t ht => by rw [hc t ht, totalPart_apply, totalPart_apply, hab t ht]⟩
  · have ha' : total δ f a = 0 := funext fun t => ha t t.subset_univ
    exact ((h4 ha').2 (h _ (h1 a ha'))).imp fun c hc t _ => congrFun hc t

end Koszul
