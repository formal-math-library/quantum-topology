import Canon.Lemmas.Cluster.SourceSink

/-!
# Isolated quantum seeds

A quantum seed is isolated when the principal part of its exchange matrix vanishes. Mutations
at different indices then do not interact: mutating at the indices of any set `I` gives a seed
whose monomials are homogeneous for the degree that records the exponents at the exchangeable
indices. Comparing homogeneous components shows that the quantum upper cluster algebra of an
isolated seed lies in its quantum cluster algebra.
-/

namespace Cluster

namespace QuantumSeed

open Matrix

open scoped Pointwise

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The degree of an exponent vector at the exchangeable indices: its restriction to them,
extended by zero. -/
def exDeg (ex : Finset ι) (α : ι → ℤ) : ι → ℤ := fun l => if l ∈ ex then α l else 0

omit [Fintype ι] in
/-- The degree at the exchangeable indices is additive. -/
theorem exDeg_add (ex : Finset ι) (α β : ι → ℤ) :
    exDeg ex (α + β) = exDeg ex α + exDeg ex β := by
  funext l
  by_cases hl : l ∈ ex <;> simp [exDeg, hl]

omit [Fintype ι] in
/-- Two vectors have the same degree exactly when they agree at the exchangeable indices. -/
theorem exDeg_eq_iff {ex : Finset ι} {α β : ι → ℤ} :
    exDeg ex α = exDeg ex β ↔ ∀ l ∈ ex, α l = β l := by
  constructor
  · intro h l hl
    have h1 := congrFun h l
    simpa [exDeg, hl] using h1
  · intro h
    funext l
    by_cases hl : l ∈ ex
    · simp [exDeg, hl, h l hl]
    · simp [exDeg, hl]

/-- Products of homogeneous elements are homogeneous of the sum of the degrees. -/
theorem mul_mem_Mspan_exDeg (S : QuantumSeed v F ex) {γ γ' : ι → ℤ} {x y : F}
    (hx : x ∈ S.Mspan {α | exDeg ex α = γ}) (hy : y ∈ S.Mspan {α | exDeg ex α = γ'}) :
    x * y ∈ S.Mspan {α | exDeg ex α = γ + γ'} := by
  refine S.Mspan_mono ?_ (S.mul_mem_Mspan hx hy)
  rintro _ ⟨α, hα, β, hβ, rfl⟩
  simp only [Set.mem_ofPred_eq] at hα hβ ⊢
  rw [exDeg_add, hα, hβ]

/-- Powers of homogeneous elements are homogeneous. -/
theorem pow_mem_Mspan_exDeg (S : QuantumSeed v F ex) {γ : ι → ℤ} {x : F}
    (hx : x ∈ S.Mspan {α | exDeg ex α = γ}) (n : ℕ) :
    x ^ n ∈ S.Mspan {α | exDeg ex α = n • γ} := by
  induction n with
  | zero =>
    rw [pow_zero, ← S.M_zero]
    refine S.M_mem_Mspan ?_
    simp only [Set.mem_ofPred_eq, zero_smul]
    funext l
    simp [exDeg]
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact S.mul_mem_Mspan_exDeg ih hx

/-- For an isolated seed and a set `I` of exchangeable indices there is a seed, reached by
mutations, that is again isolated and whose monomials with non-negative exponents on `I` are
homogeneous in the old seed, of the degree with the signs on `I` reversed. -/
theorem exists_reachable_of_isolated (S : QuantumSeed v F ex) (hS : ∀ l j : ex, S.B l j = 0)
    (I : Finset ι) (hI : I ⊆ ex) :
    ∃ T : QuantumSeed v F ex, Reachable S T ∧ (∀ l j : ex, T.B l j = 0) ∧
      ∀ β : ι → ℤ, (∀ i ∈ I, 0 ≤ β i) →
        T.M β ∈ S.Mspan {α | exDeg ex α = exDeg ex (fun l => if l ∈ I then -β l else β l)} := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨S, Reachable.refl S, hS, fun β _ => S.M_mem_Mspan ?_⟩
    simp
  | insert i I hiI ih =>
    have hi : i ∈ ex := hI (Finset.mem_insert_self i I)
    obtain ⟨T, hT, hTiso, hK⟩ := ih (fun l hl => hI (Finset.mem_insert_of_mem hl))
    have hTB : ∀ l ∈ ex, ∀ j : ex, T.B l j = 0 := fun l hl j => hTiso ⟨l, hl⟩ j
    refine ⟨T.mutate ⟨i, hi⟩, hT.trans (T.isMutation_mutate _).reachable, ?_, ?_⟩
    · intro l j
      change matrixMutation _ T.B ⟨i, hi⟩ l j = 0
      by_cases hc : (l : ι) = (⟨i, hi⟩ : ex) ∨ j = ⟨i, hi⟩
      · rw [T.matrixMutation_apply_of_eq _ _ _ hc, hTiso, neg_zero]
      · rw [not_or] at hc
        rw [T.matrixMutation_apply_of_ne _ _ _ hc.1 hc.2, hTiso, hTiso l ⟨i, hi⟩]
        simp
    · intro β hβ
      have hexch : T.exch ⟨i, hi⟩ ∈
          S.Mspan {α | exDeg ex α = exDeg ex (-(Pi.single i 1 : ι → ℤ))} := by
        refine Submodule.add_mem _ ?_ ?_
        · have h1 := hK (T.ePlus ⟨i, hi⟩) (fun l hl => by
            have hli : l ≠ i := fun h => hiI (h ▸ hl)
            simp [ePlus, hTB l (hI (Finset.mem_insert_of_mem hl)), hli])
          refine S.Mspan_mono ?_ h1
          intro α hα
          simp only [Set.mem_ofPred_eq] at hα ⊢
          rw [hα, exDeg_eq_iff]
          intro l hl
          by_cases hli : l = i
          · subst hli
            simp [hiI, T.ePlus_self ⟨l, hi⟩]
          · simp [ePlus, hTB l hl, hli]
        · have h1 := hK (T.eMinus ⟨i, hi⟩) (fun l hl => by
            have hli : l ≠ i := fun h => hiI (h ▸ hl)
            simp [eMinus, hTB l (hI (Finset.mem_insert_of_mem hl)), hli])
          refine S.Mspan_mono ?_ h1
          intro α hα
          simp only [Set.mem_ofPred_eq] at hα ⊢
          rw [hα, exDeg_eq_iff]
          intro l hl
          by_cases hli : l = i
          · subst hli
            simp [hiI, T.eMinus_self ⟨l, hi⟩]
          · simp [eMinus, hTB l hl, hli]
      have hβi : 0 ≤ β i := hβ i (Finset.mem_insert_self i I)
      have h0 := hK (Function.update β i 0) (fun l hl => by
        have hli : l ≠ i := fun h => hiI (h ▸ hl)
        rw [Function.update_of_ne hli]
        exact hβ l (Finset.mem_insert_of_mem hl))
      change T.mutM ⟨i, hi⟩ β ∈ _
      rw [mutM]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hβi
      have hn' : β (⟨i, hi⟩ : ex) = (n : ℤ) := hn
      rw [hn', zpow_natCast]
      refine S.Mspan_mono ?_ (S.mul_mem_Mspan_exDeg h0 (S.pow_mem_Mspan_exDeg hexch n))
      intro α hα
      simp only [Set.mem_ofPred_eq] at hα ⊢
      rw [hα]
      funext l
      by_cases hl : l ∈ ex
      · by_cases hli : l = i
        · subst hli
          simp [exDeg, hl, hiI, hn]
        · simp [exDeg, hl, hli]
      · simp [exDeg, hl]

/-- The homogeneous components of an element of the quantum upper cluster algebra of an
isolated seed lie in the quantum cluster algebra. -/
theorem component_mem_clusterAlgebra_of_isolated (S : QuantumSeed v F ex)
    (hS : ∀ l j : ex, S.B l j = 0) {x : F} (hx : ∀ S', Reachable S S' → x ∈ S'.torus)
    (f : (ι → ℤ) →₀ F) (hf : ∀ γ, f γ ∈ S.Mspan {α | exDeg ex α = γ})
    (hfx : (f.sum fun _ y => y) = x) (γ : ι → ℤ) : f γ ∈ S.clusterAlgebra := by
  classical
  obtain ⟨T, hT, -, hK⟩ := S.exists_reachable_of_isolated hS (ex.filter fun l => γ l < 0)
    (Finset.filter_subset _ _)
  have hxT : x ∈ Submodule.span k (Set.range T.M) := hx T hT
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxT
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ β ∈ c.support, ∀ i ∈ ex.filter (fun l => γ l < 0), 0 ≤ β i + N := by
    refine ⟨c.support.sup fun β => (ex.filter fun l => γ l < 0).sup fun i => (-(β i)).toNat,
      fun β hβ i hi => ?_⟩
    have h1 := Finset.le_sup (f := fun i => (-(β i)).toNat) hi
    have h2 := Finset.le_sup
      (f := fun β : ι → ℤ => (ex.filter fun l => γ l < 0).sup fun i => (-(β i)).toNat) hβ
    have h3 := le_trans h1 h2
    have h4 : ((-(β i)).toNat : ℤ) ≤ ((c.support.sup fun β : ι → ℤ =>
        (ex.filter fun l => γ l < 0).sup fun i => (-(β i)).toNat : ℕ) : ℤ) := by
      exact_mod_cast h3
    omega
  set I := ex.filter fun l => γ l < 0 with hIdef
  set ν : ι → ℤ := fun l => if l ∈ I then (N : ℤ) else 0 with hν
  have hP : T.M ν ∈ S.Mspan {α | exDeg ex α = -exDeg ex ν} := by
    refine S.Mspan_mono ?_ (hK ν fun i hi => by simp [hν, hi])
    intro α hα
    simp only [Set.mem_ofPred_eq] at hα ⊢
    rw [hα]
    funext l
    by_cases hl : l ∈ ex <;> by_cases hlI : l ∈ I <;> simp [exDeg, hl, hlI, hν]
  have hterm : ∀ β ∈ c.support, T.M β * T.M ν ∈ S.Mspan
      {α | exDeg ex α = exDeg ex (fun l => if l ∈ I then -β l else β l) - exDeg ex ν} := by
    intro β hβ
    rw [T.M_mul_M]
    refine Submodule.smul_mem _ _ (S.Mspan_mono ?_ (hK (β + ν) fun i hi => ?_))
    · intro α hα
      simp only [Set.mem_ofPred_eq] at hα ⊢
      rw [hα]
      funext l
      by_cases hl : l ∈ ex <;> by_cases hlI : l ∈ I <;> simp [exDeg, hl, hlI, hν]
      ring
    · simpa [hν, hi] using hN β hβ i hi
  have hPne : T.M ν ≠ 0 := T.M_ne_zero ν
  set G := f.support ∪ c.support.image
    (fun β : ι → ℤ => exDeg ex (fun l => if l ∈ I then -β l else β l)) with hG
  have hz := S.eq_zero_of_sum_eq_zero G (fun γ' => {α | exDeg ex α = γ' - exDeg ex ν})
    (by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro α hα hα'
      simp only [Set.mem_ofPred_eq] at hα hα'
      exact hab (sub_left_injective (hα.symm.trans hα')))
    (fun γ' => f γ' * T.M ν - ∑ β ∈ c.support.filter
      (fun β : ι → ℤ => exDeg ex (fun l => if l ∈ I then -β l else β l) = γ'),
        c β • (T.M β * T.M ν))
    (by
      intro γ' _
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun β hβ => ?_)
      · have h1 := S.mul_mem_Mspan_exDeg (hf γ') hP
        rwa [← sub_eq_add_neg] at h1
      · rw [Finset.mem_filter] at hβ
        rw [← hβ.2]
        exact Submodule.smul_mem _ _ (hterm β hβ.1))
    (by
      have hmaps : ∀ β ∈ c.support,
          (exDeg ex fun l => if l ∈ I then -β l else β l) ∈ G := fun β hβ =>
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hβ)
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_fiberwise_of_maps_to hmaps]
      have h1 : ∑ γ' ∈ G, f γ' = x := by
        rw [← hfx, Finsupp.sum]
        refine (Finset.sum_subset Finset.subset_union_left fun γ' _ hγ' => ?_).symm
        simpa using hγ'
      have h2 : ∑ β ∈ c.support, c β • (T.M β * T.M ν) = x * T.M ν := by
        rw [← hc, Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun β _ => (smul_mul_assoc _ _ _).symm
      rw [h1, h2, sub_self])
  by_cases hγG : γ ∈ G
  · have h1 := hz γ hγG
    have h2 : f γ * T.M ν = (∑ β ∈ c.support.filter
        (fun β : ι → ℤ => exDeg ex (fun l => if l ∈ I then -β l else β l) = γ),
        c β • T.M β) * T.M ν := by
      rw [Finset.sum_mul]
      rw [sub_eq_zero] at h1
      rw [h1]
      exact Finset.sum_congr rfl fun β _ => (smul_mul_assoc _ _ _).symm
    rw [mul_right_cancel₀ hPne h2]
    refine Subalgebra.sum_mem _ fun β hβ => Subalgebra.smul_mem _ (hT.M_mem_clusterAlgebra ?_) _
    intro l hl
    have h3 := congrFun (Finset.mem_filter.mp hβ).2 l
    by_cases hlI : l ∈ I
    · have h4 : γ l < 0 := (Finset.mem_filter.mp hlI).2
      simp only [exDeg, hl, hlI, if_true] at h3
      omega
    · have h4 : ¬ γ l < 0 := fun h => hlI (Finset.mem_filter.mpr ⟨hl, h⟩)
      simp only [exDeg, hl, hlI, if_true, if_false] at h3
      omega
  · have h1 : f γ = 0 := by
      have h2 : γ ∉ f.support := fun h => hγG (Finset.mem_union_left _ h)
      simpa using h2
    rw [h1]
    exact Subalgebra.zero_mem _

/-- For an isolated quantum seed the quantum upper cluster algebra lies in the quantum cluster
algebra. -/
theorem upperClusterAlgebra_le_clusterAlgebra_of_isolated (S : QuantumSeed v F ex)
    (hS : ∀ l j : ex, S.B l j = 0) : S.upperClusterAlgebra ≤ S.clusterAlgebra := by
  intro x hx
  rw [mem_upperClusterAlgebra_iff] at hx
  have hxS : x ∈ S.Mspan Set.univ := S.mem_torus_iff.mp (hx S (Reachable.refl S))
  obtain ⟨f, hf, hfx⟩ := S.exists_finsupp_of_mem_Mspan (exDeg ex) hxS
  have hf' : ∀ γ, f γ ∈ S.Mspan {α | exDeg ex α = γ} := fun γ =>
    S.Mspan_mono (fun α hα => hα.2) (hf γ)
  rw [← hfx]
  exact Subalgebra.sum_mem _ fun γ _ =>
    S.component_mem_clusterAlgebra_of_isolated hS hx f hf' hfx γ

end QuantumSeed

end Cluster
