/-
Singular chains carried by a subset: supports, intersections, disjoint unions.
-/
import Canon.Lemmas.AlgebraicTopology.Prism

/-!
# Singular chains carried by a subset

A singular chain of a space `X` is carried by a subset `S` when all its simplices lie in `S`
(`AlgebraicTopology.singularChainsIn`).  This file collects the elementary facts: the
characterisation by the simplices of the support, monotonicity, intersections, boundaries, and
the splitting of a chain carried by a union of two disjoint open, or two disjoint closed, sets.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- A chain is carried by `S` exactly when all its simplices lie in `S`. -/
theorem mem_singularChainsIn_iff {S : Set X} {n : ℕ} (c : singularChain X n) :
    c ∈ singularChainsIn X S n ↔ ∀ σ ∈ c.support, ∀ t, SingularSimplex.toMap σ t ∈ S := by
  classical
  constructor
  · rintro ⟨d, rfl⟩ σ hσ t
    rw [Finsupp.lmapDomain_apply] at hσ
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    rw [toMap_map_restrict]
    exact (SingularSimplex.toMap τ t).2
  · intro h
    rw [← Finsupp.sum_single c]
    exact Submodule.sum_mem _ fun σ hσ =>
      single_mem_singularChainsIn_of_forall_mem σ (h σ hσ) (c σ)

/-- A chain carried by `S` and by `T` is carried by `S ∩ T`. -/
theorem mem_singularChainsIn_inter {S T : Set X} {n : ℕ} {c : singularChain X n}
    (hS : c ∈ singularChainsIn X S n) (hT : c ∈ singularChainsIn X T n) :
    c ∈ singularChainsIn X (S ∩ T) n :=
  (mem_singularChainsIn_iff c).2 fun σ hσ t =>
    ⟨(mem_singularChainsIn_iff c).1 hS σ hσ t, (mem_singularChainsIn_iff c).1 hT σ hσ t⟩

/-- The chains carried by a subset are carried by every larger subset. -/
theorem singularChainsIn_mono {S T : Set X} (h : S ⊆ T) (n : ℕ) :
    singularChainsIn X S n ≤ singularChainsIn X T n := fun c hc =>
  (mem_singularChainsIn_iff c).2 fun σ hσ t => h ((mem_singularChainsIn_iff c).1 hc σ hσ t)

/-- The boundary of a chain carried by `S` is carried by `S`. -/
theorem singularChainBoundary_mem_singularChainsIn {S : Set X} {n : ℕ} {c : singularChain X n}
    (hc : c ∈ singularChainsIn X S n) :
    singularChainBoundary X n c ∈ singularChainsIn X S (n - 1) := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ m =>
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    rw [singularChainBoundary_single_succ]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _
    have hδ : SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) t =
        SingularSimplex.toMap σ (stdSimplex.map i.succAbove t) := by
      conv_lhs => rw [← SingularSimplex.ofMap_toMap σ, SingularSimplex.δ_ofMap,
        SingularSimplex.toMap_ofMap]
      rfl
    rw [hδ]
    exact (mem_singularChainsIn_iff c).1 hc σ hσ _

/-- A chain carried by two disjoint sets is zero. -/
theorem eq_zero_of_mem_singularChainsIn_of_disjoint {S T : Set X} (h : Disjoint S T) {n : ℕ}
    {c : singularChain X n} (hS : c ∈ singularChainsIn X S n)
    (hT : c ∈ singularChainsIn X T n) : c = 0 := by
  rw [← Finsupp.support_eq_empty]
  refine Finset.eq_empty_of_forall_notMem fun σ hσ => ?_
  obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  exact Set.disjoint_left.1 h ((mem_singularChainsIn_iff c).1 hS σ hσ t)
    ((mem_singularChainsIn_iff c).1 hT σ hσ t)

/-- A chain carried by `A ∪ B` splits into a chain carried by `A` and a chain carried by `B` as
soon as every singular simplex lying in `A ∪ B` lies in `A` or lies in `B`: the first part
collects the simplices of the chain lying in `A`. -/
theorem exists_add_of_mem_singularChainsIn_union {A B : Set X} {n : ℕ}
    (h : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌,
      (∀ t, SingularSimplex.toMap σ t ∈ A ∪ B) →
        (∀ t, SingularSimplex.toMap σ t ∈ A) ∨ ∀ t, SingularSimplex.toMap σ t ∈ B)
    {c : singularChain X n} (hc : c ∈ singularChainsIn X (A ∪ B) n) :
    ∃ cA ∈ singularChainsIn X A n, ∃ cB ∈ singularChainsIn X B n, c = cA + cB := by
  classical
  refine ⟨c.filter fun σ => ∀ t, SingularSimplex.toMap σ t ∈ A, ?_,
    c.filter fun σ => ¬ ∀ t, SingularSimplex.toMap σ t ∈ A, ?_,
    (Finsupp.filter_add_filter_not c _).symm⟩
  · refine (mem_singularChainsIn_iff _).2 fun σ hσ => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hσ
    exact hσ.2
  · refine (mem_singularChainsIn_iff _).2 fun σ hσ => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hσ
    exact (h σ ((mem_singularChainsIn_iff c).1 hc σ hσ.1)).resolve_left hσ.2

/-- A singular simplex lying in the union of two sets, whose preimage of the first is open and
closed in the standard simplex, lies in one of the two: the standard simplex is connected. -/
theorem forall_toMap_mem_or_of_isClopen_preimage {A B : Set X} {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (hA : IsClopen (SingularSimplex.toMap σ ⁻¹' A))
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ A ∪ B) :
    (∀ t, SingularSimplex.toMap σ t ∈ A) ∨ ∀ t, SingularSimplex.toMap σ t ∈ B := by
  rcases isClopen_iff.1 hA with h | h
  · refine Or.inr fun t => (hσ t).resolve_left fun ht => ?_
    have : t ∈ SingularSimplex.toMap σ ⁻¹' A := ht
    rw [h] at this
    exact this
  · exact Or.inl fun t => by
      have : t ∈ SingularSimplex.toMap σ ⁻¹' A := h ▸ Set.mem_univ t
      exact this

/-- For a singular simplex lying in the union of two disjoint sets, the preimage of the first
is the complement of the preimage of the second. -/
theorem toMap_preimage_eq_compl {A B : Set X} {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (hAB : Disjoint A B)
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ A ∪ B) :
    SingularSimplex.toMap σ ⁻¹' A = (SingularSimplex.toMap σ ⁻¹' B)ᶜ := by
  ext t
  exact ⟨fun hA hB => Set.disjoint_left.1 hAB hA hB, fun hB => (hσ t).resolve_right hB⟩

/-- A chain carried by the union of two disjoint open sets splits into a chain carried by the
first and a chain carried by the second. -/
theorem exists_add_of_mem_singularChainsIn_union_of_disjoint {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) {n : ℕ} {c : singularChain X n}
    (hc : c ∈ singularChainsIn X (U ∪ V) n) :
    ∃ cU ∈ singularChainsIn X U n, ∃ cV ∈ singularChainsIn X V n, c = cU + cV :=
  exists_add_of_mem_singularChainsIn_union (fun σ hσ =>
    forall_toMap_mem_or_of_isClopen_preimage σ
      ⟨by
        rw [toMap_preimage_eq_compl σ hUV hσ]
        exact (hV.preimage (SingularSimplex.toMap σ).continuous).isClosed_compl,
        hU.preimage (SingularSimplex.toMap σ).continuous⟩ hσ) hc

/-- A chain carried by the union of two disjoint closed sets splits into a chain carried by the
first and a chain carried by the second. -/
theorem exists_add_of_mem_singularChainsIn_union_of_isClosed {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) {n : ℕ} {c : singularChain X n}
    (hc : c ∈ singularChainsIn X (A ∪ B) n) :
    ∃ cA ∈ singularChainsIn X A n, ∃ cB ∈ singularChainsIn X B n, c = cA + cB :=
  exists_add_of_mem_singularChainsIn_union (fun σ hσ =>
    forall_toMap_mem_or_of_isClopen_preimage σ
      ⟨hA.preimage (SingularSimplex.toMap σ).continuous, by
        rw [toMap_preimage_eq_compl σ hAB hσ]
        exact (hB.preimage (SingularSimplex.toMap σ).continuous).isOpen_compl⟩ hσ) hc

end AlgebraicTopology
