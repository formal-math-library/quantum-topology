/-
The theorem on small simplices for two open sets, on singular chains.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.SingularHomology.Subdivision

/-!
# Small simplices for two open sets

A singular chain carried by the union of two open sets is, up to a boundary, a sum of a chain
carried by the first and a chain carried by the second, as soon as its boundary is such a sum.
This is the chain form of excision and of the Mayer–Vietoris sequence.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- In positive degrees the boundary of singular chains is the alternating sum of the faces of
the singular simplicial set. -/
theorem singularChainBoundary_succ_eq_intBoundary (m : ℕ) :
    singularChainBoundary X (m + 1) =
      SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) m :=
  rfl

/-- The image under a continuous map `ι` of a chain each of whose simplices is sent by `ι` into
`U` or into `V` is the sum of a chain carried by `U` and a chain carried by `V`. -/
theorem singularChainPush_mem_sup_of_forall_support {W : Type u} [TopologicalSpace W]
    (ι : C(W, X)) {U V : Set X} {k : ℕ} {s : singularChain W k}
    (hs : ∀ τ ∈ s.support, (∀ t, ι (SingularSimplex.toMap τ t) ∈ U) ∨
      ∀ t, ι (SingularSimplex.toMap τ t) ∈ V) :
    singularChainPush k ι s ∈ singularChainsIn X U k ⊔ singularChainsIn X V k := by
  have hsum : singularChainPush k ι s =
      ∑ τ ∈ s.support, singularChainPush k ι (Finsupp.single τ (s τ)) := by
    conv_lhs => rw [← Finsupp.sum_single s]
    rw [Finsupp.sum, map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun τ hτ => ?_
  rw [singularChainPush_single]
  rcases hs τ hτ with h | h
  · exact Submodule.mem_sup_left (single_mem_singularChainsIn_of_forall_mem _ h _)
  · exact Submodule.mem_sup_right (single_mem_singularChainsIn_of_forall_mem _ h _)

/-- **Small simplices for two open sets.**  A chain carried by the union of two open sets
whose boundary is a sum of a chain carried by the first and a chain carried by the second is,
up to the boundary of a chain carried by the union, such a sum itself. -/
theorem exists_add_add_boundary_of_mem_singularChainsIn_union {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) {n : ℕ} {c : singularChain X n} (hc : c ∈ singularChainsIn X (U ∪ V) n)
    (hdc : singularChainBoundary X n c ∈
      singularChainsIn X U (n - 1) ⊔ singularChainsIn X V (n - 1)) :
    ∃ e ∈ singularChainsIn X (U ∪ V) (n + 1), ∃ cU ∈ singularChainsIn X U n,
      ∃ cV ∈ singularChainsIn X V n, singularChainBoundary X (n + 1) e = c - cU - cV := by
  classical
  -- the union as a space, with its inclusion
  set ι : C(↥(U ∪ V), X) := (ContinuousMap.id X).restrict (U ∪ V) with hι
  have hιinj : Function.Injective ι := Subtype.val_injective
  obtain ⟨c', rfl⟩ : ∃ c', singularChainPush n ι c' = c := hc
  -- the cover of the union by the two open sets
  set 𝒰 : Set (Set ↥(U ∪ V)) := {ι ⁻¹' U, ι ⁻¹' V} with h𝒰def
  have h𝒰 : ⋃ S ∈ 𝒰, interior S = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    rcases x.2 with hx | hx
    · refine Set.mem_biUnion (x := ι ⁻¹' U) (by simp [h𝒰def]) ?_
      rw [(hU.preimage ι.continuous).interior_eq]
      exact hx
    · refine Set.mem_biUnion (x := ι ⁻¹' V) (by simp [h𝒰def]) ?_
      rw [(hV.preimage ι.continuous).interior_eq]
      exact hx
  obtain ⟨D, hD0, hD1, hD2⟩ :=
    SingularSubdivision.exists_homotopy_operator (X := TopCat.of ↥(U ∪ V)) (𝒰 := 𝒰) h𝒰
  -- a small simplex of the union lies in `U` or in `V`
  have hsmall : ∀ {k : ℕ} (τ : (TopCat.toSSet.obj (TopCat.of ↥(U ∪ V))) _⦋k⦌),
      (∃ S ∈ 𝒰, Set.range (TopCat.toSSetObjEquiv (TopCat.of ↥(U ∪ V)) (op ⦋k⦌) τ) ⊆ S) →
      (∀ t, ι (SingularSimplex.toMap τ t) ∈ U) ∨ ∀ t, ι (SingularSimplex.toMap τ t) ∈ V := by
    rintro k τ ⟨S, hS, hτ⟩
    rcases hS with rfl | rfl
    · exact Or.inl fun t => hτ ⟨t, rfl⟩
    · exact Or.inr fun t => hτ ⟨t, rfl⟩
  -- the chain minus the boundary of its image under the operator splits
  have key : singularChainPush n ι
      (c' - SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of ↥(U ∪ V))) n (D n c')) ∈
      singularChainsIn X U n ⊔ singularChainsIn X V n := by
    cases n with
    | zero =>
      set T : singularChain ↥(U ∪ V) 0 →ₗ[ℤ] singularChain ↥(U ∪ V) 0 :=
        LinearMap.id - SingularHomology.intBoundary _ 0 ∘ₗ D 0 with hT
      have hTmem : ∀ d, singularChainPush 0 ι (T d) ∈
          singularChainsIn X U 0 ⊔ singularChainsIn X V 0 := by
        intro d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add d₁ d₂ h₁ h₂ =>
          rw [map_add, map_add]
          exact add_mem h₁ h₂
        | single σ a =>
          rw [← Finsupp.smul_single_one σ a, map_smul, map_smul]
          refine Submodule.smul_mem _ a ?_
          exact singularChainPush_mem_sup_of_forall_support ι fun τ hτ =>
            hsmall τ (hD1 σ τ hτ)
      exact hTmem c'
    | succ m =>
      set T : singularChain ↥(U ∪ V) (m + 1) →ₗ[ℤ] singularChain ↥(U ∪ V) (m + 1) :=
        LinearMap.id - SingularHomology.intBoundary _ (m + 1) ∘ₗ D (m + 1) -
          D m ∘ₗ SingularHomology.intBoundary _ m with hT
      have hTmem : ∀ d, singularChainPush (m + 1) ι (T d) ∈
          singularChainsIn X U (m + 1) ⊔ singularChainsIn X V (m + 1) := by
        intro d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add d₁ d₂ h₁ h₂ =>
          rw [map_add, map_add]
          exact add_mem h₁ h₂
        | single σ a =>
          rw [← Finsupp.smul_single_one σ a, map_smul, map_smul]
          refine Submodule.smul_mem _ a ?_
          exact singularChainPush_mem_sup_of_forall_support ι fun τ hτ =>
            hsmall τ (hD2 m σ τ hτ)
      -- the operator vanishes on the boundary of the chain
      have hdc' : singularChainPush m ι (singularChainBoundary ↥(U ∪ V) (m + 1) c') ∈
          singularChainsIn X U m ⊔ singularChainsIn X V m := by
        have h := hdc
        rw [singularChainBoundary_singularChainPush] at h
        exact h
      obtain ⟨dU, ⟨d₁, hd₁⟩, dV, ⟨d₂, hd₂⟩, hsum⟩ := Submodule.mem_sup.1 hdc'
      set jU : C(↥U, ↥(U ∪ V)) :=
        ⟨Set.inclusion Set.subset_union_left, continuous_inclusion _⟩ with hjU
      set jV : C(↥V, ↥(U ∪ V)) :=
        ⟨Set.inclusion Set.subset_union_right, continuous_inclusion _⟩ with hjV
      have hd₁' : singularChainPush m ι (singularChainPush m jU d₁) = dU := by
        rw [← singularChainPush_comp]
        exact hd₁
      have hd₂' : singularChainPush m ι (singularChainPush m jV d₂) = dV := by
        rw [← singularChainPush_comp]
        exact hd₂
      have hbd : singularChainBoundary ↥(U ∪ V) (m + 1) c' =
          singularChainPush m jU d₁ + singularChainPush m jV d₂ := by
        refine Finsupp.mapDomain_injective (singularSimplexMap_injective m hιinj) ?_
        change singularChainPush m ι _ = singularChainPush m ι _
        rw [map_add, hd₁', hd₂', hsum]
      have hDU : D m (singularChainPush m jU d₁) = 0 := by
        have : D m ∘ₗ singularChainPush m jU = 0 := by
          refine Finsupp.lhom_ext fun σ a => ?_
          rw [LinearMap.comp_apply, singularChainPush_single, ← Finsupp.smul_single_one,
            map_smul, hD0 m _ ⟨ι ⁻¹' U, by simp [h𝒰def], ?_⟩, smul_zero, LinearMap.zero_apply]
          rintro _ ⟨t, rfl⟩
          exact (SingularSimplex.toMap σ t).2
        exact LinearMap.congr_fun this d₁
      have hDV : D m (singularChainPush m jV d₂) = 0 := by
        have : D m ∘ₗ singularChainPush m jV = 0 := by
          refine Finsupp.lhom_ext fun σ a => ?_
          rw [LinearMap.comp_apply, singularChainPush_single, ← Finsupp.smul_single_one,
            map_smul, hD0 m _ ⟨ι ⁻¹' V, by simp [h𝒰def], ?_⟩, smul_zero, LinearMap.zero_apply]
          rintro _ ⟨t, rfl⟩
          exact (SingularSimplex.toMap σ t).2
        exact LinearMap.congr_fun this d₂
      have hTc : T c' = c' - SingularHomology.intBoundary
          (TopCat.toSSet.obj (TopCat.of ↥(U ∪ V))) (m + 1) (D (m + 1) c') := by
        have h0 : D m (singularChainBoundary ↥(U ∪ V) (m + 1) c') = 0 := by
          rw [hbd, map_add, hDU, hDV, add_zero]
        rw [singularChainBoundary_succ_eq_intBoundary] at h0
        rw [hT, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.id_apply, h0, sub_zero]
      rw [← hTc]
      exact hTmem c'
  obtain ⟨cU, hcU, cV, hcV, hsum⟩ := Submodule.mem_sup.1 key
  refine ⟨singularChainPush (n + 1) ι (D n c'), ⟨D n c', rfl⟩, cU, hcU, cV, hcV, ?_⟩
  rw [singularChainBoundary_singularChainPush]
  rw [map_sub] at hsum
  change singularChainPush n ι
    (SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of ↥(U ∪ V))) n (D n c')) = _
  rw [← sub_eq_iff_eq_add'.2 hsum.symm]
  abel

end AlgebraicTopology
