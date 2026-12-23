/-
Fundamental chains of an oriented manifold which are small for open sets.
-/
import Canon.Lemmas.Duality.Orientation

/-!
# Small fundamental chains in an oriented manifold

Let `M` be a Hausdorff manifold with an orientation `O` on chains
(`AlgebraicTopology.IsOrientation`), and let `K` be a compact subset.

* If `K ⊆ U` and `L ⊆ V` are compact subsets of open sets, the union `K ∪ L` has a fundamental
  chain of the form `α₁ + α₂ + α₃` with `α₁` carried by `U ∖ L`, `α₂` by `U ∩ V` and `α₃` by
  `V ∖ K`; then `α₁ + α₂` is a fundamental chain of `K`, `α₂ + α₃` one of `L`, and `α₂` one of
  `K ∩ L` (Hatcher, proof of Lemma 3.36).
* If `K` is covered by finitely many open sets `W i`, it has a fundamental chain of the form
  `∑ i, z i` with `z i` carried by `W i`.  In particular a compact subset of an open set `W` has
  a fundamental chain carried by `W`.
* Two fundamental chains of `K` carried by an open set `W ⊇ K` are homologous inside `W`: they
  differ by the boundary of a chain carried by `W` and a chain carried by `W ∖ K`.

## Main results

* `AlgebraicTopology.exists_boundary_eq_sub_sub_sub`: small simplices for two open sets, for a
  chain whose boundary is only known to be carried by the union of two smaller open sets.
* `AlgebraicTopology.exists_boundary_eq_sub_sub_sum`: small simplices for a finite open cover,
  relative to one of its members.
* `AlgebraicTopology.exists_isOrientedFundamentalChain_add_add`: the decomposition for two open
  sets.
* `AlgebraicTopology.exists_isOrientedFundamentalChain_sum`,
  `AlgebraicTopology.exists_isOrientedFundamentalChain_mem`: small fundamental chains.
* `AlgebraicTopology.IsOrientedFundamentalChain.exists_boundary_eq_of_mem`: uniqueness inside an
  open set.
-/

open CategoryTheory Simplicial Opposite Module
open scoped Topology

noncomputable section

namespace AlgebraicTopology

/-! ### Small simplices -/

section Chains

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The boundary of the boundary of a singular chain vanishes, in every degree. -/
theorem singularChainBoundary_pred_singularChainBoundary (n : ℕ) (c : singularChain X n) :
    singularChainBoundary X (n - 1) (singularChainBoundary X n c) = 0 := by
  rcases n with _ | _ | m
  · rfl
  · rfl
  · exact singularChainBoundary_singularChainBoundary m c

/-- The boundary of the boundary of a singular chain vanishes, in every degree. -/
theorem singularChainBoundary_succ_singularChainBoundary (n : ℕ) (c : singularChain X (n + 1)) :
    singularChainBoundary X n (singularChainBoundary X (n + 1) c) = 0 :=
  singularChainBoundary_pred_singularChainBoundary (n + 1) c

/-- A chain carried by `V` which is the sum of a chain carried by `P` and a chain carried by `Q`
is the sum of a chain carried by `V ∩ P` and a chain carried by `V ∩ Q`: each of its simplices is
a simplex of one of the two summands. -/
theorem mem_sup_inter_of_eq_add {V P Q : Set X} {k : ℕ} {c x y : singularChain X k}
    (hc : c ∈ singularChainsIn X V k) (hx : x ∈ singularChainsIn X P k)
    (hy : y ∈ singularChainsIn X Q k) (h : c = x + y) :
    c ∈ singularChainsIn X (V ∩ P) k ⊔ singularChainsIn X (V ∩ Q) k := by
  classical
  rw [← Finsupp.sum_single c]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  have hV := (mem_singularChainsIn_iff c).1 hc σ hσ
  have hσ' : σ ∈ x.support ∪ y.support := Finsupp.support_add (h ▸ hσ)
  rcases Finset.mem_union.1 hσ' with h1 | h1
  · exact Submodule.mem_sup_left (single_mem_singularChainsIn_of_forall_mem (S := V ∩ P) σ
      (fun t => ⟨hV t, (mem_singularChainsIn_iff x).1 hx σ h1 t⟩) _)
  · exact Submodule.mem_sup_right (single_mem_singularChainsIn_of_forall_mem (S := V ∩ Q) σ
      (fun t => ⟨hV t, (mem_singularChainsIn_iff y).1 hy σ h1 t⟩) _)

/-- **Small simplices for two open sets, with a boundary carried by a union.**  Let `A' ⊆ A`
and `B' ⊆ B` be open sets.  A chain carried by `A ∪ B` whose boundary is carried by `A' ∪ B'`
is, up to a boundary and a chain carried by `A' ∪ B'`, the sum of a chain carried by `A` and a
chain carried by `B`. -/
theorem exists_boundary_eq_sub_sub_sub {A B A' B' : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hA' : IsOpen A') (hB' : IsOpen B') (hAA : A' ⊆ A) (hBB : B' ⊆ B) {n : ℕ}
    {c : singularChain X n} (hc : c ∈ singularChainsIn X (A ∪ B) n)
    (hdc : singularChainBoundary X n c ∈ singularChainsIn X (A' ∪ B') (n - 1)) :
    ∃ (e : singularChain X (n + 1)), ∃ e' ∈ singularChainsIn X (A' ∪ B') n,
      ∃ cA ∈ singularChainsIn X A n, ∃ cB ∈ singularChainsIn X B n,
        singularChainBoundary X (n + 1) e = c - e' - cA - cB := by
  have hsub : A' ∪ B' ⊆ A ∪ B := Set.union_subset_union hAA hBB
  cases n with
  | zero =>
    -- in degree zero the boundary vanishes
    obtain ⟨e, -, cA, hcA, cB, hcB, he⟩ :=
      exists_add_add_boundary_of_mem_singularChainsIn_union hA hB hc (Submodule.zero_mem _)
    exact ⟨e, 0, Submodule.zero_mem _, cA, hcA, cB, hcB, by rw [he, sub_zero]⟩
  | succ m =>
    -- first make the boundary small
    have hdc0 : singularChainBoundary X m (singularChainBoundary X (m + 1) c) ∈
        singularChainsIn X A' (m - 1) ⊔ singularChainsIn X B' (m - 1) := by
      rw [singularChainBoundary_succ_singularChainBoundary]
      exact Submodule.zero_mem _
    obtain ⟨e', he', dA, hdA, dB, hdB, hd⟩ :=
      exists_add_add_boundary_of_mem_singularChainsIn_union (n := m) hA' hB' hdc hdc0
    have hc' : c - e' ∈ singularChainsIn X (A ∪ B) (m + 1) :=
      Submodule.sub_mem _ hc (singularChainsIn_mono hsub _ he')
    have hdc' : singularChainBoundary X (m + 1) (c - e') ∈
        singularChainsIn X A m ⊔ singularChainsIn X B m := by
      have h1 : singularChainBoundary X (m + 1) (c - e') = dA + dB := by
        rw [map_sub, hd]
        exact (by intro a b c; abel : ∀ a b c : singularChain X m, a - (a - b - c) = b + c) _ _ _
      rw [h1]
      exact Submodule.add_mem_sup (singularChainsIn_mono hAA _ hdA)
        (singularChainsIn_mono hBB _ hdB)
    obtain ⟨e, -, cA, hcA, cB, hcB, he⟩ :=
      exists_add_add_boundary_of_mem_singularChainsIn_union hA hB hc' hdc'
    exact ⟨e, e', he', cA, hcA, cB, hcB, he⟩

/-- **Small simplices for a finite open cover, relative to one of its members.**  Let the open
set `S` and finitely many open sets `W i` cover the space.  A chain whose boundary is carried by
`S` is, up to a boundary, the sum of a chain carried by `S` and of chains carried by the sets
`W i`. -/
theorem exists_boundary_eq_sub_sub_sum {ι : Type*} (s : Finset ι) {S : Set X} {W : ι → Set X}
    (hS : IsOpen S) (hW : ∀ i ∈ s, IsOpen (W i)) (hcover : Sᶜ ⊆ ⋃ i ∈ s, W i) {n : ℕ}
    {c : singularChain X n} (hdc : singularChainBoundary X n c ∈ singularChainsIn X S (n - 1)) :
    ∃ (e : singularChain X (n + 1)), ∃ u ∈ singularChainsIn X S n,
      ∃ z : ι → singularChain X n, (∀ i, z i ∈ singularChainsIn X (W i) n) ∧
        singularChainBoundary X (n + 1) e = c - u - ∑ i ∈ s, z i := by
  classical
  set 𝒰 : Set (Set X) := insert S (W '' (s : Set ι)) with h𝒰def
  have h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ S
    · refine Set.mem_biUnion (x := S) (Set.mem_insert _ _) ?_
      rw [hS.interior_eq]
      exact hx
    · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hcover hx)
      refine Set.mem_biUnion (x := W i) (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩) ?_
      rw [(hW i hi).interior_eq]
      exact hxi
  obtain ⟨D, hD0, hD1, hD2⟩ :=
    SingularSubdivision.exists_homotopy_operator (X := TopCat.of X) (𝒰 := 𝒰) h𝒰
  -- a chain of small simplices is a sum of chains carried by the members of the cover
  have hsmall : ∀ {k : ℕ} (d : singularChain X k),
      (∀ τ ∈ d.support,
        ∃ V ∈ 𝒰, Set.range (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋k⦌) τ) ⊆ V) →
      d ∈ singularChainsIn X S k ⊔ ⨆ i ∈ s, singularChainsIn X (W i) k := by
    intro k d hd
    rw [← Finsupp.sum_single d]
    refine Submodule.sum_mem _ fun τ hτ => ?_
    obtain ⟨V, hV, hτV⟩ := hd τ hτ
    rcases hV with rfl | ⟨i, hi, rfl⟩
    · exact Submodule.mem_sup_left (single_mem_singularChainsIn_of_forall_mem τ
        (fun t => hτV ⟨t, rfl⟩) _)
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
        (single_mem_singularChainsIn_of_forall_mem τ (fun t => hτV ⟨t, rfl⟩) _)))
  -- the chain minus the boundary of its image under the operator is such a sum
  have key : c - SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) n (D n c) ∈
      singularChainsIn X S n ⊔ ⨆ i ∈ s, singularChainsIn X (W i) n := by
    cases n with
    | zero =>
      set T : singularChain X 0 →ₗ[ℤ] singularChain X 0 :=
        LinearMap.id - SingularHomology.intBoundary _ 0 ∘ₗ D 0 with hT
      have hTmem : ∀ d, T d ∈
          singularChainsIn X S 0 ⊔ ⨆ i ∈ s, singularChainsIn X (W i) 0 := by
        intro d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add d₁ d₂ h₁ h₂ =>
          rw [map_add]
          exact add_mem h₁ h₂
        | single σ a =>
          rw [← Finsupp.smul_single_one σ a, map_smul]
          exact Submodule.smul_mem _ a (hsmall _ (hD1 σ))
      exact hTmem c
    | succ m =>
      set T : singularChain X (m + 1) →ₗ[ℤ] singularChain X (m + 1) :=
        LinearMap.id - SingularHomology.intBoundary _ (m + 1) ∘ₗ D (m + 1) -
          D m ∘ₗ SingularHomology.intBoundary _ m with hT
      have hTmem : ∀ d, T d ∈
          singularChainsIn X S (m + 1) ⊔ ⨆ i ∈ s, singularChainsIn X (W i) (m + 1) := by
        intro d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add d₁ d₂ h₁ h₂ =>
          rw [map_add]
          exact add_mem h₁ h₂
        | single σ a =>
          rw [← Finsupp.smul_single_one σ a, map_smul]
          exact Submodule.smul_mem _ a (hsmall _ (hD2 m σ))
      -- the operator vanishes on the boundary of the chain, which is carried by `S`
      have hdc' : singularChainBoundary X (m + 1) c ∈ singularChainsIn X S m := hdc
      have h0 : D m (singularChainBoundary X (m + 1) c) = 0 := by
        rw [← Finsupp.sum_single (singularChainBoundary X (m + 1) c), Finsupp.sum, map_sum]
        refine Finset.sum_eq_zero fun σ hσ => ?_
        rw [← Finsupp.smul_single_one, map_smul, hD0 m σ ⟨S, Set.mem_insert _ _, ?_⟩, smul_zero]
        rintro _ ⟨t, rfl⟩
        exact (mem_singularChainsIn_iff _).1 hdc' σ hσ t
      have hTc : T c = c - SingularHomology.intBoundary
          (TopCat.toSSet.obj (TopCat.of X)) (m + 1) (D (m + 1) c) := by
        rw [singularChainBoundary_succ_eq_intBoundary] at h0
        rw [hT, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.id_apply, h0, sub_zero]
      rw [← hTc]
      exact hTmem c
  obtain ⟨u, hu, v, hv, hsum⟩ := Submodule.mem_sup.1 key
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hv
  refine ⟨D n c, u, hu, fun i => (μ i : singularChain X n), fun i => (μ i).2, ?_⟩
  have h1 : SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) n (D n c) =
      c - u - v := by
    rw [sub_sub, hsum]
    abel
  rw [hμ]
  exact h1

end Chains

/-! ### Small fundamental chains -/

variable {M : Type} [TopologicalSpace M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- **Small fundamental chains for two open sets** (Hatcher, proof of Lemma 3.36).  Let `K ⊆ U`
and `L ⊆ V` be compact subsets of open sets of a Hausdorff oriented manifold.  There are
chains `α₁` carried by `U ∖ L`, `α₂` carried by `U ∩ V` and `α₃` carried by `V ∖ K` such that
`α₁ + α₂ + α₃` is a fundamental chain of `K ∪ L`, `α₁ + α₂` one of `K`, `α₂ + α₃` one of `L`,
and `α₂` one of `K ∩ L`. -/
theorem exists_isOrientedFundamentalChain_add_add [T2Space M] (hO : IsOrientation O)
    {K L U V : Set M} (hK : IsCompact K) (hL : IsCompact L) (hU : IsOpen U) (hV : IsOpen V)
    (hKU : K ⊆ U) (hLV : L ⊆ V) :
    ∃ α₁ ∈ singularChainsIn M (U \ L) n, ∃ α₂ ∈ singularChainsIn M (U ∩ V) n,
      ∃ α₃ ∈ singularChainsIn M (V \ K) n,
        IsOrientedFundamentalChain O (K ∪ L) (α₁ + α₂ + α₃) ∧
          IsOrientedFundamentalChain O K (α₁ + α₂) ∧ IsOrientedFundamentalChain O L (α₂ + α₃) ∧
          IsOrientedFundamentalChain O (K ∩ L) α₂ := by
  have hKc : IsClosed K := hK.isClosed
  have hLc : IsClosed L := hL.isClosed
  have hWo : IsOpen (K ∪ L)ᶜ := (hK.union hL).isClosed.isOpen_compl
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO (hK.union hL)
  -- first step: up to the complement of `K ∪ L`, the chain is carried by `U ∪ V`
  have hcover : (K ∪ L)ᶜ ∪ (U ∪ V) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ K ∪ L
    · exact Or.inr (hx.imp (fun h => hKU h) fun h => hLV h)
    · exact Or.inl hx
  obtain ⟨e₁, -, cW, hcW, cN, hcN, he₁⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hWo (hU.union hV)
      (c := z) (by
        rw [hcover]
        exact (mem_singularChainsIn_iff z).2 fun _ _ _ => Set.mem_univ _)
      (Submodule.mem_sup_left hz.1)
  have hzN : IsOrientedFundamentalChain O (K ∪ L) cN :=
    hz.of_homologousRel hO ⟨-e₁, -cW, Submodule.neg_mem _ hcW, by rw [map_neg, he₁]; abel⟩
  -- second step: split off the part carried by `U ∖ L`
  have hUL : IsOpen (U \ L) := hU.sdiff hLc
  have hVK : IsOpen (V \ K) := hV.sdiff hKc
  have hAB : U \ L ∪ V = U ∪ V := by
    ext x
    constructor
    · rintro (h | h)
      · exact Or.inl h.1
      · exact Or.inr h
    · rintro (h | h)
      · by_cases hx : x ∈ L
        · exact Or.inr (hLV hx)
        · exact Or.inl ⟨h, hx⟩
      · exact Or.inr h
  have hdcN : singularChainBoundary M n cN ∈
      singularChainsIn M (U \ L ∩ (K ∪ L)ᶜ ∪ V ∩ (K ∪ L)ᶜ) (n - 1) := by
    rw [← Set.union_inter_distrib_right, hAB]
    exact mem_singularChainsIn_inter (singularChainBoundary_mem_singularChainsIn hcN) hzN.1
  obtain ⟨e₂, e', he', α₁, hα₁, β, hβ, he₂⟩ :=
    exists_boundary_eq_sub_sub_sub hUL hV (hUL.inter hWo) (hV.inter hWo) Set.inter_subset_left
      Set.inter_subset_left (c := cN) (by rw [hAB]; exact hcN) hdcN
  have he'W : e' ∈ singularChainsIn M (K ∪ L)ᶜ n :=
    singularChainsIn_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right) _ he'
  -- third step: split the rest, carried by `V`, along `U ∩ V` and `V ∖ K`
  have hV' : U ∩ V ∪ V \ K = V := by
    ext x
    constructor
    · rintro (h | h)
      · exact h.2
      · exact h.1
    · intro h
      by_cases hx : x ∈ K
      · exact Or.inl ⟨hKU hx, h⟩
      · exact Or.inr ⟨h, hx⟩
  have hdβ : singularChainBoundary M n β ∈
      singularChainsIn M (U ∩ V) (n - 1) ⊔ singularChainsIn M (V \ K) (n - 1) := by
    have h0 := singularChainBoundary_succ_singularChainBoundary n e₂
    rw [he₂, map_sub, map_sub, map_sub, sub_eq_zero] at h0
    have h1 : singularChainBoundary M n β =
        -singularChainBoundary M n α₁ +
          (singularChainBoundary M n cN - singularChainBoundary M n e') := by
      rw [← h0]
      abel
    have h2 := mem_sup_inter_of_eq_add (singularChainBoundary_mem_singularChainsIn hβ)
      (Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn hα₁))
      (Submodule.sub_mem _ hzN.1 (singularChainBoundary_mem_singularChainsIn he'W)) h1
    refine sup_le_sup (singularChainsIn_mono ?_ _) (singularChainsIn_mono ?_ _) h2
    · rintro x ⟨hxV, hxU, -⟩
      exact ⟨hxU, hxV⟩
    · rintro x ⟨hxV, hx⟩
      exact ⟨hxV, fun hxK => hx (Or.inl hxK)⟩
  obtain ⟨e₃, -, α₂, hα₂, α₃, hα₃, he₃⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union (hU.inter hV) hVK
      (c := β) (by rw [hV']; exact hβ) hdβ
  -- the sum of the three parts is a fundamental chain of the union
  have hα : IsOrientedFundamentalChain O (K ∪ L) (α₁ + α₂ + α₃) :=
    hzN.of_homologousRel hO ⟨-(e₂ + e₃), -e', Submodule.neg_mem _ he'W, by
      rw [map_neg, map_add, he₂, he₃]
      abel⟩
  have hα₁K : α₁ ∈ singularChainsIn M Lᶜ n :=
    singularChainsIn_mono (fun x hx => hx.2) _ hα₁
  have hα₃K : α₃ ∈ singularChainsIn M Kᶜ n :=
    singularChainsIn_mono (fun x hx => hx.2) _ hα₃
  refine ⟨α₁, hα₁, α₂, hα₂, α₃, hα₃, hα, ?_, ?_, ?_⟩
  · have h := (hα.mono Set.subset_union_left).add_of_mem hO (Submodule.neg_mem _ hα₃K)
    rwa [add_neg_cancel_right] at h
  · have h := (hα.mono Set.subset_union_right).add_of_mem hO (Submodule.neg_mem _ hα₁K)
    have e : α₁ + α₂ + α₃ + -α₁ = α₂ + α₃ := by abel
    rwa [e] at h
  · have h := (hα.mono (Set.inter_subset_left.trans Set.subset_union_left)).add_of_mem hO
      (Submodule.add_mem _
        (Submodule.neg_mem _ (singularChainsIn_mono
          (Set.compl_subset_compl.2 Set.inter_subset_right) _ hα₁K))
        (Submodule.neg_mem _ (singularChainsIn_mono
          (Set.compl_subset_compl.2 Set.inter_subset_left) _ hα₃K)))
    have e : α₁ + α₂ + α₃ + (-α₁ + -α₃) = α₂ := by abel
    rwa [e] at h

/-- **Small fundamental chains for a finite family of open sets.**  A compact subset `K` of a
Hausdorff oriented manifold which is covered by finitely many open sets `W i` has a
fundamental chain which is a sum of chains carried by the sets `W i`. -/
theorem exists_isOrientedFundamentalChain_sum [T2Space M] (hO : IsOrientation O) {K : Set M}
    (hK : IsCompact K) {ι : Type*} (s : Finset ι) {W : ι → Set M}
    (hW : ∀ i ∈ s, IsOpen (W i)) (hKW : K ⊆ ⋃ i ∈ s, W i) :
    ∃ z : ι → singularChain M n, (∀ i, z i ∈ singularChainsIn M (W i) n) ∧
      IsOrientedFundamentalChain O K (∑ i ∈ s, z i) := by
  obtain ⟨z₀, hz₀⟩ := exists_isOrientedFundamentalChain hO hK
  obtain ⟨e, u, hu, z, hz, he⟩ := exists_boundary_eq_sub_sub_sum s hK.isClosed.isOpen_compl hW
    (by rwa [compl_compl]) hz₀.1
  exact ⟨z, hz, hz₀.of_homologousRel hO
    ⟨-e, -u, Submodule.neg_mem _ hu, by rw [map_neg, he]; abel⟩⟩

/-- **Fundamental chains inside an open set.**  A compact subset `K` of an open set `W` of a
Hausdorff oriented manifold has a fundamental chain carried by `W`. -/
theorem exists_isOrientedFundamentalChain_mem [T2Space M] (hO : IsOrientation O) {K W : Set M}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ z ∈ singularChainsIn M W n, IsOrientedFundamentalChain O K z := by
  obtain ⟨z, hz, h⟩ := exists_isOrientedFundamentalChain_sum hO hK ({()} : Finset Unit)
    (W := fun _ => W) (fun _ _ => hW)
    (fun x hx => Set.mem_biUnion (Finset.mem_singleton_self ()) (hKW hx))
  rw [Finset.sum_singleton] at h
  exact ⟨z (), hz (), h⟩

/-- **Uniqueness of fundamental chains inside an open set.**  Two fundamental chains of a compact
set `K` which are carried by an open set `W ⊇ K` differ by the boundary of a chain carried by `W`
and a chain carried by `W ∖ K`. -/
theorem IsOrientedFundamentalChain.exists_boundary_eq_of_mem [T2Space M] (hO : IsOrientation O)
    {K W : Set M} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) {z z' : singularChain M n}
    (hz : IsOrientedFundamentalChain O K z) (hz' : IsOrientedFundamentalChain O K z')
    (hzW : z ∈ singularChainsIn M W n) (hz'W : z' ∈ singularChainsIn M W n) :
    ∃ w ∈ singularChainsIn M W (n + 1), ∃ u ∈ singularChainsIn M (W ∩ Kᶜ) n,
      singularChainBoundary M (n + 1) w = z - z' - u := by
  -- the two chains are homologous in `M` relative to the complement of `K`
  obtain ⟨w, u, hu, hw⟩ := hz'.homologousRel hO hK hz
  have hcover : W ∪ Kᶜ = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ K
    · exact Or.inl (hKW hx)
    · exact Or.inr hx
  have hdw : singularChainBoundary M (n + 1) w ∈
      singularChainsIn M W n ⊔ singularChainsIn M Kᶜ n := by
    rw [hw, sub_eq_add_neg]
    exact Submodule.add_mem_sup (Submodule.sub_mem _ hzW hz'W) (Submodule.neg_mem _ hu)
  -- small simplices: the homology splits into a part in `W` and a part off `K`
  obtain ⟨e, -, wW, hwW, wK, hwK, he⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hW hK.isClosed.isOpen_compl
      (c := w) (by
        rw [hcover]
        exact (mem_singularChainsIn_iff w).2 fun _ _ _ => Set.mem_univ _) hdw
  obtain ⟨dW, hdW⟩ : ∃ dW : singularChain M n, dW = singularChainBoundary M (n + 1) wW :=
    ⟨_, rfl⟩
  obtain ⟨dK, hdK⟩ : ∃ dK : singularChain M n, dK = singularChainBoundary M (n + 1) wK :=
    ⟨_, rfl⟩
  have hdWm : dW ∈ singularChainsIn M W n := by
    rw [hdW]
    exact singularChainBoundary_mem_singularChainsIn (n := n + 1) hwW
  have hdKm : dK ∈ singularChainsIn M Kᶜ n := by
    rw [hdK]
    exact singularChainBoundary_mem_singularChainsIn (n := n + 1) hwK
  have h0 : z - z' - u - dW - dK = 0 := by
    have h := singularChainBoundary_succ_singularChainBoundary (n + 1) e
    rw [he, map_sub, map_sub, hw] at h
    rw [hdW, hdK]
    exact h
  have hu' : u + dK = z - z' - dW :=
    calc u + dK = z - z' - dW - (z - z' - u - dW - dK) := by abel
      _ = z - z' - dW := by rw [h0, sub_zero]
  refine ⟨wW, hwW, u + dK, mem_singularChainsIn_inter ?_ ?_, hdW.symm.trans ?_⟩
  · rw [hu']
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hzW hz'W) hdWm
  · exact Submodule.add_mem _ hu hdKm
  · rw [hu']
    abel

end AlgebraicTopology
