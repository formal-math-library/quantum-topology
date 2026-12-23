/-
Classes of a closed manifold pulled back along a proper map of open subsets.
-/
import Canon.Lemmas.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.Duality.Oriented.MiddlePairing
import Canon.Lemmas.Duality.Oriented.ProperDegree
import Canon.Lemmas.Duality.Oriented.SelfPairing

/-!
# Pulling back classes of a closed manifold

Let `M` and `N` be open in the closed oriented manifolds `X` and `P` of dimension `2 k`, `k` even,
`N` connected, and `f : M → N` of degree `m` with compact preimages of compact sets.  A class of
`P` with compact support in `N` pulls back to one of `X` with compact support in `M`, and the
square is multiplied by `m`.

## Main results

* `AlgebraicTopology.Oriented.exists_mem_classesIn_selfPairing_eq`.
-/

open Set Topology

noncomputable section

namespace AlgebraicTopology

namespace Oriented

variable {M N X P : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [PreconnectedSpace N] [TopologicalSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace P]
  [T2Space P] [CompactSpace P] {n k : ℕ}
  {OM : singularChain M n → M → Prop} {ON : singularChain N n → N → Prop}
  {OX : singularChain X n → X → Prop} {OP : singularChain P n → P → Prop}
  {ι : C(M, X)} {κ : C(N, P)} {f : C(M, N)} {m : ℤ}

/-- **The pulled back class** and its square. -/
theorem exists_mem_classesIn_selfPairing_eq (hk : k + k = n) (he : Even k)
    (hM : IsOrientation OM) (hN : IsOrientation ON) (hX : IsOrientation OX) (hP : IsOrientation OP)
    (hι : IsOpenEmbedding ι) (hιO : MapsOrientation ι OM OX)
    (hκ : IsOpenEmbedding κ) (hκO : MapsOrientation κ ON OP)
    (hf : ∀ K, IsCompact K → IsCompact (f ⁻¹' K)) {y₀ : N} {z₀ : singularChain M n}
    {z₀' : singularChain N n} (hz₀ : IsOrientedFundamentalChain OM (f ⁻¹' {y₀}) z₀)
    (hz₀' : ON z₀' y₀) (h₀ : HomologousRel {y₀}ᶜ (singularChainPush n f z₀) (m • z₀'))
    {h : singularCohomologyB ℚ P ℚ k} (hh : h ∈ classesIn (range κ) k) :
    ∃ x ∈ classesIn (range ι) k,
      selfPairing hX hk x x = (m : ℚ) * selfPairing hP hk h h := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hh
  set ψ := singularCochainMap ℚ ℚ k κ φ
  have hψ : ψ ∈ compactSupportCocycles (univ : Set N) k :=
    singularCochainMap_mem_compactSupportCocycles_of_subset hκ hφ
  have hB : singularCochainMap ℚ ℚ k f ψ ∈ compactSupportCocycles (univ : Set M) k := by
    obtain ⟨K, hK, -, hψK⟩ := hψ.1
    refine ⟨⟨f ⁻¹' K, hf K hK, subset_univ _, IsVanishingOn.singularCochainMap ℚ f hψK⟩, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
      (mem_compactSupportCocycles.1 hψ).2, map_zero]
  obtain ⟨φ', hφ', hsub⟩ := exists_mem_compactSupportCocycles_range_sub_mem hι hB
  refine ⟨_, mk_mem_classesIn hφ', ?_⟩
  set A := singularCochainMap ℚ ℚ k ι φ'
  set B := singularCochainMap ℚ ℚ k f ψ
  have hA : A ∈ compactSupportCocycles (univ : Set M) k :=
    singularCochainMap_mem_compactSupportCocycles_of_subset hι hφ'
  have hcl : ∀ {c}, c ∈ compactSupportCocycles (univ : Set M) k → c ∈ cocyclesOn (univ : Set M) k :=
    fun {c} hc => by rw [cocyclesOn_univ]; exact hc.2
  have hsub' : A - B ∈ coboundariesOn (univ : Set M) k := by rw [coboundariesOn_univ]; exact hsub
  have h1 : cupPairing OM univ A A = cupPairing OM univ B A := by
    have := cupPairing_eq_zero_of_mem_coboundariesOn hM isOpen_univ hk hsub' hA
    rwa [cupPairing_sub_left hM isOpen_univ hk (hcl hA) (hcl hB) hA, sub_eq_zero] at this
  have h2 : cupPairing OM univ A B = cupPairing OM univ B B := by
    have := cupPairing_eq_zero_of_mem_coboundariesOn hM isOpen_univ hk hsub' hB
    rwa [cupPairing_sub_left hM isOpen_univ hk (hcl hA) (hcl hB) hB, sub_eq_zero] at this
  rw [selfPairing_mk, selfPairing_mk,
    ← cupPairing_singularCochainMap_of_isOpenEmbedding hι hM hX hιO hk hφ'.2 hφ', h1,
    cupPairing_comm hM hk he hB hA, h2,
    cupPairing_singularCochainMap_of_degree hM hN hf hz₀ hz₀' h₀ hk hψ.2 hψ,
    cupPairing_singularCochainMap_of_isOpenEmbedding hκ hN hP hκO hk hφ.2 hφ]

end Oriented

end AlgebraicTopology

end
