/-
Rational generators of the two-cycles of a union with a contractible open set.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.AlgebraicTopology.RankOneCupForm
import Canon.Lemmas.Duality.ConvexChart

/-!
# Rational generators of two-cycles

A finite family `g` of `2`-chains rationally spans the `2`-cycles of a space when a nonzero
multiple of every cycle is a combination of the family up to a boundary.

* `AlgebraicTopology.exists_spanning_union`: if a space is the union of a contractible open set
  and an open set whose `2`-cycles are rationally spanned by `l` cycles, and the `1`-cycles of
  the intersection are rationally multiples of one cycle, then `l + 1` cycles rationally span
  the `2`-cycles of the union.
* `AlgebraicTopology.finrank_relativeCohomology_le_of_spanning`: if the `2`-cycles of a space
  that retracts onto a compact set `W` are rationally spanned by `l` cycles, and the `1`-cycles
  of a subset `S` of `W` rationally bound in `S`, then the real cohomology of degree two of
  `(W, S)` has dimension at most `l`.
-/

open CategoryTheory Simplicial Opposite Module

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- A family of chains rationally spans the cycles of degree two of a space. -/
def IsRationallySpanning (G : Set (singularChain X 2)) : Prop :=
  ∀ c : singularChain X 2, singularChainBoundary X 2 c = 0 →
    ∃ n : ℤ, n ≠ 0 ∧ n • c ∈ Submodule.span ℤ G ⊔ LinearMap.range (singularChainBoundary X 3)

/-- A cycle in a contractible subset is a boundary. -/
theorem mem_range_boundary_of_contractibleSpace {U : Set X} [ContractibleSpace U]
    {c : singularChain X 2} (hc : c ∈ singularChainsIn X U 2)
    (hc0 : singularChainBoundary X 2 c = 0) :
    c ∈ LinearMap.range (singularChainBoundary X 3) := by
  obtain ⟨w, -, hw⟩ := exists_boundary_eq_of_contractibleSpace hc hc0
  exact ⟨w, hw⟩

/-- The image of a rationally spanned cycle under a map is spanned by the images. -/
theorem IsRationallySpanning.exists_push {Y : Type} [TopologicalSpace Y]
    {G : Set (singularChain Y 2)} (hG : IsRationallySpanning G) (f : C(Y, X))
    {c : singularChain Y 2} (hc : singularChainBoundary Y 2 c = 0) :
    ∃ n : ℤ, n ≠ 0 ∧ n • singularChainPush 2 f c ∈
      Submodule.span ℤ (singularChainPush 2 f '' G) ⊔
        LinearMap.range (singularChainBoundary X 3) := by
  obtain ⟨n, hn, h⟩ := hG c hc
  refine ⟨n, hn, ?_⟩
  obtain ⟨a, ha, b, ⟨w, rfl⟩, h⟩ := Submodule.mem_sup.1 h
  rw [← map_zsmul, ← h, map_add]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [← Submodule.map_span]
    exact Submodule.mem_map_of_mem ha
  · exact ⟨singularChainPush 3 f w, singularChainBoundary_singularChainPush 3 f w⟩

/-- **Rational generators of the two-cycles of a union.** -/
theorem exists_spanning_union {Y : Type} [TopologicalSpace Y] (f : C(Y, X))
    (hf : Topology.IsOpenEmbedding f) {U : Set X} (hU : IsOpen U) [ContractibleSpace U]
    (hUf : U ∪ Set.range f = Set.univ) {γ : singularChain X 1}
    (hγ : γ ∈ singularChainsIn X (U ∩ Set.range f) 1) (hγ0 : singularChainBoundary X 1 γ = 0)
    (hov : ∀ e ∈ singularChainsIn X (U ∩ Set.range f) 1, singularChainBoundary X 1 e = 0 →
      ∃ (m k : ℤ), m ≠ 0 ∧ ∃ w ∈ singularChainsIn X (U ∩ Set.range f) 2,
        singularChainBoundary X 2 w = m • e - k • γ)
    {l : ℕ} (g : Fin l → singularChain Y 2) (hg : ∀ k, singularChainBoundary Y 2 (g k) = 0)
    (hG : IsRationallySpanning (Set.range g)) :
    ∃ g' : Fin (l + 1) → singularChain X 2, (∀ k, singularChainBoundary X 2 (g' k) = 0) ∧
      IsRationallySpanning (Set.range g') := by
  obtain ⟨DU, hDU, hDU'⟩ := exists_boundary_eq_of_contractibleSpace (k := 0)
    (singularChainsIn_mono Set.inter_subset_left 1 hγ) hγ0
  -- the choice of the chain capping a multiple of the loop outside `U`
  obtain ⟨n₀, DV, new, hn₀, hDV, hnew0, hnew⟩ : ∃ (n₀ : ℤ) (DV new : singularChain X 2),
      n₀ ≠ 0 ∧ DV ∈ singularChainsIn X (Set.range f) 2 ∧ singularChainBoundary X 2 new = 0 ∧
        ∀ (k : ℤ) (D : singularChain X 2), D ∈ singularChainsIn X (Set.range f) 2 →
          singularChainBoundary X 2 D = k • γ → k • singularChainBoundary X 2 DV = (k * n₀) • γ ∧
            k • (n₀ • DU - DV) = k • new := by
    by_cases h : ∃ (n : ℤ) (D : singularChain X 2), n ≠ 0 ∧
        D ∈ singularChainsIn X (Set.range f) 2 ∧ singularChainBoundary X 2 D = n • γ
    · obtain ⟨n, D, hn, hD, hD'⟩ := h
      refine ⟨n, D, n • DU - D, hn, hD, ?_, fun k _ _ _ => ⟨by rw [hD', mul_smul], rfl⟩⟩
      rw [map_sub, map_zsmul, hDU', hD', sub_self]
    · refine ⟨1, 0, 0, one_ne_zero, Submodule.zero_mem _, map_zero _, fun k D hD hD' => ?_⟩
      have hk : k = 0 := by
        by_contra hk
        exact h ⟨k, D, hk, hD, hD'⟩
      subst hk
      simp only [zero_mul, zero_smul, and_self]
  let g' : Fin (l + 1) → singularChain X 2 :=
    Fin.cons new fun k => singularChainPush 2 f (g k)
  refine ⟨g', fun k => ?_, fun c hc => ?_⟩
  · refine Fin.cases ?_ (fun k => ?_) k
    · simpa [g'] using hnew0
    · simp only [g', Fin.cons_succ]
      rw [singularChainBoundary_singularChainPush, hg, map_zero]
  set M := Submodule.span ℤ (Set.range g') ⊔ LinearMap.range (singularChainBoundary X 3) with hM
  obtain ⟨e, -, cU, hcU, cV, hcV, he⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hU hf.isOpen_range
      (c := c) (n := 2) ((mem_singularChainsIn_iff c).2 fun _ _ _ => hUf ▸ Set.mem_univ _)
      (by rw [hc]; exact Submodule.zero_mem _)
  have hd : singularChainBoundary X 2 cU = -singularChainBoundary X 2 cV := by
    have h0 := congrArg (singularChainBoundary X 2) he
    rw [map_sub, map_sub, hc, zero_sub] at h0
    have h1 : singularChainBoundary X 2 (singularChainBoundary X 3 e) = 0 :=
      singularChainBoundary_singularChainBoundary 1 e
    rw [h1] at h0
    exact neg_eq_iff_eq_neg.1 (sub_eq_zero.1 h0.symm)
  have hbU : singularChainBoundary X 2 cU ∈ singularChainsIn X U 1 :=
    singularChainBoundary_mem_singularChainsIn (n := 2) hcU
  have hbV : singularChainBoundary X 2 cU ∈ singularChainsIn X (Set.range f) 1 := by
    rw [hd]
    exact Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn (n := 2) hcV)
  have he' : singularChainBoundary X 2 cU ∈ singularChainsIn X (U ∩ Set.range f) 1 :=
    mem_singularChainsIn_inter (n := 1) hbU hbV
  obtain ⟨m, k, hm, w, hw, hw'⟩ :=
    hov _ he' (singularChainBoundary_singularChainBoundary 0 cU)
  have hwU := singularChainsIn_mono Set.inter_subset_left 2 hw
  have hwV := singularChainsIn_mono Set.inter_subset_right 2 hw
  -- a cycle of `U` bounds, a cycle of the range is spanned
  have hVgen : ∀ d ∈ singularChainsIn X (Set.range f) 2, singularChainBoundary X 2 d = 0 →
      ∃ n : ℤ, n ≠ 0 ∧ n • d ∈ M := by
    intro d hd hd0
    obtain ⟨d', rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hf.isEmbedding hd
    have hd' : singularChainBoundary Y 2 d' = 0 := by
      apply singularChainPush_injective 1 hf.injective
      rw [map_zero]
      exact (singularChainBoundary_singularChainPush 2 f d').symm.trans hd0
    obtain ⟨n, hn, h⟩ := hG.exists_push f hd'
    refine ⟨n, hn, (?_ : _ ≤ M) h⟩
    refine sup_le_sup_right (Submodule.span_mono ?_) _
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.succ, by simp [g']⟩
  have hbd : singularChainBoundary X 3 e ∈ M := Submodule.mem_sup_right ⟨e, rfl⟩
  have hc' : c = cU + cV + singularChainBoundary X 3 e := by rw [he]; abel
  obtain ⟨hDV', hk'⟩ := hnew (-k) (m • cV + w)
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hcV) hwV)
    (by simp only [map_add, map_zsmul, hw', hd]; module)
  have hk : (-k) • (n₀ • DU - DV) ∈ M := by
    rw [hk']
    exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨0, by simp [g']⟩))
  have hA : n₀ • (m • cU - w) - (n₀ * k) • DU ∈ M := by
    refine Submodule.mem_sup_right (mem_range_boundary_of_contractibleSpace (U := U) ?_ ?_)
    · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ hcU) hwU)) (Submodule.smul_mem _ _ hDU)
    · simp only [map_sub, map_zsmul, hw', hDU']
      module
  obtain ⟨n, hn, hB⟩ := hVgen (n₀ • (m • cV + w) + k • DV)
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ hcV) hwV)) (Submodule.smul_mem _ _ hDV))
    (by
      simp only [map_add, map_zsmul, hw', hd, neg_smul] at hDV' ⊢
      linear_combination (norm := module) -hDV')
  refine ⟨n * (n₀ * m), mul_ne_zero hn (mul_ne_zero hn₀ hm), ?_⟩
  have key : (n * (n₀ * m)) • c = n • (n₀ • (m • cU - w) - (n₀ * k) • DU) +
      n • (n₀ • (m • cV + w) + k • DV) - n • ((-k) • (n₀ • DU - DV)) +
      (n * (n₀ * m)) • singularChainBoundary X 3 e := by
    rw [hc']
    module
  rw [key]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hA) hB) (Submodule.smul_mem _ _ hk)) (Submodule.smul_mem _ _ hbd)

/-- **Retracts and relative cohomology.**  Let `j` embed `W` into `P` with a retraction `r`, let
`l` cycles rationally span the `2`-cycles of `P`, and let the `1`-cycles of `N`, embedded in `W`
by `jN`, rationally bound.  Then `H²(W, jN N; ℝ)` has dimension at most `l`. -/
theorem finrank_relativeCohomology_le_of_spanning {W P N : Type} [TopologicalSpace W]
    [TopologicalSpace P] [TopologicalSpace N] (jN : C(N, W)) (hemb : Topology.IsEmbedding jN)
    (hN : ∀ c : singularChain N 1, singularChainBoundary N 1 c = 0 →
      ∃ (n : ℤ) (d : singularChain N 2), n ≠ 0 ∧ singularChainBoundary N 2 d = n • c)
    (j : C(W, P)) (r : C(P, W)) (hrj : r.comp j = ContinuousMap.id W)
    {l : ℕ} (g : Fin l → singularChain P 2) (hg : ∀ k, singularChainBoundary P 2 (g k) = 0)
    (hG : IsRationallySpanning (Set.range g)) :
    FiniteDimensional ℝ (relativeCohomology ℝ W ℝ (Set.range jN) 2) ∧
      finrank ℝ (relativeCohomology ℝ W ℝ (Set.range jN) 2) ≤ l := by
  have hgr : ∀ k, singularChainBoundary W 2 (singularChainPush 2 r (g k)) ∈
      singularChainsIn W (Set.range jN) (2 - 1) := fun k => by
    rw [singularChainBoundary_singularChainPush, hg, map_zero]
    exact Submodule.zero_mem _
  let E : relativeCohomology ℝ W ℝ (Set.range jN) 2 →ₗ[ℝ] Fin l → ℝ :=
    LinearMap.pi fun k => relativeCohomology.evalChain ℝ ℝ (singularChainPush 2 r (g k)) (hgr k)
  have hinj : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hφS : IsVanishingOn (φ : singularCochain W ℝ 2) (Set.range jN) :=
      mem_relativeCochains_iff_forall.1 (Submodule.mem_inf.1 φ.2).1
    have hφδ : singularCoboundary ℝ W ℝ 2 (φ : singularCochain W ℝ 2) = 0 :=
      mem_singularCocycles_iff.1 (Submodule.mem_inf.1 φ.2).2
    have hker : Submodule.span ℤ (singularChainPush 2 r '' Set.range g) ⊔
        LinearMap.range (singularChainBoundary W 3) ≤
          LinearMap.ker (Finsupp.linearCombination ℤ (φ : singularCochain W ℝ 2)) := by
      refine sup_le (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact congrFun hx k
      · rintro _ ⟨w, rfl⟩
        rw [LinearMap.mem_ker, ← linearCombination_singularCoboundary_eq (R := ℝ), hφδ,
          Finsupp.linearCombination_zero, LinearMap.zero_apply]
    have hvan : ∀ c ∈ relativeCycles W (Set.range jN) 2,
        Finsupp.linearCombination ℤ (φ : singularCochain W ℝ 2) c = 0 := by
      intro c hc
      obtain ⟨c', hc'⟩ := exists_singularChainPush_eq_of_isEmbedding hemb hc
      have hcyc' : singularChainBoundary N 1 c' = 0 := by
        apply singularChainPush_injective 0 hemb.injective
        have h1 := singularChainBoundary_singularChainPush 1 jN c'
        rw [hc'] at h1
        rw [map_zero]
        exact h1.symm.trans (singularChainBoundary_singularChainBoundary 0 c)
      obtain ⟨n₁, d', hn₁, hd'⟩ := hN c' hcyc'
      have he : singularChainBoundary W 2 (n₁ • c - singularChainPush 2 jN d') = 0 := by
        rw [map_sub, map_zsmul, singularChainBoundary_singularChainPush, hd', map_zsmul, hc',
          sub_self]
      have hje : singularChainBoundary P 2
          (singularChainPush 2 j (n₁ • c - singularChainPush 2 jN d')) = 0 := by
        rw [singularChainBoundary_singularChainPush, he, map_zero]
      obtain ⟨n₂, hn₂, h⟩ := hG.exists_push r hje
      have h0 : Finsupp.linearCombination ℤ (φ : singularCochain W ℝ 2)
          (singularChainPush 2 jN d') = 0 :=
        linearCombination_eq_zero_of_mem_relativeCochains (Submodule.mem_inf.1 φ.2).1
          (singularChainPush_mem_singularChainsIn_of_forall 2 jN Set.mem_range_self d')
      have h2 := LinearMap.mem_ker.1 (hker h)
      have hid : singularChainPush 2 r (singularChainPush 2 j
          (n₁ • c - singularChainPush 2 jN d')) = n₁ • c - singularChainPush 2 jN d' := by
        rw [← singularChainPush_comp, hrj]
        exact Finsupp.mapDomain_id
      rw [hid, map_zsmul, map_sub, map_zsmul, h0, sub_zero, smul_smul] at h2
      exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero hn₂ hn₁)
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨χ, hχ, hδ⟩ :=
      exists_isVanishingOn_coboundary_eq (R := ℝ) (Module.Baer.of_divisible ℝ) hvan
    exact ⟨χ, mem_relativeCochains_iff_forall.2 hχ, hδ⟩
  refine ⟨FiniteDimensional.of_injective E hinj, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_fin_fun] at h

end AlgebraicTopology
