/-
Relative two-cycles of a space that retracts by deformation onto a space with cyclic second
homology, relative to a subspace whose one-cycles bound after multiplication.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique

/-!
# Relative two-cycles of a deformation retract

Let `N` be embedded in `W` by `jN`, and let `W` retract by deformation onto the image of a
space `S₀`: continuous maps `r : W → S₀` and `s : S₀ → W` with `s ∘ r` homotopic to the
identity.  Suppose that a nonzero multiple of every singular `1`-cycle of `N` bounds, and that
a nonzero multiple of every singular `2`-cycle of `S₀` is, up to a boundary, a multiple of one
chain `μ`.  Then a nonzero multiple of every singular `2`-chain of `W` with boundary carried by
the image of `N` is homologous, relative to that image, to a multiple of the image of `μ`.

The proof caps the boundary of the chain off inside `N`, pushes the resulting cycle into `S₀`
along the homotopy, and compares it with `μ` there.

## Main result

* `AlgebraicTopology.exists_zsmul_homologousRel_of_retract`
-/

namespace AlgebraicTopology

/-- **Relative two-cycles of a deformation retract are multiples of one cycle.**  Let `N` be
embedded in `W` by `jN`, with a nonzero multiple of every `1`-cycle of `N` a boundary; let
`r : W → S₀` and `s : S₀ → W` be continuous with `s ∘ r` homotopic to the identity of `W`; and
let a nonzero multiple of every `2`-cycle of `S₀` differ by a boundary from a multiple of the
chain `μ`.  Then for every `2`-chain `c` of `W` whose boundary is carried by the range of `jN`
there are integers `n ≠ 0` and `k` such that `n • c` is homologous to `k` times the image of `μ`
under `s`, relative to the range of `jN`. -/
theorem exists_zsmul_homologousRel_of_retract {W S₀ N : Type} [TopologicalSpace W]
    [TopologicalSpace S₀] [TopologicalSpace N] (jN : C(N, W)) (hemb : Topology.IsEmbedding jN)
    (hN : ∀ c : singularChain N 1, singularChainBoundary N 1 c = 0 →
      ∃ (n : ℤ) (d : singularChain N 2), n ≠ 0 ∧ singularChainBoundary N 2 d = n • c)
    (r : C(W, S₀)) (s : C(S₀, W)) (H : (s.comp r).Homotopy (ContinuousMap.id W))
    (μ : singularChain S₀ 2)
    (hS₀ : ∀ e : singularChain S₀ 2, singularChainBoundary S₀ 2 e = 0 →
      ∃ (n k : ℤ) (w : singularChain S₀ 3), n ≠ 0 ∧ singularChainBoundary S₀ 3 w = n • e - k • μ)
    (c : singularChain W 2)
    (hc : singularChainBoundary W 2 c ∈ singularChainsIn W (Set.range jN) 1) :
    ∃ n k : ℤ, n ≠ 0 ∧ HomologousRel (Set.range jN) (n • c) (k • singularChainPush 2 s μ) := by
  -- the boundary of `c` comes from a cycle `c'` of `N`
  obtain ⟨c', hc'⟩ := exists_singularChainPush_eq_of_isEmbedding hemb hc
  have hcyc' : singularChainBoundary N 1 c' = 0 := by
    apply singularChainPush_injective 0 hemb.injective
    have h1 := singularChainBoundary_singularChainPush 1 jN c'
    rw [hc'] at h1
    rw [map_zero]
    exact h1.symm.trans (singularChainBoundary_singularChainBoundary 0 c)
  -- a multiple of `c'` bounds `d'` in `N`; cap `n₁ • c` off by `d'`
  obtain ⟨n₁, d', hn₁, hd'⟩ := hN c' hcyc'
  have hecyc : singularChainBoundary W 2 (n₁ • c - singularChainPush 2 jN d') = 0 := by
    rw [map_sub, map_zsmul, singularChainBoundary_singularChainPush, hd', map_zsmul, hc',
      sub_self]
  -- the capped cycle is homologous to its image under `s ∘ r`
  obtain ⟨b, hb⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy H _ hecyc
  have hb' : singularChainBoundary W 3 b =
      singularChainPush 2 (ContinuousMap.id W) (n₁ • c - singularChainPush 2 jN d') -
        singularChainPush 2 (s.comp r) (n₁ • c - singularChainPush 2 jN d') := hb
  have hid : singularChainPush 2 (ContinuousMap.id W) (n₁ • c - singularChainPush 2 jN d') =
      n₁ • c - singularChainPush 2 jN d' := by
    have h : singularSimplexMap 2 (ContinuousMap.id W) = id :=
      funext fun σ => SingularSimplex.ext_toMap fun _ => rfl
    rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
  -- in `S₀` a multiple of the image is a multiple of `μ` up to a boundary
  have hrcyc : singularChainBoundary S₀ 2
      (singularChainPush 2 r (n₁ • c - singularChainPush 2 jN d')) = 0 := by
    rw [singularChainBoundary_singularChainPush, hecyc, map_zero]
  obtain ⟨n₂, k, w, hn₂, hw⟩ := hS₀ _ hrcyc
  refine ⟨n₂ * n₁, k, mul_ne_zero hn₂ hn₁, -(n₂ • b + singularChainPush 3 s w),
    -(n₂ • singularChainPush 2 jN d'), ?_, ?_⟩
  · exact Submodule.neg_mem _ (Submodule.smul_mem _ _
      (singularChainPush_mem_singularChainsIn_of_forall 2 jN (fun x => Set.mem_range_self x) d'))
  · have h1 : singularChainBoundary W 3 (singularChainPush 3 s w) =
        singularChainPush 2 s
          (n₂ • singularChainPush 2 r (n₁ • c - singularChainPush 2 jN d') - k • μ) := by
      rw [singularChainBoundary_singularChainPush, hw]
    rw [map_neg, map_add, map_zsmul, h1, hb', hid, singularChainPush_comp]
    simp only [map_sub, map_zsmul, smul_sub, mul_smul]
    abel

end AlgebraicTopology
