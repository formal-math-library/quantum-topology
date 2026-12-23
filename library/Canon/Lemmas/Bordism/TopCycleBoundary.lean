/-
A bordism has no homology above its dimension: its cycles of degree above the dimension are
boundaries.
-/
import Canon.Lemmas.Bordism.FundamentalCycleUnique

/-!
# Cycles of a bordism above its dimension

A bordism of dimension `m + 1` is a compact manifold with boundary.  Its cycles of degree
`m + 2` are boundaries: such a cycle is homologous to zero relative to the two collars of the
ends, because the complement of the collars is a compact set of interior points; the part
carried by the collars is a cycle in each of them; and the collars retract onto the ends, which
are closed manifolds of dimension `m` and have no homology above `m`.

## Main results

* `BordismB.exists_boundary_eq_of_halfLine_prod_succ`: the cycles of degree above `m` of the
  product of the half line with a closed `m`-manifold are boundaries.
* `BordismB.exists_boundary_eq_of_mem_range_collar_succ`: so are the cycles of degree above `m`
  carried by the image of an embedding of such a product.
* `BordismB.exists_boundary_eq_of_boundary_eq_zero`: the cycles of degree `m + 2` of a bordism
  of dimension `m + 1` are boundaries.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {S S' : ClosedOrientedManifold m}

/-- **The product of the half line with a closed `m`-manifold has no cycles of degree above `m`
up to boundaries**: the product retracts onto the manifold, which has no homology above its
dimension. -/
theorem exists_boundary_eq_of_halfLine_prod_succ (N : ClosedOrientedManifold m) {j : ℕ}
    (hj : m ≤ j) {c : singularChain (EuclideanHalfSpace 1 × N.carrier) (j + 1)}
    (hc : singularChainBoundary (EuclideanHalfSpace 1 × N.carrier) (j + 1) c = 0) :
    ∃ b : singularChain (EuclideanHalfSpace 1 × N.carrier) (j + 2),
      singularChainBoundary (EuclideanHalfSpace 1 × N.carrier) (j + 2) b = c := by
  set ι : C(N.carrier, EuclideanHalfSpace 1 × N.carrier) :=
    ⟨fun x => (Manifold.halfLineMk 0, x), by fun_prop⟩
  -- the map of chains induced by the identity is the identity
  have hid : singularChainPush (j + 1) (ContinuousMap.id (EuclideanHalfSpace 1 × N.carrier)) c =
      c := by
    have h : singularSimplexMap (j + 1) (ContinuousMap.id (EuclideanHalfSpace 1 × N.carrier)) =
        id := funext fun σ => SingularSimplex.ext_toMap fun _ => rfl
    simp only [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
  -- the prism identity for the collapse: `c` is homologous to its projection to the end
  have hP := singularChainBoundary_prismOperator_succ (halfLineCollapse N.carrier) j c
  rw [hc, map_zero, sub_zero, homotopySlice_halfLineCollapse_one, hid,
    homotopySlice_halfLineCollapse_zero, singularChainPush_comp] at hP
  have hcyc : singularChainBoundary N.carrier (j + 1)
      (singularChainPush (j + 1) ContinuousMap.snd c) = 0 := by
    rw [singularChainBoundary_singularChainPush, hc, map_zero]
  obtain ⟨b₀, hb₀⟩ := Manifold.exists_boundary_eq_of_finrank_lt (I := 𝓡 m) (M := N.carrier)
    (i := j + 1) (by rw [finrank_euclideanSpace_fin]; omega) hcyc
  refine ⟨prismOperator (halfLineCollapse N.carrier) (j + 1) c + singularChainPush (j + 2) ι b₀, ?_⟩
  have hpush := singularChainBoundary_singularChainPush (j + 2) ι b₀
  rw [map_add, hP, hpush]
  change c - singularChainPush (j + 1) ι (singularChainPush (j + 1) ContinuousMap.snd c) +
    singularChainPush (j + 1) ι (singularChainBoundary N.carrier (j + 2) b₀) = c
  rw [hb₀]
  abel

/-- **A cycle of degree above `m` carried by the image of an embedding of the product of the
half line with a closed `m`-manifold is a boundary.** -/
theorem exists_boundary_eq_of_mem_range_collar_succ (N : ClosedOrientedManifold m) {Y : Type}
    [TopologicalSpace Y] (f : C(EuclideanHalfSpace 1 × N.carrier, Y))
    (hf : Topology.IsEmbedding f) {j : ℕ} (hj : m ≤ j) {u : singularChain Y (j + 1)}
    (hu : u ∈ singularChainsIn Y (Set.range f) (j + 1))
    (hcyc : singularChainBoundary Y (j + 1) u = 0) :
    ∃ b : singularChain Y (j + 2), singularChainBoundary Y (j + 2) b = u := by
  obtain ⟨c, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hf hu
  have hc : singularChainBoundary (EuclideanHalfSpace 1 × N.carrier) (j + 1) c = 0 := by
    refine singularChainPush_injective j hf.injective ?_
    have h := singularChainBoundary_singularChainPush (j + 1) f c
    rw [hcyc] at h
    rw [map_zero]
    exact h.symm
  obtain ⟨b, hb⟩ := exists_boundary_eq_of_halfLine_prod_succ N hj hc
  refine ⟨singularChainPush (j + 2) f b, ?_⟩
  have h := singularChainBoundary_singularChainPush (j + 2) f b
  rw [h]
  change singularChainPush (j + 1) f (singularChainBoundary _ (j + 2) b) = _
  rw [hb]

/-- **A bordism has no homology above its dimension**: every singular cycle of degree `m + 2`
of a bordism of dimension `m + 1` is a boundary. -/
theorem exists_boundary_eq_of_boundary_eq_zero (W : BordismB S S')
    {c : singularChain W.carrier (m + 2)}
    (hc : singularChainBoundary W.carrier (m + 2) c = 0) :
    ∃ b : singularChain W.carrier (m + 3), singularChainBoundary W.carrier (m + 3) b = c := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := finrank_euclideanSpace_fin
  -- the two open collars of width one
  set A : Set W.carrier := W.inCollar '' {p | Manifold.halfLineCoord p.1 < 1}
  set B : Set W.carrier := W.outCollar '' {p | Manifold.halfLineCoord p.1 < 1}
  have hAo : IsOpen A := W.isOpenEmbedding_inCollar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hBo : IsOpen B := W.isOpenEmbedding_outCollar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hAB : Disjoint A B :=
    W.disjoint_range.mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)
  -- their complement is a compact set of interior points
  have hK : IsCompact (A ∪ B)ᶜ := (hAo.union hBo).isClosed_compl.isCompact
  have hKi : ∀ x ∈ (A ∪ B)ᶜ, (𝓡∂ (m + 1)).IsInteriorPoint x := by
    intro x hx
    by_contra hxb
    have hxb' : x ∈ (𝓡∂ (m + 1)).boundary W.carrier :=
      (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_left hxb
    rw [W.boundary_eq] at hxb'
    rcases hxb' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hx (Or.inl ⟨p, (show p.1.1 0 = 0 from hp).trans_lt one_pos, rfl⟩)
    · exact hx (Or.inr ⟨p, (show p.1.1 0 = 0 from hp).trans_lt one_pos, rfl⟩)
  -- above the dimension the cycle is zero relative to the collars
  have hb : singularChainBoundary W.carrier (m + 2) c ∈
      singularChainsIn W.carrier ((A ∪ B)ᶜ)ᶜ (m + 2 - 1) := by
    rw [hc]
    exact Submodule.zero_mem _
  obtain ⟨e, u, hu, he⟩ := (Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ (m + 1)) hn hK
    hKi).1 (m + 2) (Nat.lt_succ_self _) c hb
  rw [compl_compl] at hu
  -- the part carried by the collars splits into two cycles
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ :=
    exists_add_of_mem_singularChainsIn_union_of_disjoint hAo hBo hAB hu
  have hsum : singularChainBoundary W.carrier (m + 2) u₁ +
      singularChainBoundary W.carrier (m + 2) u₂ = 0 := by
    have h2 := congrArg (singularChainBoundary W.carrier (m + 2)) he
    rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub, map_zero, hc, sub_zero,
      zero_sub, map_add] at h2
    rw [← neg_eq_zero]
    exact h2.symm
  have h₁ : singularChainBoundary W.carrier (m + 2) u₁ = 0 := by
    refine eq_zero_of_mem_singularChainsIn_of_disjoint hAB
      (singularChainBoundary_mem_singularChainsIn hu₁) ?_
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn hu₂)
  have h₂ : singularChainBoundary W.carrier (m + 2) u₂ = 0 := by
    rw [h₁, zero_add] at hsum
    exact hsum
  -- each of them is a boundary, the collars retracting onto the ends
  obtain ⟨b₁, hb₁⟩ := exists_boundary_eq_of_mem_range_collar_succ S
    ⟨W.inCollar, W.continuous_inCollar⟩ W.isOpenEmbedding_inCollar.isEmbedding (Nat.le_succ m)
    (singularChainsIn_mono (Set.image_subset_range _ _) _ hu₁) h₁
  obtain ⟨b₂, hb₂⟩ := exists_boundary_eq_of_mem_range_collar_succ S'
    ⟨W.outCollar, W.continuous_outCollar⟩ W.isOpenEmbedding_outCollar.isEmbedding (Nat.le_succ m)
    (singularChainsIn_mono (Set.image_subset_range _ _) _ hu₂) h₂
  refine ⟨-e - b₁ - b₂, ?_⟩
  rw [map_sub, map_sub, map_neg, he, hb₁, hb₂]
  change (-(0 - c - (u₁ + u₂)) - u₁ - u₂ : singularChain W.carrier (m + 2)) = c
  abel

end BordismB
