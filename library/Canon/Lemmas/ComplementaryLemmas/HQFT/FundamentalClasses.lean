/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.HQFT.CobordismBordism
import Canon.Lemmas.ComplementaryLemmas.HQFT.LocalDegree
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.RealFundamentalClass

/-!
# Fundamental cycles of pointed closed manifolds and of cobordisms exist

The singular chains that represent the fundamental classes of closed oriented manifolds of positive
dimension, and those that represent the relative fundamental classes of cobordisms between them,
satisfy all the laws of `HQFT.FundamentalClasses`.

## Main definitions

* `ComplementaryLemmas.fundamentalClasses d`: the inhabitant in dimension `d + 1`.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology HQFT
open scoped Manifold Topology ContDiff

noncomputable section

namespace ComplementaryLemmas

section Chains

variable {X : Type} [TopologicalSpace X]

/-- The two boundaries of singular chains agree. -/
theorem singularBoundary_apply (n : ℕ) (c : singularChain X (n + 1)) :
    (TopCat.of X).singularBoundary n c = singularChainBoundary X (n + 1) c := by
  refine LinearMap.congr_fun (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_) c
  simp only [TopCat.singularBoundary, singularChainBoundary, LinearMap.comp_apply,
    Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The chains that vanish in the local homology at a point are those homologous to zero relative
to its complement. -/
theorem mem_localNullChains_iff {x : X} {k : ℕ} {c : singularChain X k} :
    c ∈ localNullChains (TopCat.of X) x k ↔ HomologousRel {x}ᶜ c 0 := by
  rw [localNullChains, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, _, ⟨u, rfl⟩, rfl⟩
    refine ⟨-w, -_, Submodule.neg_mem _ ⟨u, rfl⟩, ?_⟩
    rw [map_neg, ← singularBoundary_apply]
    exact (fun a b => by abel : ∀ a b : singularChain X k, -a = 0 - (a + b) - -b) _ _
  · rintro ⟨w, u, ⟨u', rfl⟩, hw⟩
    refine ⟨_, ⟨-w, rfl⟩, _, ⟨-u', rfl⟩, ?_⟩
    rw [map_neg, singularBoundary_apply, hw, map_neg]
    exact (fun a b => by abel : ∀ a b : singularChain X k, -(0 - a - b) + -b = a) _ _

end Chains

section Union

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} {M N L : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [TopologicalSpace L] [ChartedSpace H L] [IsManifold I 1 L] {oM : ManifoldOrientation I M}
  {oN : ManifoldOrientation I N} {oL : ManifoldOrientation I L}

/-- In positive dimension a map which preserves the orientations is differentiable. -/
theorem mdifferentiableAt_of_isPreserving {f : M → L} (hf : oM.IsPreserving oL f) (m : M) :
    MDifferentiableAt I I f m := by
  by_contra h
  have h0 := hf m
  rw [mfderiv_zero_of_not_mdifferentiableAt h] at h0
  have : LinearMap.det (0 : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) = 0 :=
    LinearMap.det_zero' (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  rw [show (ContinuousLinearMap.toLinearMap _ : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin (n + 1))) = 0 from rfl, this, mul_zero] at h0
  exact h0.false

/-- An open embedding which preserves the orientations carries the local classes at interior points
to the local classes. -/
theorem isLocalCycleAt_push {f : C(M, L)} (hf : Function.Injective f) (ho : oM.IsPreserving oL f)
    {a : singularChain M (n + 1)} {m : M} (hm : I.IsInteriorPoint m) (hm' : I.IsInteriorPoint (f m))
    (ha : Manifold.IsLocalCycleAt oM.toOrientation a m) :
    Manifold.IsLocalCycleAt oL.toOrientation (singularChainPush (n + 1) f a) (f m) :=
  ha.push finrank_euclideanSpace_fin f hm hm' (mdifferentiableAt_of_isPreserving ho m)
    ((ManifoldOrientation.preservesAt_toOrientation_iff oM oL m).2 (ho m)) fun _ h => hf h

/-- **Chains representing the orientations of two pieces** add up to a chain which represents the
orientation of their disjoint union, at every interior point. -/
theorem isLocalCycleAt_add_push {i : C(M, L)} {j : C(N, L)}
    (h : IsOrientedDisjointUnion oM oN oL i j) {a : singularChain M (n + 1)}
    {b : singularChain N (n + 1)}
    (ha : ∀ m, I.IsInteriorPoint m → Manifold.IsLocalCycleAt oM.toOrientation a m)
    (hb : ∀ m, I.IsInteriorPoint m → Manifold.IsLocalCycleAt oN.toOrientation b m)
    (hi : ∀ m, I.IsInteriorPoint (i m) → I.IsInteriorPoint m)
    (hj : ∀ m, I.IsInteriorPoint (j m) → I.IsInteriorPoint m) {x : L} (hx : I.IsInteriorPoint x) :
    Manifold.IsLocalCycleAt oL.toOrientation
      (singularChainPush (n + 1) i a + singularChainPush (n + 1) j b) x := by
  obtain ⟨hie, hje, hio, hjo, hc⟩ := h
  rcases hc.codisjoint.top_le (Set.mem_univ x) with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine (isLocalCycleAt_push hie.injective hio (hi m hx) hx (ha m (hi m hx))).of_homologousRel ?_
    have h0 : singularChainPush (n + 1) j b ∈ singularChainsIn L {i m}ᶜ (n + 1) :=
      singularChainPush_mem_singularChainsIn_of_forall _ j (T := {i m}ᶜ)
        (fun y hy => Set.disjoint_left.1 hc.disjoint ⟨m, rfl⟩ ⟨y, hy⟩) b
    simpa using (HomologousRel.refl {i m}ᶜ (singularChainPush (n + 1) i a)).add
      (HomologousRel.of_mem h0).symm
  · refine (isLocalCycleAt_push hje.injective hjo (hj m hx) hx (hb m (hj m hx))).of_homologousRel ?_
    have h0 : singularChainPush (n + 1) i a ∈ singularChainsIn L {j m}ᶜ (n + 1) :=
      singularChainPush_mem_singularChainsIn_of_forall _ i (T := {j m}ᶜ)
        (fun y hy => Set.disjoint_left.1 hc.disjoint ⟨y, hy⟩ ⟨m, rfl⟩) a
    simpa using (HomologousRel.of_mem h0).symm.add
      (HomologousRel.refl {j m}ᶜ (singularChainPush (n + 1) j b))

end Union

variable {d : ℕ}

/-- The chains which represent the fundamental class of a pointed closed manifold. -/
def fundamentalCycles (M : PointedClosedManifold.{0} (d + 1)) : Set (singularChain M.M (d + 1)) :=
  {a | Manifold.IsFundamentalCycle M.orientation.toOrientation a}

/-- The chains which represent the relative fundamental class of a cobordism. -/
def fundamentalChains (W : HQFT.Cobordism.{0} (d + 1)) : Set (singularChain W.W (d + 1 + 1)) :=
  {B | Manifold.IsFundamentalCycle W.orientation.toOrientation B}

/-- The chains carried by the boundary of a cobordism come from its two bases. -/
theorem exists_push_add_push (W : HQFT.Cobordism.{0} (d + 1)) {k : ℕ} {c : singularChain W.W k}
    (hc : c ∈ singularChainsIn W.W ((𝓡∂ (d + 1 + 1)).boundary W.W) k) :
    ∃ (e₀ : singularChain W.base₀.M k) (e₁ : singularChain W.base₁.M k),
      c = singularChainPush k ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩ e₀ +
        singularChainPush k ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩ e₁ := by
  rw [← W.range_union] at hc
  obtain ⟨c₀, hc₀, c₁, hc₁, rfl⟩ := exists_add_of_mem_singularChainsIn_union_of_isClosed
    W.isClosedEmbedding₀.isClosed_range W.isClosedEmbedding₁.isClosed_range W.disjoint_range hc
  obtain ⟨e₀, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding
    (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) W.isClosedEmbedding₀.isEmbedding hc₀
  obtain ⟨e₁, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding
    (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) W.isClosedEmbedding₁.isEmbedding hc₁
  exact ⟨e₀, e₁, rfl⟩

/-- Chains of the bases of a cobordism are carried by its boundary. -/
theorem push_incl_mem (W : HQFT.Cobordism.{0} (d + 1)) {k : ℕ} (e₀ : singularChain W.base₀.M k)
    (e₁ : singularChain W.base₁.M k) :
    singularChainPush k ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩ e₀ ∈
        singularChainsIn W.W ((𝓡∂ (d + 1 + 1)).boundary W.W) k ∧
      singularChainPush k ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩ e₁ ∈
        singularChainsIn W.W ((𝓡∂ (d + 1 + 1)).boundary W.W) k :=
  ⟨singularChainPush_mem_singularChainsIn_of_forall k _
      (fun m => W.range_union.subset (Or.inl ⟨m, rfl⟩)) e₀,
    singularChainPush_mem_singularChainsIn_of_forall k _
      (fun m => W.range_union.subset (Or.inr ⟨m, rfl⟩)) e₁⟩

/-- **Fundamental cycles exist**: the chains which represent the fundamental classes of pointed
closed oriented manifolds of positive dimension and of their cobordisms satisfy the laws of
`HQFT.FundamentalClasses`. -/
def fundamentalClasses (d : ℕ) : FundamentalClasses.{0} (d + 1) where
  cycles := fundamentalCycles
  chains := fundamentalChains
  nonempty M := (closedManifold M).exists_isFundamentalCycle
  isCycle M a ha m h := by
    obtain rfl : d = m := by omega
    rw [cast_eq, singularBoundary_apply]
    exact Manifold.IsFundamentalCycle.boundary_eq_zero ha
  mem_cycles_iff M a ha b := by
    constructor
    · intro hb
      obtain ⟨c, hc⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sub hb ha
      exact ⟨c, (singularBoundary_apply _ c).trans hc⟩
    · rintro ⟨c, hc⟩
      rw [singularBoundary_apply] at hc
      have h := Manifold.IsFundamentalCycle.add_singularChainBoundary ha (-c) (b := b - a)
        (by rw [map_neg, hc, neg_sub])
      rwa [add_sub_cancel] at h
  image_cycles M N φ hφ := by
    have hp : M.orientation.toOrientation.Preserves N.orientation.toOrientation φ :=
      (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 hφ
    refine Set.Subset.antisymm ?_ fun b hb => ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact Manifold.IsFundamentalCycle.push_diffeomorph ha φ hp
    · refine ⟨singularChainPush _ ⟨φ.symm, φ.symm.continuous⟩ b,
        Manifold.IsFundamentalCycle.push_diffeomorph hb φ.symm hp.diffeomorph_symm, ?_⟩
      refine (singularChainPush_comp _ ⟨φ, φ.continuous⟩ ⟨φ.symm, φ.symm.continuous⟩
        b).symm.trans ?_
      rw [show (⟨φ, φ.continuous⟩ : C(M.M, N.M)).comp ⟨φ.symm, φ.symm.continuous⟩ =
        ContinuousMap.id N.M from ContinuousMap.ext φ.apply_symm_apply]
      exact Finsupp.mapDomain_id
  exists_chains W b₀ h₀ b₁ h₁ := by
    obtain ⟨B, hB, hb⟩ := (cobordismBordism W).exists_isFundamentalCycle_boundary_eq h₀ h₁
    refine ⟨B, hB, (singularBoundary_apply _ B).trans (hb.trans ?_)⟩
    rw [cobordismBordism_inEnd, cobordismBordism_outEnd, sub_eq_neg_add]
    rfl
  mem_chains_iff W B hB B' := by
    constructor
    · intro hB'
      obtain ⟨b₀, b₁, h₀, h₁, hb⟩ := (cobordismBordism W).exists_isFundamentalCycle_ends hB'
      obtain ⟨c, e, he, hc⟩ : ∃ (c : singularChain W.W (d + 1 + 1 + 1))
          (e : singularChain W.W (d + 1 + 1)),
          e ∈ singularChainsIn W.W ((𝓡∂ (d + 1 + 1)).boundary W.W) (d + 1 + 1) ∧
            singularChainBoundary W.W (d + 1 + 1 + 1) c = B - B' - e :=
        (cobordismBordism W).exists_boundary_eq_sub_sub rfl hB' hB
      obtain ⟨e₀, e₁, he'⟩ := exists_push_add_push W he
      refine ⟨⟨b₀, h₀, b₁, h₁, (singularBoundary_apply _ B').trans (hb.trans ?_)⟩, c, e₀, e₁, ?_⟩
      · rw [cobordismBordism_inEnd, cobordismBordism_outEnd, sub_eq_neg_add]
        rfl
      · rw [singularBoundary_apply, hc, he']
        exact (sub_add_cancel _ _).symm.trans (add_assoc _ _ _).symm
    · rintro ⟨⟨b₀, h₀, b₁, h₁, hb⟩, c, e₀, e₁, hc⟩
      have hm := push_incl_mem W b₀ b₁
      have hm' := push_incl_mem W e₀ e₁
      refine ⟨finrank_euclideanSpace_fin, ?_, fun x hx => ?_⟩
      · rw [← singularBoundary_apply, hb]
        exact Submodule.add_mem _ (Submodule.neg_mem _ hm.1) hm.2
      · have hsub : (𝓡∂ (d + 1 + 1)).boundary W.W ⊆ ({x}ᶜ : Set W.W) := fun y hy hyx =>
          ((𝓡∂ (d + 1 + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
            (Set.mem_singleton_iff.1 hyx ▸ hy)
        refine Manifold.IsLocalCycleAt.of_homologousRel (hB.2.2 x hx) ⟨-c, -(_ + _),
          Submodule.neg_mem _ (singularChainsIn_mono hsub _ (Submodule.add_mem _ hm'.1 hm'.2)), ?_⟩
        rw [map_neg, ← singularBoundary_apply]
        exact (fun a b x p q h => by
          rw [← neg_sub a b, h]
          abel : ∀ a b x p q : singularChain W.W (d + 1 + 1), a - b = x + p + q →
            -x = b - a - -(p + q)) _ _ _ _ _ hc
  cycles_localDegree M a ha ε ψ hψ := by
    rw [mem_localNullChains_iff]
    have hx := isInteriorPoint_of_isOrientedChart hψ 0
    exact ((isLocalCycleAt_orientedSimplex hψ).homologousRel finrank_euclideanSpace_fin hx
      (ha.2.2 _ hx)).sub_zero
  cycles_local_ne_zero M a ha m k hk h :=
    Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero finrank_euclideanSpace_fin
      BoundarylessManifold.isInteriorPoint (ha.2.2 m BoundarylessManifold.isInteriorPoint) hk
      (mem_localNullChains_iff.1 h)
  cycles_disjointUnion M N L i j h a ha b hb := by
    refine ⟨finrank_euclideanSpace_fin, ?_, fun x hx => isLocalCycleAt_add_push h ha.2.2 hb.2.2
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hx⟩
    have h0 : singularChainBoundary L.M (d + 1)
        (singularChainPush (d + 1) i a + singularChainPush (d + 1) j b) = 0 := by
      rw [map_add, singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush,
        Manifold.IsFundamentalCycle.boundary_eq_zero ha,
        Manifold.IsFundamentalCycle.boundary_eq_zero hb, map_zero, map_zero, add_zero]
    exact h0 ▸ Submodule.zero_mem _
  chains_localDegree W B hB ε ψ hψ := by
    rw [mem_localNullChains_iff]
    have hx := isInteriorPoint_of_isOrientedChart hψ 0
    exact ((isLocalCycleAt_orientedSimplex hψ).homologousRel finrank_euclideanSpace_fin hx
      (hB.2.2 _ hx)).sub_zero
  chains_local_ne_zero W B hB w hw k hk h := by
    have hx : (𝓡∂ (d + 1 + 1)).IsInteriorPoint w :=
      ((𝓡∂ (d + 1 + 1)).isInteriorPoint_iff_not_isBoundaryPoint w).2 hw
    exact Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero finrank_euclideanSpace_fin hx
      (hB.2.2 w hx) hk (mem_localNullChains_iff.1 h)
  chains_disjointUnion W₁ W₂ W i j h hi₀ hi₁ hj₀ hj₁ B₁ hB₁ B₂ hB₂ := by
    have hbd : ∀ (V : HQFT.Cobordism.{0} (d + 1)) (f : C(V.W, W.W)),
        (∀ m, f (V.incl₀ m) ∈ Set.range W.incl₀) → (∀ m, f (V.incl₁ m) ∈ Set.range W.incl₁) →
        ∀ w ∈ (𝓡∂ (d + 1 + 1)).boundary V.W, f w ∈ (𝓡∂ (d + 1 + 1)).boundary W.W := by
      intro V f h₀ h₁ w hw
      rw [← V.range_union] at hw
      rw [← W.range_union]
      rcases hw with ⟨m, rfl⟩ | ⟨m, rfl⟩
      exacts [Or.inl (h₀ m), Or.inr (h₁ m)]
    have hint : ∀ (V : HQFT.Cobordism.{0} (d + 1)) (f : C(V.W, W.W)),
        (∀ m, f (V.incl₀ m) ∈ Set.range W.incl₀) → (∀ m, f (V.incl₁ m) ∈ Set.range W.incl₁) →
        ∀ w, (𝓡∂ (d + 1 + 1)).IsInteriorPoint (f w) → (𝓡∂ (d + 1 + 1)).IsInteriorPoint w := by
      intro V f h₀ h₁ w hw
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hw ⊢
      exact fun h => hw (hbd V f h₀ h₁ w h)
    refine ⟨finrank_euclideanSpace_fin, ?_, fun x hx => isLocalCycleAt_add_push h hB₁.2.2 hB₂.2.2
      (hint W₁ i hi₀ hi₁) (hint W₂ j hj₀ hj₁) hx⟩
    rw [map_add]
    refine Submodule.add_mem _ ?_ ?_
    · exact (singularChainBoundary_singularChainPush _ i B₁) ▸
        singularChainPush_mem_singularChainsIn _ i (hbd W₁ i hi₀ hi₁) hB₁.2.1
    · exact (singularChainBoundary_singularChainPush _ j B₂) ▸
        singularChainPush_mem_singularChainsIn _ j (hbd W₂ j hj₀ hj₁) hB₂.2.1

end ComplementaryLemmas

end
