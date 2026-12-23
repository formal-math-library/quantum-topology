/-
Fundamental cycles represent the sum of the fundamental classes of the components.
-/
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse

/-!
# The fundamental class, component by component

Turaev (*Homotopy field theory in dimension 2 and group-algebras*, 1.3) calls a singular cycle of a
closed oriented manifold `M` fundamental when its class in `H_d(M; ℤ)` is `[M] = ∑ [K]`, a sum over
the components `K` of `M`, and he treats the chains of a cobordism `W` and the class
`[W] ∈ H_{d+1}(W, ∂W; ℤ)` in the same way.  The library asks instead that the chain represent the
orientation at every interior point (`Manifold.IsFundamentalCycle`).  The two notions agree.

The fundamental class of a component `K` is the generator of the infinite cyclic group
`H_n(K, K ∩ ∂M; ℤ)` which the orientation singles out at one interior point of `K`
(`Checks.FundamentalClass.RepresentsClassOf`).

## Main results

* `Checks.FundamentalClass.isFundamentalCycle_iff_sum_components`: closed manifolds.
* `Checks.FundamentalClass.isFundamentalCycle_iff_sum_components_bordism`: bordisms.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology Manifold
open scoped Manifold Topology ContDiff

noncomputable section

namespace Checks.FundamentalClass

section Part

variable {X : Type} [TopologicalSpace X] {K S : Set X} {n : ℕ}

open Classical in
/-- The part of a singular chain which lies in `K`: the simplices that leave `K` are dropped. -/
def chainPart (K : Set X) (n : ℕ) : singularChain X n →+ singularChain X n :=
  Finsupp.filterAddHom fun σ => ∀ t, SingularSimplex.toMap σ t ∈ K

open Classical in
/-- The coefficient of a simplex of `K` does not change. -/
theorem chainPart_apply_of_pos (c : singularChain X n)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (h : ∀ t, SingularSimplex.toMap σ t ∈ K) :
    chainPart K n c σ = c σ :=
  Finsupp.filter_apply_pos (fun σ => ∀ t, SingularSimplex.toMap σ t ∈ K) c h

open Classical in
/-- The coefficient of a simplex which leaves `K` becomes zero. -/
theorem chainPart_apply_of_neg (c : singularChain X n)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (h : ¬ ∀ t, SingularSimplex.toMap σ t ∈ K) :
    chainPart K n c σ = 0 :=
  Finsupp.filter_apply_neg (fun σ => ∀ t, SingularSimplex.toMap σ t ∈ K) c h

/-- A simplex of the part in `K` is a simplex of the chain and lies in `K`. -/
theorem mem_support_chainPart {c : singularChain X n}
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (h : σ ∈ (chainPart K n c).support) :
    σ ∈ c.support ∧ ∀ t, SingularSimplex.toMap σ t ∈ K := by
  by_cases hK : ∀ t, SingularSimplex.toMap σ t ∈ K
  · rw [Finsupp.mem_support_iff, chainPart_apply_of_pos c hK] at h
    exact ⟨Finsupp.mem_support_iff.2 h, hK⟩
  · rw [Finsupp.mem_support_iff, chainPart_apply_of_neg c hK] at h
    exact absurd rfl h

/-- The part in `K` is carried by `K`. -/
theorem chainPart_mem (c : singularChain X n) : chainPart K n c ∈ singularChainsIn X K n :=
  (mem_singularChainsIn_iff _).2 fun _ hσ => (mem_support_chainPart hσ).2

/-- The part in `K` of a chain carried by `S` is carried by `S`. -/
theorem chainPart_mem_of_mem {c : singularChain X n} (hc : c ∈ singularChainsIn X S n) :
    chainPart K n c ∈ singularChainsIn X S n :=
  (mem_singularChainsIn_iff _).2 fun σ hσ =>
    (mem_singularChainsIn_iff c).1 hc σ (mem_support_chainPart hσ).1

/-- A chain carried by `K` is its part in `K`. -/
theorem chainPart_of_mem {c : singularChain X n} (hc : c ∈ singularChainsIn X K n) :
    chainPart K n c = c := by
  ext σ
  by_cases hσ : σ ∈ c.support
  · exact chainPart_apply_of_pos c ((mem_singularChainsIn_iff c).1 hc σ hσ)
  · have h0 : σ ∉ (chainPart K n c).support := fun h => hσ (mem_support_chainPart h).1
    rw [Finsupp.notMem_support_iff.1 hσ, Finsupp.notMem_support_iff.1 h0]

/-- A chain carried by the complement of `K` has no part in `K`. -/
theorem chainPart_of_mem_compl {c : singularChain X n} (hc : c ∈ singularChainsIn X Kᶜ n) :
    chainPart K n c = 0 :=
  eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_compl_right (a := K)) (chainPart_mem c)
    (chainPart_mem_of_mem hc)

/-- A chain minus its part in a clopen set lies in the complement. -/
theorem sub_chainPart_mem (hK : IsClopen K) (c : singularChain X n) :
    c - chainPart K n c ∈ singularChainsIn X Kᶜ n := by
  refine (mem_singularChainsIn_iff _).2 fun σ hσ => ?_
  refine (forall_toMap_mem_or_of_isClopen_preimage (A := K) (B := Kᶜ) σ
    (hK.preimage (SingularSimplex.toMap σ).continuous) fun t => em _).resolve_left fun h => ?_
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, chainPart_apply_of_pos c h, sub_self] at hσ
  exact hσ rfl

/-- Taking the part in a clopen set commutes with the boundary. -/
theorem singularChainBoundary_chainPart (hK : IsClopen K) (c : singularChain X n) :
    singularChainBoundary X n (chainPart K n c) =
      chainPart K (n - 1) (singularChainBoundary X n c) := by
  have h := congrArg (singularChainBoundary X n) (add_sub_cancel (chainPart K n c) c)
  rw [map_add] at h
  rw [← h, map_add, chainPart_of_mem (singularChainBoundary_mem_singularChainsIn (chainPart_mem c)),
    chainPart_of_mem_compl (singularChainBoundary_mem_singularChainsIn (sub_chainPart_mem hK c)),
    add_zero]

/-- A chain is the sum of its parts in the components. -/
theorem sum_chainPart [Fintype (ConnectedComponents X)] (c : singularChain X n) :
    ∑ K : ConnectedComponents X, chainPart (ConnectedComponents.mk ⁻¹' {K}) n c = c := by
  ext σ
  obtain ⟨t₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  rw [Finsupp.finsetSum_apply,
    Finset.sum_eq_single (ConnectedComponents.mk (SingularSimplex.toMap σ t₀))]
  · refine chainPart_apply_of_pos c fun t => ?_
    exact PreconnectedSpace.constant (inferInstanceAs (PreconnectedSpace (stdSimplex ℝ _)))
      (f := fun t => ConnectedComponents.mk (SingularSimplex.toMap σ t))
      (ConnectedComponents.continuous_coe.comp (SingularSimplex.toMap σ).continuous)
  · exact fun K _ hK => chainPart_apply_of_neg c fun h => hK (h t₀).symm
  · exact fun h => absurd (Finset.mem_univ _) h

end Part

section Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The chain `a` **represents the fundamental class of the component `K`** of an oriented manifold
of dimension `n`: it is a cycle of `K` relative to the boundary of the manifold, every such cycle is
homologous in `K`, relative to the boundary, to a multiple of it, so that its class generates
`H_n(K, K ∩ ∂M; ℤ)`, and of the two generators it is the one which has the sign of the orientation
at an interior point of `K`. -/
structure RepresentsClassOf (o : Manifold.Orientation I M) (K : Set M) {n : ℕ}
    (a : singularChain M n) : Prop where
  /-- The chain lies in `K`. -/
  mem : a ∈ singularChainsIn M K n
  /-- It is a cycle relative to the boundary. -/
  boundary_mem : singularChainBoundary M n a ∈ singularChainsIn M (I.boundary M) (n - 1)
  /-- Its class generates the homology of `K` relative to the boundary. -/
  generates : ∀ c ∈ singularChainsIn M K n,
    singularChainBoundary M n c ∈ singularChainsIn M (I.boundary M) (n - 1) →
      ∃ (m : ℤ), ∃ w ∈ singularChainsIn M K (n + 1),
        ∃ u ∈ singularChainsIn M (K ∩ I.boundary M) n,
          singularChainBoundary M (n + 1) w = c - m • a - u
  /-- It has the sign of the orientation at one interior point. -/
  sign : ∃ x ∈ K, I.IsInteriorPoint x ∧ IsLocalCycleAt o a x

variable [T2Space M] [FiniteDimensional ℝ E] {o : Manifold.Orientation I M} {d : ℕ}
  {K : Set M}

/-- The chain represents the orientation at every interior point of a clopen set with connected
interior as soon as it does so at one. -/
theorem isLocalCycleAt_of_mem (hE : finrank ℝ E = d + 1) (hK : IsClopen K)
    (hint : IsOpen (I.interior M)) (hconn : IsPreconnected (K ∩ I.interior M))
    {c : singularChain M (d + 1)}
    (hc : singularChainBoundary M (d + 1) c ∈ singularChainsIn M (I.boundary M) d) {x y : M}
    (hx : x ∈ K) (hxi : I.IsInteriorPoint x) (hy : y ∈ K) (hyi : I.IsInteriorPoint y)
    (h : IsLocalCycleAt o c x) : IsLocalCycleAt o c y := by
  refine IsLocalCycleAt.of_isPreconnected hE (hK.2.inter hint) hconn (fun _ h => h.2)
    (singularChainsIn_mono ?_ d hc) ⟨hx, hxi⟩ ⟨hy, hyi⟩ h
  rintro p hp ⟨-, hpi⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint p).1 hpi hp

/-- The part of a fundamental cycle in a clopen set with connected interior represents the
fundamental class of that set. -/
theorem representsClassOf_chainPart (hE : finrank ℝ E = d + 1) (hK : IsClopen K)
    (hint : IsOpen (I.interior M)) (hconn : IsPreconnected (K ∩ I.interior M)) {x₀ : M}
    (hx₀ : x₀ ∈ K) (hx₀i : I.IsInteriorPoint x₀)
    (huniq : ∀ z z' : singularChain M (d + 1), IsFundamentalCycle o z → IsFundamentalCycle o z' →
      ∃ (b : singularChain M (d + 1 + 1)) (u : singularChain M (d + 1)),
        u ∈ singularChainsIn M (I.boundary M) (d + 1) ∧
          singularChainBoundary M (d + 1 + 1) b = z' - z - u)
    {z : singularChain M (d + 1)} (hz : IsFundamentalCycle o z) :
    RepresentsClassOf o K (chainPart K (d + 1) z) := by
  have hzx : IsLocalCycleAt o z x₀ := hz.2.2 x₀ hx₀i
  have hax : IsLocalCycleAt o (chainPart K (d + 1) z) x₀ :=
    hzx.of_homologousRel ⟨0, -(z - chainPart K (d + 1) z), Submodule.neg_mem _
      (singularChainsIn_mono (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx₀)) _
        (sub_chainPart_mem hK z)), by rw [map_zero]; abel⟩
  have hab : singularChainBoundary M (d + 1) (chainPart K (d + 1) z) ∈
      singularChainsIn M (I.boundary M) d := by
    rw [singularChainBoundary_chainPart hK]
    exact chainPart_mem_of_mem hz.2.1
  have haK : chainPart K (d + 1) z ∈ singularChainsIn M K (d + 1) := chainPart_mem z
  obtain ⟨a, ha⟩ : ∃ a, a = chainPart K (d + 1) z := ⟨_, rfl⟩
  rw [← ha] at hax hab haK ⊢
  refine ⟨haK, hab, fun c hc hcb => ?_, x₀, hx₀, hx₀i, hax⟩
  -- the multiple at the point `x₀`
  obtain ⟨m, w, u, hu, hw⟩ := hax.exists_homologousRel_zsmul hE hx₀i
    (c := c) (singularChainsIn_mono (fun p hp hpx => by
      rw [Set.mem_singleton_iff.1 hpx] at hp
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x₀).1 hx₀i hp) d hcb)
  have hca : c - m • a ∈ singularChainsIn M K (d + 1) :=
    Submodule.sub_mem _ hc (Submodule.smul_mem _ m haK)
  have hfb : singularChainBoundary M (d + 1) (z + (c - m • a)) ∈
      singularChainsIn M (I.boundary M) d := by
    rw [map_add, map_sub, map_zsmul]
    exact Submodule.add_mem _ hz.2.1 (Submodule.sub_mem _ hcb (Submodule.smul_mem _ m hab))
  -- adding `c - m a` to `z` gives a fundamental cycle
  have hx₀' : IsLocalCycleAt o (z + (c - m • a)) x₀ :=
    hzx.of_homologousRel ⟨w, u, hu, by rw [hw]; abel⟩
  have hf : IsFundamentalCycle o (z + (c - m • a)) := by
    refine isFundamentalCycle_iff.2 ⟨hE, hfb, fun y hy => ?_⟩
    by_cases hyK : y ∈ K
    · exact isLocalCycleAt_of_mem hE hK hint hconn hfb hx₀ hx₀i hyK hy hx₀'
    · have hKy : K ⊆ {y}ᶜ := fun p hp hpy => hyK (Set.mem_singleton_iff.1 hpy ▸ hp)
      have hzy : IsLocalCycleAt o z y := hz.2.2 y hy
      exact hzy.of_homologousRel ⟨0, c - m • a, singularChainsIn_mono hKy _ hca,
        (map_zero _).trans (by rw [add_sub_cancel_left, sub_self])⟩
  obtain ⟨b, u', hu', hb⟩ := huniq _ _ hz hf
  refine ⟨m, chainPart K (d + 1 + 1) b, chainPart_mem b, chainPart K (d + 1) u',
    mem_singularChainsIn_inter (chainPart_mem u') (chainPart_mem_of_mem hu'), ?_⟩
  have h1 : z + (c - m • a) - z - u' = c - m • a - u' := by rw [add_sub_cancel_left]
  refine (singularChainBoundary_chainPart hK b).trans ?_
  refine (congrArg (chainPart K (d + 1)) (hb.trans h1)).trans ?_
  rw [map_sub, chainPart_of_mem hca]

/-- A chain which is the sum of representatives of the classes of the components, up to a boundary
and a chain in the boundary of the manifold, is a fundamental cycle. -/
theorem isFundamentalCycle_of_sum [Fintype (ConnectedComponents M)] (hE : finrank ℝ E = d + 1)
    (hopen : ∀ K : ConnectedComponents M, IsClopen (ConnectedComponents.mk ⁻¹' {K}))
    (hint : IsOpen (I.interior M))
    (hconn : ∀ K : ConnectedComponents M,
      IsPreconnected (ConnectedComponents.mk ⁻¹' {K} ∩ I.interior M))
    {z : singularChain M (d + 1)} {a : ConnectedComponents M → singularChain M (d + 1)}
    (ha : ∀ K, RepresentsClassOf o (ConnectedComponents.mk ⁻¹' {K}) (a K))
    {w : singularChain M (d + 1 + 1)} {u : singularChain M (d + 1)}
    (hu : u ∈ singularChainsIn M (I.boundary M) (d + 1))
    (hw : singularChainBoundary M (d + 1 + 1) w = z - ∑ K, a K - u) : IsFundamentalCycle o z := by
  classical
  have hzb : singularChainBoundary M (d + 1) z ∈
      singularChainsIn M (I.boundary M) (d + 1 - 1) := by
    have h0 : singularChainBoundary M (d + 1) (z - ∑ K, a K - u) = 0 :=
      (congrArg (singularChainBoundary M (d + 1)) hw).symm.trans
        (singularChainBoundary_singularChainBoundary d w)
    rw [map_sub, map_sub, map_sum, sub_sub, sub_eq_zero] at h0
    rw [h0]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun K _ => (ha K).boundary_mem)
      (singularChainBoundary_mem_singularChainsIn hu)
  refine isFundamentalCycle_iff.2 ⟨hE, hzb, fun x hx => ?_⟩
  obtain ⟨y, hyK, hyi, hy⟩ := (ha (ConnectedComponents.mk x)).sign
  have hax : IsLocalCycleAt o (a (ConnectedComponents.mk x)) x :=
    isLocalCycleAt_of_mem hE (hopen _) hint (hconn _) (ha _).boundary_mem hyK hyi rfl hx hy
  have hbx : I.boundary M ⊆ {x}ᶜ := fun p hp hpx =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
      (Set.mem_singleton_iff.1 hpx ▸ hp)
  have hKx : ∀ K ∈ Finset.univ.erase (ConnectedComponents.mk x),
      ConnectedComponents.mk ⁻¹' {K} ⊆ ({x}ᶜ : Set M) := fun K hK p hp hpx =>
    Finset.ne_of_mem_erase hK (by rw [← Set.mem_singleton_iff.1 hpx]; exact hp.symm)
  refine hax.of_homologousRel ⟨w,
    ∑ K ∈ Finset.univ.erase (ConnectedComponents.mk x), a K + u, Submodule.add_mem _
      (Submodule.sum_mem _ fun K hK => singularChainsIn_mono (hKx K hK) _ (ha K).mem)
      (singularChainsIn_mono hbx _ hu), hw.trans ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (ConnectedComponents.mk x))]
  abel

end Manifold

/-- **Closed manifolds.**  A chain of a closed oriented manifold of positive dimension is a
fundamental cycle exactly when its class is `∑ [K]`, summed over the components `K`: it differs by a
boundary from a sum of cycles, one in each component, which generate `H_{d+1}(K; ℤ)` with the sign
of the orientation.  This is Turaev's definition (1.3, page 5). -/
theorem isFundamentalCycle_iff_sum_components {d : ℕ} (M : BordismB.ClosedOrientedManifold (d + 1))
    (z : singularChain M.carrier (d + 1)) :
    IsFundamentalCycle M.orientation z ↔
      ∃ a : ConnectedComponents M.carrier → singularChain M.carrier (d + 1),
        (∀ K, RepresentsClassOf M.orientation (ConnectedComponents.mk ⁻¹' {K}) (a K)) ∧
          ∃ w : singularChain M.carrier (d + 1 + 1),
            singularChainBoundary M.carrier (d + 1 + 1) w = z - ∑ᶠ K, a K := by
  classical
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin (d + 1))) M.carrier
  have : Finite (ConnectedComponents M.carrier) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents M.carrier)
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := finrank_euclideanSpace_fin
  have hopen : ∀ K : ConnectedComponents M.carrier,
      IsClopen (ConnectedComponents.mk ⁻¹' {K} : Set M.carrier) := fun K =>
    (isClopen_discrete {K}).preimage ConnectedComponents.continuous_coe
  have hi : (𝓡 (d + 1)).interior M.carrier = Set.univ := ModelWithCorners.interior_eq_univ
  have hint : IsOpen ((𝓡 (d + 1)).interior M.carrier) := hi ▸ isOpen_univ
  have hconn : ∀ K : ConnectedComponents M.carrier,
      IsPreconnected (ConnectedComponents.mk ⁻¹' {K} ∩ (𝓡 (d + 1)).interior M.carrier) := by
    intro K
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    rw [hi, Set.inter_univ, connectedComponents_preimage_singleton]
    exact isPreconnected_connectedComponent
  constructor
  · intro hz
    refine ⟨fun K => chainPart (ConnectedComponents.mk ⁻¹' {K}) (d + 1) z, fun K => ?_, 0, ?_⟩
    · obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe K
      refine representsClassOf_chainPart hE (hopen K) hint (hconn K) (x₀ := x) hx
        BoundarylessManifold.isInteriorPoint (fun y y' hy hy' => ?_) hz
      obtain ⟨b, hb⟩ := hy.exists_boundary_eq_sub hy'
      exact ⟨b, 0, Submodule.zero_mem _, hb.trans (sub_zero _).symm⟩
    · rw [finsum_eq_sum_of_fintype, sum_chainPart, sub_self]
      exact map_zero _
  · rintro ⟨a, ha, w, hw⟩
    rw [finsum_eq_sum_of_fintype] at hw
    exact isFundamentalCycle_of_sum hE hopen hint hconn ha (Submodule.zero_mem _)
      (hw.trans (sub_zero _).symm)

/-- The interior of a clopen connected piece of a manifold with boundary is connected. -/
theorem isPreconnected_inter_interior {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {K : Set M} (hK : IsClopen K)
    (hKc : IsPreconnected K) : IsPreconnected (K ∩ (𝓡∂ n).interior M) := by
  intro u v hu hv huv ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  by_contra hne
  have hdis : ∀ z ∈ K ∩ (𝓡∂ n).interior M, z ∈ u → z ∉ v := fun z hz h1 h2 =>
    hne ⟨z, hz, h1, h2⟩
  have hcl : K ⊆ closure (K ∩ (𝓡∂ n).interior M ∩ u) ∪ closure (K ∩ (𝓡∂ n).interior M ∩ v) := by
    rw [← closure_union, ← Set.inter_union_distrib_left, Set.inter_eq_left.2 huv]
    exact (ModelWithCorners.dense_interior (I := 𝓡∂ n)).open_subset_closure_inter hK.2
  obtain ⟨x, hxK, hxu, hxv⟩ := isPreconnected_closed_iff.1 hKc _ _ isClosed_closure
    isClosed_closure hcl ⟨a, ha.1, subset_closure ⟨ha, hau⟩⟩ ⟨b, hb.1, subset_closure ⟨hb, hbv⟩⟩
  obtain ⟨B, hBo, hxB, hBK, hB⟩ :=
    Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := n) x (hK.2.mem_nhds hxK)
  obtain ⟨a', ha'B, ha'i, ha'u⟩ := mem_closure_iff.1 hxu B hBo hxB
  obtain ⟨b', hb'B, hb'i, hb'v⟩ := mem_closure_iff.1 hxv B hBo hxB
  obtain ⟨z, hz, hzu, hzv⟩ := hB u v hu hv (fun p hp => huv ⟨hBK hp.1, hp.2⟩)
    ⟨a', ⟨ha'B, ha'i.2⟩, ha'u⟩ ⟨b', ⟨hb'B, hb'i.2⟩, hb'v⟩
  exact hdis z ⟨hBK hz.1, hz.2⟩ hzu hzv

/-- **Cobordisms.**  A chain of an oriented cobordism `W` is a fundamental cycle exactly when its
class in `H_{m+1}(W, ∂W; ℤ)` is `∑ [K]`, summed over the components `K` of `W`.  This is Turaev's
definition (1.3, page 6). -/
theorem isFundamentalCycle_iff_sum_components_bordism {m : ℕ}
    {S S' : BordismB.ClosedOrientedManifold m} (W : BordismB S S')
    (z : singularChain W.carrier (m + 1)) :
    IsFundamentalCycle W.orientation z ↔
      ∃ a : ConnectedComponents W.carrier → singularChain W.carrier (m + 1),
        (∀ K, RepresentsClassOf W.orientation (ConnectedComponents.mk ⁻¹' {K}) (a K)) ∧
          ∃ w : singularChain W.carrier (m + 1 + 1),
            ∃ u ∈ singularChainsIn W.carrier ((𝓡∂ (m + 1)).boundary W.carrier) (m + 1),
              singularChainBoundary W.carrier (m + 1 + 1) w = z - ∑ᶠ K, a K - u := by
  classical
  have : LocallyConnectedSpace W.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) W.carrier
  have : Finite (ConnectedComponents W.carrier) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents W.carrier)
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := finrank_euclideanSpace_fin
  have hopen : ∀ K : ConnectedComponents W.carrier,
      IsClopen (ConnectedComponents.mk ⁻¹' {K} : Set W.carrier) := fun K =>
    (isClopen_discrete {K}).preimage ConnectedComponents.continuous_coe
  have hint : IsOpen ((𝓡∂ (m + 1)).interior W.carrier) :=
    ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  have hconn : ∀ K : ConnectedComponents W.carrier,
      IsPreconnected (ConnectedComponents.mk ⁻¹' {K} ∩ (𝓡∂ (m + 1)).interior W.carrier) := by
    intro K
    refine isPreconnected_inter_interior (hopen K) ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    rw [connectedComponents_preimage_singleton]
    exact isPreconnected_connectedComponent
  constructor
  · intro hz
    refine ⟨fun K => chainPart (ConnectedComponents.mk ⁻¹' {K}) (m + 1) z, fun K => ?_, 0, 0,
      Submodule.zero_mem _, ?_⟩
    · obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe K
      obtain ⟨x, hxK, hxi⟩ := (ModelWithCorners.dense_interior (I := 𝓡∂ (m + 1))
        (M := W.carrier)).inter_open_nonempty _ (hopen K).2 ⟨y, hy⟩
      refine representsClassOf_chainPart hE (hopen K) hint (hconn K) hxK hxi
        (fun y y' hy hy' => ?_) hz
      exact W.exists_boundary_eq_sub_sub rfl hy hy'
    · rw [finsum_eq_sum_of_fintype, sum_chainPart, sub_self, sub_zero]
      exact map_zero _
  · rintro ⟨a, ha, w, u, hu, hw⟩
    rw [finsum_eq_sum_of_fintype] at hw
    exact isFundamentalCycle_of_sum hE hopen hint hconn ha hu hw

end Checks.FundamentalClass
