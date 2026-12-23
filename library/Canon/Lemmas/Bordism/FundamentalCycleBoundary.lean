/-
The boundary of a fundamental cycle of a bordism is a fundamental cycle of the incoming end.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Manifold.CollarTwist

/-!
# The boundary of a fundamental cycle of a bordism

The part of the boundary of a fundamental cycle of a bordism which lies on the incoming end is
minus a fundamental cycle of the incoming end.

The proof compares the fundamental cycle `w` of the bordism with the prism `c₀` over a
fundamental cycle `y₀` of the incoming end, in the part of the in-collar below the height `3`.
Both represent the orientation at the points of the slab of heights between `1` and `2`, so
their difference is a boundary plus a chain which misses the slab.  The part of that chain below
the slab lies in the collar, and its projection to the incoming end is a chain whose boundary is
the difference of `y₀` and the incoming part of the boundary of `w`.

## Main results

* `Manifold.IsFundamentalCycle.add_singularChainBoundary`: a fundamental cycle plus a boundary
  is a fundamental cycle, in every degree.
* `BordismB.isFundamentalCycle_of_boundary_eq`: the incoming part of the boundary of a
  fundamental cycle.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A fundamental cycle plus the boundary of a chain is a fundamental cycle, in every degree. -/
theorem IsFundamentalCycle.add_singularChainBoundary {o : Orientation I M} {n : ℕ}
    {z : singularChain M n} (hz : IsFundamentalCycle o z) (a : singularChain M (n + 1))
    {b : singularChain M n} (hb : b = singularChainBoundary M (n + 1) a) :
    IsFundamentalCycle o (z + b) := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨h1, ?_, fun x hx => ?_⟩
  · have h0 : singularChainBoundary M n b = 0 := by
      rw [hb]
      cases n with
      | zero => rfl
      | succ k => exact singularChainBoundary_singularChainBoundary k a
    rw [map_add, h0, add_zero]
    exact h2
  · obtain ⟨p, e, t₀, τ, w, u, c, h4, h5, h6, h7, h8, h9, h10⟩ := h3 x hx
    refine ⟨p, e, t₀, τ, w + a, u, c, h4, h5, h6, h7, h8, h9, ?_⟩
    rw [map_add, h10, hb]
    abel

end Manifold

namespace BordismB

variable {m : ℕ} {S S' : ClosedOrientedManifold m}

/-- **The boundary of a fundamental cycle, at the incoming end.**  If the boundary of a
fundamental cycle of the bordism `W` is a chain carried by the out-collar minus the image of a
chain `y` of the incoming end, then `y` is a fundamental cycle of the incoming end. -/
theorem isFundamentalCycle_of_boundary_eq (W : BordismB S S')
    {w : singularChain W.carrier (m + 1)} (hw : Manifold.IsFundamentalCycle W.orientation w)
    {y : singularChain S.carrier m} {b : singularChain W.carrier m}
    (hb : b ∈ singularChainsIn W.carrier (Set.range W.outCollar) m)
    (h : singularChainBoundary W.carrier (m + 1) w = b - singularChainPush m W.inEnd y) :
    Manifold.IsFundamentalCycle S.orientation y := by
  -- a fundamental cycle `y₀` of the incoming end and its prism `c₀` of height `3` in the collar
  obtain ⟨y₀, hy₀⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace S.orientation
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m))
  obtain ⟨c₀, hc₀, -, hc₀loc⟩ := W.exists_collar_prism hy₀ (T := 3) (by norm_num)
  -- the slab `K` of heights between `1` and `2`, and the two parts `A`, `B` of its complement
  let K : Set W.carrier := W.inCollar '' {p | 1 ≤ p.1.1 0 ∧ p.1.1 0 ≤ 2}
  let A : Set W.carrier := W.inCollar '' {p | p.1.1 0 < 1}
  let B : Set W.carrier := (W.inCollar '' {p | p.1.1 0 ≤ 2})ᶜ
  have hKc : IsCompact K := by
    refine IsCompact.image ?_ W.continuous_inCollar
    refine IsCompact.of_isClosed_subset
      ((Manifold.isCompact_halfLineCoord_le 2).prod (isCompact_univ (X := S.carrier))) ?_
      fun p hp => ⟨hp.2, Set.mem_univ _⟩
    exact (isClosed_le continuous_const
      (Manifold.continuous_halfLineCoord.comp continuous_fst)).inter
      (isClosed_le (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hKi : ∀ x ∈ K, (𝓡∂ (m + 1)).IsInteriorPoint x := by
    rintro _ ⟨p, hp, rfl⟩
    exact W.isInteriorPoint_inCollar (lt_of_lt_of_le one_pos hp.1)
  have hAo : IsOpen A :=
    W.isOpenEmbedding_inCollar.isOpenMap _
      (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hBo : IsOpen B :=
    (Manifold.isClosed_image_halfLineCoord_le W.continuous_inCollar 2).isOpen_compl
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.2 fun x hxA hxB => hxB ?_
    obtain ⟨p, hp, rfl⟩ := hxA
    exact ⟨p, show p.1.1 0 ≤ 2 from (lt_trans (show p.1.1 0 < 1 from hp) one_lt_two).le, rfl⟩
  have hKAB : Kᶜ = A ∪ B := by
    ext x
    constructor
    · intro hx
      by_cases hx2 : x ∈ W.inCollar '' {p | p.1.1 0 ≤ 2}
      · obtain ⟨p, hp, rfl⟩ := hx2
        refine Or.inl ⟨p, ?_, rfl⟩
        by_contra hlt
        exact hx ⟨p, ⟨not_lt.1 hlt, hp⟩, rfl⟩
      · exact Or.inr hx2
    · rintro (⟨p, hp, rfl⟩ | hx) ⟨q, hq, hqx⟩
      · rw [W.injective_inCollar hqx] at hq
        exact absurd hp (not_lt.2 hq.1)
      · exact hx ⟨q, hq.2, hqx⟩
  -- the chains on the two sides of the slab
  have hin : ∀ c : singularChain S.carrier m,
      singularChainPush m W.inEnd c ∈ singularChainsIn W.carrier A m := fun c =>
    singularChainPush_mem_singularChainsIn_of_forall m W.inEnd (T := A) (fun x =>
      ⟨(Manifold.halfLineMk 0, x), by
        show Manifold.halfLineCoord (Manifold.halfLineMk 0) < 1
        rw [Manifold.halfLineCoord_mk]
        norm_num, rfl⟩) c
  have hsl : singularChainPush m (W.inSlice 3) y₀ ∈ singularChainsIn W.carrier B m :=
    singularChainPush_mem_singularChainsIn_of_forall m (W.inSlice 3) (T := B) (fun x => by
      rintro ⟨q, hq, hqx⟩
      have hq' : Manifold.halfLineCoord q.1 ≤ 2 := hq
      rw [W.injective_inCollar (show W.inCollar q = W.inCollar (Manifold.halfLineMk 3, x) from hqx),
        Manifold.halfLineCoord_mk] at hq'
      norm_num at hq') y₀
  have hbB : b ∈ singularChainsIn W.carrier B m := by
    refine singularChainsIn_mono (S := Set.range W.outCollar) (T := B) ?_ m hb
    rintro _ ⟨q, rfl⟩ hq
    exact W.outCollar_notMem_image_inCollar q _ hq
  -- at the points of the slab, `w` and `c₀` represent the orientation
  have hloc : ∀ x ∈ K, HomologousRel {x}ᶜ (w - c₀) 0 := by
    rintro _ ⟨p, hp, rfl⟩
    have hx := W.isInteriorPoint_inCollar (p := p) (lt_of_lt_of_le one_pos hp.1)
    have hc : Manifold.IsLocalCycleAt W.orientation c₀ (W.inCollar p) := by
      have := hc₀loc (p.1.1 0) p.2 (lt_of_lt_of_le one_pos hp.1)
        (lt_of_le_of_lt hp.2 (by norm_num))
      rwa [show Manifold.halfLineMk (p.1.1 0) = p.1 from Manifold.halfLineMk_coord p.1] at this
    obtain ⟨e, u, hu, he⟩ := Manifold.IsLocalCycleAt.homologousRel hw.1 hx hc
      (show Manifold.IsLocalCycleAt W.orientation w _ from hw.2.2 _ hx)
    exact ⟨-e, -u, Submodule.neg_mem _ hu, by rw [map_neg, he]; abel⟩
  have hbd : singularChainBoundary W.carrier (m + 1) (w - c₀) ∈
      singularChainsIn W.carrier Kᶜ (m + 1 - 1) := by
    rw [map_sub, h, hc₀, hKAB]
    exact Submodule.sub_mem _
      (Submodule.sub_mem _ (singularChainsIn_mono Set.subset_union_right m hbB)
        (singularChainsIn_mono Set.subset_union_left m (hin y)))
      (Submodule.sub_mem _ (singularChainsIn_mono Set.subset_union_right m hsl)
        (singularChainsIn_mono Set.subset_union_left m (hin y₀)))
  -- detection on the slab: `w - c₀` is a boundary plus chains in `A` and in `B`
  obtain ⟨e, u, hu, he⟩ :=
    (Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ (m + 1)) hw.1 hKc hKi).2
      (w - c₀) hbd hloc
  rw [hKAB] at hu
  obtain ⟨uA, huA, uB, huB, rfl⟩ :=
    exists_add_of_mem_singularChainsIn_union_of_disjoint hAo hBo hAB hu
  -- the boundary of the part in `A` is the image of `y - y₀`
  obtain ⟨dA, hdA⟩ : ∃ d : singularChain W.carrier m,
      d = singularChainBoundary W.carrier (m + 1) uA := ⟨_, rfl⟩
  obtain ⟨dB, hdB⟩ : ∃ d : singularChain W.carrier m,
      d = singularChainBoundary W.carrier (m + 1) uB := ⟨_, rfl⟩
  have hdAm : dA ∈ singularChainsIn W.carrier A m := by
    have hA := singularChainBoundary_mem_singularChainsIn huA
    rw [hdA]
    exact hA
  have hdBm : dB ∈ singularChainsIn W.carrier B m := by
    have hB := singularChainBoundary_mem_singularChainsIn huB
    rw [hdB]
    exact hB
  have h0 : singularChainBoundary W.carrier (m + 1)
      (singularChainBoundary W.carrier (m + 1 + 1) e) = 0 :=
    singularChainBoundary_singularChainBoundary m e
  rw [he] at h0
  simp only [map_sub, map_add, map_zero, h, hc₀, ← hdA, ← hdB] at h0
  have h1 : dA - singularChainPush m W.inEnd (y - y₀) =
      singularChainPush m (W.inSlice 3) y₀ - b - dB := by
    rw [map_sub, ← sub_eq_zero, ← neg_eq_zero, ← h0]
    abel
  have h2 : dA - singularChainPush m W.inEnd (y - y₀) = 0 := by
    refine eq_zero_of_mem_singularChainsIn_of_disjoint hAB
      (Submodule.sub_mem _ hdAm (hin _)) ?_
    rw [h1]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hsl hbB) hdBm
  -- lift the part in `A` to the collar and project it to the incoming end
  let jc : C(EuclideanHalfSpace 1 × S.carrier, W.carrier) :=
    ⟨W.inCollar, W.continuous_inCollar⟩
  let ι₀ : C(S.carrier, EuclideanHalfSpace 1 × S.carrier) :=
    ⟨fun x => (Manifold.halfLineMk 0, x), by fun_prop⟩
  let pr : C(EuclideanHalfSpace 1 × S.carrier, S.carrier) := ⟨Prod.snd, continuous_snd⟩
  obtain ⟨v, hv⟩ := exists_singularChainPush_eq_of_isEmbedding (f := jc)
    W.isOpenEmbedding_inCollar.isEmbedding
    (singularChainsIn_mono (Set.image_subset_range _ _) (m + 1) huA)
  have hdv : singularChainBoundary _ (m + 1) v = singularChainPush m ι₀ (y - y₀) := by
    refine singularChainPush_injective m (f := jc) W.injective_inCollar ?_
    calc singularChainPush m jc (singularChainBoundary _ (m + 1) v)
        = singularChainBoundary W.carrier (m + 1) (singularChainPush (m + 1) jc v) :=
          (singularChainBoundary_singularChainPush (m + 1) jc v).symm
      _ = singularChainPush m W.inEnd (y - y₀) := by
          rw [hv, ← hdA]
          exact sub_eq_zero.1 h2
      _ = singularChainPush m jc (singularChainPush m ι₀ (y - y₀)) :=
          singularChainPush_comp m jc ι₀ (y - y₀)
  have hid : ∀ c : singularChain S.carrier m, singularChainPush m (pr.comp ι₀) c = c := by
    intro c
    have hmap : singularSimplexMap m (pr.comp ι₀) = id :=
      funext fun σ => SingularSimplex.ext_toMap fun z => rfl
    simp only [singularChainPush, Finsupp.lmapDomain_apply, hmap, Finsupp.mapDomain_id]
  have ha : singularChainBoundary S.carrier (m + 1) (singularChainPush (m + 1) pr v) = y - y₀ :=
    calc singularChainBoundary S.carrier (m + 1) (singularChainPush (m + 1) pr v)
        = singularChainPush m pr (singularChainBoundary _ (m + 1) v) :=
          singularChainBoundary_singularChainPush (m + 1) pr v
      _ = singularChainPush m (pr.comp ι₀) (y - y₀) := by
          rw [hdv]
          exact (singularChainPush_comp m pr ι₀ (y - y₀)).symm
      _ = y - y₀ := hid _
  have hy : y = y₀ + (y - y₀) := by abel
  rw [hy]
  exact hy₀.add_singularChainBoundary _ ha.symm

end BordismB
