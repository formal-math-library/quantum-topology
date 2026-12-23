/-
Fundamental cycles of closed oriented manifolds and of oriented bordisms.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Bordism.FundamentalCycleExists
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.Manifold.FundamentalCycleMaps

/-!
# Fundamental cycles of bordisms

The fundamental classes of the objects and morphisms of the bordism category, on singular
chains.  A closed oriented manifold has a fundamental cycle, unique up to boundaries, and no
homology above its dimension.  A bordism has a fundamental cycle with any prescribed pair of
fundamental cycles of its ends as boundary, outgoing minus incoming; equivalent bordisms and the
reversed bordism have the corresponding fundamental cycles.

## Main results

* `BordismB.ClosedOrientedManifold.exists_isFundamentalCycle`,
  `BordismB.ClosedOrientedManifold.exists_boundary_eq_sub`,
  `BordismB.ClosedOrientedManifold.exists_boundary_eq`: closed manifolds.
* `BordismB.exists_isFundamentalCycle_boundary_eq`: fundamental cycles of a bordism with a
  prescribed boundary.
* `BordismB.isFundamentalCycle_push_of_equiv`, `BordismB.isFundamentalCycle_reverse_neg`:
  equivalent bordisms and the reversed bordism.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {S S' : ClosedOrientedManifold m}

/-! ### Closed manifolds -/

/-- **Every closed oriented manifold has a fundamental cycle.** -/
theorem ClosedOrientedManifold.exists_isFundamentalCycle (S : ClosedOrientedManifold m) :
    ∃ y : singularChain S.carrier m, Manifold.IsFundamentalCycle S.orientation y :=
  Manifold.exists_isFundamentalCycle_of_compactSpace S.orientation finrank_euclideanSpace_fin

/-- **The fundamental cycles of a closed oriented manifold differ by boundaries.** -/
theorem ClosedOrientedManifold.exists_boundary_eq_sub (S : ClosedOrientedManifold m)
    {y y' : singularChain S.carrier m} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S.orientation y') :
    ∃ a : singularChain S.carrier (m + 1), singularChainBoundary S.carrier (m + 1) a = y' - y :=
  Manifold.IsFundamentalCycle.exists_boundary_eq_sub hy hy'

/-- **A closed manifold has no homology in the degree above its dimension.** -/
theorem ClosedOrientedManifold.exists_boundary_eq (S : ClosedOrientedManifold m)
    {c : singularChain S.carrier (m + 1)} (hc : singularChainBoundary S.carrier (m + 1) c = 0) :
    ∃ b : singularChain S.carrier (m + 2), singularChainBoundary S.carrier (m + 2) b = c :=
  Manifold.exists_boundary_eq_of_finrank_lt (I := 𝓡 m)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.lt_succ_self m) hc

/-! ### Bordisms -/

/-- **The fundamental cycles of the reversed bordism** are the negatives of the fundamental
cycles of the bordism. -/
theorem isFundamentalCycle_reverse_neg (W : BordismB S S') {w : singularChain W.carrier (m + 1)}
    (hw : Manifold.IsFundamentalCycle W.orientation w) :
    Manifold.IsFundamentalCycle W.reverse.orientation (-w) :=
  Manifold.IsFundamentalCycle.neg hw

/-- **Fundamental cycles with a prescribed boundary.**  For fundamental cycles `y` and `y'` of
the two ends of a bordism `W` there is a fundamental cycle of `W` whose boundary is `y'` on the
outgoing end minus `y` on the incoming end. -/
theorem exists_isFundamentalCycle_boundary_eq (W : BordismB S S') {y : singularChain S.carrier m}
    {y' : singularChain S'.carrier m} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S'.orientation y') :
    ∃ w : singularChain W.carrier (m + 1), Manifold.IsFundamentalCycle W.orientation w ∧
      singularChainBoundary W.carrier (m + 1) w =
        singularChainPush m W.outEnd y' - singularChainPush m W.inEnd y := by
  obtain ⟨w₀, hw₀⟩ := W.exists_isFundamentalCycle
  have hin : Set.range W.inEnd = W.inCollar '' {p | p.1.1 0 = 0} := W.image_inCollar_zero.symm
  have hout : Set.range W.outEnd = W.outCollar '' {p | p.1.1 0 = 0} :=
    W.image_outCollar_zero.symm
  have hbd : (𝓡∂ (m + 1)).boundary W.carrier = Set.range W.inEnd ∪ Set.range W.outEnd := by
    rw [W.boundary_eq, hin, hout]
  have hdisj : Disjoint (Set.range W.inEnd) (Set.range W.outEnd) :=
    W.disjoint_range.mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
      (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
  have hb : singularChainBoundary W.carrier (m + 1) w₀ ∈
      singularChainsIn W.carrier (Set.range W.inEnd ∪ Set.range W.outEnd) m := by
    have h := hw₀.2.1
    rw [hbd] at h
    exact h
  obtain ⟨bin, hbin, bout, hbout, hsplit⟩ :=
    exists_add_of_mem_singularChainsIn_union_of_isClosed
      W.isClosedEmbedding_inCollar_zero.isClosed_range
      W.isClosedEmbedding_outCollar_zero.isClosed_range hdisj hb
  obtain ⟨y₁, hy₁⟩ := exists_singularChainPush_eq_of_isEmbedding (f := W.inEnd)
    W.isClosedEmbedding_inCollar_zero.isEmbedding hbin
  obtain ⟨y₁', hy₁'⟩ := exists_singularChainPush_eq_of_isEmbedding (f := W.outEnd)
    W.isClosedEmbedding_outCollar_zero.isEmbedding hbout
  have hbw : singularChainBoundary W.carrier (m + 1) w₀ =
      singularChainPush m W.outEnd y₁' - singularChainPush m W.inEnd (-y₁) := by
    rw [hsplit, ← hy₁, ← hy₁', map_neg]
    abel
  have hfy₁ : Manifold.IsFundamentalCycle S.orientation (-y₁) :=
    W.isFundamentalCycle_of_boundary_eq hw₀
      (singularChainPush_mem_singularChainsIn_of_forall m W.outEnd
        (fun x => Set.mem_range_self (f := W.outCollar) (Manifold.halfLineMk 0, x)) y₁') hbw
  have hfy₁' : Manifold.IsFundamentalCycle S'.orientation y₁' := by
    refine W.reverse.isFundamentalCycle_of_boundary_eq (W.isFundamentalCycle_reverse_neg hw₀)
      (b := singularChainPush m W.inEnd (-y₁))
      (singularChainPush_mem_singularChainsIn_of_forall m W.inEnd
        (fun x => Set.mem_range_self (f := W.inCollar) (Manifold.halfLineMk 0, x)) _) ?_
    change singularChainBoundary W.carrier (m + 1) (-w₀) =
      singularChainPush m W.inEnd (-y₁) - singularChainPush m W.outEnd y₁'
    rw [map_neg, hbw]
    abel
  obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub hfy₁ hy
  obtain ⟨a', ha'⟩ := S'.exists_boundary_eq_sub hfy₁' hy'
  refine ⟨w₀ + (singularChainPush (m + 1) W.outEnd a' - singularChainPush (m + 1) W.inEnd a),
    hw₀.add_of_mem_boundary (Submodule.sub_mem _ ?_ ?_), ?_⟩
  · exact singularChainPush_mem_singularChainsIn_of_forall (m + 1) W.outEnd
      (fun x => hbd ▸ Or.inr ⟨x, rfl⟩) a'
  · exact singularChainPush_mem_singularChainsIn_of_forall (m + 1) W.inEnd
      (fun x => hbd ▸ Or.inl ⟨x, rfl⟩) a
  · have e₁ := singularChainBoundary_singularChainPush (m + 1) W.outEnd a'
    have e₂ := singularChainBoundary_singularChainPush (m + 1) W.inEnd a
    rw [map_add, map_sub, e₁, e₂, hbw]
    change _ + (singularChainPush m W.outEnd (singularChainBoundary S'.carrier (m + 1) a') -
      singularChainPush m W.inEnd (singularChainBoundary S.carrier (m + 1) a)) = _
    rw [ha, ha']
    simp only [map_sub, map_neg]
    abel

/-- **Equivalent bordisms have the same fundamental cycles**: a diffeomorphism of bordisms which
preserves orientation and agrees with the inclusions of the ends carries a fundamental cycle to
a fundamental cycle, with the same boundary data. -/
theorem isFundamentalCycle_push_of_equiv {W W' : BordismB S S'}
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    (hin : ∀ x : S.carrier, ψ (W.inEnd x) = W'.inEnd x)
    (hout : ∀ x : S'.carrier, ψ (W.outEnd x) = W'.outEnd x)
    {w : singularChain W.carrier (m + 1)} (hw : Manifold.IsFundamentalCycle W.orientation w)
    {y : singularChain S.carrier m} {y' : singularChain S'.carrier m}
    (h : singularChainBoundary W.carrier (m + 1) w =
      singularChainPush m W.outEnd y' - singularChainPush m W.inEnd y) :
    Manifold.IsFundamentalCycle W'.orientation
        (singularChainPush (m + 1) ⟨ψ, ψ.continuous⟩ w) ∧
      singularChainBoundary W'.carrier (m + 1) (singularChainPush (m + 1) ⟨ψ, ψ.continuous⟩ w) =
        singularChainPush m W'.outEnd y' - singularChainPush m W'.inEnd y := by
  refine ⟨hw.push_diffeomorph ψ hψ, ?_⟩
  have e := singularChainBoundary_singularChainPush (m + 1) (⟨ψ, ψ.continuous⟩ : C(_, _)) w
  rw [e]
  change singularChainPush m ⟨ψ, ψ.continuous⟩ (singularChainBoundary W.carrier (m + 1) w) = _
  rw [h, map_sub, ← singularChainPush_comp, ← singularChainPush_comp]
  have e₁ : (⟨ψ, ψ.continuous⟩ : C(W.carrier, W'.carrier)).comp W.outEnd = W'.outEnd :=
    ContinuousMap.ext hout
  have e₂ : (⟨ψ, ψ.continuous⟩ : C(W.carrier, W'.carrier)).comp W.inEnd = W'.inEnd :=
    ContinuousMap.ext hin
  rw [e₁, e₂]

end BordismB
