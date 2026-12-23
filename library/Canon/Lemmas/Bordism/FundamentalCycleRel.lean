/-
Fundamental cycles of a bordism differ by a boundary and a chain carried by the boundary.
-/
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.FundamentalCycleUnique

/-!
# Fundamental cycles of a bordism relative to its boundary

The boundary of a fundamental cycle of a bordism is a fundamental cycle of the outgoing end minus
a fundamental cycle of the incoming end.  Hence any two fundamental cycles of a bordism differ by
a boundary and a chain carried by the boundary of the bordism: they represent the same class
relative to the boundary.

## Main results

* `BordismB.exists_isFundamentalCycle_ends`: the boundary of a fundamental cycle of a bordism.
* `BordismB.exists_boundary_eq_sub_sub`: two fundamental cycles of a bordism differ by a boundary
  and a chain carried by the boundary.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {S S' : ClosedOrientedManifold m}

/-- **The boundary of a fundamental cycle of a bordism** is a fundamental cycle of the outgoing
end minus a fundamental cycle of the incoming end, both carried into the bordism. -/
theorem exists_isFundamentalCycle_ends (W : BordismB S S') {w : singularChain W.carrier (m + 1)}
    (hw : Manifold.IsFundamentalCycle W.orientation w) :
    ∃ (y : singularChain S.carrier m) (y' : singularChain S'.carrier m),
      Manifold.IsFundamentalCycle S.orientation y ∧
        Manifold.IsFundamentalCycle S'.orientation y' ∧
        singularChainBoundary W.carrier (m + 1) w =
          singularChainPush m W.outEnd y' - singularChainPush m W.inEnd y := by
  have hin : Set.range W.inEnd = W.inCollar '' {p | p.1.1 0 = 0} := W.image_inCollar_zero.symm
  have hout : Set.range W.outEnd = W.outCollar '' {p | p.1.1 0 = 0} :=
    W.image_outCollar_zero.symm
  have hbd : (𝓡∂ (m + 1)).boundary W.carrier = Set.range W.inEnd ∪ Set.range W.outEnd := by
    rw [W.boundary_eq, hin, hout]
  have hdisj : Disjoint (Set.range W.inEnd) (Set.range W.outEnd) :=
    W.disjoint_range.mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
      (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
  have hb : singularChainBoundary W.carrier (m + 1) w ∈
      singularChainsIn W.carrier (Set.range W.inEnd ∪ Set.range W.outEnd) m := by
    have h := hw.2.1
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
  have hbw : singularChainBoundary W.carrier (m + 1) w =
      singularChainPush m W.outEnd y₁' - singularChainPush m W.inEnd (-y₁) := by
    rw [hsplit, ← hy₁, ← hy₁', map_neg]
    abel
  refine ⟨-y₁, y₁', ?_, ?_, hbw⟩
  · exact W.isFundamentalCycle_of_boundary_eq hw
      (singularChainPush_mem_singularChainsIn_of_forall m W.outEnd
        (fun x => Set.mem_range_self (f := W.outCollar) (Manifold.halfLineMk 0, x)) y₁') hbw
  · refine W.reverse.isFundamentalCycle_of_boundary_eq (W.isFundamentalCycle_reverse_neg hw)
      (b := singularChainPush m W.inEnd (-y₁))
      (singularChainPush_mem_singularChainsIn_of_forall m W.inEnd
        (fun x => Set.mem_range_self (f := W.inCollar) (Manifold.halfLineMk 0, x)) _) ?_
    change singularChainBoundary W.carrier (m + 1) (-w) =
      singularChainPush m W.inEnd (-y₁) - singularChainPush m W.outEnd y₁'
    rw [map_neg, hbw]
    abel

/-- **The fundamental cycles of a bordism represent one class relative to the boundary**: any
two of them differ by a boundary and a chain carried by the boundary of the bordism. -/
theorem exists_boundary_eq_sub_sub (W : BordismB S S') {n : ℕ} (hn : m + 1 = n)
    {w w' : singularChain W.carrier n} (hw : Manifold.IsFundamentalCycle W.orientation w)
    (hw' : Manifold.IsFundamentalCycle W.orientation w') :
    ∃ (b : singularChain W.carrier (n + 1)) (c : singularChain W.carrier n),
      c ∈ singularChainsIn W.carrier ((𝓡∂ (m + 1)).boundary W.carrier) n ∧
        singularChainBoundary W.carrier (n + 1) b = w' - w - c := by
  subst hn
  have hin : Set.range W.inEnd = W.inCollar '' {p | p.1.1 0 = 0} := W.image_inCollar_zero.symm
  have hout : Set.range W.outEnd = W.outCollar '' {p | p.1.1 0 = 0} :=
    W.image_outCollar_zero.symm
  have hbd : (𝓡∂ (m + 1)).boundary W.carrier = Set.range W.inEnd ∪ Set.range W.outEnd := by
    rw [W.boundary_eq, hin, hout]
  obtain ⟨y, y', hy, hy', hb⟩ := W.exists_isFundamentalCycle_ends hw
  obtain ⟨z, z', hz, hz', hb'⟩ := W.exists_isFundamentalCycle_ends hw'
  obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub hy hz
  obtain ⟨a', ha'⟩ := S'.exists_boundary_eq_sub hy' hz'
  set c : singularChain W.carrier (m + 1) :=
    singularChainPush (m + 1) W.outEnd a' - singularChainPush (m + 1) W.inEnd a with hc
  have hcmem : c ∈ singularChainsIn W.carrier ((𝓡∂ (m + 1)).boundary W.carrier) (m + 1) :=
    Submodule.sub_mem _
      (singularChainPush_mem_singularChainsIn_of_forall (m + 1) W.outEnd
        (fun x => hbd ▸ Or.inr ⟨x, rfl⟩) a')
      (singularChainPush_mem_singularChainsIn_of_forall (m + 1) W.inEnd
        (fun x => hbd ▸ Or.inl ⟨x, rfl⟩) a)
  have hwc : Manifold.IsFundamentalCycle W.orientation (w + c) := hw.add_of_mem_boundary hcmem
  have hbc : singularChainBoundary W.carrier (m + 1) (w + c) =
      singularChainBoundary W.carrier (m + 1) w' := by
    have e₁ := singularChainBoundary_singularChainPush (m + 1) W.outEnd a'
    have e₂ := singularChainBoundary_singularChainPush (m + 1) W.inEnd a
    rw [map_add, hc, map_sub, e₁, e₂, hb, hb']
    change _ + (singularChainPush m W.outEnd (singularChainBoundary S'.carrier (m + 1) a') -
      singularChainPush m W.inEnd (singularChainBoundary S.carrier (m + 1) a)) = _
    rw [ha, ha']
    simp only [map_sub]
    abel
  obtain ⟨b, hb⟩ := W.exists_boundary_eq_sub hwc hw' hbc
  exact ⟨b, c, hcmem, by rw [hb]; abel⟩

end BordismB
