/-
The corner formula for the multiplicities of a chain in a bordered Heegaard diagram.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.CrossingCharts
import Canon.Lemmas.Manifold.DeRhamPeriods.Chains
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.SingularHomology.CornerCount

/-!
# Corners of a chain in a bordered Heegaard diagram

Let the boundary of a 2-chain in the surface of a bordered diagram be the sum of a chain in the
α-curves and the closed disc around the puncture and a chain in the β-circles.  At a crossing the
alternating sum of the multiplicities of the 2-chain is up to sign the multiplicity of the crossing
in the boundary of the second chain.  So the 2-chain has the multiplicities of a periodic domain if
and only if the two chains are cycles.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.exists_sum_cornerSet_eq`: the corner formula.
* `BorderedFloer.AnalyticBorderedDiagram.sum_cornerSet_eq_zero`: the corner condition for cycles.
* `BorderedFloer.AnalyticBorderedDiagram.IsPeriodicDomain.sbdry_eq_zero`: the two chains are cycles.
-/

open SingularSubdivision TopManifold Set Metric Topology

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {d : SChain H.Surface 2} {a b : SChain H.Surface 1} {n : H.Surface → ℤ}

/-- The β-circles do not meet the closed disc around the puncture. -/
theorem disjoint_betaSet_closedBall :
    Disjoint H.betaSet (H.endChart.symm '' closedBall 0 (1 / 2)) := by
  refine disjoint_left.2 ?_
  rintro _ hp ⟨w, hw, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hp
  refine disjoint_left.1 (H.circle_spec.1 j).2 hj (H.endChart.map_target ?_)
  rw [H.endChart_spec.2.2.1]
  exact closedBall_subset_ball (by norm_num) hw

/-- **The corner formula.**  If the boundary of a 2-chain is the sum of a chain in the α-curves and
the disc around the puncture and a chain in the β-circles, then the alternating sum of its
multiplicities at a crossing is up to sign the multiplicity of the crossing in the boundary of the
second chain. -/
theorem exists_sum_cornerSet_eq (μ : ROrientation ℤ 2 H.Surface) (hd : sbdry H.Surface 1 d = a + b)
    (ha : ∀ σ ∈ a.support, range σ ⊆ H.alphaSet ∪ H.endChart.symm '' closedBall 0 (1 / 2))
    (hb : ∀ σ ∈ b.support, range σ ⊆ H.betaSet)
    (hn : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, n y = n x)
    (hμ : ∀ x ∉ H.alphaSet ∪ H.betaSet, x ∉ H.endChart.symm '' closedBall 0 (1 / 2) →
      relativeClass ({x}ᶜ : Set H.Surface) d = n x • (μ.toFun x).val)
    {p : H.Surface} {c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
    (hc : Manifold3.IsCrossingChart univ H.alphaSet H.betaSet p c) {q : ZMod 4 → H.Surface}
    (hq : ∀ j, q j ∈ HeegaardFloer.cornerSet c j) :
    ∃ u : ℤˣ, ∑ j : ZMod 4, (-1) ^ j.val * n (q j) = u * sbdry H.Surface 0 b (.const _ p) := by
  have hK : IsClosed (H.endChart.symm '' closedBall 0 (1 / 2)) := by
    refine ((isCompact_closedBall _ _).image_of_continuousOn
      (H.endChart.continuousOn_symm.mono ?_)).isClosed
    rw [H.endChart_spec.2.2.1]
    exact closedBall_subset_ball (by norm_num)
  have hp : p ∈ H.betaSet := by
    rw [← hc.2.1]
    exact (hc.2.2 0 (mem_ball_self one_pos)).2.2 rfl
  have hev := hK.isOpen_compl.eventually_mem (disjoint_left.1 disjoint_betaSet_closedBall hp)
  exact SingularSubdivision.exists_sum_cornerSet_eq μ hc
    (hev.mono fun x hx h => h.resolve_right hx) hd ha hb hn (hev.mono fun x hx h => hμ x h hx) hq

/-- **The corner condition.**  The multiplicities of a 2-chain whose boundary is a cycle in the
α-curves and the disc around the puncture and a cycle in the β-circles have alternating sum zero at
every crossing. -/
theorem sum_cornerSet_eq_zero (μ : ROrientation ℤ 2 H.Surface) (hd : sbdry H.Surface 1 d = a + b)
    (hb0 : sbdry H.Surface 0 b = 0)
    (ha : ∀ σ ∈ a.support, range σ ⊆ H.alphaSet ∪ H.endChart.symm '' closedBall 0 (1 / 2))
    (hb : ∀ σ ∈ b.support, range σ ⊆ H.betaSet)
    (hn : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, n y = n x)
    (hμ : ∀ x ∉ H.alphaSet ∪ H.betaSet, x ∉ H.endChart.symm '' closedBall 0 (1 / 2) →
      relativeClass ({x}ᶜ : Set H.Surface) d = n x • (μ.toFun x).val)
    {p : H.Surface} {c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
    (hc : Manifold3.IsCrossingChart univ H.alphaSet H.betaSet p c) {q : ZMod 4 → H.Surface}
    (hq : ∀ j, q j ∈ HeegaardFloer.cornerSet c j) : ∑ j : ZMod 4, (-1) ^ j.val * n (q j) = 0 := by
  obtain ⟨u, hu⟩ := exists_sum_cornerSet_eq μ hd ha hb hn hμ hc hq
  rw [hu, hb0, Finsupp.zero_apply, mul_zero]

/-- **The boundary of a periodic domain.**  If a 2-chain has the multiplicities of a periodic domain
and its boundary is the sum of a chain in the α-curves and the disc around the puncture and a chain
in the β-circles, then the latter is a cycle. -/
theorem IsPeriodicDomain.sbdry_eq_zero (hn : H.IsPeriodicDomain n) (μ : ROrientation ℤ 2 H.Surface)
    (hd : sbdry H.Surface 1 d = a + b)
    (ha : ∀ σ ∈ a.support, range σ ⊆ H.alphaSet ∪ H.endChart.symm '' closedBall 0 (1 / 2))
    (hb : ∀ σ ∈ b.support, range σ ⊆ H.betaSet)
    (hμ : ∀ x ∉ H.alphaSet ∪ H.betaSet, x ∉ H.endChart.symm '' closedBall 0 (1 / 2) →
      relativeClass ({x}ᶜ : Set H.Surface) d = n x • (μ.toFun x).val) :
    sbdry H.Surface 0 b = 0 := by
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ => ?_)
  obtain ⟨p, rfl⟩ : ∃ p, σ = .const _ p := ⟨σ (stdSimplex.vertex 0), ContinuousMap.ext fun t =>
    congrArg σ (Subsingleton.elim _ _)⟩
  have hp : p ∈ H.betaSet :=
    Manifold.DeRhamPeriods.sbdry_mem_chainsIn hb hσ ⟨stdSimplex.vertex 0, rfl⟩
  have hp' : p ∈ H.alphaSet ∪ H.endChart.symm '' closedBall 0 (1 / 2) := by
    have h := sbdry_sbdry d
    rw [hd, map_add] at h
    rw [← neg_eq_of_add_eq_zero_right h, Finsupp.support_neg] at hσ
    exact Manifold.DeRhamPeriods.sbdry_mem_chainsIn ha hσ ⟨stdSimplex.vertex 0, rfl⟩
  have hpc := And.intro (hp'.resolve_right (disjoint_left.1 disjoint_betaSet_closedBall hp)) hp
  obtain ⟨c, hc⟩ := H.exists_isCrossingChart hpc
  choose q hq using Manifold3.cornerSet_nonempty c
  obtain ⟨u, hu⟩ := exists_sum_cornerSet_eq μ hd ha hb
    (fun x hx y hy => hn.1 x ⟨mem_univ x, hx⟩ y (compl_eq_univ_sdiff _ ▸ hy)) hμ hc hq
  rw [hn.2.2 p hpc c hc q hq] at hu
  exact Finsupp.mem_support_iff.1 hσ ((mul_eq_zero.1 hu.symm).resolve_left u.ne_zero)

end BorderedFloer.AnalyticBorderedDiagram
