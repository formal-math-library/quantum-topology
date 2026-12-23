import Canon.Lemmas.ComplementaryLemmas.TreePair
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Separation.Connected

namespace RingSpaceWideningReal

open scoped BigOperators Topology
open EInfinityRingSpace

/-- The `E∞` operad pair over which the examples live. Its operations are step maps, with the metric
that measures where two of them differ. -/
noncomputable abbrev treePair : Operad.EInfinityPair.{0} := ComplementaryLemmas.treePair

/-- The real numbers with their usual (not discrete) topology, regarded as an `E∞` ring space over
the named pair `treePair` by the wider step `ofTopologicalRing`: sums and products. Not
degenerate: the ring is nonzero and the topology is the usual one. -/
noncomputable def realRingSpace : EInfinityRingSpace treePair :=
  ofTopologicalRing treePair ℝ

/-- The declaration evaluated at the instance: in `realRingSpace` the additive action sends
`(y₁, …, yₖ)` to `∑ yᵢ`, the multiplicative action sends `(x₁, …, xₖ)` to `∏ xᵢ`, and the units
are `0` and `1` of `ℝ`. -/
theorem realRingSpace_act {k : ℕ} (c : treePair.add.ops k) (g : treePair.mul.ops k)
    (x : Fin k → ℝ) :
    @Eq ℝ (realRingSpace.addAct.act c x) (∑ i, x i) ∧
      @Eq ℝ (realRingSpace.mulAct.act g x) (∏ i, x i) ∧
      @Eq ℝ realRingSpace.zero 0 ∧ @Eq ℝ realRingSpace.one 1 :=
  ⟨rfl, rfl, Fin.sum_univ_zero (Fin.elim0 : Fin 0 → ℝ),
    Fin.prod_univ_zero (Fin.elim0 : Fin 0 → ℝ)⟩

/-- The assumption that the printed construction makes and the wider step drops fails at the
instance: the space `realRingSpace` does not carry the discrete topology (`ℝ` is connected and has
two distinct points). -/
theorem realRingSpace_not_discreteTopology : ¬ DiscreteTopology realRingSpace.carrier := by
  intro h
  have : PathConnectedSpace realRingSpace.carrier := inferInstanceAs (PathConnectedSpace ℝ)
  have hs : Subsingleton realRingSpace.carrier := PreconnectedSpace.trivial_of_discrete
  exact zero_ne_one (α := ℝ) (hs.elim (0 : ℝ) (1 : ℝ))

/-- What the width costs: `π₀` of `realRingSpace` does not recover the ring, since `ℝ` is path
connected and the map `ℝ → π₀` sends `0` and `1` to the same class. -/
theorem realRingSpace_pi0_not_injective :
    ¬ Function.Injective (ZerothHomotopy.mk : realRingSpace.carrier → _) := by
  intro h
  have : PathConnectedSpace realRingSpace.carrier := inferInstanceAs (PathConnectedSpace ℝ)
  exact zero_ne_one (α := ℝ)
    (h (a₁ := (0 : ℝ)) (a₂ := (1 : ℝ)) (ZerothHomotopy.sound (PathConnectedSpace.joined _ _).some))

/-- The printed case given back: with the discrete topology on `ℝ`, the wider step is the printed
construction `ofCommRing`. -/
theorem ofCommRing_real_eq :
    (ofCommRing treePair ℝ =
      (letI : TopologicalSpace ℝ := ⊥
       haveI : DiscreteTopology ℝ := ⟨rfl⟩
       ofTopologicalRing treePair ℝ)) :=
  rfl

/-- Separating example at the same ring `ℝ`: the printed object `ofCommRing` carries the discrete
topology, the wider step at the usual topology does not. -/
theorem real_discrete_separation :
    DiscreteTopology (ofCommRing treePair ℝ).carrier ∧ ¬ DiscreteTopology realRingSpace.carrier :=
  ⟨⟨rfl⟩, realRingSpace_not_discreteTopology⟩

end RingSpaceWideningReal
