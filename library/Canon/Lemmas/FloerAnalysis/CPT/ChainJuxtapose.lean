/-
The class of a chain limit as an iterated juxtaposition.
-/
import Canon.Lemmas.FloerAnalysis.CPT.ChainClass
import Canon.Lemmas.FloerAnalysis.GLUA.ChainClasses

/-!
# Chain limits and juxtaposition

Through the paths of arcs an iterated juxtaposition is the composite of representing paths, so
the class of a chain limit is the iterated juxtaposition of the classes of the chain.

## Main results

* `FloerAnalysis.IsChainLimit.eventually_eq_juxtaposeChain`: the class of a chain limit.
-/

open Set Topology Filter HeegaardFloer

namespace FloerAnalysis

open CPT

variable {X W : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace W] {Ta Tb : Set X}

/-- **The class of a chain limit is the iterated juxtaposition** of the classes of its members. -/
theorem IsChainLimit.eventually_eq_juxtaposeChain (P : CPT.ShortPaths Ta Tb) {e : X → W}
    (he : Continuous e) (hinj : Function.Injective e) {m : ℕ} {p : Fin (m + 2) → X}
    (hp : ∀ j, p j ∈ Ta ∩ Tb)
    (u : ℕ → {u : C(Metric.closedBall (0 : ℂ) 1, X) //
      IsWhitneyDisk Ta Tb (p 0) (p (Fin.last (m + 1))) u})
    (w : ∀ i : Fin (m + 1), {w : C(Metric.closedBall (0 : ℂ) 1, X) //
      IsWhitneyDisk Ta Tb (p i.castSucc) (p i.succ) w})
    {c : ℕ → Fin (m + 1) → ℝ}
    (h : IsChainLimit (fun n z => e (stripForm (u n).1 z)) (m + 1) (e ∘ p)
      (fun i z => e (stripForm (w i).1 z)) c) :
    ∀ᶠ n in atTop, (Quot.mk _ (u n) : WhitneyClass Ta Tb (p 0) (p (Fin.last (m + 1)))) =
      GLUA.juxtaposeChain p fun i => Quot.mk _ (w i) := by
  filter_upwards [h.eventually_classEquiv_eq P he hinj hp u w] with n hn
  exact (WhitneyPath.classEquiv (hp 0) (hp (Fin.last (m + 1)))).injective
    (hn.trans (GLUA.classEquiv_juxtaposeChain hp _ _ fun i =>
      classEquiv_mk (hx := hp i.castSucc) (hy := hp i.succ) (w i)).symm)

end FloerAnalysis
