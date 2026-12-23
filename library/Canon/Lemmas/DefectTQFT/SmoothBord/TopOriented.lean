/-
The top strata of decorated manifolds carry the orientation of the manifold.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Decorated
import Canon.Lemmas.OrientedStratified.ModelsTopOriented
import Canon.Lemmas.OrientedStratified.TopStratum

/-!
# The top strata of decorated manifolds

In the neighbourhoods that adjacency maps allow the top strata are dense and carry the orientation
of Euclidean space.  So they do so in decorated manifolds and bordisms.

## Main results

* `DefectTQFT.isTopOriented_of_mem_models`
* `DefectTQFT.DecoratedClosed.isTopOriented`, `DefectTQFT.DecoratedBord.isTopOriented`
* `DefectTQFT.DecoratedBord.mem_closure_stratum`
-/

open Set Topology Filter

noncomputable section

universe u v

namespace DefectTQFT

open OrientedStratified Stratification SignedModel

variable {n : ℕ}

/-- The top strata of the decorated neighbourhoods carry the orientation of Euclidean space. -/
theorem isTopOriented_of_mem_models {L : Fin (n + 1) → Type v} {F : (adjacencyLevel n).Maps L}
    {T : Decorated fullSpace L (Euc n)} (hT : T ∈ (adjacencyLevel n).models F) :
    T.IsTopOriented := by
  induction n with
  | zero => exact hT
  | succ n ih =>
    rcases hT with ⟨T', hT', rfl⟩ | ⟨a, ε, S, hS, rfl⟩
    · exact IsTopOriented.lineCylinder (ih hT')
    · exact IsTopOriented.cone S.2.2.1 S.2.2.2.1 ε

variable {L : Fin (n + 2) → Type u} {F : (adjacencyLevel.{u} (n + 1)).Maps L}

namespace DecoratedClosed

/-- The top strata carry the orientation of the manifold. -/
theorem isTopOriented (M : DecoratedClosed F) : M.strat.IsTopOriented :=
  isTopOriented_of_forall fun x => by
    obtain ⟨_, ⟨T, hT, rfl⟩, f, -, ⟨y, rfl⟩, h⟩ := M.isLabelledAt x
    exact ((isTopOriented_of_mem_models hT).topOrientedAt y).map (h y).1

end DecoratedClosed

namespace DecoratedBord

variable {M N : DecoratedClosed F}

/-- The top strata carry the orientation of the manifold. -/
theorem isTopOriented (B : DecoratedBord M N) : B.strat.IsTopOriented :=
  isTopOriented_of_forall fun x => by
    by_cases hx : x ∈ B.strat.interior
    · obtain ⟨_, ⟨T, hT, rfl⟩, f, -, ⟨y, rfl⟩, h⟩ := B.isLabelledAt x hx
      exact ((isTopOriented_of_mem_models hT).topOrientedAt y).toHalf.map (h y).1
    · rcases B.boundary_eq.subset hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact ((M.isTopOriented.topOrientedAt y).prodHalf _).map (B.inCollar.isOrientedIsoAt _)
      · exact ((N.isTopOriented.topOrientedAt y).prodHalf _).rev.map (B.outCollar.isOrientedIsoAt _)

/-- The top strata are dense. -/
theorem mem_closure_stratum (B : DecoratedBord M N) {x : B.carrier} (hx : x ∈ B.strat.interior) :
    x ∈ closure (B.strat.stratum (n + 1)) := by
  obtain ⟨_, ⟨T, hT, rfl⟩, f, hf, ⟨y, rfl⟩, h⟩ := B.isLabelledAt x hx
  refine map_mem_closure hf.continuous (T.dense_stratum_self y) fun z hz => ?_
  exact (mem_stratum_iff (h z).1.2.1.self_of_nhds _).2 hz

end DecoratedBord

end DefectTQFT
