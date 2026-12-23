/-
Decorated closed manifolds and bordisms with smooth strata.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData
import Canon.Lemmas.OrientedStratified.Labelled.Basic

/-!
# Decorated manifolds and bordisms with smooth strata

For adjacency maps `F` of dimension `n + 1` an object is a closed manifold of dimension `n` with
smooth oriented strata, an `i`-stratum being labelled by a label of `F` for the dimension `i + 1`,
which has around every point a neighbourhood that `F` allows.  A bordism of dimension `n + 1` has
labelled strata that restrict to those of its ends along the collars, and neighbourhoods that `F`
allows around its interior points.

## Main definitions

* `OrientedStratified.Stratification.IsLabelledAt`: labelled local models.
* `DefectTQFT.DecoratedClosed F`: the objects.
* `DefectTQFT.DecoratedBord M N`: the bordisms; they are compared by
  `OrientedStratified.LabelledBord.Equiv`.
-/

open Set Topology

noncomputable section

universe u v

namespace OrientedStratified.Stratification

/-- Some labelled model in `N` is isomorphic, with labels and orientations, to an open neighbourhood
of `x` in the manifold with strata `S` and labels `k`. -/
def IsLabelledAt {C : ∀ j, Set (Fin j → ℝ)} {d : ℕ} {Λ : Type v} {X : Type} [TopologicalSpace X]
    (N : Set (Stratification C d (Euc d) × (Euc d → Λ))) (S : Stratification C d X) (k : X → Λ)
    (x : X) : Prop :=
  ∃ T ∈ N, ∃ f : Euc d → X, IsOpenEmbedding f ∧ x ∈ range f ∧
    ∀ y, T.1.IsOrientedIsoAt S f y ∧ k (f y) = T.2 y

end OrientedStratified.Stratification

namespace DefectTQFT

open OrientedStratified SignedModel

variable {n : ℕ} {L : Fin (n + 2) → Type u}

/-- The neighbourhoods of dimension `n` that the adjacency maps `F` of dimension `n + 1` allow in a
closed manifold: an `i`-stratum has a label for the dimension `i + 1`. -/
def closedModels (F : (adjacencyLevel.{u} (n + 1)).Maps L) :
    Set (Stratification fullSpace n (Euc n) × (Euc n → Σ i, L i)) :=
  (fun T => (T.toStratification, fun y => Decorated.raise (T.label y))) ''
    (adjacencyLevel n).models F.1

/-- The neighbourhoods of dimension `n + 1` that the adjacency maps `F` allow in the interior of a
bordism. -/
def bordModels (F : (adjacencyLevel.{u} (n + 1)).Maps L) :
    Set (Stratification halfSpace (n + 1) (Euc (n + 1)) × (Euc (n + 1) → Σ i, L i)) :=
  (fun T => (T.toHalf, T.label)) '' (adjacencyLevel (n + 1)).models F

/-- A closed manifold of dimension `n` with smooth oriented strata, decorated by the adjacency maps
`F` of dimension `n + 1`: an `i`-stratum has a label for the dimension `i + 1`, and each point has a
neighbourhood that `F` allows. -/
structure DecoratedClosed (F : (adjacencyLevel.{u} (n + 1)).Maps L) extends
    LabelledClosed.{0} (Σ i, L i) n where
  isLabelledAt : ∀ x, strat.IsLabelledAt (closedModels F) label x

/-- A bordism of dimension `n + 1` with smooth oriented strata between decorated closed manifolds,
decorated by the adjacency maps `F`: along the collars the labels are those of the ends, and each
interior point has a neighbourhood that `F` allows. -/
structure DecoratedBord {F : (adjacencyLevel.{u} (n + 1)).Maps L} (M N : DecoratedClosed F) extends
    LabelledBord M.toLabelledClosed N.toLabelledClosed where
  isLabelledAt : ∀ x ∈ strat.interior, strat.IsLabelledAt (bordModels F) label x

variable {F : (adjacencyLevel.{u} (n + 1)).Maps L}

/-- The label of a point says the dimension of its stratum. -/
theorem DecoratedClosed.mem_stratum (M : DecoratedClosed F) (x : M.carrier) :
    ∃ j, j + 1 = ((M.label x).1 : ℕ) ∧ x ∈ M.strat.stratum j := by
  obtain ⟨_, ⟨T, hT, rfl⟩, f, hf, ⟨z, rfl⟩, hfi⟩ := M.isLabelledAt x
  exact ⟨(T.label z).1, congrArg (fun a : Σ i, L i => (a.1 : ℕ)) (hfi z).2.symm,
    (Stratification.mem_stratum_iff (hfi z).1.2.1.self_of_nhds _).2 (T.mem_stratum z)⟩

/-- The label of a point says the dimension of its stratum. -/
theorem DecoratedBord.mem_stratum {M N : DecoratedClosed F} (W : DecoratedBord M N)
    (x : W.carrier) : x ∈ W.strat.stratum (W.label x).1 := by
  by_cases hx : x ∈ W.strat.interior
  · obtain ⟨_, ⟨T, hT, rfl⟩, f, hf, ⟨z, rfl⟩, hfi⟩ := W.isLabelledAt x hx
    rw [(hfi z).2]
    exact (Stratification.mem_stratum_iff (hfi z).1.2.1.self_of_nhds _).2 (T.mem_stratum z)
  · rcases W.boundary_eq.subset hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨j, hj, hy⟩ := M.mem_stratum y
      rw [W.label_in, ← hj]
      exact (Stratification.mem_stratum_iff (W.inCollar.isOrientedIsoAt _).2.1.self_of_nhds _).2
        (Stratification.mem_stratumOf_prodSkeleton.2 hy)
    · obtain ⟨j, hj, hy⟩ := N.mem_stratum y
      rw [W.label_out, ← hj]
      exact (Stratification.mem_stratum_iff (W.outCollar.isOrientedIsoAt _).2.1.self_of_nhds _).2
        (Stratification.mem_stratumOf_prodSkeleton.2 hy)

end DefectTQFT
