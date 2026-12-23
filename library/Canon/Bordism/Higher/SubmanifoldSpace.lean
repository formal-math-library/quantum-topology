/-
The space of closed submanifolds of an open subset of a real vector space.
-/
import Canon.Bordism.Higher.Submanifold
import Canon.Bordism.Higher.TangentSpace
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The space of closed submanifolds of an open set

For an open subset `U` of a real normed space `E`, the submanifolds of `U` of dimension `d` that
are closed in `U`, compact or not, form a topological space: near a submanifold `M` are those
submanifolds that coincide, on a given compact part of `U`, with the image of an embedding of `M`
that is close to the inclusion in the Whitney `C^∞` sense. A manifold may thus escape to the end
of `U` and disappear, and two submanifolds that differ only far out are near one another.

The Whitney neighbourhoods of the inclusion are written without charts: a map `j : M → E` is
within `ε : M → ℝ` of the inclusion to order `k` when, near each point `x` of `M`, the
displacement `y ↦ j y - y` is the restriction of a smooth map `g : E → E` whose derivatives of
order at most `k` at `x` have norm less than `ε x`.

## Main definitions

* `HigherBord.IsNearInclusion M k ε j`: `j` is within `ε` of the inclusion to order `k`.
* `HigherBord.IsEmbeddingInto M U j`: `j` is a smooth embedding of `M` into `U`.
* `HigherBord.ClosedSubmanifold U d`: the submanifolds of `U` of dimension `d` closed in `U`.
* `HigherBord.ClosedSubmanifold.basicNhd`: the basic neighbourhoods of a submanifold.
* `HigherBord.SubmanifoldSpace U d`: the resulting topological space.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

universe u

namespace HigherBord

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `j : M → E` is within `ε` of the inclusion of `M` to order `k`: near each point `x`
of `M` the displacement `y ↦ j y - y` extends to a smooth map `g : E → E` with all derivatives of
order at most `k` at `x` of norm less than `ε x`. -/
def IsNearInclusion (M : Set E) (k : ℕ) (ε : M → ℝ) (j : M → E) : Prop :=
  ∀ x : M, ∃ g : E → E, ContDiff ℝ ∞ g ∧ (∀ᶠ y : M in 𝓝 x, g y = j y - y) ∧
    ∀ i ≤ k, ‖iteratedFDeriv ℝ i g (x : E)‖ < ε x

/-- The map `j : M → E` is a smooth embedding of the submanifold `M` into `U`: a topological
embedding with values in `U`, near each point the restriction of a smooth map, and with an
injective differential on every tangent space of `M`. -/
def IsEmbeddingInto (M U : Set E) (j : M → E) : Prop :=
  Topology.IsEmbedding j ∧ range j ⊆ U ∧
    ∀ x : M, ∃ g : E → E, ContDiff ℝ ∞ g ∧ (∀ᶠ y : M in 𝓝 x, g y = j y) ∧
      ∀ v ∈ tangentSpace M (x : E), fderiv ℝ g (x : E) v = 0 → v = 0

/-- The smooth submanifolds of dimension `d` lying in `U` and closed as subsets of `U`. -/
abbrev ClosedSubmanifold (U : Set E) (d : ℕ) : Type u :=
  {M : Set E // M ⊆ U ∧ closure M ∩ U ⊆ M ∧ IsSubmanifold d M}

namespace ClosedSubmanifold

variable {U : Set E} {d : ℕ}

/-- The neighbourhood of `M` given by a compact set `K`, an order `k` and a function `ε`: the
submanifolds `N` for which some embedding `j` of `M` into `U`, within `ε` of the inclusion to
order `k`, has `N ∩ K = j(M) ∩ K`. -/
def basicNhd (M : ClosedSubmanifold U d) (K : Set E) (k : ℕ) (ε : M.1 → ℝ) :
    Set (ClosedSubmanifold U d) :=
  {N | ∃ j : M.1 → E, IsEmbeddingInto M.1 U j ∧ IsNearInclusion M.1 k ε j ∧
    N.1 ∩ K = range j ∩ K}

/-- The basic neighbourhoods shrink as the compact set and the order grow and the bound falls. -/
theorem basicNhd_mono {M : ClosedSubmanifold U d} {K K' : Set E} {k k' : ℕ} {ε ε' : M.1 → ℝ}
    (hK : K ⊆ K') (hk : k ≤ k') (hε : ∀ x, ε' x ≤ ε x) :
    M.basicNhd K' k' ε' ⊆ M.basicNhd K k ε := by
  rintro N ⟨j, hj, hn, hN⟩
  refine ⟨j, hj, fun x => ?_, ?_⟩
  · obtain ⟨g, hg, hgj, hb⟩ := hn x
    exact ⟨g, hg, hgj, fun i hi => (hb i (hi.trans hk)).trans_le (hε x)⟩
  · rw [← inter_eq_right.2 hK, ← inter_assoc, ← inter_assoc, hN]

/-- The topology of the submanifolds closed in `U`: a set is open when it contains, with each of
its points `M`, a neighbourhood of `M` given by a compact subset of `U`, an order and a positive
continuous function on `M`. -/
@[instance_reducible]
def topology (U : Set E) (d : ℕ) : TopologicalSpace (ClosedSubmanifold U d) where
  IsOpen s := ∀ M ∈ s, ∃ (K : Set E) (k : ℕ) (ε : M.1 → ℝ), IsCompact K ∧ K ⊆ U ∧
    Continuous ε ∧ (∀ x, 0 < ε x) ∧ M.basicNhd K k ε ⊆ s
  isOpen_univ _ _ := ⟨∅, 0, fun _ => 1, isCompact_empty, empty_subset _, continuous_const,
    fun _ => one_pos, subset_univ _⟩
  isOpen_inter s t hs ht M hM := by
    obtain ⟨K, k, ε, hK, hKU, hε, hεpos, hsub⟩ := hs M hM.1
    obtain ⟨K', k', ε', hK', hKU', hε', hεpos', hsub'⟩ := ht M hM.2
    exact ⟨K ∪ K', max k k', fun x => min (ε x) (ε' x), hK.union hK', union_subset hKU hKU',
      hε.min hε', fun x => lt_min (hεpos x) (hεpos' x), subset_inter
        ((basicNhd_mono subset_union_left (le_max_left k k') fun x => min_le_left _ _).trans hsub)
        ((basicNhd_mono subset_union_right (le_max_right k k') fun x => min_le_right _ _).trans
          hsub')⟩
  isOpen_sUnion S hS := by
    rintro M ⟨s, hs, hMs⟩
    obtain ⟨K, k, ε, hK, hKU, hε, hεpos, hsub⟩ := hS s hs M hMs
    exact ⟨K, k, ε, hK, hKU, hε, hεpos, hsub.trans (subset_sUnion_of_mem hs)⟩

end ClosedSubmanifold

/-- The space `Sub(U)` of the `d`-dimensional smooth submanifolds of `U` that are closed as
subsets of `U` and need not be compact, with the Galatius topology: a set of submanifolds is
open when, around each of its points `M`, there are a compact `K ⊆ U` and a neighbourhood `W` of
the inclusion among the embeddings of `M` into `U`, in the Whitney `C^∞` topology, such that it
contains all the submanifolds `N` with `N ∩ K = j(M) ∩ K` for an embedding `j` in `W`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.37
Convention: `U` is any subset of a real normed space, meant open in a finite-dimensional one; the passage's case is `U = V × (0,1)^n`, `d = n`. A submanifold stands for the class of the embeddings with that image. `W` runs over the basic Whitney neighbourhoods of the inclusion: the embeddings whose displacement has, at each `x`, an extension with derivatives up to order `k` below `ε x`, for `ε` positive and continuous. -/
def SubmanifoldSpace (U : Set E) (d : ℕ) : TopCat.{u} :=
  @TopCat.of (ClosedSubmanifold U d) (ClosedSubmanifold.topology U d)

end HigherBord
