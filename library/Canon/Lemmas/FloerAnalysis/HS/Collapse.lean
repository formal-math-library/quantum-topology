/-
Seeing a domain of a triple from outside the thin band between curves and their translates.
-/
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Compactness.Compact

/-!
# Domains seen from outside a thin band

Let `T` be the surface without the curves `α` and `β`, and fix finitely many points of it, among
them a basepoint or a point of each quarter at every crossing.  Paths joining these points inside
`T` stay in a compact set, so translates `δ` of the `β` that are close enough miss them.  A domain
of `(α, β, δ)` then gives, by its values at the chosen points, a domain of `(α, β)`: this is the
comparison in Ozsváth and Szabó's proof of Proposition 9.8.

## Main results

* `FloerAnalysis.HS.exists_isCompact_joining`: the compact set of paths.
* `FloerAnalysis.HS.exists_extension`: the domain of the two families.
-/

open Set

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S]

/-- For finitely many points of an open set `T` of a locally path connected space there is a
compact subset `K` of `T` such that removing a set that misses `K` leaves those of the points
that shared a component of `T` in one component. -/
theorem exists_isCompact_joining [LocallyPathConnectedSpace S] {T Q : Set S} (hT : IsOpen T)
    (hQ : Q.Finite) (hQT : Q ⊆ T) :
    ∃ K, IsCompact K ∧ K ⊆ T ∧ Q ⊆ K ∧ ∀ D, Disjoint D K → ∀ q ∈ Q, ∀ q' ∈ Q,
      q' ∈ connectedComponentIn T q → q' ∈ connectedComponentIn (T \ D) q := by
  classical
  set P : Set (S × S) := {x | x.1 ∈ Q ∧ x.2 ∈ Q ∧ x.2 ∈ connectedComponentIn T x.1}
  have hP : P.Finite := (hQ.prod hQ).subset fun x hx => ⟨hx.1, hx.2.1⟩
  have hJ : ∀ x ∈ P, JoinedIn T x.1 x.2 := fun x hx => by
    have hc : IsPathConnected (connectedComponentIn T x.1) := by
      rw [← hT.connectedComponentIn.isConnected_iff_isPathConnected]
      exact isConnected_connectedComponentIn_iff.2 (hQT hx.1)
    exact (hc.joinedIn _ (mem_connectedComponentIn (hQT hx.1)) _ hx.2.2).mono
      (connectedComponentIn_subset T x.1)
  choose γ hγ using hJ
  have := hP.to_subtype
  refine ⟨Q ∪ ⋃ x : P, range (γ x.1 x.2), ?_, ?_, subset_union_left,
    fun D hD q hq q' hq' hqq' => ?_⟩
  · exact hQ.isCompact.union (isCompact_iUnion fun x => isCompact_range (γ x.1 x.2).continuous)
  · exact union_subset hQT (iUnion_subset fun x => range_subset_iff.2 (hγ x.1 x.2))
  · have hx : (q, q') ∈ P := ⟨hq, hq', hqq'⟩
    have hmem : range (γ (q, q') hx) ⊆ Q ∪ ⋃ x : P, range (γ x.1 x.2) :=
      (subset_iUnion (fun x : P => range (γ x.1 x.2)) ⟨(q, q'), hx⟩).trans subset_union_right
    refine (isPreconnected_range (γ (q, q') hx).continuous).subset_connectedComponentIn
      ⟨0, (γ (q, q') hx).source⟩ ?_ ⟨1, (γ (q, q') hx).target⟩
    exact fun z hz => ⟨range_subset_iff.2 (hγ _ hx) hz,
      fun hzD => disjoint_left.1 hD hzD (hmem hz)⟩

/-- If the points of `Q` meet every component of `T` and points of `Q` in one component of `T`
stay in one component of `T \ D`, then a function constant on the components of `T \ D` agrees on
`Q` with one constant on those of `T`. -/
theorem exists_extension {T D Q : Set S} {γ : Type*} [Inhabited γ] (f : S → γ)
    (hQ : ∀ x ∈ T, (connectedComponentIn T x ∩ Q).Nonempty)
    (hQT : Q ⊆ T)
    (hjoin : ∀ q ∈ Q, ∀ q' ∈ Q, q' ∈ connectedComponentIn T q →
      q' ∈ connectedComponentIn (T \ D) q)
    (hf : ∀ u ∈ T \ D, ∀ v ∈ connectedComponentIn (T \ D) u, f v = f u) :
    ∃ g : S → γ, EqOn g f Q ∧ (∀ x ∈ T, ∀ y ∈ connectedComponentIn T x, g y = g x) ∧
      ∀ x ∈ T, ∃ q ∈ Q, g x = f q := by
  classical
  refine ⟨fun x => if h : (connectedComponentIn T x ∩ Q).Nonempty then f h.some else default,
    fun q hq => ?_, fun x hx y hy => ?_, fun x hx => ⟨_, (hQ x hx).some_mem.2, dif_pos (hQ x hx)⟩⟩
  · have h : (connectedComponentIn T q ∩ Q).Nonempty := ⟨q, mem_connectedComponentIn (hQT hq), hq⟩
    simp only [dif_pos h]
    have hj := hjoin q hq _ h.some_mem.2 h.some_mem.1
    exact hf q (connectedComponentIn_nonempty_iff.1 ⟨_, hj⟩) _ hj
  · simp only [connectedComponentIn_eq hy]

end FloerAnalysis.HS
