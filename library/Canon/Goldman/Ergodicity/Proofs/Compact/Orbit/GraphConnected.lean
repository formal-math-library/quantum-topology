/-
Crosses in finite products of preconnected sets.
-/
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Crosses

In a finite product of preconnected sets the points with all coordinates but one in given
non-empty parts form a preconnected set.  The fibres of the tuple of lifted commutators on the
representations with at most one exceptional handle are of this form.

## Main results

* `Goldman.CompactErgodicity.Orbit.isPreconnected_pi_cross`: crosses are preconnected.
-/

open Set

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

/-- In a product of preconnected sets the points with at most one coordinate outside given
non-empty parts form a preconnected set. -/
theorem isPreconnected_pi_cross {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {F O : ∀ i, Set (X i)} (hF : ∀ i, IsPreconnected (F i))
    (hO : ∀ i, O i ⊆ F i) (hne : ∀ i, (O i).Nonempty) :
    IsPreconnected {x ∈ univ.pi F | ∃ i, ∀ j, j ≠ i → x j ∈ O j} := by
  classical
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact Set.Subsingleton.isPreconnected fun x _ y _ => funext fun i => hι.elim i
  choose b hb using hne
  set S := {x ∈ univ.pi F | ∃ i, ∀ j, j ≠ i → x j ∈ O j} with hS
  have hbS : b ∈ S := ⟨fun i _ => hO i (hb i), i₀, fun j _ => hb j⟩
  -- one coordinate may be moved through its whole set when the others are in the parts
  have hmove : ∀ y ∈ univ.pi F, ∀ i, (∀ j, j ≠ i → y j ∈ O j) → ∀ a ∈ F i,
      Function.update y i a ∈ connectedComponentIn S y := fun y hy i hi a ha => by
    refine ((hF i).image (Function.update y i)
      (continuous_const.update i continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y i, hy i (mem_univ _), Function.update_eq_self i y⟩ ?_ ⟨a, ha, rfl⟩
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨fun j _ => ?_, i, fun j hj => by rw [Function.update_of_ne hj]; exact hi j hj⟩
    rcases eq_or_ne j i with rfl | hj
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hj]; exact hy j (mem_univ _)
  -- all coordinates are brought to the base point one after the other
  have hbase : ∀ y, (∀ j, y j ∈ O j) → y ∈ connectedComponentIn S b := fun y hy => by
    suffices h : ∀ s : Finset ι, s.piecewise y b ∈ connectedComponentIn S b by
      simpa using h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using mem_connectedComponentIn hbS
    | insert i s hi ih =>
      have hz : ∀ j, s.piecewise y b j ∈ O j := fun j => by
        by_cases hj : j ∈ s <;> simp [hj, hy j, hb j]
      rw [Finset.piecewise_insert, connectedComponentIn_eq ih]
      exact hmove _ (fun j _ => hO j (hz j)) i (fun j _ => hz j) _ (hO i (hy i))
  have hall : S ⊆ connectedComponentIn S b := fun x hx => by
    obtain ⟨hxF, i, hi⟩ := hx
    have h1 : Function.update x i (b i) ∈ connectedComponentIn S b := hbase _ fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; exact hb j
      · rw [Function.update_of_ne hj]; exact hi j hj
    rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq (hmove x hxF i hi _ (hO i (hb i)))]
    exact mem_connectedComponentIn ⟨hxF, i, hi⟩
  have heq : connectedComponentIn S b = S :=
    Subset.antisymm (connectedComponentIn_subset S b) hall
  exact heq ▸ isPreconnected_connectedComponentIn

end Goldman.CompactErgodicity.Orbit
