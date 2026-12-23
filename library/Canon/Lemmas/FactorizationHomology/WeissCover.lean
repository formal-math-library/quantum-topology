/-
Weiss covers as covers of the powers of an open set.
-/
import Canon.AlgebraicTopology.Quasicategory.Shape
import Canon.AlgebraicTopology.TQFT.FactorizationHomology.Skein
import Canon.Published2.WeissBasis

/-!
# Weiss covers

Open subsets of an open set `U` form a Weiss cover when every finite set of points of `U` lies in
one of them.  Equivalently, their `n`-th powers cover the `n`-th power of `U`, for every `n`.  The
library has this notion for indexed families and for sets of subsets, and the two agree.
-/

open Set

namespace TopologicalSpace.Opens

universe u

variable {X : Type u} [TopologicalSpace X] {ι : Type u} {U : Opens X} {V : ι → Opens X}

/-- **A Weiss cover is a cover of all powers**: open subsets of `U` form a Weiss cover of `U` exactly
when for every `n` their `n`-th powers cover the `n`-th power of `U`. -/
theorem isWeissCover_iff_iUnion_pi (hV : ∀ i, V i ≤ U) : U.IsWeissCover V ↔
    ∀ n, ⋃ i, univ.pi (fun _ : Fin n => (V i : Set X)) = univ.pi fun _ => (U : Set X) := by
  classical
  refine ⟨fun h n => (iUnion_subset fun i => pi_mono fun _ _ => hV i).antisymm fun x hx => ?_,
    fun h => ⟨hV, fun s hs => ?_⟩⟩
  · obtain ⟨i, hi⟩ := h.2 (Finset.univ.image x) (by simpa [subset_def] using hx)
    exact mem_iUnion.2 ⟨i, fun j _ => hi (by simp)⟩
  · have hx : (fun j => (s.equivFin.symm j : X)) ∈ univ.pi fun _ : Fin s.card => (U : Set X) :=
      fun j _ => hs (s.equivFin.symm j).2
    rw [← h] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, fun x hx => by simpa using hi (s.equivFin ⟨x, hx⟩) trivial⟩

/-- The members of a Weiss cover form a Weiss cover as a set of subsets. -/
theorem isWeissCover_iff_range : U.IsWeissCover V ↔
    Published2.WeissBasis.IsWeissCover (range fun i => (V i : Set X)) U := by
  refine and_congr ?_ ⟨fun h S hS hSU => ?_, fun h s hs => ?_⟩
  · simp only [forall_mem_range, (V _).isOpen, true_and]
    rfl
  · simpa using h hS.toFinset (by simpa using hSU)
  · simpa using h s s.finite_toSet hs

/-- The Weiss covers of the whole space. -/
theorem isWeissCover_top_iff_range : (⊤ : Opens X).IsWeissCover V ↔
    TopologicalSpace.IsWeissCover (range fun i => (V i : Set X)) :=
  and_congr (by simp [Opens.isOpen]) (by simp)

end TopologicalSpace.Opens
