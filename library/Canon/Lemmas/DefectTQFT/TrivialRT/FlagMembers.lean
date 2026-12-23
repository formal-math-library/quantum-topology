import Canon.DefectTQFT.TrivialRT.SphericalPoint

/-!
# The orientation of the sphere of a tetrahedron, computed

The barycentres of the proper faces of a tetrahedron are numbered below `16`, so the sign of a top
simplex of the dual of the boundary of a tetrahedron is computed on lists.

## Main results

* `DefectTQFT.DatumSphere.topValue_eq`: the sign of a top simplex, computed.
-/

noncomputable section

namespace DefectTQFT.DatumSphere

open Finset

/-- The members of a set of numbers below `16`, increasingly. -/
def members (u : Finset ℕ) : List ℕ :=
  (List.range 16).filter (· ∈ u)

/-- Sorting a set of numbers below `16`. -/
theorem sort_eq_members {u : Finset ℕ} (hu : u ⊆ range 16) : u.sort (· ≤ ·) = members u := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h h' => le_antisymm h h')
    (pairwise_sort u _) ?_ ((List.perm_ext_iff_of_nodup (sort_nodup _ _)
    (List.nodup_range.filter _)).2 fun a => ?_)
  · exact ((List.pairwise_lt_range (n := 16)).imp le_of_lt).filter _
  · simp only [mem_sort, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => ⟨mem_range.1 (hu h), h⟩, fun h => h.2⟩

/-- The list of a flag, computed. -/
def flagMembers (t : Finset ℕ) : List (Finset ℕ) → List ℕ
  | [] => []
  | s :: l => members (s \ t) ++ flagMembers s l

/-- The list of a flag of sets below `16`. -/
theorem flagList_eq_flagMembers (t : Finset ℕ) (l : List (Finset ℕ)) (h : ∀ s ∈ l, s ⊆ range 16) :
    flagList t l = flagMembers t l := by
  induction l generalizing t with
  | nil => rfl
  | cons s l ih =>
    rw [flagList, flagMembers, sort_eq_members ((sdiff_subset).trans (h s List.mem_cons_self)),
      ih s fun s' hs' => h s' (List.mem_cons_of_mem _ hs')]

/-- The orientation of a top simplex of the sphere, computed. -/
def topValue (u : Finset ℕ) : ℤˣ :=
  match (members u ++ [15]).map faceVertices with
  | [] => -1
  | s :: l => -((-1) ^ ((s.card - 1) * l.length) * (-1) ^ inversions (flagMembers ∅ (s :: l)))

theorem topValue_eq {u : Finset ℕ} (hu : u ⊆ range 16) :
    -dualOrientation (fun _ => 1) ((u.sort (· ≤ ·) ++ [15]).map faceVertices) =
      topValue u := by
  rw [topValue, sort_eq_members hu]
  have h16 : ∀ s ∈ (members u ++ [15]).map faceVertices, s ⊆ range 16 := fun s hs i hi => by
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hs
    exact mem_range.2 ((mem_range.1 (mem_filter.1 hi).1).trans (by norm_num))
  generalize (members u ++ [15]).map faceVertices = L at h16 ⊢
  cases L with
  | nil => rfl
  | cons s l => rw [dualOrientation, flagSign, listingSign, one_mul, flagList_eq_flagMembers _ _ h16]

end DefectTQFT.DatumSphere

end
