/-
The induced orientation of the boundary of a simplex, in every dimension.
-/
import Canon.Lemmas.Checks.DualCellOrientation

/-!
# The boundary orientation of a simplex

Let the simplex on the vertices `0, …, n + 1` be oriented by a sign. A listing of a facet is
positive for the induced orientation when the listing of the simplex that puts the omitted vertex
first is positive. The edge from the omitted vertex to the facet points outwards, so this is the
orientation of the boundary with the outward normal first.

## Main result

* `Checks.BoundaryOrientation.simplexBoundaryOrientation_ofFn_succ`: the sign of a listing of a
  facet is that of the listing of the simplex that starts with the omitted vertex.
-/

open Finset DefectTQFT

namespace Checks.BoundaryOrientation

/-- The sign of a listing of a facet of the simplex is the sign of the listing of the whole simplex
that begins with the omitted vertex. -/
theorem simplexBoundaryOrientation_ofFn_succ (n : ℕ) (ε : ℤˣ) (f : Equiv.Perm (Fin (n + 2))) :
    simplexBoundaryOrientation n ε (List.ofFn fun k : Fin (n + 1) => f k.succ) =
      ε * Equiv.Perm.sign f := by
  have hset : (List.ofFn fun k : Fin (n + 1) => f k.succ).toFinset = {f 0}ᶜ := by
    ext x
    simp only [List.mem_toFinset, List.mem_ofFn, mem_compl, mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩ h
      exact Fin.succ_ne_zero k (f.injective h)
    · intro h
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 fun h' : f.symm x = 0 => h (by simp [← h'])
      exact ⟨k, by simp [hk]⟩
  have hnd : (List.ofFn fun k : Fin (n + 1) => f k.succ).Nodup :=
    List.nodup_ofFn.2 (f.injective.comp (Fin.succ_injective _))
  have hcount : (List.ofFn fun k : Fin (n + 1) => f k.succ).countP
      (fun b => decide (b < f 0)) = (f 0 : ℕ) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
      List.toFinset_filter, hset, ← Fin.card_Iio (f 0)]
    congr 1
    ext x
    simp +contextual [ne_of_lt]
  rw [← DualCellOrientation.neg_one_pow_inversions_perm, List.ofFn_succ (f := f), inversions,
    simplexBoundaryOrientation, hset, hcount]
  simp

end Checks.BoundaryOrientation
