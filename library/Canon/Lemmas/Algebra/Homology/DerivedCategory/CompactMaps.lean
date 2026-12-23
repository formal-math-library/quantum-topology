import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeGenerator
import Canon.Lemmas.CategoryTheory.Triangulated.CompactMaps

/-!
# Maps out of compact complexes

## Main results

* `DerivedCategory.exists_forall_isLE_hom_eq_zero`: a compact complex of modules has no maps to
  complexes in low degrees.
-/

universe w' u

open CategoryTheory Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- **Compact complexes of modules** have no maps to complexes in low degrees. -/
theorem exists_forall_isLE_hom_eq_zero {K : DerivedCategory (ModuleCat.{u} R)}
    (hK : factorsFiniteSums.{u} _ K) : ∃ n : ℤ, ∀ N : DerivedCategory (ModuleCat.{u} R),
      N.IsLE n → ∀ f : K ⟶ N, f = 0 := by
  have h (Z : DerivedCategory (ModuleCat.{u} R)) (hZ : TStructure.t.le (-1) Z)
      (f : (singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ Z) : f = 0 := by
    have hZ : Z.IsLE (-1) := ⟨hZ⟩
    have h := isZero_of_isLE Z (-1) 0 (by lia)
    obtain ⟨g, -, hg⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of R R) (Y := Z) 0
    exact (hg f (h.eq_of_tgt _ _)).trans (hg 0 (h.eq_of_tgt _ _)).symm
  obtain ⟨n, hn⟩ := TStructure.t.exists_forall_le_eq_zero (fun _ : PUnit.{u + 1} =>
    (singleFunctor _ 0).obj (ModuleCat.of R R)) (fun _ => factorsFiniteSums_free)
    (fun X hX => isZero_of_free_shift (hX .unit)) (fun _ => ⟨-1, h⟩) hK
  exact ⟨n, fun N hN => hn N hN.le⟩

end DerivedCategory
