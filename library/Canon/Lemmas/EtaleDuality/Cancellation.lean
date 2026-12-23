import Canon.Lemmas.CategoryTheory.Abelian.NoetherianSerre
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Cancellation in derived categories

In a derived category an object whose cohomology objects are noetherian is not isomorphic to its sum
with a nonzero object.

## Main results

* `EtaleDuality.isZero_of_iso_biprod`: the theorem.
-/

open CategoryTheory Limits DerivedCategory

namespace EtaleDuality

/-- An object whose cohomology objects are noetherian is not isomorphic to its sum with a nonzero
object. -/
theorem isZero_of_iso_biprod {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {K C : DerivedCategory A} (hK : ∀ n, IsNoetherianObject ((homologyFunctor A n).obj K))
    (e : K ≅ K ⊞ C) : IsZero C := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have : IsIso (0 : C ⟶ C) := (isIso_iff _ _).2 fun n ↦ by
    have := hK n
    have := preservesBinaryBiproduct_of_preservesBiproduct (homologyFunctor A n) K C
    have h : IsZero ((homologyFunctor A n).obj C) := CategoryTheory.isZero_of_iso_biprod
      ((homologyFunctor A n).mapIso e ≪≫ (homologyFunctor A n).mapBiprod K C)
    exact ⟨0, h.eq_of_src _ _, h.eq_of_src _ _⟩
  rw [← IsIso.hom_inv_id (0 : C ⟶ C), zero_comp]

end EtaleDuality
