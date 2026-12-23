/-
Objects that are dualizable in the top degree are the fully dualizable ones.
-/
import Canon.CobordismLurie.DualizablePart.Proofs
import Canon.HigherCat.KDualizableObject
import Canon.Lemmas.HigherCat.FullyDualizablePart
import Canon.Lemmas.HigherCat.GammaMono
import Canon.Lemmas.HigherFusion.GappedBoundary.DualizableDuals

/-!
# Objects of a symmetric monoidal `(∞, n)`-category that lie in a subcategory with duals

Douglas, Schommer-Pries and Snyder call an object `n`-dualizable when it lies in a symmetric
monoidal subcategory with duals; Lurie calls it fully dualizable when it comes from an object of the
universal symmetric monoidal category with duals over the given one. In every symmetric monoidal
`(∞, n)`-category the two agree, because the universal category with duals is a subcategory. For
`n = 3` these are also the objects of the fully dualizable part.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace Checks.DualizableObjects

/-- **Dualizable objects.** An object of a symmetric monoidal `(∞, n)`-category lies in a symmetric
monoidal subcategory with duals exactly when it is fully dualizable. -/
theorem isKDualizableObject_iff_isFullyDualizable {n : ℕ} (hn : 1 ≤ n)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hA : IsSymmetricMonoidalComplete A)
    (x : (A.obj (1 : ℕ)).Obj) : IsKDualizableObject n A x ↔ IsFullyDualizable A x := by
  refine ⟨fun ⟨D, ι, d, _, hD, hDn, he⟩ => ⟨D, ι, d, hD, hDn, he⟩, fun h => ?_⟩
  obtain ⟨D, ι, hD, hDd, -, hι, hx⟩ :=
    CobordismLurie.exists_universal_part_with_duals_proved n hn A hA
  obtain ⟨d, hd⟩ := (hx x).2 h
  exact ⟨D, ι, d, (mono_iff_injective_app ι).2 fun m k l => (hι m k).1 l, hD.1, hDd, hd⟩

/-- **The fully dualizable part.** The objects of the fully dualizable part of a symmetric monoidal
3-category are exactly its 3-dualizable objects. -/
theorem isKDualizableObject_iff_of_isFullyDualizablePart
    {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A} (h : IsFullyDualizablePart ι)
    (x : (A.obj (1 : ℕ)).Obj) :
    IsKDualizableObject 3 A x ↔
      ∃ d, ((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d = x := by
  have key := fun B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 =>
    HigherFusion.isFullyDualizableCategory_iff_complete_and_hasDuals B (by decide)
  rw [isKDualizableObject_iff_isFullyDualizable (by decide) h.1 x]
  constructor
  · intro hx
    obtain ⟨D', ι', hD, hDd, -, hι, hx'⟩ :=
      CobordismLurie.exists_universal_part_with_duals_proved 3 (by decide) A h.1
    obtain ⟨d, hd⟩ := (hx' x).2 hx
    obtain ⟨κ, rfl⟩ := h.2.2 D' ι' ⟨hι, (key D').2 ⟨hD, hDd⟩⟩
    exact ((h.2.1.isComponentInclusion (1 : ℕ) _).mem_range_of_π₀_eq
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (h.1.2 (1 : ℕ)) _ _).1 hd)).1
        ⟨((κ.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d, rfl⟩
  · rintro ⟨d, rfl⟩
    have hD := (key D).1 h.2.1.2
    exact ⟨D, ι, d, hD.1.1, hD.2, IsEquivalentObj.refl _ _⟩

end Checks.DualizableObjects
