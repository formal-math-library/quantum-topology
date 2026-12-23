import Canon.Lemmas.InfinityCat.Stable.Octahedron
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# The homotopy category of a stable ∞-category is triangulated

The homotopy category of a stable ∞-category is additive; suspension gives it a shift; the cofibre
triangles are the distinguished triangles of a triangulated structure (Lurie, *Higher algebra*,
Theorem 1.1.2.14).

## Main results

* `InfinityFoundations.exists_isTriangulated_hoFunctor`
-/

universe u

open CategoryTheory CategoryTheory.Pretriangulated Simplicial Opposite
open InfinityCat

noncomputable section

namespace InfinityFoundations

/-- **The homotopy category of a stable ∞-category is triangulated.** -/
theorem exists_isTriangulated_hoFunctor (C : SSet.{u}) (hC : SSet.IsStableCategory C) :
    ∃ (_ : Limits.HasZeroObject (SSet.hoFunctor.obj C))
      (_ : Preadditive (SSet.hoFunctor.obj C)) (_ : HasShift (SSet.hoFunctor.obj C) ℤ)
      (_ : ∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj C) n).Additive)
      (_ : Pretriangulated (SSet.hoFunctor.obj C))
      (φ : SuspensionIso C (shiftFunctor (SSet.hoFunctor.obj C) (1 : ℤ))),
        IsTriangulated (SSet.hoFunctor.obj C) ∧
          ∀ T : Triangle (SSet.hoFunctor.obj C),
            T ∈ distTriang (SSet.hoFunctor.obj C) ↔ IsCofiberTriangle φ T := by
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have hadd := additive_shiftFunctor_hoFunctor hC
  refine ⟨this, inferInstance, inferInstance, hadd,
    cofiberPretriangulated hC (suspensionShiftIso hC), suspensionShiftIso hC, ?_, fun T => Iff.rfl⟩
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  exact isTriangulated_of_isCofiberTriangle (suspensionShiftIso hC) hC fun T => Iff.rfl

end InfinityFoundations
