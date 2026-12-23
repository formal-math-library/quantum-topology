import Canon.InfinityCat.PresentablyStableMonoidal
import Canon.Lemmas.InfinityCat.Stable.IdempotentComplete
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# Split idempotents in presentably stable symmetric monoidal infinity-categories

The homotopy category of a stable infinity-category is pretriangulated, so it has split
idempotents once the infinity-category has small colimits.

See more: Lurie, *Higher algebra*, Theorem 1.1.2.14 and Lemma 1.2.4.6.

## Main results

* `InfinityCat.isIdempotentComplete_homotopyCategory_of_isStableCategory`
* `InfinityCat.SymmetricMonoidalInfinityCategory.isIdempotentComplete_underlying`
-/

universe w u

open CategoryTheory CategoryTheory.Limits SSet

namespace InfinityCat

/-- The homotopy category of a cocomplete stable infinity-category has split idempotents. -/
theorem isIdempotentComplete_homotopyCategory_of_isStableCategory [UnivLE.{w, u}] {C : SSet.{u}}
    [SSet.Quasicategory C] (hs : SSet.IsStableCategory C) (hC : SSet.IsCocomplete.{w} C) :
    IsIdempotentComplete ((truncation 2).obj C).HomotopyCategory := by
  let := hoPreadditive hs
  let := suspensionHasShift hs
  have := hasZeroObject_hoFunctor hs.exists_zero
  have := fun n => additive_shiftFunctor_hoFunctor hs n
  let := cofiberPretriangulated hs (suspensionShiftIso hs)
  exact @isIdempotentComplete_homotopyCategory.{w, u} _ C _ ‹_› ‹_› ‹_› ‹_› ‹_› hC

namespace SymmetricMonoidalInfinityCategory

/-- A presentably stable symmetric monoidal infinity-category has split idempotents in the
homotopy category of its underlying infinity-category. -/
theorem isIdempotentComplete_underlying (A : SymmetricMonoidalInfinityCategory.{max u (w + 1)})
    (hA : A.IsPresentablyStableSymmetricMonoidal.{w}) :
    IsIdempotentComplete
      ((truncation 2).obj (underlying A.proj : SSet.{max u (w + 1)})).HomotopyCategory := by
  obtain ⟨⟨⟨_, hp⟩, -⟩, hs⟩ := hA
  exact isIdempotentComplete_homotopyCategory_of_isStableCategory.{w, max u (w + 1)} hs hp.1

end SymmetricMonoidalInfinityCategory

end InfinityCat
