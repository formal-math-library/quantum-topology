import Canon.CobordismGeneral.Values.Proofs.Pairs.Reindex
import Canon.CobordismGeneral.Values.Proofs.Targets.Truncation

/-!
# The pairs form of a truncation, read in one direction more

Maps out of diagrams read in one direction more into a complete target are maps into its
truncation. So a pairs form for the truncation is one for the target, read in one direction more,
and caps which are universal in the truncation are those with a unit in the first two of the last
three directions.

## Main results

* `CobordismGeneral.Values.IsPairsForm.of_truncation`
* `CobordismGeneral.Values.IsPairsForm.of_truncation_capClasses`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- **A pairs form for the truncation is one for the target in one direction more.** -/
theorem IsPairsForm.of_truncation {m : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1)}
    (hC : IsSymmetricMonoidalComplete C) {O B N T : Local.Diagram m} {v : O ⟶ N} {i : O ⟶ B}
    [Mono i] {a : N ⟶ T} {c : B ⟶ T} {w : v ≫ a = i ≫ c}
    {U : Set (SSet.π₀ (mapSpace B (Local.model (C ⋙ NUpleSimplicialSpace.truncation m 1))))}
    (hP : IsPairsForm w U) :
    IsPairsForm (Z := Local.model C)
      (show Functor.whiskerLeft (Slices.forgetLast m) v ≫
          Functor.whiskerLeft (Slices.forgetLast m) a =
        Functor.whiskerLeft (Slices.forgetLast m) i ≫
          Functor.whiskerLeft (Slices.forgetLast m) c by
        rw [← Functor.whiskerLeft_comp, w, Functor.whiskerLeft_comp])
      (SSet.mapπ₀ (Slices.truncationReading C B) ⁻¹' U) :=
  hP.map (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete
      (Slices.isSymmetricMonoidalComplete_truncation hC)))
    ((Functor.whiskeringLeft _ _ SSet.{0}).obj (Slices.forgetLast m))
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))
    (fun X ↦ Slices.truncationReading C X) (Slices.isWeakEquivalence_truncationReading hC)
    (fun f ↦ (Slices.precomp_truncationReading f).symm) _

/-- **The pairs form with universal caps, read in one direction more**: the chosen caps are those
with a unit when read in the first two of the last three directions. -/
theorem IsPairsForm.of_truncation_capClasses {j : ℕ}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)} (hC : IsSymmetricMonoidalComplete C)
    {O B N T : Local.Diagram (j + 2)} {v : O ⟶ N} {i : O ⟶ B} [Mono i] {a : N ⟶ T} {c : B ⟶ T}
    {w : v ≫ a = i ≫ c} (q : cubePart j Local.pairCorner ⟶ B)
    (hP : IsPairsForm w (Local.classesOver q
      (capClasses (Slices.isSymmetricMonoidalComplete_truncation hC)))) :
    IsPairsForm (Z := Local.model C)
      (show Functor.whiskerLeft (Slices.forgetLast (j + 2)) v ≫
          Functor.whiskerLeft (Slices.forgetLast (j + 2)) a =
        Functor.whiskerLeft (Slices.forgetLast (j + 2)) i ≫
          Functor.whiskerLeft (Slices.forgetLast (j + 2)) c by
        rw [← Functor.whiskerLeft_comp, w, Functor.whiskerLeft_comp])
      (Local.classesOver (Functor.whiskerLeft (Slices.forgetLast (j + 2)) q)
        (SSet.mapπ₀ (readTruncated j Local.pairCorner (Local.model C)) ⁻¹'
          unitCorners (isSymmetricMonoidalComplete_truncatedTwo_model hC))) := by
  have h := hP.of_truncation hC
  rw [← truncationReading_preimage_capClasses hC]
  have e : SSet.mapπ₀ (Slices.truncationReading C B) ⁻¹' Local.classesOver q
      (capClasses (Slices.isSymmetricMonoidalComplete_truncation hC)) =
      Local.classesOver (Functor.whiskerLeft (Slices.forgetLast (j + 2)) q)
        (SSet.mapπ₀ (Slices.truncationReading C (cubePart j Local.pairCorner)) ⁻¹'
          capClasses (Slices.isSymmetricMonoidalComplete_truncation hC)) :=
    Set.ext fun x ↦ by
      rw [Local.classesOver, Local.classesOver, Set.mem_preimage, Set.mem_preimage,
        Set.mem_preimage, Set.mem_preimage, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply,
        Slices.precomp_truncationReading]
  rwa [e] at h

end CobordismGeneral.Values
