import Canon.CobordismGeneral.Values.Proofs.Pairs.Reindex
import Canon.CobordismGeneral.Values.Proofs.Reverse.Maps
import Canon.CobordismGeneral.Values.Proofs.Reverse.Subdiagrams

/-!
# The pairs form with one time reflected

A pairs form of framed bordisms in the target read backwards in one direction gives one in the
target for the reflected cap, the chosen components being those read backwards.

## Main definitions

* `CobordismGeneral.Values.revCap i`, `revCapBoundary i`: the reflected cap and boundary.

## Main results

* `CobordismGeneral.Values.IsPairsForm.reverse`: **the pairs form with one time reflected.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat Canon.Bordism CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (regularSub)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} (i : Fin (n + 1)) {r : ℕ}

/-- The frames reflected in one time are frames. -/
def frameReversal :
    fieldBord (frameType (n + 1) r) ≅ revIndex i ⋙ fieldBord (frameType (n + 1) r) :=
  timeReversalIso i (map_reflectTimes_frameType i r)

/-- The frames without critical points reflected in one time are such frames. -/
def regularReversal :
    (regularSub (fieldStructure (frameType (n + 1) r))).toDiagram ≅
      revIndex i ⋙ (regularSub (fieldStructure (frameType (n + 1) r))).toDiagram :=
  @asIso _ _ _ _ (timeReversalRegular i)
    (isIso_timeReversalRegular i (map_reflectTimes_frameType i r))

variable {O B : Local.Diagram (n + 1)}

/-- A cap with one time reflected. -/
def revCap (c : B ⟶ fieldBord (frameType (n + 1) r)) :
    revIndex i ⋙ B ⟶ fieldBord (frameType (n + 1) r) :=
  Functor.whiskerLeft (revIndex i) c ≫ (frameReversal i).inv

/-- A boundary with one time reflected. -/
def revCapBoundary (v : O ⟶ (regularSub (fieldStructure (frameType (n + 1) r))).toDiagram) :
    revIndex i ⋙ O ⟶ (regularSub (fieldStructure (frameType (n + 1) r))).toDiagram :=
  Functor.whiskerLeft (revIndex i) v ≫ (regularReversal i).inv

/-- The reflections of all frames and of those without critical points agree. -/
theorem regularReversal_inv_ι :
    (regularReversal i).inv ≫ (regularSub (fieldStructure (frameType (n + 1) r))).ι =
      Functor.whiskerLeft (revIndex i) (regularSub (fieldStructure (frameType (n + 1) r))).ι ≫
        (frameReversal i).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact (timeReversalSub_ι i (regularSub (fieldStructure (frameType (n + 1) r)))
    (regularSub (fieldStructure (frameType (n + 1) r))) fun _ h ↦ isRegular_reverseFamily i h).symm

/-- The reflected boundary is that of the reflected cap. -/
theorem revCapBoundary_ι {v : O ⟶ (regularSub (fieldStructure (frameType (n + 1) r))).toDiagram}
    {ι : O ⟶ B} {c : B ⟶ fieldBord (frameType (n + 1) r)}
    (w : v ≫ (regularSub (fieldStructure (frameType (n + 1) r))).ι = ι ≫ c) :
    revCapBoundary i v ≫ (regularSub (fieldStructure (frameType (n + 1) r))).ι =
      Functor.whiskerLeft (revIndex i) ι ≫ revCap i c := by
  rw [revCapBoundary, Category.assoc, regularReversal_inv_ι, revCap, ← Category.assoc,
    ← Category.assoc, ← Functor.whiskerLeft_comp, w, Functor.whiskerLeft_comp]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- **The pairs form with one time reflected**: from the reversed target to the target. -/
theorem IsPairsForm.reverse (hC : IsSymmetricMonoidalComplete C)
    {v : O ⟶ (regularSub (fieldStructure (frameType (n + 1) r))).toDiagram} {ι : O ⟶ B} [Mono ι]
    {c : B ⟶ fieldBord (frameType (n + 1) r)}
    {w : v ≫ (regularSub (fieldStructure (frameType (n + 1) r))).ι = ι ≫ c}
    {U : Set (SSet.π₀ (mapSpace B (Local.model ((revTarget i).obj C))))}
    (hP : IsPairsForm w U) :
    IsPairsForm (Z := Local.model C) (revCapBoundary_ι i w)
      (SSet.mapπ₀ (revReading i C B) ⁻¹' U) := by
  let F := (Functor.whiskeringLeft (Local.Index (n + 1)) (Local.Index (n + 1)) SSet.{0}).obj
    (revIndex i)
  have : Mono (F.map ι) := Canon.mono_whiskerLeft (F := revIndex i) ι inferInstance
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have h := hP.map (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete
      (isSymmetricMonoidalComplete_revTarget i hC))) F hF (revReading i C)
    (isWeakEquivalence_revReading i C hC) (fun f ↦ (precomp_revReading i C f).symm)
    (by rw [← F.map_comp, w, F.map_comp])
  exact h.of_iso hF (regularReversal i).symm (frameReversal i).symm
    (regularReversal_inv_ι i).symm rfl rfl _

end CobordismGeneral.Values
