import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentSmall
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoverPoints
import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohColimits

/-!
# Coherent sheaves on a covered prestack form a small set up to isomorphism

Over a field of characteristic zero the homotopy categories of quasi-coherent sheaves and of
modules are triangulated and evaluations are exact, and evaluations at a finite cover by affine
opens detect zero.  So the coherent sheaves are few as soon as these evaluations have fully
faithful right adjoints that commute on zero objects.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.1.

## Main results

* `DerivedGeometry.Prestack.locallySmall_and_exists_small_coherentObjects`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
  InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k} {κ : Type w} [Finite κ]
  {y : κ → (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  {r : ∀ i, hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}) ⥤
    hoFunctor.obj (QCoh Z : SSet.{u + 1})}
  [∀ i, (r i).Full] [∀ i, (r i).Faithful]
  (adj : ∀ i, (hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor ⊣ r i)
  (hy : ∀ i, IsAffineOpenPoint Z (y i).1.1)
  (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
    ∃ i, Nonempty (Edge (y i).1.1 x))
  (hker : ∀ i j X, IsZero ((hoFunctor.map (underlyingEvaluation Z (y j))).toFunctor.obj X) →
    IsZero ((hoFunctor.map (underlyingEvaluation Z (y j))).toFunctor.obj
      ((r i).obj ((hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.obj X))))

include adj hy hcov hker

/-- Quasi-coherent sheaves have small morphism sets and coherent sheaves are few, given adjoints
to the evaluations at a finite cover by affine opens. -/
theorem locallySmall_and_exists_small_coherentObjects :
    LocallySmall.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ∧
      ∃ (ι : Type u) (g : ι → (coherentSheaves Z) _⦋0⦌),
        ∀ s ∈ coherentObjects Z, ∃ i, Nonempty (hoObj (g i).1 ≅ hoObj s) := by
  let _ : Algebra ℚ k := DivisionRing.toRatAlgebra
  have hZ := isStableCategory_qcoh Z
  have hM := fun i =>
    isStableCategory_underlying_modProj (v := (dgPoints.algebra Z).app _ (y i))
  have := hZ.quasicategory
  have := fun i => (hM i).quasicategory
  let _ := suspensionHasShift hZ
  let _ := hoPreadditive hZ
  have := hasZeroObject_hoFunctor hZ.exists_zero
  have := additive_shiftFunctor_hoFunctor hZ
  let _ := cofiberPretriangulated hZ (suspensionShiftIso hZ)
  let _ := fun i => suspensionHasShift (hM i)
  let _ := fun i => hoPreadditive (hM i)
  have := fun i => hasZeroObject_hoFunctor (hM i).exists_zero
  have := fun i => additive_shiftFunctor_hoFunctor (hM i)
  let _ := fun i => cofiberPretriangulated (hM i) (suspensionShiftIso (hM i))
  choose _ hex using fun i => exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (preservesSmallColimits_underlyingEvaluation Z (y i)) (hM i).exists_zero
    (suspensionShiftIso hZ) (suspensionShiftIso (hM i)) hZ.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Z) fun _ => inferInstance)
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  have := hex
  have hzero := isZero_of_isZero_evaluation (isEquivalence_toAnimated k) hy hcov
  exact ⟨locallySmall_qcoh_of_cover adj hzero hker,
    exists_small_coherentObjects_of_cover adj hzero hker hy⟩

end DerivedGeometry.Prestack

end
