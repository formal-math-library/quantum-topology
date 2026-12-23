import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.Stable.Octahedron
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject

/-!
# Homotopy categories of quasi-coherent sheaves over a field

Over a field of characteristic zero the homotopy categories of quasi-coherent sheaves on all
prestacks are triangulated by cofibre sequences and have small coproducts, and all pullbacks
are exact and preserve coproducts: the setting of descent of universal left adjointability.

See more: Lurie, *Higher algebra*, Theorem 1.1.2.14.

## Main results

* `DerivedGeometry.Prestack.exists_triangulated_qcohHo`: the structure.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
open InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- Quasi-coherent sheaves over a field are cocomplete. -/
theorem isCocomplete_qcoh (T : Prestack k) : SSet.IsCocomplete.{u} (QCoh T : SSet.{u + 1}) :=
  have := quasicategory_dgAlgebra k
  (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange T).2.1

/-- The homotopy categories of quasi-coherent sheaves have small coproducts. -/
theorem hasCoproducts_hoFunctor_qcoh (T : Prestack k) :
    HasCoproducts.{u} (hoFunctor.obj (QCoh T : SSet.{u + 1})) :=
  have := (isStableCategory_qcoh T).quasicategory
  DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh T)

/-- Pullbacks preserve small coproducts on homotopy categories. -/
theorem preservesCoproducts_hoFunctor_underlyingPullback {S T : Prestack k} (f : S ⟶ T)
    (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (hoFunctor.map (underlyingPullback f)).toFunctor :=
  have := (isStableCategory_qcoh S).quasicategory
  have := (isStableCategory_qcoh T).quasicategory
  DiscreteDiagram.preservesCoproducts.{u, u + 1} _ (isCocomplete_qcoh T)
    (fun _ _ => (preservesSmallColimits_iff _).1
      (preservesSmallColimits_underlyingPullback_field f) _ fun _ => ‹Small.{u} _›) J

/-- **The homotopy categories of quasi-coherent sheaves over a field of characteristic zero are
triangulated by cofibre sequences, with small coproducts, and pullbacks are exact and preserve
coproducts.** -/
theorem exists_triangulated_qcohHo :
    ∃ (hshift : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ)
      (_ : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T)))
      (_ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T)))
      (_ : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive)
      (_ : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T)))
      (_ : ∀ {S T : Prestack k} (φ : S ⟶ T), (qcohHo.map φ.op).toFunctor.CommShift ℤ),
      (∀ T : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op T))) ∧
      (∀ {S T : Prestack k} (φ : S ⟶ T), (qcohHo.map φ.op).toFunctor.IsTriangulated) ∧
      (∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))) ∧
      (∀ {S T : Prestack k} (φ : S ⟶ T) (J : Type u),
        PreservesColimitsOfShape (Discrete J) (qcohHo.map φ.op).toFunctor) ∧
      ∀ T : Prestack k,
        letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := hshift T
        ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
          (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
          ∀ K : Triangle (qcohHo.obj (op T)),
            K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K := by
  have hS := fun T : Prestack k => isStableCategory_qcoh T
  have := fun T => (hS T).quasicategory
  let _ : ∀ T : Prestack k, HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ :=
    fun T => suspensionHasShift (hS T)
  let _ : ∀ T : Prestack k, Preadditive (hoFunctor.obj (QCoh T : SSet.{u + 1})) :=
    fun T => hoPreadditive (hS T)
  have : ∀ T : Prestack k, HasZeroObject (hoFunctor.obj (QCoh T : SSet.{u + 1})) :=
    fun T => hasZeroObject_hoFunctor (hS T).exists_zero
  have : ∀ (T : Prestack k) (n : ℤ),
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) n).Additive :=
    fun T => additive_shiftFunctor_hoFunctor (hS T)
  let φ := fun T : Prestack k => suspensionShiftIso (hS T)
  let _ : ∀ T : Prestack k, Pretriangulated (hoFunctor.obj (QCoh T : SSet.{u + 1})) :=
    fun T => cofiberPretriangulated (hS T) (φ T)
  have key : ∀ {S T : Prestack k} (f : S ⟶ T),
      ∃ h : (hoFunctor.map (underlyingPullback f)).toFunctor.CommShift ℤ,
        @Functor.IsTriangulated _ _ _ _ _ _ (hoFunctor.map (underlyingPullback f)).toFunctor h
          _ _ _ _ _ _ _ _ := fun {S T} f =>
    exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
      (C := (QCoh T : SSet.{u + 1})) (D := (QCoh S : SSet.{u + 1})) (F := underlyingPullback f)
      (preservesSmallColimits_underlyingPullback_field f) (hS S).exists_zero (φ T) (φ S)
      (hS T).exists_zero
      (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh T) fun _ => inferInstance)
      (fun _ => Iff.rfl) fun _ => Iff.rfl
  choose hc ht using @key
  have hcop : ∀ T : Prestack k, HasCoproducts.{u} (hoFunctor.obj (QCoh T : SSet.{u + 1})) :=
    fun T => hasCoproducts_hoFunctor_qcoh T
  have hO : ∀ T : Prestack k,
      CategoryTheory.IsTriangulated (hoFunctor.obj (QCoh T : SSet.{u + 1})) :=
    fun T => isTriangulated_of_isCofiberTriangle (φ T) (hS T) fun _ => Iff.rfl
  exact ⟨fun T => inferInstanceAs (HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ),
    fun T => inferInstanceAs (Preadditive (hoFunctor.obj (QCoh T : SSet.{u + 1}))),
    fun T => inferInstanceAs (HasZeroObject (hoFunctor.obj (QCoh T : SSet.{u + 1}))),
    fun T n => inferInstanceAs (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) n).Additive,
    fun T => inferInstanceAs (Pretriangulated (hoFunctor.obj (QCoh T : SSet.{u + 1}))),
    fun f => hc f,
    hO, fun f => ht f, hcop, fun f J => preservesCoproducts_hoFunctor_underlyingPullback f J,
    fun T => ⟨φ T, fun _ => Iff.rfl⟩⟩

end DerivedGeometry.Prestack
