import Canon.CobordismGeneral.Values.Proofs.Reverse.Family
import Canon.CobordismGeneral.Values.Proofs.Reverse.Index

/-!
# Bordisms with one time reversed

Reflecting one time identifies the diagram of bordisms with fields with the diagram opposite in
that direction, when reflecting twice gives back the values.

## Main definitions

* `CobordismGeneral.Values.timeReversal i`: the map to the opposite diagram.
* `CobordismGeneral.Values.timeReversalIso i`: the isomorphism.

## Main results

* `CobordismGeneral.Values.timeReversal_timeReversal`: reversing twice.
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (fieldBord fieldBord_map_apply)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} (i : Fin n) {D : FieldType n}

/-- An identity of interval indices is its own conjugate. -/
theorem isReversedIndex_id {k : Fin n → ℕ} :
    IsReversedIndex (i := i) (fun j ↦ (OrderHom.id : Fin (k j + 1) →o Fin (k j + 1)))
      (fun _ ↦ OrderHom.id) :=
  ⟨fun r ↦ (Fin.rev_rev r).symm, fun _ _ ↦ rfl⟩

/-- The interval maps of a reversed map of indices are conjugated. -/
theorem isReversedIndex_revIndex {d d' : Local.Index n} (u : d ⟶ d') :
    IsReversedIndex (i := i) (k' := fun j ↦ (d'.2.unop j).len)
      (fun j ↦ (u.2.unop j).toOrderHom) (fun j ↦ (((revIndex i).map u).2.unop j).toOrderHom) where
  self r := by
    change (revMap i u.2.unop i).toOrderHom r = _
    rw [revMap_self]
    rfl
  of_ne j h := by
    change (revMap i u.2.unop j).toOrderHom = _
    rw [revMap_of_ne i _ h]

/-- **Reflecting one time**, as a map to the bordisms opposite in that direction. -/
def timeReversal : fieldBord D ⟶ revIndex i ⋙ fieldBord D where
  app d :=
    { app := fun L ↦ ↾fun σ ↦ reverseStructured i σ
      naturality := fun L L' f ↦ by
        ext σ
        exact reverseStructured_reindex i (b := L.unop) σ some (isReversedIndex_id i) f.unop }
  naturality d d' u := by
    ext L σ
    refine Eq.trans ?_ (fieldBord_map_apply ((revIndex i).map u) _).symm
    exact (congrArg (reverseStructured i) (fieldBord_map_apply u σ)).trans
      (reverseStructured_reindex i (b := L.unop) σ _ (isReversedIndex_revIndex i u) (𝟙 _))

/-- Reversing twice gives back the bordisms, when reflecting twice gives back values. -/
theorem timeReversal_timeReversal
    (hD : ∀ x : D.Value, D.map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n)
      (D.map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n) x) = x)
    {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (σ : ((fieldBord D).obj d).obj L) :
    ((timeReversal i).app d).app L (((timeReversal i).app d).app L σ) = σ :=
  reverseStructured_reverseStructured i hD σ

/-- **The bordisms are isomorphic to those opposite in one direction.** -/
def timeReversalIso
    (hD : ∀ x : D.Value, D.map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n)
      (D.map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n) x) = x) :
    fieldBord D ≅ revIndex i ⋙ fieldBord D :=
  NatIso.ofComponents
    (fun d ↦
      { hom := (timeReversal i).app d
        inv := (timeReversal i).app d
        hom_inv_id := by
          ext L σ
          exact timeReversal_timeReversal i hD σ
        inv_hom_id := by
          ext L σ
          exact timeReversal_timeReversal i hD σ })
    fun u ↦ (timeReversal i).naturality u

end CobordismGeneral.Values
