import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.CobordismGeneral.Values.Proofs.Overlap.Band
import Canon.CobordismLow.Structured.Proofs.Frames.OverEmpty

/-!
# The tilted products over no last times

Bordisms all of whose values have an impossible property are bordisms with fields without values,
which the diagram without simplices models locally.  So every target sees the tilted products over
the empty set as an equivalence.

## Main results

* `CobordismGeneral.Values.exists_isLocal_emptyDiagram`: the local map from no simplices.
* `CobordismGeneral.Values.isWeakEquivalence_precomp_bandPart_empty`: the equivalence.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord valueSub value fieldBordMap)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

open Slices (LastTimes slicedType)

/-- The diagram without simplices. -/
abbrev emptyDiagram {N : ℕ} (F : CobordismLow.Local.Diagram N) : CobordismLow.Local.Diagram N :=
  (CobordismLow.Local.Sub.empty F).toDiagram

/-- The diagram without simplices has none. -/
theorem isEmpty_emptyDiagram {N : ℕ} (F : CobordismLow.Local.Diagram N)
    (d : CobordismLow.Local.Index N) (L : SimplexCategoryᵒᵖ) :
    IsEmpty (((emptyDiagram F).obj d).obj L) :=
  ⟨fun z ↦ z.2⟩

variable {n : ℕ} (D : FieldType n) {P : D.Value → Prop}

/-- The kind of fields with the values having a property, none of them admissible: for an
impossible property, fields without values. -/
def withoutValues (P : D.Value → Prop) : FieldType n where
  Value := {x : D.Value // P x}
  topology := inferInstance
  IsAdmissible _ _ := False
  map _ x := x
  map_id _ := rfl
  map_congr h := h.elim
  isAdmissible_map h := h.elim
  continuous_map _ hv := hv

/-- Bordisms all of whose values have an impossible property receive a local map from the diagram
without simplices. -/
theorem exists_isLocal_emptyDiagram (hP : ∀ x, ¬ P x) :
    ∃ α : emptyDiagram (fieldBord D) ⟶ (valueSub D P).toDiagram,
      CobordismLow.Local.IsLocal α := by
  have : IsEmpty (withoutValues D P).Value := ⟨fun x ↦ hP _ x.2⟩
  let v : C((withoutValues D P).Value, D.Value) := ⟨fun x ↦ x.1, continuous_subtype_val⟩
  let incl : fieldBord (withoutValues D P) ⟶ (valueSub D P).toDiagram :=
    CobordismLow.Local.Sub.lift (fieldBordMap v fun _ _ h ↦ (h : False).elim) (valueSub D P)
      fun {_ _} τ p ↦ isEmptyElim ((τ.2 : TangentField (withoutValues D P) _).value p)
  have : IsIso incl := CobordismLow.Local.Sub.isIso_lift _ _ _
    (fun {_ _} ↦ CobordismLow.Opens.fieldBordMap_injective _ _ Subtype.val_injective)
    fun {d L} z hz ↦ ⟨⟨z.1, ({
      value := fun p ↦ (hP _ (hz p)).elim
      continuous_value := continuous_of_const fun p ↦ (hP _ (hz p)).elim
      isAdmissible := fun p ↦ (hP _ (hz p)).elim } : TangentField (withoutValues D P) _)⟩,
      StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ (hP _ (hz ⟨p, hp'⟩)).elim⟩
  let j : emptyDiagram (fieldBord D) ⟶ fieldBord (withoutValues D P) :=
    { app := fun d ↦
        { app := fun L ↦ ↾fun z ↦ ((isEmpty_emptyDiagram _ d L).false z).elim
          naturality := fun L _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
            ((isEmpty_emptyDiagram _ _ L).false z).elim }
      naturality := fun d _ _ ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        ((isEmpty_emptyDiagram _ d L).false z).elim }
  exact ⟨j ≫ incl, (CobordismLow.isLocal_fieldBord_of_isEmpty j (isEmpty_emptyDiagram _)).comp
    (CobordismLow.Local.isLocal_of_isIso incl)⟩

variable {k : ℕ} (ε : ℝ) (h : ε ≠ 0)

/-- **The tilted products over the empty set** are seen as an equivalence by complete targets. -/
theorem isWeakEquivalence_precomp_bandPart_empty
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1)} (hT : IsSymmetricMonoidalComplete T) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (bandPart ε h (∅ : Set (Fin (k + 1) → ℝ))) (CobordismLow.Local.model T)) := by
  obtain ⟨α, hα⟩ := exists_isLocal_emptyDiagram (slicedType k)
    (P := fun x ↦ x.2.1 ∈ (∅ : Set (Fin (k + 1) → ℝ))) fun _ hx ↦ hx
  obtain ⟨β, hβ⟩ := exists_isLocal_emptyDiagram (slicedType (k + 1))
    (P := fun x ↦ x.2.1 ∈ bandSet (∅ : Set (Fin (k + 1) → ℝ))) fun _ hx ↦ hx
  let A := Functor.whiskerLeft (Slices.forgetLast k) α
  let ι : Slices.forgetLast k ⋙ emptyDiagram (fieldBord (slicedType k)) ⟶
      emptyDiagram (fieldBord (slicedType (k + 1))) :=
    { app := fun d ↦
        { app := fun L ↦ ↾fun z ↦ ((isEmpty_emptyDiagram _ _ L).false z).elim
          naturality := fun L _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
            ((isEmpty_emptyDiagram _ _ L).false z).elim }
      naturality := fun d _ _ ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        ((isEmpty_emptyDiagram _ _ L).false z).elim }
  have : IsIso ι := CobordismLow.Local.Sub.isIso_of_isEmpty ι
    (fun _ _ ↦ isEmpty_emptyDiagram _ _ _) (isEmpty_emptyDiagram _)
  have e : A ≫ bandPart ε h ∅ = ι ≫ β := by
    ext d L z
    exact ((isEmpty_emptyDiagram _ _ L).false z).elim
  have hTt := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hT
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (Slices.isWeakEquivalence_precomp_forgetLast hα hT)).1 ?_
  rw [← Canon.mapSpace.precomp_comp]
  exact (congrArg (fun u ↦ Canon.IsWeakEquivalence
    (mapSpace.precomp u (CobordismLow.Local.model T))) e).mpr
      (((CobordismLow.Local.isLocal_of_isIso ι).comp hβ).isWeakEquivalence hTt)

end CobordismGeneral.Values
