import Canon.CobordismLow.Structured.Proofs.Opens.Deform

/-!
# Deformations of values defined on a part of them

A deformation of the values of fields which is defined and continuous only where a property holds
still deforms the bordisms all of whose values have that property: these are the bordisms with
fields valued in that part.

## Main definitions

* `CobordismGeneral.Values.partType D Q hQ`: the fields of a kind valued in a part.
* `CobordismGeneral.Values.ofPart`: their bordisms among those whose values have the property.

## Main results

* `CobordismGeneral.Values.isIso_ofPart`
* `CobordismGeneral.Values.isWeakEquivalence_homOfLE_valueSub_of_part`: deformation retracts.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Sub Local.Index)
open CobordismLow.Opens (fieldBord fieldBordMap value valueSub valueSub_mono atTime)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} (D : FieldType n) (Q : D.Value → Prop) (hQ : ∀ L x, Q x → Q (D.map L x))

/-- The fields of a kind with values in a part that linear maps keep. -/
def partType : FieldType n where
  Value := {x // Q x}
  topology := inferInstanceAs (TopologicalSpace {x // Q x})
  IsAdmissible W x := D.IsAdmissible W x.1
  map L x := ⟨D.map L x.1, hQ L x.1 x.2⟩
  map_id x := Subtype.ext (D.map_id x.1)
  map_congr h h' := Subtype.ext (D.map_congr h h')
  isAdmissible_map h hL := D.isAdmissible_map h hL
  continuous_map hL hv := (D.continuous_map hL (continuous_subtype_val.comp hv)).subtype_mk _

/-- The values in the part as values. -/
def partValue : C((partType D Q hQ).Value, D.Value) :=
  ⟨fun x ↦ x.1, continuous_subtype_val⟩

variable (P : D.Value → Prop)

/-- The bordisms valued in the part whose values have a property, among those whose values
have it. -/
def ofPart : (valueSub (partType D Q hQ) fun x ↦ P x.1).toDiagram ⟶ (valueSub D P).toDiagram :=
  Local.Sub.lift ((valueSub (partType D Q hQ) fun x ↦ P x.1).ι ≫
      fieldBordMap (D := partType D Q hQ) (partValue D Q hQ) fun _ _ h ↦ h)
    (valueSub D P) fun z ↦ z.2

/-- **Bordisms valued in a part are the bordisms whose values lie there.** -/
theorem isIso_ofPart (hPQ : ∀ x, P x → Q x) : IsIso (ofPart D Q hQ P) := by
  refine Local.Sub.isIso_lift ((valueSub (partType D Q hQ) fun x ↦ P x.1).ι ≫
      fieldBordMap (D := partType D Q hQ) (partValue D Q hQ) fun _ _ h ↦ h) (valueSub D P)
    (fun z ↦ z.2) (fun {d L} z z' e ↦ Subtype.ext
    (CobordismLow.Opens.fieldBordMap_injective (D := partType D Q hQ) (partValue D Q hQ)
      (fun _ _ h ↦ h) Subtype.val_injective e)) fun {d L} z hz ↦ ?_
  let τ : StructuredFamily (fieldStructure D) _ _ _ := z
  let φ : TangentField D τ.family.total := τ.str
  let ψ : TangentField (partType D Q hQ) τ.family.total :=
    { value := fun p ↦ ⟨φ.value p, hPQ _ (hz p)⟩
      continuous_value := φ.continuous_value.subtype_mk _
      isAdmissible := fun p ↦ φ.isAdmissible p }
  exact ⟨⟨⟨τ.family, ψ⟩, fun p ↦ hz p⟩, StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl⟩

/-- **A deformation retract defined on a part.** When the values with a property deform, through
admissible values with it and a stronger one, into those with the stronger one, by a family of
maps defined on these values only, the bordisms with the stronger include by a weak equivalence
into those with the weaker, at every index. -/
theorem isWeakEquivalence_homOfLE_valueSub_of_part (hPQ : ∀ x, P x → Q x)
    (v : C(I × (partType D Q hQ).Value, (partType D Q hQ).Value))
    (hv : ∀ t W (x : (partType D Q hQ).Value), D.IsAdmissible W x.1 →
      D.IsAdmissible W (atTime v t x).1)
    (h₀ : ∀ x, atTime v 0 x = x) (h₁ : ∀ x, P (atTime v 1 x).1)
    (hP : ∀ t (x : (partType D Q hQ).Value), P x.1 → P (atTime v t x).1) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE (valueSub_mono hPQ)).app d) := by
  have := isIso_ofPart D Q hQ P hPQ
  have := isIso_ofPart D Q hQ Q fun _ h ↦ h
  have h := CobordismLow.Opens.isWeakEquivalence_homOfLE_valueSub (D := partType D Q hQ)
    (P := fun x ↦ P x.1) (Q := fun x ↦ Q x.1) (fun x h ↦ hPQ _ h) v hv h₀ (fun x _ ↦ h₁ x) hP
    (fun t x _ ↦ (atTime v t x).2) d
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso ((ofPart D Q hQ P).app d)) ?_
  have e : ofPart D Q hQ P ≫ Local.Sub.homOfLE (valueSub_mono hPQ) =
      Local.Sub.homOfLE (valueSub_mono (D := partType D Q hQ) (P := fun x ↦ P x.1)
        (Q := fun x ↦ Q x.1) fun x h ↦ hPQ x.1 h) ≫ ofPart D Q hQ Q := rfl
  rw [← NatTrans.comp_app, e, NatTrans.comp_app]
  exact h.comp (isWeakEquivalence_of_isIso _)

end CobordismGeneral.Values
