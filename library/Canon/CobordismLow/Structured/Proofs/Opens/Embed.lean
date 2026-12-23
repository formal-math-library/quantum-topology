import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Fields with values in an embedded space of values

Let a map of values embed the values of one kind of fields in those of another so that admissible
values are exactly those with an admissible image.  Then, for a property of values that only
values in the image have, the bordisms with fields of the first kind having it are the bordisms
with fields of the second kind having it.

## Main results

* `CobordismLow.Opens.isIso_restrictMap_fieldBordMap`: the isomorphism of subdiagrams.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology

noncomputable section

namespace CobordismLow.Opens

variable {n : ℕ} {D E : FieldType n} (v : C(D.Value, E.Value))
  (hv : ∀ W x, D.IsAdmissible W x → E.IsAdmissible W (v x)) (P : E.Value → Prop)

/-- The map of values carries values with the pulled back property to values with the property. -/
theorem mapsInto_fieldBordMap :
    Local.Sub.MapsInto (fieldBordMap v hv) (valueSub D fun x ↦ P (v x)) (valueSub E P) :=
  fun {_ _} _ hz p ↦ hz p

/-- An embedding of values gives an isomorphism of the bordisms whose values have a property that
only values in the image have. -/
theorem isIso_restrictMap_fieldBordMap (he : IsEmbedding v)
    (hv' : ∀ W x, E.IsAdmissible W (v x) → D.IsAdmissible W x) (hP : ∀ y, P y → y ∈ range v) :
    IsIso (Local.Sub.restrictMap (fieldBordMap v hv) (valueSub D fun x ↦ P (v x)) (valueSub E P)
      (mapsInto_fieldBordMap v hv P)) := by
  let F := Local.Sub.restrictMap (fieldBordMap v hv) (valueSub D fun x ↦ P (v x)) (valueSub E P)
      (mapsInto_fieldBordMap v hv P)
  have hd : ∀ d, IsIso (F.app d) := fun d ↦ by
    have hL : ∀ L, IsIso ((F.app d).app L) := fun L ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun z z' h ↦ Subtype.ext ?_, fun w ↦ ?_⟩
      · exact fieldBordMap_injective v hv he.injective (congrArg Subtype.val h)
      · let σ : StructuredFamily (fieldStructure E) _ _ _ := w.1
        let φ : TangentField E σ.family.total := σ.str
        choose x hx using fun p : σ.family.total ↦ hP _ (w.2 p)
        let ψ : TangentField D σ.family.total :=
          { value := x
            continuous_value := he.isInducing.continuous_iff.2
              (φ.continuous_value.congr fun p ↦ (hx p).symm)
            isAdmissible := fun p ↦ hv' _ _ (by rw [hx p]; exact φ.isAdmissible p) }
        refine ⟨⟨⟨σ.family, ψ⟩, fun p ↦ by
          show P (v (x p))
          rw [hx p]
          exact w.2 p⟩, Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ hx _)⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app F

end CobordismLow.Opens
