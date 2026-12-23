import Canon.CobordismLow.Structured.Proofs.Frames.OverEmpty
import Canon.CobordismSingularities.Structured.Proofs.Descent.Exhaust

/-!
# Descent over the empty set

Families of bordisms with fields without points are the bordisms with fields of a kind without
values, which are local over nothing.  Hence in a class that contains them every map out of a
diagram without simplices to the part over the empty set is local.

## Main results

* `CobordismSingularities.Descent.isLocal_valueSub_false_of_isEmpty`: families without points.
* `CobordismSingularities.Descent.isLocal_valuesIn_empty`: the part over the empty set.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology CobordismLow

noncomputable section

namespace CobordismSingularities.Descent

variable {n : ℕ}

/-- A map from a diagram without simplices to the families without points is local. -/
theorem isLocal_valueSub_false_of_isEmpty {D : FieldType n} {L : Local.Diagram n}
    (α : L ⟶ (Opens.valueSub D fun _ => False).toDiagram)
    (hL : ∀ d l, IsEmpty ((L.obj d).obj l)) : Local.IsLocal α := by
  let D₀ : FieldType n :=
    { Value := Empty
      IsAdmissible := fun _ _ => True
      map := fun _ v => v
      map_id := fun _ => rfl
      map_congr := fun _ _ => rfl
      isAdmissible_map := fun _ _ => trivial
      continuous_map := fun _ hv => hv }
  let v : C(D₀.Value, D.Value) :=
    ⟨isEmptyElim, continuous_of_discreteTopology (α := Empty)⟩
  have hv : ∀ W x, D₀.IsAdmissible W x → D.IsAdmissible W (v x) := fun _ x => (x : Empty).elim
  let full := Opens.valueSub D₀ fun _ => False
  have hfull : IsIso full.ι :=
    ⟨Local.Sub.lift (𝟙 _) full fun {_ _} x p =>
      (Opens.value (x : StructuredFamily (fieldStructure D₀) _ _ _) p : Empty).elim, rfl, rfl⟩
  have hZ := Opens.isIso_restrictMap_fieldBordMap v hv (fun _ => False)
    (.of_subsingleton (X := Empty) v) (fun _ x => (x : Empty).elim) fun _ h => h.elim
  let Z := Local.Sub.restrictMap (Opens.fieldBordMap v hv) full _
    (Opens.mapsInto_fieldBordMap v hv fun _ => False)
  have : IsIso Z := hZ
  have : IsEmpty D₀.Value := inferInstanceAs (IsEmpty Empty)
  have e : α = (α ≫ inv Z ≫ full.ι) ≫ inv full.ι ≫ Z := by simp
  rw [e]
  exact (isLocal_fieldBord_of_isEmpty _ hL).comp (Local.isLocal_of_isIso _)

variable {D : FieldType n} {Y : Type} [TopologicalSpace Y] (f : C(D.Value, Y))
  {W : Local.Sub (Opens.fieldBord D)}

/-- **Over the empty set.** In a class with all families without points, a map from a diagram
without simplices to the members over the empty set is local. -/
theorem isLocal_valuesIn_empty (hW : (Opens.valueSub D fun _ => False) ≤ W)
    {L : Local.Diagram n} (α : L ⟶ (valuesIn f W ∅).toDiagram)
    (hL : ∀ d l, IsEmpty ((L.obj d).obj l)) : Local.IsLocal α := by
  let e : (valuesIn f W ∅).toDiagram ⟶ (Opens.valueSub D fun _ => False).toDiagram :=
    Local.Sub.lift ((valuesIn f W ∅).ι ≫ W.ι) _ fun {_ _} z p => (z.2 p).elim
  have : IsIso e := Local.Sub.isIso_lift _ _ _
    (fun {_ _} a b h => Subtype.ext (Subtype.ext h)) fun z hz =>
      ⟨⟨⟨z, hW z hz⟩, fun p => (hz p).elim⟩, rfl⟩
  exact (Local.isLocal_of_isIso e).of_comp_right (isLocal_valueSub_false_of_isEmpty (α ≫ e) hL)

end CobordismSingularities.Descent
