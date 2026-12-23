import Canon.CobordismLow.Structured.Proofs.Stage.Small

/-!
# Excision inside the bordisms whose values have a property

The bordisms with fields restricted to the values with a property are the bordisms all of whose
values have it.  So, when the last member of the tower over the locally small bordisms includes
locally in all bordisms with restricted fields, the bordisms with one of finitely many further
properties include locally in the bordisms with the given one.

## Main results

* `CobordismLow.Opens.isIso_toValueSub`: restricted fields as a subdiagram.
* `CobordismLow.Opens.isLocal_iUnion_valueSub_le`: excision inside a property of values.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat

noncomputable section

namespace CobordismLow.Opens

variable {n : ℕ} (D : FieldType n) (P : D.Value → Prop) (hP : ∀ L x, P x → P (D.map L x))

/-- The values of restricted fields as values. -/
def forgetRestriction : C((restrictType D P hP).Value, D.Value) :=
  ⟨fun x ↦ x, continuous_id⟩

/-- The bordisms with restricted fields among the bordisms all of whose values have the
property. -/
def toValueSub : fieldBord (restrictType D P hP) ⟶ (valueSub D P).toDiagram :=
  Local.Sub.lift (fieldBordMap (forgetRestriction D P hP) fun _ _ h ↦ h.1) (valueSub D P)
    fun σ p ↦ ((σ.2 : TangentField (restrictType D P hP) _).isAdmissible p).2

/-- Forgetting the restriction of fields loses nothing. -/
theorem injective_forgetRestriction {d : Local.Index n} {L : SimplexCategoryᵒᵖ} :
    Function.Injective (((fieldBordMap (forgetRestriction D P hP) fun _ _ h ↦ h.1).app d).app L) :=
  fieldBordMap_injective _ _ Function.injective_id

/-- A field with values having the property is one with restricted values. -/
theorem exists_restriction {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord D).obj d).obj L) (hz : (valueSub D P).Mem z) :
    ∃ y, ((fieldBordMap (forgetRestriction D P hP) fun _ _ h ↦ h.1).app d).app L y = z := by
  let σ : StructuredFamily (fieldStructure D) _ _ _ := z
  let φ : TangentField D σ.family.total := σ.str
  let ψ : TangentField (restrictType D P hP) σ.family.total :=
    { value := φ.value
      continuous_value := φ.continuous_value
      isAdmissible := fun p ↦ ⟨φ.isAdmissible p, hz p⟩ }
  exact ⟨⟨σ.family, ψ⟩, StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl⟩

/-- The bordisms with restricted fields are those all of whose values have the property. -/
theorem isIso_toValueSub : IsIso (toValueSub D P hP) :=
  Local.Sub.isIso_lift (fieldBordMap (forgetRestriction D P hP) fun _ _ h ↦ h.1) (valueSub D P)
    (fun σ p ↦ ((σ.2 : TangentField (restrictType D P hP) _).isAdmissible p).2)
    (fun {_ _} ↦ injective_forgetRestriction D P hP) (exists_restriction D P hP)

variable {N : ℕ} (U : Fin (N + 1) → D.Value → Prop)

/-- The values with the property and one of finitely many further ones have the property. -/
theorem iUnion_valueSub_le :
    Local.Sub.iUnion (fun i ↦ valueSub D fun x ↦ P x ∧ U i x) ≤ valueSub D P :=
  fun _ _ _ ⟨_, h⟩ p ↦ (h p).1

/-- **Excision inside a property.** If the last member of the tower over the locally small
bordisms with restricted fields includes locally in all of them, then the bordisms with the
property and one of finitely many further ones include locally in those with the property. -/
theorem isLocal_iUnion_valueSub_le (hU : ∀ i L x, U i x → U i (D.map L x))
    (htop : Local.IsLocal
      (Stage.stageTower (Opens.locallySmallSub (restrictType D P hP) U) n).ι) :
    Local.IsLocal (Local.Sub.homOfLE (iUnion_valueSub_le D P U)) := by
  let R := restrictType D P hP
  let s' := Local.Sub.iUnion fun i ↦ valueSub R (U i)
  let t := Local.Sub.iUnion fun i ↦ valueSub D fun x ↦ P x ∧ U i x
  have h₀ := (Stage.isLocal_valueSub_le_stageTower R U hU n le_rfl).comp htop
  rw [Local.Sub.homOfLE_ι] at h₀
  let v := fieldBordMap (forgetRestriction D P hP) fun _ _ h ↦ h.1
  have hmem : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (z : (s'.toDiagram.obj d).obj L),
      t.Mem (((s'.ι ≫ v).app d).app L z) := fun z ↦
    let ⟨i, hi⟩ := z.2
    ⟨i, fun p ↦ ⟨((z.1.2 : TangentField R _).isAdmissible p).2, hi p⟩⟩
  have : IsIso (Local.Sub.lift (s'.ι ≫ v) t hmem) := Local.Sub.isIso_lift _ _ _
    (fun {_ _} z z' he ↦ Subtype.ext (injective_forgetRestriction D P hP he))
    fun z ⟨i, hi⟩ ↦ by
      obtain ⟨y, hy⟩ := exists_restriction D P hP z fun p ↦ (hi p).1
      subst hy
      exact ⟨⟨y, i, fun p ↦ (hi p).2⟩, rfl⟩
  have : IsIso (toValueSub D P hP) := isIso_toValueSub D P hP
  refine (Local.isLocal_of_isIso (Local.Sub.lift (s'.ι ≫ v) t hmem)).of_comp_left ?_
  show Local.IsLocal (s'.ι ≫ toValueSub D P hP)
  exact h₀.comp (Local.isLocal_of_isIso _)

end CobordismLow.Opens
