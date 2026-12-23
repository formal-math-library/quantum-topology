import Canon.CategoryTheory.Monoidal.Fusion.SphericalStructure

noncomputable section

universe v u

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace PivotalStructure

variable (φ : PivotalStructure C)

/-- The trace `Tr₊(f) : 1 → X ⊗ X* → X** ⊗ X* → 1` of formula (2) of §2.4.2, formed with the
components `ψ_X` of a fixed pivotal structure `ψ` (composites `ψ_X f` read as `f ≫ ψ_X`).
Concretely: the coevaluation `η_ X Xᘁ`, then `f ≫ ψ_X` whiskered on the right by `Xᘁ`, then the
evaluation `ε_ Xᘁ Xᘁᘁ`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.3, p. 10; the
trace as in §2.4.2, unnumbered, Eq. (2)-(3), and Remark 2.9. -/
def printedTracePlus {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Xᘁ ≫ (f ≫ (φ.iso X).hom) ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ

/-- The trace `Tr₋(f) : 1 → X* ⊗ X** → X* ⊗ X → 1` of formula (3) of §2.4.2, formed with the
components `ψ_X` of a fixed pivotal structure `ψ` (composites `f ψ_X⁻¹` read as `ψ_X⁻¹ ≫ f`).
Concretely: the coevaluation `η_ Xᘁ Xᘁᘁ`, then `ψ_X⁻¹ ≫ f` whiskered on the left by `Xᘁ`, then
the evaluation `ε_ X Xᘁ`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.3, p. 10; the
trace as in §2.4.2, unnumbered, Eq. (2)-(3), and Remark 2.9. -/
def printedTraceMinus {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ Xᘁ (Xᘁ)ᘁ ≫ Xᘁ ◁ ((φ.iso X).inv ≫ f) ≫ ε_ X Xᘁ

/-- The dimension `d₊(X) = Tr₊(id_X)` defined using a fixed pivotal structure `ψ`, i.e. the
trace `printedTracePlus` applied to `𝟙 X`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.3, p. 10. -/
def printedDimPlus (X : C) : 𝟙_ C ⟶ 𝟙_ C := φ.printedTracePlus (𝟙 X)

/-- The dimension `d₋(X) = Tr₋(id_X)` defined using a fixed pivotal structure `ψ`, i.e. the
trace `printedTraceMinus` applied to `𝟙 X`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.3, p. 10. -/
def printedDimMinus (X : C) : 𝟙_ C ⟶ 𝟙_ C := φ.printedTraceMinus (𝟙 X)

/-- The components of the underlying natural isomorphism are those of the pivotal structure. -/
@[simp]
theorem toDoubleDualIso_iso (X : C) : φ.toDoubleDualIso.iso X = φ.iso X := rfl

/-- The coercion is characterised by its components: a natural isomorphism `ψ : id ≅ (-)**`
is the underlying one of the pivotal structure `φ` exactly when `ψ_X = φ_X` for every `X`. -/
theorem eq_toDoubleDualIso_iff (ψ : DoubleDualIso C) :
    ψ = φ.toDoubleDualIso ↔ ∀ X : C, ψ.iso X = φ.iso X := by
  constructor
  · rintro rfl X
    rfl
  · intro h
    obtain ⟨iso, nat⟩ := ψ
    have hiso : iso = φ.iso := funext h
    subst hiso
    rfl

/-- The coercion forgets only the tensor law, which is a proposition: two pivotal structures
with the same underlying natural isomorphism are equal. -/
theorem toDoubleDualIso_inj (φ' : PivotalStructure C) :
    φ.toDoubleDualIso = φ'.toDoubleDualIso ↔ φ = φ' := by
  constructor
  · intro h
    have hiso : φ.iso = φ'.iso := funext fun X => by
      rw [← toDoubleDualIso_iso φ X, ← toDoubleDualIso_iso φ' X, h]
    obtain ⟨iso, nat, ten⟩ := φ
    obtain ⟨iso', nat', ten'⟩ := φ'
    simp only at hiso
    subst hiso
    rfl
  · rintro rfl
    rfl

/-- The traces and dimensions of the module, taken at the underlying natural isomorphism of a
pivotal structure `ψ`, are the printed `Tr±` and `d±` defined above.
True by unfolding: the printed forms above are the module's own formulas with `φ.iso` in place of
`ψ.iso`, so this records that the traces are formed using `ψ` and tests nothing further about
`Tr±`. -/
theorem toDoubleDualIso_traces_and_dims :
    (∀ {X : C} (f : X ⟶ X), φ.toDoubleDualIso.tracePlus f = φ.printedTracePlus f) ∧
    (∀ {X : C} (f : X ⟶ X), φ.toDoubleDualIso.traceMinus f = φ.printedTraceMinus f) ∧
    (∀ X : C, φ.toDoubleDualIso.dimPlus X = φ.printedDimPlus X) ∧
    (∀ X : C, φ.toDoubleDualIso.dimMinus X = φ.printedDimMinus X) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end PivotalStructure

end MonoidalCategory

end CategoryTheory
