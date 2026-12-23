/-
Readings of the spaces of surfaces with rows from fillings and closings.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.ClosingForms
import Canon.DGGPR.StateSpace.Proofs.Model.Coupons
import Canon.DGGPR.StateSpace.Proofs.Model.RowFilling
import Canon.DGGPR.StateSpace.Proofs.Presentation.Pointed

/-!
# Readings from fillings and closings

On the standard surface with a row that has a projective colour the classes of the fillings are
read as morphisms from a projective `P` to the power of the coend, `P` the dual of the row or the
product of the duals of its parts.  When each coupon into loops beside `P` has a test that sees
the fillings through the trace against its form, and the bound on the space holds, this is a
reading.

## Main definitions

* `FieldTheoryResults.DGGPR.rowClass`: the class of a filling.
* `FieldTheoryResults.DGGPR.HasClosings`: tests that see fillings through forms of closings.
* `FieldTheoryResults.DGGPR.rowReading`.
-/

open CategoryTheory MonoidalCategory TensorCat Canon Canon.SpinTQFT DGGPR DGGPR.Spanning
  DGGPR.StateSpace

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {L : CobordismLaws C} {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k}
  {g : ℕ} {s : Shrink} {row : List (C × Bool)}

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RigidCategory C] in
/-- A surface with a row with a projective colour has projective points. -/
theorem hasProjectivePoints_rowSurface (h : ∃ i, Projective (row.get i).1) :
    HasProjectivePoints (rowSurface g s row) := by
  obtain ⟨i, hi⟩ := h
  refine fun x => ⟨rowMark g s row i, Set.mem_range_self i, ?_, hi⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.mem_univ _

variable (L τ g s) in
/-- The class of a filling of a surface with a row that has a projective colour. -/
def rowClass (h : ∃ i, Projective (row.get i).1) (X : Fin (g + 1) → C)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)) :
    (pointedKernel τ).Space (⟨rowSurface g s row⟩ : Cob L) :=
  (pointedKernel τ).classOf (Cob.homMk (S := 𝟙_ (Cob L)) (rowFilling g s row X φ)
    (isAdmissible_rowFilling (.inl h)))

variable {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ 𝟙_ C)
  (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
  {P : (isProjective C).FullSubcategory}
  (rd : ∀ X : Fin (g + 1) → C, (𝟙_ C ⟶ rowObj (fillingRow g row X)) →
    (P.obj ⟶ BraidRep.tensorPow F (g + 1)))

variable (τ s) in
/-- Every coupon into loops beside `P` has a test on which the fillings have the trace of their
reading followed by the form of the coupon, up to one non-zero factor. -/
def HasClosings (h : ∃ j, Projective (row.get j).1) : Prop :=
  ∃ c : k, c ≠ 0 ∧ ∀ (Y : Fin (g + 1) → C)
    (q : 𝟙_ C ⟶ RibbonDiagramB.obj (loopRow (g + 1) Y) ⊗ P.obj),
    ∃ N : (⟨rowSurface g s row⟩ : Cob L) ⟶ 𝟙_ (Cob L),
      ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)),
        testValue N (rowClass L τ g s h X φ) = c * t P (rd X φ ≫ closingForm i w (g + 1) Y q)

variable {i w t rd} {G : C} (h : ∃ j, Projective (row.get j).1)
  (hG : Epi (toRightCoendLeg i G)) (hw : IsNondegeneratePairing w)
  (hrd : Function.Surjective (rd fun _ => G)) (hclose : HasClosings τ s i w t rd h (L := L))
  (hbound : Module.finrank k ((pointedKernel τ).Space (⟨rowSurface g s row⟩ : Cob L)) ≤
    Module.finrank k (P.obj ⟶ BraidRep.tensorPow F (g + 1)))

/-- **The reading of a surface with a row.** -/
def rowReading : Reading t ((pointedKernel τ).Space (⟨rowSurface g s row⟩ : Cob L)) P
    (BraidRep.tensorPow F (g + 1)) where
  ι := Σ X : Fin (g + 1) → C, (𝟙_ C ⟶ rowObj (fillingRow g row X))
  vec a := rowClass L τ g s h a.1 a.2
  rd a := rd a.1 a.2
  surjective_rd f := have ⟨φ, hφ⟩ := hrd f; ⟨⟨fun _ => G, φ⟩, hφ⟩
  κ := Σ Y : Fin (g + 1) → C, (𝟙_ C ⟶ RibbonDiagramB.obj (loopRow (g + 1) Y) ⊗ P.obj)
  form b := closingForm i w (g + 1) b.1 b.2
  surjective_form f :=
    have ⟨q, hq⟩ := surjective_closingForm hw (fun _ : Fin (g + 1) => hG) P.property f
    ⟨⟨fun _ => G, q⟩, hq⟩
  closing b := testValue (hclose.choose_spec.2 b.1 b.2).choose
  scale := hclose.choose
  scale_ne_zero := hclose.choose_spec.1
  closing_vec a b := (hclose.choose_spec.2 b.1 b.2).choose_spec a.1 a.2
  finrank_le := hbound

end FieldTheoryResults.DGGPR

end
