import Canon.Lemmas.CategoryTheory.Triangulated.ClassFibres

/-!
# Duals that arise by fibres of endomorphisms

Let the duals of objects of a monoidal triangulated category arise from translates of the unit by
taking fibres of endomorphisms.  Then the same holds for their images under monoidal exact functors
and for their tensor products.

## Main results

* `CategoryTheory.Triangulated.exists_exactPairing_map`: images.
* `CategoryTheory.Triangulated.exists_exactPairing_tensor`: tensor products.
-/

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The first object of a chain of fibres of endomorphisms may be replaced by an isomorphic one. -/
theorem exists_iso_reflTransGen {X X' Y : C} (h : Relation.ReflTransGen IsEndFibre X Y)
    (e : X ≅ X') : ∃ Y', Nonempty (Y ≅ Y') ∧ Relation.ReflTransGen IsEndFibre X' Y' := by
  obtain rfl | ⟨Z, hZ, hZ'⟩ := h.cases_head
  · exact ⟨X', ⟨e⟩, .refl⟩
  · exact ⟨Y, ⟨Iso.refl Y⟩, .head (hZ.of_iso e) hZ'⟩

variable [MonoidalCategory C]

/-- **Monoidal exact functors** keep duals which arise from a translate of the unit by fibres of
endomorphisms. -/
theorem exists_exactPairing_map {C' : Type*} [Category* C'] [Preadditive C'] [HasZeroObject C']
    [HasShift C' ℤ] [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']
    [MonoidalCategory C'] {A D : C} [ExactPairing A D] {b : ℤ}
    (h : Relation.ReflTransGen IsEndFibre ((𝟙_ C)⟦b⟧) D) (T : C ⥤ C') [T.Monoidal] [T.CommShift ℤ]
    [T.IsTriangulated] :
    ∃ D' : C', Nonempty (ExactPairing (T.obj A) D') ∧
      Relation.ReflTransGen IsEndFibre ((𝟙_ C')⟦b⟧) D' := by
  obtain ⟨D', ⟨e⟩, hD'⟩ := exists_iso_reflTransGen (h.lift T.obj fun _ _ h => h.map T)
    ((T.commShiftIso b).app (𝟙_ C) ≪≫
      (shiftFunctor C' b).mapIso (Functor.Monoidal.εIso T).symm)
  let _ := Functor.Monoidal.mapExactPairing T A D
  exact ⟨D', ⟨exactPairingCongrRight e.symm⟩, hD'⟩

/-- **Duals of tensor products** arise from a translate of the unit by fibres of endomorphisms if
the duals of the factors do. -/
theorem exists_exactPairing_tensor [∀ M : C, (tensorRight M).CommShift ℤ]
    [∀ M : C, (tensorRight M).IsTriangulated] [∀ M : C, (tensorLeft M).CommShift ℤ]
    [∀ M : C, (tensorLeft M).IsTriangulated] {A₁ A₂ D₁ D₂ : C} [ExactPairing A₁ D₁]
    [ExactPairing A₂ D₂] {b₁ b₂ : ℤ} (h₁ : Relation.ReflTransGen IsEndFibre ((𝟙_ C)⟦b₁⟧) D₁)
    (h₂ : Relation.ReflTransGen IsEndFibre ((𝟙_ C)⟦b₂⟧) D₂) :
    ∃ (b : ℤ) (D : C), Nonempty (ExactPairing (A₁ ⊗ A₂) D) ∧
      Relation.ReflTransGen IsEndFibre ((𝟙_ C)⟦b⟧) D := by
  let M : C := (𝟙_ C)⟦b₁⟧
  obtain ⟨D, ⟨e⟩, hD⟩ := exists_iso_reflTransGen
    ((h₂.lift (· ⊗ M) fun _ _ h => h.map (tensorRight M)).trans
      (h₁.lift (D₂ ⊗ ·) fun _ _ h => h.map (tensorLeft D₂)))
    (((tensorRight M).commShiftIso b₂).app (𝟙_ C) ≪≫ (shiftFunctor C b₂).mapIso (λ_ M) ≪≫
      ((shiftFunctorAdd C b₁ b₂).app (𝟙_ C)).symm)
  exact ⟨b₁ + b₂, D, ⟨exactPairingCongrRight e.symm⟩, hD⟩

end CategoryTheory.Triangulated
