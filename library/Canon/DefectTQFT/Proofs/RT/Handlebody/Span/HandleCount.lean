/-
The count of colourings of a surface with two marks of unit colour is the dimension of the state
space.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.Colours
import Canon.Lemmas.Semisimple.HandlePower
import Canon.ReshetikhinTuraev.StateSpace

/-!
# The count of colourings and the state space

Each cut puts a factor `V ⊗ V*` beside the row; so the colourings of a row count the invariants of
the row times a power of the handle object.

## Main results

* `DefectTQFT.RT.colourCount_eq_finrank`.
* `DefectTQFT.RT.colourCount_unit_pair`: the dimension of the state space.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory RibbonGraphB DGGPR.Spanning TensorCat

noncomputable section

universe v u

namespace DefectTQFT.RT

variable (k : Type v) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]
  [HasFiniteBiproducts C] [TensorCat.IsFusion k C] [Fintype (TensorCat.SimpleClass C)]

omit [Field k] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- The row of a concatenation. -/
theorem nonempty_rowObj_append_iso (l l' : List (C × Bool)) :
    Nonempty (rowObj (l ++ l') ≅ rowObj l ⊗ rowObj l') :=
  ⟨eqToIso (congrArg tensorList (List.map_append (f := endColour) (l₁ := l) (l₂ := l'))) ≪≫
    (tensorListAppend _ _).symm⟩

/-- The colourings count the invariants of the row times a power of the handle object. -/
theorem colourCount_eq_finrank : ∀ (h : ℕ) (l : List (C × Bool)),
    colourCount k l h = Module.finrank k
      (𝟙_ C ⟶ rowObj l ⊗ BraidRep.tensorPow (ReshetikhinTuraev.handleObject C) h)
  | 0, l => (CategoryTheory.Linear.homCongr k (Iso.refl (𝟙_ C)) (ρ_ (rowObj l))).finrank_eq.symm
  | h + 1, l => by
    let H := ReshetikhinTuraev.handleObject C
    let P := BraidRep.tensorPow H h
    let e : rowObj l ⊗ H ⊗ P ≅ H ⊗ rowObj l ⊗ P :=
      (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ (rowObj l) H) P ≪≫ α_ _ _ _
    have : ∀ X : C, Module.Finite k (𝟙_ C ⟶ X) := fun X => IsLocallyFinite.finite_hom _ X
    show _ = Module.finrank k (𝟙_ C ⟶ rowObj l ⊗ H ⊗ P)
    rw [(CategoryTheory.Linear.homCongr k (Iso.refl (𝟙_ C)) e).finrank_eq]
    refine Eq.trans ?_ (Semisimple.finrank_hom_biproduct_tensor_eq_sum
      (fun a : TensorCat.SimpleClass C => a.out ⊗ (a.outᘁ : C)) (𝟙_ C) (rowObj l ⊗ P)).symm
    refine Finset.sum_congr rfl fun a _ => (colourCount_eq_finrank h _).trans ?_
    obtain ⟨r⟩ := nonempty_rowObj_append_iso l [(a.out, true), (a.out, false)]
    let p : rowObj (l ++ [(a.out, true), (a.out, false)]) ⊗ P ≅
        (a.out ⊗ (a.outᘁ : C)) ⊗ rowObj l ⊗ P :=
      whiskerRightIso (r ≪≫ β_ _ _) P ≪≫ α_ _ _ _
    exact (CategoryTheory.Linear.homCongr k (Iso.refl (𝟙_ C)) p).finrank_eq

omit [Field k] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- The row of two units of opposite signs is the unit. -/
theorem nonempty_rowObj_pair_iso_unit {P : C} (e : P ≅ 𝟙_ C) :
    Nonempty (rowObj [(P, true), (P, false)] ≅ 𝟙_ C) :=
  ⟨eqToIso (show rowObj [(P, true), (P, false)] = P ⊗ (Pᘁ : C) by
      simp [rowObj, endColour, tensorList]) ≪≫ whiskerRightIso e _ ≪≫ λ_ _ ≪≫
    rightDualIso (inferInstance : ExactPairing P (Pᘁ : C))
      (exactPairingCongrLeft e : ExactPairing P (𝟙_ C))⟩

/-- **The dimension of the state space** is the count of colourings of two marks of unit colour. -/
theorem colourCount_unit_pair (h : ℕ) :
    colourCount k [(𝟙_ C, true), (𝟙_ C, false)] h =
      Module.finrank k (ReshetikhinTuraev.stateSpace k C h) := by
  obtain ⟨e⟩ := nonempty_rowObj_pair_iso_unit (Iso.refl (𝟙_ C))
  exact (colourCount_eq_finrank k h _).trans (CategoryTheory.Linear.homCongr k (Iso.refl (𝟙_ C))
    (whiskerRightIso e _ ≪≫ λ_ _)).finrank_eq

end DefectTQFT.RT

end
