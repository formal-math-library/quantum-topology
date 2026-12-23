import Canon.CategoryTheory.Monoidal.Traced.Compact

namespace CategoryTheory

open MonoidalCategory BraidedCategory

universe v u

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C]

/-- `b_A = (ε_{A*} ⊗ id_A) ∘ (id_{A*} ⊗ c_{A,A**}) ∘ (η_A ⊗ id_{A**})` (Selinger §4.5). -/
theorem leftDualLeftDualIso_hom_eq (A : C) :
    (leftDualLeftDualIso A).hom =
      (λ_ _).inv ≫ η_ (ᘁA : C) A ▷ (ᘁ(ᘁA) : C) ≫ (α_ _ _ _).hom ≫
        (ᘁA : C) ◁ (β_ A (ᘁ(ᘁA) : C)).hom ≫ (α_ _ _ _).inv ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ A ≫
          (λ_ A).hom := by
  have e : (leftDualLeftDualIso A).hom =
      (λ_ _).inv ≫ (η_ (ᘁA : C) A ≫ (β_ A (ᘁA : C)).inv) ▷ (ᘁ(ᘁA) : C) ≫
        (A ◁ 𝟙 (ᘁA : C)) ▷ (ᘁ(ᘁA) : C) ≫ (α_ _ _ _).hom ≫ A ◁ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ≫
          (ρ_ A).hom := rfl
  have key : (β_ A (ᘁA : C)).inv ▷ (ᘁ(ᘁA) : C) ≫ (α_ _ _ _).hom ≫ A ◁ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ≫
      (ρ_ A).hom = (α_ _ _ _).hom ≫ (ᘁA : C) ◁ (β_ A (ᘁ(ᘁA) : C)).hom ≫ (α_ _ _ _).inv ≫
        ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ A ≫ (λ_ A).hom := by
    rw [← cancel_epi ((β_ A (ᘁA : C)).hom ▷ (ᘁ(ᘁA) : C)), hom_inv_whiskerRight_assoc,
      ← BraidedCategory.hexagon_forward_assoc, Iso.hom_inv_id_assoc,
      ← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor]
  rw [e, comp_whiskerRight, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.assoc,
    key]

/-- `b_A⁻¹ = (id_{A**} ⊗ ε_A) ∘ (c⁻¹_{A**,A} ⊗ id_{A*}) ∘ (id_A ⊗ η_{A*})` (Selinger §4.5). -/
theorem leftDualLeftDualIso_inv_eq (A : C) :
    (leftDualLeftDualIso A).inv =
      (ρ_ A).inv ≫ A ◁ η_ (ᘁ(ᘁA) : C) (ᘁA : C) ≫ (α_ _ _ _).inv ≫
        (β_ (ᘁ(ᘁA) : C) A).inv ▷ (ᘁA : C) ≫ (α_ _ _ _).hom ≫ (ᘁ(ᘁA) : C) ◁ ε_ (ᘁA : C) A ≫
          (ρ_ _).hom := by
  have e : (leftDualLeftDualIso A).inv =
      (λ_ A).inv ≫ η_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ A ≫ ((ᘁ(ᘁA) : C) ◁ 𝟙 (ᘁA : C)) ▷ A ≫
        (α_ _ _ _).hom ≫ (ᘁ(ᘁA) : C) ◁ ((β_ (ᘁA : C) A).hom ≫ ε_ (ᘁA : C) A) ≫
          (ρ_ _).hom := rfl
  have h1 : (α_ A (ᘁ(ᘁA) : C) (ᘁA : C)).inv ≫ (β_ (ᘁ(ᘁA) : C) A).inv ▷ (ᘁA : C) ≫
      (α_ (ᘁ(ᘁA) : C) A (ᘁA : C)).hom = (β_ ((ᘁ(ᘁA) : C) ⊗ (ᘁA : C)) A).inv ≫
        (α_ (ᘁ(ᘁA) : C) (ᘁA : C) A).hom ≫ (ᘁ(ᘁA) : C) ◁ (β_ (ᘁA : C) A).hom := by
    rw [braiding_tensor_left_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]
  have h2 : (ρ_ A).inv ≫ (β_ (𝟙_ C) A).inv = (λ_ A).inv := by
    rw [← cancel_mono (λ_ A).hom, Iso.inv_hom_id, ← braiding_rightUnitor]
    simp only [braiding_inv_tensorUnit_left, Iso.inv_hom_id_assoc, braiding_tensorUnit_left,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e, whiskerLeft_id, id_whiskerRight, Category.id_comp, whiskerLeft_comp, reassoc_of% h1,
    braiding_inv_naturality_right_assoc, reassoc_of% h2, Category.assoc]

/-- In a braided pivotal category the twist `θ_A` of `Dagger.Pivotal` is `b_A ∘ i_A` (4.8). -/
theorem braidedTwist_eq_pivot_comp_leftDualLeftDualIso [PivotalCategory C] (A : C) :
    PivotalCategory.braidedTwist A =
      (PivotalCategory.pivot A).hom ≫ (leftDualLeftDualIso A).hom := by
  rw [leftDualLeftDualIso_hom_eq]; rfl

end

end CategoryTheory

namespace FGModuleCat

open CategoryTheory MonoidalCategory

/-- `ℝⁿ` as an object of `C∼`, given that it is positive-dimensional. -/
noncomputable abbrev realSpace (n : ℕ)
    (hn : finrankPos ℝ (FGModuleCat.of ℝ (Fin n → ℝ)) := by
      show 0 < Module.finrank ℝ (Fin _ → ℝ); rw [Module.finrank_fin_fun]; norm_num) :
    DimSquareSubcategory ℝ :=
  ⟨⟨FGModuleCat.of ℝ (Fin n → ℝ), hn⟩⟩

/-- `ℝ¹ ∼ ℝ⁴` (`1 · 4 = 2²`): `C∼` has a morphism `ℝ¹ → ℝ⁴` although the dimensions differ. -/
theorem nonempty_hom_realSpace_one_four : Nonempty (realSpace 1 ⟶ realSpace 4) :=
  ⟨⟨ObjectProperty.homMk 0, by
    show IsSquare (Module.finrank ℝ (Fin 1 → ℝ) * Module.finrank ℝ (Fin 4 → ℝ))
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]; exact ⟨2, rfl⟩⟩⟩

/-- `ℝ² ≁ ℝ¹` (`2 · 1` is not a square): `C∼` has no morphism `ℝ² → ℝ¹`. -/
theorem isEmpty_hom_realSpace_two_one : IsEmpty (realSpace 2 ⟶ realSpace 1) :=
  ⟨fun f => by
    have h := f.property
    change IsSquare (Module.finrank ℝ (Fin 2 → ℝ) * Module.finrank ℝ (Fin 1 → ℝ)) at h
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    obtain ⟨r, hr⟩ := h
    have hr1 : r ≤ 1 := by nlinarith
    interval_cases r <;> omega⟩

/-- The unit `ℝ` of `C∼` is related exactly to the spaces of square dimension: for `n > 0`, `C∼`
has a morphism `𝟙 → ℝⁿ` iff `n` is a perfect square. -/
theorem nonempty_hom_unit_realSpace_iff (n : ℕ) (hn : 0 < n) :
    Nonempty (𝟙_ (DimSquareSubcategory ℝ) ⟶ realSpace n
      (by show 0 < Module.finrank ℝ (Fin n → ℝ); rw [Module.finrank_fin_fun]; exact hn)) ↔
      IsSquare n := by
  have e : Module.finrank ℝ (𝟙_ (FGModuleCat ℝ) : FGModuleCat ℝ) = 1 := Module.finrank_self ℝ
  constructor
  · rintro ⟨f⟩
    have h := f.property
    change IsSquare (Module.finrank ℝ (𝟙_ (FGModuleCat ℝ) : FGModuleCat ℝ) *
      Module.finrank ℝ (Fin n → ℝ)) at h
    rwa [e, Module.finrank_fin_fun, one_mul] at h
  · intro h
    refine ⟨⟨ObjectProperty.homMk 0, ?_⟩⟩
    change IsSquare (Module.finrank ℝ (𝟙_ (FGModuleCat ℝ) : FGModuleCat ℝ) *
      Module.finrank ℝ (Fin n → ℝ))
    rwa [e, Module.finrank_fin_fun, one_mul]

/-- `ℝ²` has a (right) dual in `C∼`: the dual space `(ℝ²)*`, with the evaluation and coevaluation
of `FGModuleCat ℝ`, which lie in `C∼` because `2 · 2 · 1` is a square. -/
theorem nonempty_hasRightDual_realSpace_two : Nonempty (HasRightDual (realSpace 2)) := by
  let V : FGModuleCat ℝ := (realSpace 2).obj.obj
  have hV : 0 < Module.finrank ℝ V := (realSpace 2).obj.property
  have hD : Module.finrank ℝ (FGModuleCatDual ℝ V) = Module.finrank ℝ V :=
    Subspace.dual_finrank_eq
  let D : DimSquareSubcategory ℝ := ⟨⟨FGModuleCatDual ℝ V, by
    show 0 < Module.finrank ℝ (FGModuleCatDual ℝ V); rw [hD]; exact hV⟩⟩
  have e1 : Module.finrank ℝ (𝟙_ (FGModuleCat ℝ) : FGModuleCat ℝ) = 1 := Module.finrank_self ℝ
  have eVD : Module.finrank ℝ (V ⊗ FGModuleCatDual ℝ V : FGModuleCat ℝ) =
      Module.finrank ℝ V * Module.finrank ℝ V := by
    refine (Module.finrank_tensorProduct (R := ℝ) (S := ℝ) (M := V)
      (M' := FGModuleCatDual ℝ V)).trans ?_
    rw [hD]
  have eDV : Module.finrank ℝ (FGModuleCatDual ℝ V ⊗ V : FGModuleCat ℝ) =
      Module.finrank ℝ V * Module.finrank ℝ V := by
    refine (Module.finrank_tensorProduct (R := ℝ) (S := ℝ) (M := FGModuleCatDual ℝ V)
      (M' := V)).trans ?_
    rw [hD]
  exact ⟨{ rightDual := D
           exact :=
            { coevaluation' := ⟨ObjectProperty.homMk (FGModuleCatCoevaluation ℝ V), by
                change IsSquare (Module.finrank ℝ (𝟙_ (FGModuleCat ℝ) : FGModuleCat ℝ) *
                  Module.finrank ℝ (V ⊗ FGModuleCatDual ℝ V : FGModuleCat ℝ))
                rw [e1, eVD, one_mul]; exact ⟨_, rfl⟩⟩
              evaluation' := ⟨ObjectProperty.homMk (FGModuleCatEvaluation ℝ V), by
                change IsSquare (Module.finrank ℝ (FGModuleCatDual ℝ V ⊗ V : FGModuleCat ℝ) *
                  Module.finrank ℝ (𝟙_ (FGModuleCat ℝ) : FGModuleCat ℝ))
                rw [e1, eDV, mul_one]; exact ⟨_, rfl⟩⟩
              coevaluation_evaluation' := by
                apply WideSubcategory.hom_ext; apply ObjectProperty.hom_ext
                exact ExactPairing.coevaluation_evaluation' (X := V) (Y := FGModuleCatDual ℝ V)
              evaluation_coevaluation' := by
                apply WideSubcategory.hom_ext; apply ObjectProperty.hom_ext
                exact ExactPairing.evaluation_coevaluation' (X := V)
                  (Y := FGModuleCatDual ℝ V) } }⟩

end FGModuleCat

namespace CategoryTheory

open MonoidalCategory BraidedCategory

universe v u

section Agreement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A braided autonomous category (Selinger §4.5) is a braided monoidal category that is autonomous:
`[BraidedCategory C] [RigidCategory C]`, with no axiom linking braiding and duals. By Selinger's
Lemma 4.17, in a braided category having duals on one side is the same as being autonomous.
Catalogue: qt-def-braided-autonomous-category. -/
theorem braidedCategory_nonempty_rigidCategory_iff [BraidedCategory C] :
    (Nonempty (RigidCategory C) ↔ Nonempty (LeftRigidCategory C)) ∧
      (Nonempty (RigidCategory C) ↔ Nonempty (RightRigidCategory C)) :=
  ⟨⟨fun ⟨h⟩ => ⟨h.toLeftRigidCategory⟩,
      fun ⟨h⟩ => ⟨@BraidedCategory.rigidCategoryOfLeftRigidCategory C _ _ _ h⟩⟩,
    ⟨fun ⟨h⟩ => ⟨h.toRightRigidCategory⟩,
      fun ⟨h⟩ => ⟨@BraidedCategory.rigidCategoryOfRightRigidCategory C _ _ _ h⟩⟩⟩

/-- A compact closed category (Selinger §4.8) is a tortile category with twist `θ_A = id_A`
(Remark 3.10). For a braided rigid category, the braiding is symmetric (Mathlib's
`SymmetricCategory`) iff the identity twist makes it a ribbon (tortile) category.
Catalogue: qt-def-compact-closed-category. -/
theorem symmetricCategory_iff_ribbonCategory_twist_eq_id [inst : BraidedCategory C]
    [RigidCategory C] :
    Nonempty {s : SymmetricCategory C // s.toBraidedCategory = inst} ↔
      ∃ R : RibbonCategory C, ∀ X : C, (R.twist X).hom = 𝟙 X := by
  constructor
  · rintro ⟨s, hs⟩
    subst hs
    exact ⟨{ twist := fun X => Iso.refl X
             twist_naturality := fun f => by simp
             twist_tensor := fun X Y => by simp
             twist_rightDual := fun X => by simp [rightAdjointMate_id] }, fun X => rfl⟩
  · rintro ⟨R, hR⟩
    refine ⟨⟨{ toBraidedCategory := inst, symmetry := fun X Y => ?_ }, rfl⟩⟩
    have h := R.twist_tensor X Y
    rw [hR, hR, hR] at h
    simpa using h.symm

/-- The crossing of wires `A` and `B` is the braiding `c_{A,B}` (Selinger §3.3); for a composite
term the bundle crossing is the composite of the crossings of its single wires.
Catalogue: qt-not-graphical-notation-for-the-braiding-wire-crossing. -/
theorem braiding_bundle_crossing [BraidedCategory C] (A B D : C) :
    (BraidedCategory.braiding (A ⊗ B) D).hom =
        (α_ A B D).hom ≫ A ◁ (BraidedCategory.braiding B D).hom ≫ (α_ A D B).inv ≫
          (BraidedCategory.braiding A D).hom ▷ B ≫ (α_ D A B).hom ∧
      (BraidedCategory.braiding A (B ⊗ D)).hom =
        (α_ A B D).inv ≫ (BraidedCategory.braiding A B).hom ▷ D ≫ (α_ B A D).hom ≫
          B ◁ (BraidedCategory.braiding A D).hom ≫ (α_ B D A).inv :=
  ⟨braiding_tensor_left_hom A B D, braiding_tensor_right_hom A B D⟩

end Agreement

end CategoryTheory
