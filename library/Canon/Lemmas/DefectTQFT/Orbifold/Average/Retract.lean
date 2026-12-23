/-
Objects of `C_A` on retracts of finite sums of objects of `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Enclose
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Sums and retracts in `C_A`

An object `Z` of `C` with maps to and from finitely many objects of `C_A` that sum to its
identity, and whose composites the other way are morphisms of `C_A`, carries exactly one
structure of an object of `C_A` for which these maps are morphisms.  Split idempotents and
finite biproducts are special cases.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.exists_retract`: that object.
* `CrossingObject.isIdempotentComplete`, `CrossingObject.hasFiniteBiproducts`: the special cases.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- Morphisms that agree after each of finitely many maps summing to the identity are equal. -/
theorem eq_of_retract {J : Type*} [Fintype J] {Z W : C} {S : J → C} {u : ∀ j, Z ⟶ S j}
    {v : ∀ j, S j ⟶ Z} (hsum : ∑ j, u j ≫ v j = 𝟙 Z) (F : C ⥤ C) [F.Additive]
    {f g : F.obj Z ⟶ W} (h : ∀ j, F.map (v j) ≫ f = F.map (v j) ≫ g) : f = g := by
  have e : ∀ t : F.obj Z ⟶ W, t = ∑ j, F.map (u j) ≫ F.map (v j) ≫ t := fun t => by
    rw [show ∑ j, F.map (u j) ≫ F.map (v j) ≫ t = F.map (∑ j, u j ≫ v j) ≫ t by
      simp [Functor.map_sum, Preadditive.sum_comp], hsum, F.map_id, Category.id_comp]
  rw [e f, e g]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]

variable (D) in
/-- A bent crossing is natural in the object. -/
theorem bendCrossing_naturality {X Y : C} (f : X ⟶ Y) {a : X ⊗ D.T ⟶ D.T ⊗ X}
    {b : Y ⊗ D.T ⟶ D.T ⊗ Y} (h : f ▷ D.T ≫ b = a ≫ D.T ◁ f) :
    (D.Tᘁ : C) ◁ f ≫ D.bendCrossing b = D.bendCrossing a ≫ f ▷ (D.Tᘁ : C) := by
  unfold bendCrossing
  calc
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ (f ▷ 𝟙_ C ≫ Y ◁ η_ D.T (D.Tᘁ : C)) ⊗≫
        (D.Tᘁ : C) ◁ b ▷ (D.Tᘁ : C) ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ (Y ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ X ◁ η_ D.T (D.Tᘁ : C) ⊗≫
        (D.Tᘁ : C) ◁ (f ▷ D.T ≫ b) ▷ (D.Tᘁ : C) ⊗≫
          ε_ D.T (D.Tᘁ : C) ▷ (Y ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ X ◁ η_ D.T (D.Tᘁ : C) ⊗≫ (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫
        (((D.Tᘁ : C) ⊗ D.T) ◁ (f ▷ (D.Tᘁ : C)) ≫
          ε_ D.T (D.Tᘁ : C) ▷ (Y ⊗ (D.Tᘁ : C))) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

variable (D) in
/-- A bent crossing back is natural in the object. -/
theorem bendCrossingBar_naturality {X Y : C} (f : X ⟶ Y) {a : D.T ⊗ X ⟶ X ⊗ D.T}
    {b : D.T ⊗ Y ⟶ Y ⊗ D.T} (h : D.T ◁ f ≫ b = a ≫ f ▷ D.T) :
    f ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar b = D.bendCrossingBar a ≫ (D.Tᘁ : C) ◁ f := by
  unfold bendCrossingBar
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (f ▷ (D.Tᘁ : C)) ≫
          TensorCat.coevaluationTwisted θ D.T ▷ (Y ⊗ (D.Tᘁ : C))) ⊗≫
        (D.Tᘁ : C) ◁ b ▷ (D.Tᘁ : C) ⊗≫
          ((D.Tᘁ : C) ⊗ Y) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫
        (D.Tᘁ : C) ◁ (D.T ◁ f ≫ b) ▷ (D.Tᘁ : C) ⊗≫
          ((D.Tᘁ : C) ⊗ Y) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫
        (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫
        (D.Tᘁ : C) ◁ (f ▷ (D.T ⊗ (D.Tᘁ : C)) ≫ Y ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

namespace CrossingObject

/-- The crossing back is natural in morphisms of `C_A`. -/
theorem tauBar_naturality {X Y : D.CrossingObject} (f : X ⟶ Y) (i : Fin 2) :
    D.T ◁ f.1 ≫ Y.tauBar i = X.tauBar i ≫ f.1 ▷ D.T := by
  have e : ∀ Z : D.CrossingObject,
      (D.sheetWeight i).inv ▷ Z.X ≫ Z.sigmaBar i ≫ Z.X ◁ D.leftWeight.inv = Z.tauBar i := by
    intro Z
    simp [sigmaBar]
  rw [← e X, ← e Y, whisker_exchange_assoc, ← reassoc_of% sigmaBar_naturality f i]
  simp only [Category.assoc]
  rw [whisker_exchange]

variable {J : Type*} [Fintype J] {X : J → D.CrossingObject} {Z : C}
  {u : ∀ j, Z ⟶ (X j).X} {v : ∀ j, (X j).X ⟶ Z} {e : ∀ j l, X j ⟶ X l}
  (hvu : ∀ j l, v j ≫ u l = (e j l).1) (hsum : ∑ j, u j ≫ v j = 𝟙 Z)

include hvu hsum in
/-- An object of `C` that is a retract of a sum of objects of `C_A`, compatibly with the
structures, is an object of `C_A`. -/
theorem exists_retract :
    ∃ (W : D.CrossingObject) (p : ∀ j, W ⟶ X j) (q : ∀ j, X j ⟶ W),
      (∀ j l, q j ≫ p l = e j l) ∧ ∑ j, (p j).1 ≫ (q j).1 = 𝟙 W.X := by
  classical
  let l₀ : D.A ⊗ Z ⟶ Z := ∑ j, D.A ◁ u j ≫ (X j).bimodule.actLeft ≫ v j
  let r₀ : Z ⊗ D.A ⟶ Z := ∑ j, u j ▷ D.A ≫ (X j).bimodule.actRight ≫ v j
  let t₀ : Fin 2 → (Z ⊗ D.T ⟶ D.T ⊗ Z) :=
    fun i => ∑ j, u j ▷ D.T ≫ (X j).tau i ≫ D.T ◁ v j
  let b₀ : Fin 2 → (D.T ⊗ Z ⟶ Z ⊗ D.T) :=
    fun i => ∑ j, D.T ◁ u j ≫ (X j).tauBar i ≫ v j ▷ D.T
  have huv : ∀ j, ∑ m, (e j m).1 ≫ v m = v j := fun j => by
    simp only [← hvu, Category.assoc, ← Preadditive.comp_sum, hsum, Category.comp_id]
  have hl : ∀ j, D.A ◁ v j ≫ l₀ = (X j).bimodule.actLeft ≫ v j := fun j => by
    simp only [l₀, Preadditive.comp_sum, ← MonoidalCategory.whiskerLeft_comp_assoc, hvu]
    simp only [reassoc_of% (e j _).2.1, ← Preadditive.comp_sum, huv]
  have hr : ∀ j, v j ▷ D.A ≫ r₀ = (X j).bimodule.actRight ≫ v j := fun j => by
    simp only [r₀, Preadditive.comp_sum, ← comp_whiskerRight_assoc, hvu]
    simp only [reassoc_of% (e j _).2.2.1, ← Preadditive.comp_sum, huv]
  have ht : ∀ i j, v j ▷ D.T ≫ t₀ i = (X j).tau i ≫ D.T ◁ v j := fun i j => by
    simp only [t₀, Preadditive.comp_sum, ← comp_whiskerRight_assoc, hvu]
    simp only [reassoc_of% (e j _).2.2.2 i, ← Preadditive.comp_sum,
      ← MonoidalCategory.whiskerLeft_comp]
    rw [← whiskerLeft_sum, huv]
  have hb : ∀ i j, D.T ◁ v j ≫ b₀ i = (X j).tauBar i ≫ v j ▷ D.T := fun i j => by
    simp only [b₀, Preadditive.comp_sum, ← MonoidalCategory.whiskerLeft_comp_assoc, hvu]
    simp only [reassoc_of% tauBar_naturality (e j _) i, ← Preadditive.comp_sum,
      ← comp_whiskerRight]
    rw [← sum_whiskerRight, huv]
  let P : BimoduleStructure D.A D.A Z :=
    { actLeft := l₀
      actRight := r₀
      one_actLeft := eq_of_retract hsum (tensorLeft (𝟙_ C)) fun j => by
        simp only [curriedTensor_obj_map]
        rw [whisker_exchange_assoc, hl, reassoc_of% (X j).bimodule.one_actLeft,
          leftUnitor_naturality]
      mul_actLeft := eq_of_retract hsum (tensorLeft (D.A ⊗ D.A)) fun j => by
        simp only [curriedTensor_obj_map]
        rw [whisker_exchange_assoc, hl, reassoc_of% (X j).bimodule.mul_actLeft,
          associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hl,
          MonoidalCategory.whiskerLeft_comp_assoc, hl]
      actRight_one := eq_of_retract hsum (tensorRight (𝟙_ C)) fun j => by
        simp only [Functor.flip_obj_map, curriedTensor_map_app]
        rw [← whisker_exchange_assoc, hr, reassoc_of% (X j).bimodule.actRight_one,
          rightUnitor_naturality]
      actRight_mul := eq_of_retract hsum (tensorRight (D.A ⊗ D.A)) fun j => by
        simp only [Functor.flip_obj_map, curriedTensor_map_app]
        rw [← whisker_exchange_assoc, hr, reassoc_of% (X j).bimodule.actRight_mul,
          associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hr,
          comp_whiskerRight_assoc, hr]
      actLeft_actRight := eq_of_retract hsum (tensorLeft D.A ⋙ tensorRight D.A) fun j => by
        simp only [Functor.comp_map, curriedTensor_obj_map, Functor.flip_obj_map,
          curriedTensor_map_app]
        rw [← comp_whiskerRight_assoc, hl, comp_whiskerRight_assoc, hr,
          reassoc_of% (X j).bimodule.actLeft_actRight, associator_naturality_middle_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, hr, MonoidalCategory.whiskerLeft_comp_assoc,
          hl] }
  have hbelow : ∀ j, v j ▷ D.T ≫ contraction r₀ D.bimodule.actLeft =
      contraction (X j).bimodule.actRight D.bimodule.actLeft ≫ v j ▷ D.T := fun j => by
    have h := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
      (l' := D.bimodule.actLeft) (hr j) (by simp)
    rwa [tensorHom_id] at h
  have habove : ∀ i j, D.T ◁ v j ≫ contraction (D.actAt i) l₀ =
      contraction (D.actAt i) (X j).bimodule.actLeft ≫ D.T ◁ v j := fun i j => by
    have h := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp) (hl j)
    rwa [id_tensorHom] at h
  have hd : ∀ j, D.A ◁ (v j ▷ D.T) ≫ actFirstLeft l₀ D.T =
      actFirstLeft (X j).bimodule.actLeft D.T ≫ v j ▷ D.T := fun j =>
    actFirstLeft_natural_fst (hl j) D.T
  let W : D.CrossingObject :=
    { X := Z
      bimodule := P
      tau := t₀
      tauBar := b₀
      contraction_tau := fun i => eq_of_retract hsum (tensorRight D.T) fun j => by
        simp only [Functor.flip_obj_map, curriedTensor_map_app, P]
        rw [reassoc_of% hbelow j, ht, reassoc_of% (X j).contraction_tau i]
      tau_contraction := fun i => eq_of_retract hsum (tensorRight D.T) fun j => by
        simp only [Functor.flip_obj_map, curriedTensor_map_app, P]
        rw [reassoc_of% ht i j, habove, reassoc_of% (X j).tau_contraction i, ht]
      contraction_tauBar := fun i => eq_of_retract hsum (tensorLeft D.T) fun j => by
        simp only [curriedTensor_obj_map, P]
        rw [reassoc_of% habove i j, hb, reassoc_of% (X j).contraction_tauBar i]
      tauBar_contraction := fun i => eq_of_retract hsum (tensorLeft D.T) fun j => by
        simp only [curriedTensor_obj_map, P]
        rw [reassoc_of% hb i j, hbelow, reassoc_of% (X j).tauBar_contraction i, hb]
      tau_left := fun i => eq_of_retract hsum (tensorRight D.T ⋙ tensorLeft D.A) fun j => by
        simp only [Functor.comp_map, curriedTensor_obj_map, Functor.flip_obj_map,
          curriedTensor_map_app, P]
        rw [reassoc_of% hd j, ht, reassoc_of% (X j).tau_left i,
          ← MonoidalCategory.whiskerLeft_comp_assoc, ht, MonoidalCategory.whiskerLeft_comp_assoc,
          actFirstLeft_natural_snd]
      tau_right := fun i => eq_of_retract hsum (tensorRight D.T ⋙ tensorRight D.A) fun j => by
        simp only [Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app, P]
        rw [actSecondRight_natural_fst_assoc, ht, reassoc_of% (X j).tau_right i,
          ← comp_whiskerRight_assoc, ht, comp_whiskerRight_assoc,
          actSecondRight_natural_snd (hr j)]
      tau_right_other := fun i =>
        eq_of_retract hsum (tensorRight D.T ⋙ tensorRight D.A) fun j => by
        simp only [Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app]
        rw [actSecondRight_natural_fst_assoc, ht, reassoc_of% (X j).tau_right_other i,
          ← comp_whiskerRight_assoc, ht, comp_whiskerRight_assoc, actFirstRight_natural_snd]
      tauBar_left := fun i => eq_of_retract hsum (tensorLeft D.T ⋙ tensorLeft D.A) fun j => by
        simp only [Functor.comp_map, curriedTensor_obj_map, P]
        rw [actFirstLeft_natural_snd_assoc, hb, reassoc_of% (X j).tauBar_left i,
          ← MonoidalCategory.whiskerLeft_comp_assoc, hb, MonoidalCategory.whiskerLeft_comp_assoc,
          hd j]
      tauBar_right := fun i => eq_of_retract hsum (tensorLeft D.T ⋙ tensorRight D.A) fun j => by
        simp only [Functor.comp_map, curriedTensor_obj_map, Functor.flip_obj_map,
          curriedTensor_map_app, P]
        rw [actSecondRight_natural_snd_assoc (hr j), hb, reassoc_of% (X j).tauBar_right i,
          ← comp_whiskerRight_assoc, hb, comp_whiskerRight_assoc, actSecondRight_natural_fst]
      tauBar_right_other := fun i =>
        eq_of_retract hsum (tensorLeft D.T ⋙ tensorRight D.A) fun j => by
        simp only [Functor.comp_map, curriedTensor_obj_map, Functor.flip_obj_map,
          curriedTensor_map_app]
        rw [actFirstRight_natural_snd_assoc, hb, reassoc_of% (X j).tauBar_right_other i,
          ← comp_whiskerRight_assoc, hb, comp_whiskerRight_assoc, actSecondRight_natural_fst]
      slide_fst := eq_of_retract hsum (tensorRight (D.T ⊗ D.T)) fun j => by
        simp only [Functor.flip_obj_map, curriedTensor_map_app, MonoidalCategory.tensorHom_def,
          Category.assoc]
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ht,
          comp_whiskerRight_assoc, associator_naturality_middle_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, braiding_inv_naturality_left,
          MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
          whisker_exchange_assoc, associator_naturality_right]
        have h := (X j).slide_fst
        simp only [MonoidalCategory.tensorHom_def, Category.assoc] at h
        rw [reassoc_of% h, ← whisker_exchange_assoc (v j), associator_inv_naturality_left_assoc,
          ← comp_whiskerRight_assoc, ht, comp_whiskerRight_assoc,
          ← whisker_exchange_assoc (D.T ◁ v j),
          associator_naturality_middle_assoc]
        simp only [← MonoidalCategory.whiskerLeft_comp, ht]
      slide_snd := eq_of_retract hsum (tensorRight (D.T ⊗ D.T)) fun j => by
        simp only [Functor.flip_obj_map, curriedTensor_map_app, MonoidalCategory.tensorHom_def,
          Category.assoc,
          comp_whiskerRight]
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ht,
          comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (D.T ◁ v j), whisker_exchange,
          comp_whiskerRight_assoc, associator_naturality_middle_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, ht,
          MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
          whisker_exchange_assoc, associator_naturality_right]
        have h := (X j).slide_snd
        simp only [MonoidalCategory.tensorHom_def, Category.assoc, comp_whiskerRight] at h
        rw [reassoc_of% h, ← whisker_exchange_assoc (v j), associator_inv_naturality_left_assoc,
          ← comp_whiskerRight_assoc, ht, comp_whiskerRight_assoc,
          ← whisker_exchange_assoc (D.T ◁ v j),
          associator_naturality_middle_assoc]
        simp only [← MonoidalCategory.whiskerLeft_comp, ht]
      slide_third := eq_of_retract hsum (tensorRight (D.T ⊗ D.T)) fun j => by
        simp only [Functor.flip_obj_map, curriedTensor_map_app, Category.assoc, comp_whiskerRight]
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ht,
          comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (D.T ◁ v j), whisker_exchange,
          comp_whiskerRight_assoc, associator_naturality_middle_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, ht,
          MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
          whisker_exchange_assoc, associator_naturality_right]
        have h := (X j).slide_third
        simp only [Category.assoc, comp_whiskerRight] at h
        rw [reassoc_of% h, ← whisker_exchange_assoc (v j), associator_inv_naturality_left_assoc,
          ← comp_whiskerRight_assoc, ht, comp_whiskerRight_assoc,
          associator_naturality_middle_assoc]
        simp only [← MonoidalCategory.whiskerLeft_comp, braiding_naturality_left]
      tau_tauBar := fun i => eq_of_retract hsum (tensorRight D.T) fun j => by
        simp only [Functor.flip_obj_map, curriedTensor_map_app, P]
        rw [reassoc_of% ht i j, whisker_exchange_assoc, hb, reassoc_of% (X j).tau_tauBar i,
          reassoc_of% hbelow j, ← whisker_exchange]
      tauBar_tau := fun i => eq_of_retract hsum (tensorLeft D.T) fun j => by
        simp only [curriedTensor_obj_map, P]
        rw [reassoc_of% hb i j, ← whisker_exchange_assoc, ht, reassoc_of% (X j).tauBar_tau i,
          reassoc_of% habove i j, whisker_exchange]
      bend_tau_tauBar := fun i => eq_of_retract hsum (tensorLeft (D.Tᘁ : C)) fun j => by
        simp only [curriedTensor_obj_map, P]
        have hp := actRightBy_naturality (hr j).symm.symm D.psi.hom
        have hq := actLeftBy_naturality (hl j) D.psi.inv
        have h := (X j).bend_tau_tauBar i
        simp only [Category.assoc, comp_whiskerRight] at h ⊢
        rw [reassoc_of% D.bendCrossing_naturality (v j) (ht i j),
          ← comp_whiskerRight_assoc (v j), ← hp, comp_whiskerRight_assoc,
          ← comp_whiskerRight_assoc (v j), ← hp, comp_whiskerRight_assoc,
          D.bendCrossingBar_naturality (v j) (hb i j), reassoc_of% h]
        have hc : (D.Tᘁ : C) ◁ v j ≫ contraction (dualActLeft D.bimodule.actLeft) l₀ =
            contraction (dualActLeft D.bimodule.actLeft) (X j).bimodule.actLeft ≫
              (D.Tᘁ : C) ◁ v j := by
          simpa using contraction_natural (f := 𝟙 (D.Tᘁ : C))
            (r := dualActLeft D.bimodule.actLeft) (r' := dualActLeft D.bimodule.actLeft)
            (by simp) (hl j)
        rw [reassoc_of% hc]
        simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [hq, reassoc_of% hq]
      bend_tauBar_tau := fun i => eq_of_retract hsum (tensorRight (D.Tᘁ : C)) fun j => by
        simp only [Functor.flip_obj_map, curriedTensor_map_app, P]
        have hp := actLeftBy_naturality (hl j) D.psi.hom
        have hq := actRightBy_naturality (hr j) D.psi.inv
        have h := (X j).bend_tauBar_tau i
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp] at h ⊢
        rw [reassoc_of% D.bendCrossingBar_naturality (v j) (hb i j),
          ← MonoidalCategory.whiskerLeft_comp_assoc _ (v j), ← hp,
          MonoidalCategory.whiskerLeft_comp_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc _ (v j), ← hp,
          MonoidalCategory.whiskerLeft_comp_assoc,
          D.bendCrossing_naturality (v j) (ht i j), reassoc_of% h]
        have hc : v j ▷ (D.Tᘁ : C) ≫ contraction r₀ (dualActRight θ (D.actAt i)) =
            contraction (X j).bimodule.actRight (dualActRight θ (D.actAt i)) ≫
              v j ▷ (D.Tᘁ : C) := by
          simpa using contraction_natural (g := 𝟙 (D.Tᘁ : C))
            (l := dualActRight θ (D.actAt i)) (l' := dualActRight θ (D.actAt i))
            (hr j) (by simp)
        rw [reassoc_of% hc]
        simp only [← comp_whiskerRight, Category.assoc]
        rw [hq, reassoc_of% hq] }
  let p : ∀ m, W ⟶ X m := fun m => ⟨u m,
    eq_of_retract hsum (tensorLeft D.A) fun j => by
      simp only [curriedTensor_obj_map, W, P]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hvu, (e j m).2.1, reassoc_of% hl j, hvu],
    eq_of_retract hsum (tensorRight D.A) fun j => by
      simp only [Functor.flip_obj_map, curriedTensor_map_app, W, P]
      rw [← comp_whiskerRight_assoc, hvu, (e j m).2.2.1, reassoc_of% hr j, hvu],
    fun i => eq_of_retract hsum (tensorRight D.T) fun j => by
      simp only [Functor.flip_obj_map, curriedTensor_map_app, W]
      rw [← comp_whiskerRight_assoc, hvu, (e j m).2.2.2 i, reassoc_of% ht i j,
        ← MonoidalCategory.whiskerLeft_comp, hvu]⟩
  refine ⟨W, p, fun j => ⟨v j, hl j, hr j, fun i => ht i j⟩, fun j m => Subtype.ext (hvu j m),
    hsum⟩

/-- Idempotents split in `C_A` when they split in `C`. -/
theorem isIdempotentComplete [IsIdempotentComplete C] :
    IsIdempotentComplete D.CrossingObject := by
  refine ⟨fun X f hf => ?_⟩
  have hf' : f.1 ≫ f.1 = f.1 := congrArg Subtype.val hf
  obtain ⟨Z, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X.X f.1 hf'
  obtain ⟨W, a, b, hab, hsum⟩ := exists_retract (X := fun _ : PUnit.{1} => X)
    (u := fun _ => i) (v := fun _ => p) (e := fun _ _ => f) (fun _ _ => hpi)
    (by simpa using hip)
  refine ⟨W, a ⟨⟩, b ⟨⟩, Subtype.ext ?_, hab _ _⟩
  exact (by simpa using hsum : (a ⟨⟩).1 ≫ (b ⟨⟩).1 = 𝟙 W.X)

/-- `C_A` has finite biproducts when `C` has them. -/
theorem hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts D.CrossingObject := by
  classical
  refine ⟨fun n => ⟨fun f => ?_⟩⟩
  obtain ⟨W, p, q, hpq, hsum⟩ := exists_retract (X := f) (u := biproduct.π fun j => (f j).X)
    (v := biproduct.ι fun j => (f j).X)
    (e := fun j l => if h : j = l then eqToHom (congrArg f h) else 0) (fun j l => by
      by_cases h : j = l
      · subst h
        simp only [biproduct.ι_π_self, dite_true, eqToHom_refl]
        rfl
      · simp only [biproduct.ι_π_ne _ h, dif_neg h]
        rfl) biproduct.total
  refine hasBiproduct_of_total
    { pt := W
      π := p
      ι := q
      ι_π := fun j l => by
        rw [hpq]
        split_ifs <;> simp } ?_
  refine Subtype.ext (Eq.trans ?_ hsum)
  exact map_sum (⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ : (W ⟶ W) →+ (W.X ⟶ W.X)) _ _

end CrossingObject

end DefectTQFT.SpecialOrbifoldDatum

end
