import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided.Equivalence
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.LinearAlgebra.Dual.Lemmas


namespace CategoryTheory.CrossedBraidedEquivalenceWidening.LinearHull

open MonoidalCategory Limits Opposite ZeroObject

noncomputable def unitScalars : ℚˣ →* Aut (𝟙_ (FGModuleCat.{0} ℚ)) where
  toFun c :=
    { hom := (c : ℚ) • 𝟙 _
      inv := ((c⁻¹ : ℚˣ) : ℚ) • 𝟙 _
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }
  map_one' := Iso.ext (by
    change ((1 : ℚˣ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) = 𝟙 _
    simp)
  map_mul' a b := Iso.ext (by
    change ((a * b : ℚˣ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) =
      ((b : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ≫ ((a : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)))
    simp [smul_smul])

noncomputable def dualFunctor : (FGModuleCat.{0} ℚ)ᵒᵖ ⥤ FGModuleCat.{0} ℚ where
  obj V := FGModuleCat.of ℚ (Module.Dual ℚ V.unop)
  map f := FGModuleCat.ofHom f.unop.hom.hom.dualMap
  map_id _ := rfl
  map_comp _ _ := rfl

theorem scalarAut_unitScalars (X : FGModuleCat.{0} ℚ) (c : ℚˣ) :
    scalarAut ℚ (FGModuleCat.{0} ℚ) unitScalars X c = (c : ℚ) • 𝟙 X := by
  change (ρ_ X).inv ≫ X ◁ ((c : ℚ) • 𝟙 _) ≫ (ρ_ X).hom = _
  rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id]

theorem linearHullProperty_dualFunctor :
    linearHullProperty ℚ (FGModuleCat.{0} ℚ) unitScalars dualFunctor ∧
      ¬ IsZero (dualFunctor.obj (op (𝟙_ (FGModuleCat.{0} ℚ)))) := by
  refine ⟨fun X c => ?_, fun h => ?_⟩
  · rw [scalarAut_unitScalars]
    refine FGModuleCat.hom_ext
      (LinearMap.ext fun (φ : Module.Dual ℚ X) => LinearMap.ext fun v => ?_)
    change φ ((c : ℚ) • v) = (c : ℚ) • φ v
    exact map_smul φ _ v
  · have hz := (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map_isZero h
    have hsub : Subsingleton (Module.Dual ℚ ℚ) := ModuleCat.isZero_iff_subsingleton.mp hz
    have h1 := congrArg (fun φ : Module.Dual ℚ ℚ => φ 1) (hsub.elim LinearMap.id 0)
    exact one_ne_zero h1

theorem not_all_invertible :
    ¬ ∀ X : FGModuleCat.{0} ℚ, ∃ Y : FGModuleCat.{0} ℚ, Nonempty (X ⊗ Y ≅ 𝟙_ _) := by
  intro h
  obtain ⟨Y, ⟨e⟩⟩ := h 0
  have hXY : IsZero ((0 : FGModuleCat.{0} ℚ) ⊗ Y) := by
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, (isZero_zero _).eq_of_src (𝟙 _) 0,
      MonoidalPreadditive.zero_whiskerRight]
  have h1 := (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map_isZero (hXY.of_iso e.symm)
  have hsub : Subsingleton ℚ := ModuleCat.isZero_iff_subsingleton.mp h1
  exact one_ne_zero (hsub.elim (1 : ℚ) 0)

theorem scalarAut_point (X : Discrete PUnit.{1}) (c : ℚˣ) :
    scalarAut ℚ (Discrete PUnit.{1}) 1 X c = 𝟙 X :=
  Subsingleton.elim _ _

theorem linearHullProperty_point_zero :
    linearHullProperty ℚ (Discrete PUnit.{1}) 1
      ((Functor.const _).obj (0 : FGModuleCat.{0} ℚ)) :=
  fun _ _ => (isZero_zero (FGModuleCat.{0} ℚ)).eq_of_src _ _

theorem linearHull_point_isZero (F : LinearHull ℚ (Discrete PUnit.{1}) 1)
    (X : Discrete PUnit.{1}) : IsZero (F.obj.obj (op X)) := by
  have h := F.property X (Units.mk0 2 two_ne_zero)
  rw [scalarAut_point, op_id, F.obj.map_id, Units.val_mk0, two_smul] at h
  rw [IsZero.iff_id_eq_zero]
  simpa using h

theorem not_bijective_point :
    ¬ Function.Bijective (1 : ℚˣ →* Aut (𝟙_ (Discrete PUnit.{1}))) := by
  intro h
  have h1 := congrArg (fun u : ℚˣ => (u : ℚ))
    (h.1 (a₁ := -1) (a₂ := 1) (Iso.ext (Subsingleton.elim _ _)))
  norm_num at h1

theorem linearHull_point_zmodTwo :
    (∀ X : Discrete PUnit.{1}, ∃ Y : Discrete PUnit.{1}, Nonempty (X ⊗ Y ≅ 𝟙_ _)) ∧
      Function.Bijective (1 : (ZMod 2)ˣ →* Aut (𝟙_ (Discrete PUnit.{1}))) ∧
      linearHullProperty (ZMod 2) (Discrete PUnit.{1}) 1
        ((Functor.const _).obj (FGModuleCat.of (ZMod 2) (ZMod 2))) := by
  refine ⟨fun X => ⟨X, ⟨Discrete.eqToIso (Subsingleton.elim _ _)⟩⟩,
    ⟨fun a b _ => ?_, fun a => ⟨1, Iso.ext (Subsingleton.elim _ _)⟩⟩, fun X c => ?_⟩
  · have hu : ∀ a b : (ZMod 2)ˣ, a = b := by decide
    exact hu a b
  · have hc : (c : ZMod 2) = 1 := by revert c; decide
    rw [hc, one_smul]
    rfl

end CategoryTheory.CrossedBraidedEquivalenceWidening.LinearHull
