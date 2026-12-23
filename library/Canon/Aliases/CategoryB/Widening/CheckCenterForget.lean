import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Pi

namespace CenterForgetRows

open CategoryTheory MonoidalCategory TensorProduct

universe v u

/-- For a `ℂ`-module `X`, viewed as the central object `(X, c)` through the symmetric braiding,
the half-braiding component `c_{V,X} : V ⊗ X → X ⊗ V`, which Mathlib stores as the inverse of
`X.2.β V`, sends `v ⊗ x` to `x ⊗ v`, and `Center.forget` returns `X`.
Catalogue: qt-con-forgetful-functor-from-the-drinfeld-center. -/
theorem ofBraidedObj_halfBraiding_apply (X V : ModuleCat.{0} ℂ) (v : V) (x : X) :
    (Center.forget (ModuleCat.{0} ℂ)).obj (Center.ofBraidedObj X) = X ∧
      ((Center.ofBraidedObj X).2.β V).symm.hom (v ⊗ₜ x) = x ⊗ₜ v := by
  refine ⟨by simp, ?_⟩
  exact ModuleCat.MonoidalCategory.braiding_inv_apply (M := X) (N := V) x v

/-- Value at `V = X = ℂ²`: the half-braiding `c_{V,X}` of the central lift sends `e₀ ⊗ e₁` to
`e₁ ⊗ e₀`, which is not `e₀ ⊗ e₁`: the coordinate functional `a ⊗ b ↦ a₀ b₁` takes the value
`0` on the one and `1` on the other.
Catalogue: qt-con-forgetful-functor-from-the-drinfeld-center. -/
theorem ofBraidedObj_halfBraiding_value :
    ((Center.ofBraidedObj (ModuleCat.of ℂ (Fin 2 → ℂ))).2.β
        (ModuleCat.of ℂ (Fin 2 → ℂ))).symm.hom
        ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 1 1 : Fin 2 → ℂ)) =
      (Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 0 1 : Fin 2 → ℂ) ∧
    (Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ) ≠
      (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 1 1 : Fin 2 → ℂ) := by
  refine ⟨(ofBraidedObj_halfBraiding_apply _ _ _ _).2, fun h => ?_⟩
  have := congrArg (fun t => TensorProduct.lid ℂ ℂ
    (TensorProduct.map (LinearMap.proj 0) (LinearMap.proj 1) t)) h
  simp at this

/-- Value: `Center.forget` sends the central lift of `2 • β_{V,V}` at `V = ℂ²` to the map that
sends `e₀ ⊗ e₁` to `2 • (e₁ ⊗ e₀)`.
Catalogue: qt-con-forgetful-functor-from-the-drinfeld-center. -/
theorem forget_map_ofBraided_two_smul_braiding :
    (Center.forget (ModuleCat.{0} ℂ)).map ((Center.ofBraided (ModuleCat.{0} ℂ)).map
        ((2 : ℂ) • (β_ (ModuleCat.of ℂ (Fin 2 → ℂ)) (ModuleCat.of ℂ (Fin 2 → ℂ))).hom))
        ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 1 1 : Fin 2 → ℂ)) =
      (2 : ℂ) • ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 0 1 : Fin 2 → ℂ)) := by
  change ModuleCat.Hom.hom ((2 : ℂ) • (β_ (ModuleCat.of ℂ (Fin 2 → ℂ))
    (ModuleCat.of ℂ (Fin 2 → ℂ))).hom) ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ
      (Pi.single 1 1 : Fin 2 → ℂ)) = _
  rw [ModuleCat.hom_smul, LinearMap.smul_apply]
  exact congrArg ((2 : ℂ) • ·) (ModuleCat.MonoidalCategory.braiding_hom_apply _ _)

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [Linear ℂ C] [MonoidalLinear ℂ C]

/-- Over a preadditive, `ℂ`-linear monoidal category `C` whose tensor product is additive and
`ℂ`-linear, the forgetful functor `Center.forget` is faithful, and the sets of underlying
morphisms of central morphisms `X ⟶ Y` contain `0` and are closed under `+`, `-` and `r •`.
No preadditive or `ℂ`-linear structure on `Center C` is stated here.
Catalogue: qt-con-forgetful-functor-from-the-drinfeld-center. -/
theorem forget_additive_linear (X Y : Center C) :
    (∀ f g : X ⟶ Y, (Center.forget C).map f = (Center.forget C).map g → f = g) ∧
      (∃ h : X ⟶ Y, (Center.forget C).map h = 0) ∧
      (∀ f g : X ⟶ Y, ∃ h : X ⟶ Y,
        (Center.forget C).map h = (Center.forget C).map f + (Center.forget C).map g) ∧
      (∀ f : X ⟶ Y, ∃ h : X ⟶ Y, (Center.forget C).map h = -(Center.forget C).map f) ∧
      (∀ (r : ℂ) (f : X ⟶ Y), ∃ h : X ⟶ Y,
        (Center.forget C).map h = r • (Center.forget C).map f) := by
  refine ⟨fun f g hfg => Center.ext f g hfg, ⟨⟨0, fun U => ?_⟩, rfl⟩,
    fun f g => ⟨⟨f.f + g.f, fun U => ?_⟩, rfl⟩, fun f => ⟨⟨-f.f, fun U => ?_⟩, rfl⟩,
    fun r f => ⟨⟨r • f.f, fun U => ?_⟩, rfl⟩⟩
  · simp
  · rw [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, f.comm, g.comm]
  · have h₁ : (-f.f) ▷ U = -(f.f ▷ U) := (tensorRight U).map_neg
    have h₂ : U ◁ (-f.f) = -(U ◁ f.f) := (tensorLeft U).map_neg
    rw [h₁, h₂, Preadditive.neg_comp, Preadditive.comp_neg, f.comm]
  · rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, f.comm]

end Linear

/-- Value at `ℂ`-modules: for `V = ℂ²` there is a central endomorphism of the central lift of
`V ⊗ V` whose underlying map sends `e₀ ⊗ e₁` to `e₁ ⊗ e₀ + e₀ ⊗ e₁` (the witness is the sum of
the central lifts of `β_{V,V}` and of `𝟙_{V ⊗ V}`).
Catalogue: qt-con-forgetful-functor-from-the-drinfeld-center. -/
theorem forget_add_value :
    ∃ h : (Center.ofBraided (ModuleCat.{0} ℂ)).obj
          (ModuleCat.of ℂ (Fin 2 → ℂ) ⊗ ModuleCat.of ℂ (Fin 2 → ℂ)) ⟶
        (Center.ofBraided (ModuleCat.{0} ℂ)).obj
          (ModuleCat.of ℂ (Fin 2 → ℂ) ⊗ ModuleCat.of ℂ (Fin 2 → ℂ)),
      (Center.forget (ModuleCat.{0} ℂ)).map h
          ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 1 1 : Fin 2 → ℂ)) =
        (Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 0 1 : Fin 2 → ℂ) +
          (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 1 1 : Fin 2 → ℂ) := by
  obtain ⟨h, hh⟩ := (forget_additive_linear (C := ModuleCat.{0} ℂ) _ _).2.2.1
    ((Center.ofBraided (ModuleCat.{0} ℂ)).map
      (β_ (ModuleCat.of ℂ (Fin 2 → ℂ)) (ModuleCat.of ℂ (Fin 2 → ℂ))).hom)
    (𝟙 _)
  refine ⟨h, ?_⟩
  rw [hh]
  change ModuleCat.Hom.hom ((β_ (ModuleCat.of ℂ (Fin 2 → ℂ)) (ModuleCat.of ℂ (Fin 2 → ℂ))).hom +
    𝟙 _) ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 1 1 : Fin 2 → ℂ)) = _
  rw [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_id, LinearMap.id_apply]
  exact congrArg (· + _) (ModuleCat.MonoidalCategory.braiding_hom_apply _ _)

end CenterForgetRows
