import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Charts of a curve over an affine base

If two affine opens cover a scheme `Y`, with functions on them and on their intersection those of a
two-chart curve extended to `R`, line bundles on `Y` are bundles on the two charts. A cover of a
curve `X` by two charts gives such a model on every pullback of `X` to `Spec R`.

## Main results

* `ClassicalLanglands.Picard.exists_tensorEquiv`: functions on `U × Spec R` for affine `U`.
* `ClassicalLanglands.Picard.TwoChartCover.exists_model`: the model of `X × Spec R`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ClassicalLanglands.CurveBridge
open scoped TensorProduct

noncomputable section

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

namespace TwoChartCurve

/-- Two affine opens of `Y` covering it, whose rings, with that of their intersection, are those of
`C` over `R`. -/
structure Model (C : TwoChartCurve k) (R : Type u) [CommRing R] [Algebra k R]
    (Y : Scheme.{u}) where
  /-- The first chart. -/
  U₀ : Y.Opens
  /-- The second chart. -/
  U₁ : Y.Opens
  isAffineOpen₀ : IsAffineOpen U₀
  isAffineOpen₁ : IsAffineOpen U₁
  isAffineOpen : IsAffineOpen (U₀ ⊓ U₁)
  sup_eq_top : U₀ ⊔ U₁ = ⊤
  /-- The functions on the first chart. -/
  e₀ : R ⊗[k] C.A₀ ≃+* Γ(Y, U₀)
  /-- The functions on the second chart. -/
  e₁ : R ⊗[k] C.A₁ ≃+* Γ(Y, U₁)
  /-- The functions on the intersection. -/
  e : R ⊗[k] C.A ≃+* Γ(Y, U₀ ⊓ U₁)
  map_e₀ : ∀ a, Y.presheaf.map (homOfLE inf_le_left).op (e₀ a) = e (C.res₀ R a)
  map_e₁ : ∀ a, Y.presheaf.map (homOfLE inf_le_right).op (e₁ a) = e (C.res₁ R a)

end TwoChartCurve

variable {X Y : Scheme.{u}} {f : X ⟶ Spec (.of k)} {g : Y ⟶ X} {q : Y ⟶ Spec (.of R)}

variable (q) in
/-- Functions of the base on an open of a scheme over `Spec R`. -/
abbrev baseFunctions (W : Y.Opens) : R →+* Γ(Y, W) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ q.appLE ⊤ W le_top).hom

/-- The functions of the base are compatible with restriction. -/
theorem map_baseFunctions {W W' : Y.Opens} (h : W' ≤ W) (r : R) :
    Y.presheaf.map (homOfLE h).op (baseFunctions q W r) = baseFunctions q W' r := by
  simp only [baseFunctions, ← ConcreteCategory.comp_apply, Category.assoc]
  exact ConcreteCategory.congr_hom
    (congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·) (q.appLE_map le_top (homOfLE h).op)) r

/-- Ring maps out of a tensor product agreeing on pure tensors are equal. -/
theorem ringHom_tensor_ext {A B : Type*} [CommRing A] [Algebra k A] [CommRing B]
    {φ ψ : R ⊗[k] A →+* B} (h : ∀ r a, φ (r ⊗ₜ a) = ψ (r ⊗ₜ a)) : φ = ψ := by
  refine RingHom.ext fun x ↦ ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul r a => exact h r a

/-- Over an affine open `U` of `X` the functions on `X ×_k Spec R` are `R ⊗_k Γ(X, U)`. -/
theorem exists_tensorEquiv
    (H : IsPullback g q f (Spec.map (CommRingCat.ofHom (algebraMap k R)))) {U : X.Opens}
    (hU : IsAffineOpen U) :
    letI := (constants f U).toAlgebra
    ∃ e : R ⊗[k] Γ(X, U) ≃+* Γ(Y, g ⁻¹ᵁ U),
      ∀ r a, e (r ⊗ₜ a) = baseFunctions q _ r * g.app U a := by
  let := (constants f U).toAlgebra
  have hUY : g ⁻¹ᵁ U = g ⁻¹ᵁ U ⊓ q ⁻¹ᵁ ⊤ := by simp
  have h := ((isIso_pushoutSection_iff H (US := ⊤) le_top le_top hUY).1
    (isIso_pushoutSection_of_isAffineOpen H le_top le_top hUY (isAffineOpen_top _)
      (isAffineOpen_top _) hU)).flip
  have h' : IsPushout (CommRingCat.ofHom (algebraMap k R))
      (CommRingCat.ofHom (algebraMap k Γ(X, U))) (CommRingCat.ofHom (baseFunctions q (g ⁻¹ᵁ U)))
      (g.app U) := by
    refine h.of_iso (Scheme.ΓSpecIso (.of k)) (Scheme.ΓSpecIso (.of R)) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · simp only [Scheme.Hom.appLE]
      erw [Category.comp_id]
      exact Scheme.ΓSpecIso_naturality _
    · simp [RingHom.algebraMap_toAlgebra, constants, Scheme.Hom.appLE]
    · simp
    · simp [Scheme.Hom.app_eq_appLE]
  have ht := CommRingCat.isPushout_tensorProduct k R Γ(X, U)
  let i := ht.isoIsPushout _ _ h'
  refine ⟨i.commRingCatIsoToRingEquiv, fun r a ↦ ?_⟩
  have h1 : ∀ r : R, i.hom (r ⊗ₜ (1 : Γ(X, U))) = baseFunctions q (g ⁻¹ᵁ U) r := fun r ↦
    ConcreteCategory.congr_hom (ht.inl_isoIsPushout_hom _ _ h') r
  have h2 : ∀ a : Γ(X, U), i.hom ((1 : R) ⊗ₜ a) = g.app U a := fun a ↦
    ConcreteCategory.congr_hom (ht.inr_isoIsPushout_hom _ _ h') a
  change i.hom (r ⊗ₜ a) = _
  rw [← h1, ← h2, ← map_mul]
  simp

/-- A cover of a curve by two charts gives charts on its pullback to `Spec R`, on which a function
`r ⊗ a` is `r` times the pullback of `a`. -/
theorem TwoChartCover.exists_model [IsSmoothProjectiveCurve f] (C : TwoChartCover f)
    (H : IsPullback g q f (Spec.map (CommRingCat.ofHom (algebraMap k R)))) :
    ∃ M : C.toTwoChartCurve.Model R Y,
      ∃ (h₀ : M.U₀ = g ⁻¹ᵁ C.U₀) (h₁ : M.U₁ = g ⁻¹ᵁ C.U₁),
        (∀ (r : R) (a : Γ(X, C.U₀)),
          M.e₀ (r ⊗ₜ a) = baseFunctions q M.U₀ r * g.appLE C.U₀ M.U₀ h₀.le a) ∧
        (∀ (r : R) (a : Γ(X, C.U₁)),
          M.e₁ (r ⊗ₜ a) = baseFunctions q M.U₁ r * g.appLE C.U₁ M.U₁ h₁.le a) ∧
        ∀ (r : R) (a : Γ(X, C.U₀ ⊓ C.U₁)),
          M.e (r ⊗ₜ a) = baseFunctions q (M.U₀ ⊓ M.U₁) r *
            g.appLE (C.U₀ ⊓ C.U₁) (M.U₀ ⊓ M.U₁) (by rw [h₀, h₁]; rfl) a := by
  have : IsAffineHom g :=
    MorphismProperty.of_isPullback H.flip (inferInstance :
      IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k R))))
  have hU : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  let := (constants f C.U₀).toAlgebra
  let := (constants f C.U₁).toAlgebra
  let := (constants f (C.U₀ ⊓ C.U₁)).toAlgebra
  obtain ⟨e₀, he₀⟩ := exists_tensorEquiv H C.isAffineOpen₀
  obtain ⟨e₁, he₁⟩ := exists_tensorEquiv H C.isAffineOpen₁
  obtain ⟨e, he⟩ := exists_tensorEquiv H hU
  refine ⟨{ U₀ := g ⁻¹ᵁ C.U₀
            U₁ := g ⁻¹ᵁ C.U₁
            isAffineOpen₀ := C.isAffineOpen₀.preimage g
            isAffineOpen₁ := C.isAffineOpen₁.preimage g
            isAffineOpen := hU.preimage g
            sup_eq_top := ?_
            e₀ := e₀
            e₁ := e₁
            e := e
            map_e₀ := fun a ↦ ?_
            map_e₁ := fun a ↦ ?_ }, rfl, rfl, fun r a ↦ ?_, fun r a ↦ ?_, fun r a ↦ ?_⟩
  · rw [← Scheme.Hom.preimage_sup, C.sup_eq_top]; rfl
  · refine RingHom.congr_fun (ringHom_tensor_ext (φ := (Y.presheaf.map _).hom.comp e₀.toRingHom)
      (ψ := e.toRingHom.comp (C.toTwoChartCurve.res₀ R).toRingHom) fun r a ↦ ?_) a
    refine Eq.trans ?_ (he r _).symm
    refine (congrArg _ (he₀ r a)).trans
      ((map_mul (Y.presheaf.map (homOfLE (inf_le_left : _ ⊓ _ ≤ _)).op).hom _ _).trans ?_)
    exact congrArg₂ (· * ·) (map_baseFunctions _ r)
      (ConcreteCategory.congr_hom (g.naturality (homOfLE inf_le_left).op) a).symm
  · refine RingHom.congr_fun (ringHom_tensor_ext (φ := (Y.presheaf.map _).hom.comp e₁.toRingHom)
      (ψ := e.toRingHom.comp (C.toTwoChartCurve.res₁ R).toRingHom) fun r a ↦ ?_) a
    refine Eq.trans ?_ (he r _).symm
    refine (congrArg _ (he₁ r a)).trans
      ((map_mul (Y.presheaf.map (homOfLE (inf_le_right : _ ⊓ _ ≤ _)).op).hom _ _).trans ?_)
    exact congrArg₂ (· * ·) (map_baseFunctions _ r)
      (ConcreteCategory.congr_hom (g.naturality (homOfLE inf_le_right).op) a).symm
  · exact (he₀ r a).trans (congrArg _ (ConcreteCategory.congr_hom g.app_eq_appLE a))
  · exact (he₁ r a).trans (congrArg _ (ConcreteCategory.congr_hom g.app_eq_appLE a))
  · exact (he r a).trans (congrArg _ (ConcreteCategory.congr_hom g.app_eq_appLE a))

end ClassicalLanglands.Picard
