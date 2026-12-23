import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Model
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Affine test schemes and the charts of the curve over them

Every affine scheme over `k` is the spectrum of a `k`-algebra `R`, and morphisms between them are
maps of algebras. For a curve with two charts we fix the model of `X × Spec R` on the charts
`U_i × Spec R`; the models of two algebras correspond along a map between them.

## Main definitions

* `ClassicalLanglands.Picard.specOver`, `specOverMap`.
* `ClassicalLanglands.Picard.TwoChartCover.model`.

## Main results

* `ClassicalLanglands.Picard.exists_specOverMap_eq`, `nonempty_iso_specOver`.
* `ClassicalLanglands.Picard.TwoChartCover.appLE_model_e₀` and its variants: compatibility.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open ClassicalLanglands.CurveBridge
open scoped TensorProduct

noncomputable section

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k]

variable (k) in
/-- The spectrum of a `k`-algebra as a scheme over `k`. -/
@[reducible] def specOver (R : Type u) [CommRing R] [Algebra k R] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

variable {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  [CommRing R''] [Algebra k R'']

/-- The morphism of spectra given by a map of algebras. -/
def specOverMap (φ : R →ₐ[k] R') : specOver k R' ⟶ specOver k R :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext φ.commutes)

@[simp]
theorem specOverMap_left (φ : R →ₐ[k] R') :
    (specOverMap φ).left = Spec.map (CommRingCat.ofHom φ.toRingHom) := rfl

theorem specOverMap_id : specOverMap (AlgHom.id k R) = 𝟙 (specOver k R) :=
  Over.OverMorphism.ext (Spec.map_id (CommRingCat.of R))

theorem specOverMap_comp (φ : R →ₐ[k] R') (ψ : R' →ₐ[k] R'') :
    specOverMap (ψ.comp φ) = specOverMap ψ ≫ specOverMap φ :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom φ.toRingHom)
    (CommRingCat.ofHom ψ.toRingHom))

theorem specOverMap_injective :
    Function.Injective (specOverMap : (R →ₐ[k] R') → (specOver k R' ⟶ specOver k R)) :=
  fun _ _ h ↦ AlgHom.ext fun a ↦
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg (·.left) h))) a

/-- Every morphism of spectra over `k` is given by a map of algebras. -/
theorem exists_specOverMap_eq (a : specOver k R' ⟶ specOver k R) :
    ∃ φ : R →ₐ[k] R', specOverMap φ = a := by
  have h : CommRingCat.ofHom (algebraMap k R) ≫ Spec.preimage a.left =
      CommRingCat.ofHom (algebraMap k R') :=
    Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage]; exact Over.w a)
  exact ⟨⟨(Spec.preimage a.left).hom, fun c ↦ ConcreteCategory.congr_hom h c⟩,
    Over.OverMorphism.ext (Spec.map_preimage a.left)⟩

/-- An affine scheme over `k` is the spectrum of a `k`-algebra. -/
theorem nonempty_iso_specOver (Y : Over (Spec (.of k))) [IsAffine Y.left] :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R), Nonempty (Y ≅ specOver k R) := by
  let φ := Spec.preimage (Y.left.isoSpec.inv ≫ Y.hom)
  let _ : Algebra k Γ(Y.left, ⊤) := φ.hom.toAlgebra
  refine ⟨Γ(Y.left, ⊤), inferInstance, inferInstance, ⟨Over.isoMk Y.left.isoSpec ?_⟩⟩
  change Y.left.isoSpec.hom ≫ Spec.map φ = Y.hom
  rw [Spec.map_preimage, Iso.hom_inv_id_assoc]

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom)

namespace TwoChartCover

variable (R) in
/-- The model of `X × Spec R` on the charts `U_i × Spec R`. -/
def model : C.toTwoChartCurve.Model R (X ⊗ specOver k R).left :=
  (C.exists_model (g := (fst X _).left) (q := (snd X (specOver k R)).left)
    (IsPullback.of_hasPullback _ _)).choose

theorem model_U₀ : (C.model R).U₀ = (fst X (specOver k R)).left ⁻¹ᵁ C.U₀ :=
  (C.exists_model (g := (fst X _).left) (q := (snd X (specOver k R)).left)
    (IsPullback.of_hasPullback _ _)).choose_spec.choose

theorem model_U₁ : (C.model R).U₁ = (fst X (specOver k R)).left ⁻¹ᵁ C.U₁ :=
  (C.exists_model (g := (fst X _).left) (q := (snd X (specOver k R)).left)
    (IsPullback.of_hasPullback _ _)).choose_spec.choose_spec.choose

theorem model_U₀_inf_U₁ :
    (C.model R).U₀ ⊓ (C.model R).U₁ = (fst X (specOver k R)).left ⁻¹ᵁ (C.U₀ ⊓ C.U₁) := by
  rw [C.model_U₀, C.model_U₁]
  rfl

theorem model_e₀_tmul (r : R) (a : Γ(X.left, C.U₀)) :
    (C.model R).e₀ (r ⊗ₜ a) = baseFunctions (snd X (specOver k R)).left (C.model R).U₀ r *
      (fst X (specOver k R)).left.appLE C.U₀ (C.model R).U₀ C.model_U₀.le a :=
  (C.exists_model (g := (fst X _).left) (q := (snd X (specOver k R)).left)
    (IsPullback.of_hasPullback _ _)).choose_spec.choose_spec.choose_spec.1 r a

theorem model_e₁_tmul (r : R) (a : Γ(X.left, C.U₁)) :
    (C.model R).e₁ (r ⊗ₜ a) = baseFunctions (snd X (specOver k R)).left (C.model R).U₁ r *
      (fst X (specOver k R)).left.appLE C.U₁ (C.model R).U₁ C.model_U₁.le a :=
  (C.exists_model (g := (fst X _).left) (q := (snd X (specOver k R)).left)
    (IsPullback.of_hasPullback _ _)).choose_spec.choose_spec.choose_spec.2.1 r a

theorem model_e_tmul (r : R) (a : Γ(X.left, C.U₀ ⊓ C.U₁)) :
    (C.model R).e (r ⊗ₜ a) =
      baseFunctions (snd X (specOver k R)).left ((C.model R).U₀ ⊓ (C.model R).U₁) r *
        (fst X (specOver k R)).left.appLE (C.U₀ ⊓ C.U₁) ((C.model R).U₀ ⊓ (C.model R).U₁)
          C.model_U₀_inf_U₁.le a :=
  (C.exists_model (g := (fst X _).left) (q := (snd X (specOver k R)).left)
    (IsPullback.of_hasPullback _ _)).choose_spec.choose_spec.choose_spec.2.2 r a

variable (φ : R →ₐ[k] R')

theorem preimage_model_U₀ :
    (X ◁ specOverMap φ).left ⁻¹ᵁ (C.model R).U₀ = (C.model R').U₀ := by
  rw [C.model_U₀, C.model_U₀, ← Scheme.Hom.comp_preimage, ← Over.comp_left, whiskerLeft_fst]

theorem preimage_model_U₁ :
    (X ◁ specOverMap φ).left ⁻¹ᵁ (C.model R).U₁ = (C.model R').U₁ := by
  rw [C.model_U₁, C.model_U₁, ← Scheme.Hom.comp_preimage, ← Over.comp_left, whiskerLeft_fst]

theorem preimage_model_U₀_inf_U₁ :
    (X ◁ specOverMap φ).left ⁻¹ᵁ ((C.model R).U₀ ⊓ (C.model R).U₁) =
      (C.model R').U₀ ⊓ (C.model R').U₁ := by
  rw [C.model_U₀_inf_U₁, C.model_U₀_inf_U₁, ← Scheme.Hom.comp_preimage, ← Over.comp_left,
    whiskerLeft_fst]

omit [IsSmoothProjectiveCurve X.hom] in
/-- A function `r ⊗ a` on `U × Spec R` pulls back to `φ r ⊗ a`. -/
theorem appLE_whiskerLeft {U : X.left.Opens} {W : (X ⊗ specOver k R).left.Opens}
    {W' : (X ⊗ specOver k R').left.Opens} (h : W ≤ (fst X (specOver k R)).left ⁻¹ᵁ U)
    (h' : W' ≤ (fst X (specOver k R')).left ⁻¹ᵁ U)
    (hW : W' ≤ (X ◁ specOverMap φ).left ⁻¹ᵁ W) (r : R) (a : Γ(X.left, U)) :
    (X ◁ specOverMap φ).left.appLE W W' hW
        (baseFunctions (snd X (specOver k R)).left W r *
          (fst X (specOver k R)).left.appLE U W h a) =
      baseFunctions (snd X (specOver k R')).left W' (φ r) *
        (fst X (specOver k R')).left.appLE U W' h' a := by
  rw [map_mul]
  congr 1
  · have key : (Scheme.ΓSpecIso (.of R)).inv ≫ (snd X (specOver k R)).left.appLE ⊤ W le_top ≫
        (X ◁ specOverMap φ).left.appLE W W' hW =
      CommRingCat.ofHom φ.toRingHom ≫ (Scheme.ΓSpecIso (.of R')).inv ≫
        (snd X (specOver k R')).left.appLE ⊤ W' le_top := by
      have hsq : (X ◁ specOverMap φ).left ≫ (snd X (specOver k R)).left =
          (snd X (specOver k R')).left ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) := by
        rw [← Over.comp_left, whiskerLeft_snd]; rfl
      rw [Scheme.Hom.appLE_comp_appLE _ _ ⊤ W W' le_top hW]
      simp only [hsq]
      rw [Scheme.Hom.comp_appLE, ← Category.assoc, ← Category.assoc]
      congr 1
      exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)).symm
    exact ConcreteCategory.congr_hom key r
  · have key : (fst X (specOver k R)).left.appLE U W h ≫
        (X ◁ specOverMap φ).left.appLE W W' hW =
      (fst X (specOver k R')).left.appLE U W' h' := by
      rw [Scheme.Hom.appLE_comp_appLE]
      simp only [← Over.comp_left, whiskerLeft_fst]
    exact ConcreteCategory.congr_hom key a

/-- The models correspond on the first chart. -/
theorem appLE_model_e₀ (z : R ⊗[k] C.toTwoChartCurve.A₀) :
    (X ◁ specOverMap φ).left.appLE (C.model R).U₀ (C.model R').U₀ (C.preimage_model_U₀ φ).ge
        ((C.model R).e₀ z) =
      (C.model R').e₀ (Algebra.TensorProduct.map φ (AlgHom.id k _) z) := by
  refine RingHom.congr_fun (ringHom_tensor_ext (k := k)
    (φ := ((X ◁ specOverMap φ).left.appLE _ _ (C.preimage_model_U₀ φ).ge).hom.comp
      (C.model R).e₀.toRingHom)
    (ψ := (C.model R').e₀.toRingHom.comp (Algebra.TensorProduct.map φ (AlgHom.id k _)).toRingHom)
    fun r a ↦ ?_) z
  exact ((congrArg _ (C.model_e₀_tmul r a)).trans
    (appLE_whiskerLeft φ C.model_U₀.le C.model_U₀.le _ r a)).trans (C.model_e₀_tmul _ a).symm

/-- The models correspond on the second chart. -/
theorem appLE_model_e₁ (z : R ⊗[k] C.toTwoChartCurve.A₁) :
    (X ◁ specOverMap φ).left.appLE (C.model R).U₁ (C.model R').U₁ (C.preimage_model_U₁ φ).ge
        ((C.model R).e₁ z) =
      (C.model R').e₁ (Algebra.TensorProduct.map φ (AlgHom.id k _) z) := by
  refine RingHom.congr_fun (ringHom_tensor_ext (k := k)
    (φ := ((X ◁ specOverMap φ).left.appLE _ _ (C.preimage_model_U₁ φ).ge).hom.comp
      (C.model R).e₁.toRingHom)
    (ψ := (C.model R').e₁.toRingHom.comp (Algebra.TensorProduct.map φ (AlgHom.id k _)).toRingHom)
    fun r a ↦ ?_) z
  exact ((congrArg _ (C.model_e₁_tmul r a)).trans
    (appLE_whiskerLeft φ C.model_U₁.le C.model_U₁.le _ r a)).trans (C.model_e₁_tmul _ a).symm

/-- The models correspond on the intersection of the charts. -/
theorem appLE_model_e (z : R ⊗[k] C.toTwoChartCurve.A) :
    (X ◁ specOverMap φ).left.appLE _ _ (C.preimage_model_U₀_inf_U₁ φ).ge ((C.model R).e z) =
      (C.model R').e (Algebra.TensorProduct.map φ (AlgHom.id k _) z) := by
  refine RingHom.congr_fun (ringHom_tensor_ext (k := k)
    (φ := ((X ◁ specOverMap φ).left.appLE _ _ (C.preimage_model_U₀_inf_U₁ φ).ge).hom.comp
      (C.model R).e.toRingHom)
    (ψ := (C.model R').e.toRingHom.comp (Algebra.TensorProduct.map φ (AlgHom.id k _)).toRingHom)
    fun r a ↦ ?_) z
  exact ((congrArg _ (C.model_e_tmul r a)).trans
    (appLE_whiskerLeft φ C.model_U₀_inf_U₁.le C.model_U₀_inf_U₁.le _ r a)).trans
      (C.model_e_tmul _ a).symm

end TwoChartCover

end ClassicalLanglands.Picard
