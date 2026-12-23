import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.FurtherNotions.SurfaceGluing.Copairing

/-!
# Tests for the morphism dual to a pairing

* Laws: `λ ∘ λ̄ = 1`, and `λ̄` is divided by a number when `λ` is multiplied by it.
* The source's setting: for simple objects of a premodular category only `λ̄` is dual to `λ`.
* Values: for vector spaces, the sum of a dual basis and its basis over the dimension; in pointed
  categories, whose morphisms are numbers, the inverse number.
* What fails: without the factor the coevaluation is dual to `λ` in dimension `1` only.
* Outside the source: in dimension `0` the value is `0`.
-/

noncomputable section

universe w v u

namespace FurtherNotions.SurfaceGluing.CopairingTest

open CategoryTheory MonoidalCategory BraidedCategory TensorProduct
open ModifiedTrace (twistedCoevaluation)

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {U U' : C}

/-- The coevaluation on the other side, followed by `e⁻¹` and `λ`, is the dimension. -/
theorem twistedCoevaluation_comp_pairing (θ : 𝟭 C ≅ 𝟭 C) (e : U ≅ U'ᘁ) :
    (twistedCoevaluation θ U' ≫ e.inv ▷ U') ≫ e.hom ▷ U' ≫ ε_ U' (U'ᘁ : C) =
      TensorCat.ribbonDim θ U' := by
  rw [Category.assoc, ← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight, Category.id_comp,
    TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
  simp [twistedCoevaluation]

/-- In a ribbon category the second leg of a morphism `𝟙 ⟶ U ⊗ U'` can be bent. -/
theorem exists_eq_bend {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (g : 𝟙_ C ⟶ U ⊗ U') :
    ∃ h : U'ᘁ ⟶ U, g = twistedCoevaluation θ U' ≫ h ▷ U' := by
  let _ := TensorCat.twistedPairing θ U'
  refine ⟨(λ_ _).inv ≫ (tensorRightHomEquiv (𝟙_ C) (U'ᘁ : C) U' U).symm g, ?_⟩
  conv_lhs => rw [← (tensorRightHomEquiv (𝟙_ C) (U'ᘁ : C) U' U).apply_symm_apply g]
  rw [ModifiedTrace.twistedCoevaluation_eq_coevaluation hθ]
  generalize (tensorRightHomEquiv (𝟙_ C) (U'ᘁ : C) U' U).symm g = f
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  monoidal

end General

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {U U' : C}

/-- Laws: `λ ∘ λ̄ = 1`, when the dimension is not `0`. -/
theorem copairing_comp_pairing (e : U ≅ U'ᘁ) (h0 : TensorCat.ribbonScalarDim k θ U' ≠ 0) :
    copairing k θ e ≫ e.hom ▷ U' ≫ ε_ U' (U'ᘁ : C) = 𝟙 (𝟙_ C) := by
  have hd : TensorCat.ribbonScalarDim k θ U' • 𝟙 (𝟙_ C) = TensorCat.ribbonDim θ U' := by
    refine TensorCat.endScalar_smul_self k ?_
    by_contra hne
    exact h0 (dif_neg fun ⟨a, ha, _⟩ => hne ⟨a, ha⟩)
  rw [copairing, Linear.smul_comp, twistedCoevaluation_comp_pairing, ← hd, smul_smul,
    inv_mul_cancel₀ h0, one_smul]

/-- Outside the source: in dimension `0` the default is `0`. -/
theorem copairing_eq_zero (e : U ≅ U'ᘁ) (h0 : TensorCat.ribbonScalarDim k θ U' = 0) :
    copairing k θ e = 0 := by
  rw [copairing, h0, inv_zero, zero_smul]

/-- What fails: without the factor the coevaluation is not dual to `λ`, in other dimensions. -/
theorem twistedCoevaluation_comp_pairing_ne (e : U ≅ U'ᘁ)
    (h1 : TensorCat.ribbonScalarDim k θ U' ≠ 1) (hC : 𝟙 (𝟙_ C) ≠ 0) :
    (twistedCoevaluation θ U' ≫ e.inv ▷ U') ≫ e.hom ▷ U' ≫ ε_ U' (U'ᘁ : C) ≠ 𝟙 (𝟙_ C) :=
  fun h => h1 <| by
    rw [TensorCat.ribbonScalarDim, ← twistedCoevaluation_comp_pairing θ e, h,
      TensorCat.endScalar_id k hC]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Laws: when `λ` is multiplied by a number, `λ̄` is divided by it. -/
theorem copairing_of_smul {e e' : U ≅ U'ᘁ} {a : k} (ha : a ≠ 0) (h : e'.hom = a • e.hom) :
    copairing k θ e' = a⁻¹ • copairing k θ e := by
  have h1 : e'.inv = a⁻¹ • e.inv := by
    rw [← cancel_mono e'.hom, e'.inv_hom_id, h, Linear.smul_comp, Linear.comp_smul, e.inv_hom_id,
      smul_smul, inv_mul_cancel₀ ha, one_smul]
  simp [copairing, h1, smul_comm a⁻¹]

/-- The source's setting: in a premodular category over an algebraically closed field, with `U'`
simple, `λ̄` is the only morphism with `λ ∘ λ̄ = 1`. -/
theorem comp_pairing_eq_one_iff [IsAlgClosed k] (hθ : TensorCat.IsPremodular k θ) [Simple U']
    (e : U ≅ U'ᘁ) (g : 𝟙_ C ⟶ U ⊗ U') :
    g ≫ e.hom ▷ U' ≫ ε_ U' (U'ᘁ : C) = 𝟙 (𝟙_ C) ↔ g = copairing k θ e := by
  have := hθ.1
  refine ⟨fun h => ?_, fun h => h ▸ copairing_comp_pairing e
    (TensorCat.ribbonScalarDim_ne_zero k θ U')⟩
  obtain ⟨f, rfl⟩ := exists_eq_bend hθ.2 g
  have : Simple (U'ᘁ : C) := TensorCat.IsMultitensor.simple_of_exactPairing k U' (U'ᘁ : C)
  obtain ⟨a, ha⟩ := TensorCat.exists_smul_id_eq
    (TensorCat.IsLocallyFinite.bijective_algebraMap_end k (U'ᘁ : C)) (f ≫ e.hom)
  obtain rfl : f = a • e.inv := by
    rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, ← ha, Linear.smul_comp,
      Category.id_comp]
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsFusion.unit_end
  have hone : (a * TensorCat.ribbonScalarDim k θ U') • 𝟙 (𝟙_ C) = (1 : k) • 𝟙 (𝟙_ C) := by
    have hd : TensorCat.ribbonScalarDim k θ U' • 𝟙 (𝟙_ C) = TensorCat.ribbonDim θ U' :=
      TensorCat.endScalar_smul_id_eq hu _
    rw [mul_smul, hd, one_smul, ← h, ← twistedCoevaluation_comp_pairing θ e]
    simp
  have he : a = (TensorCat.ribbonScalarDim k θ U')⁻¹ := eq_inv_of_mul_eq_one_left
    (TensorCat.smul_id_injective k (TensorCat.id_ne_zero_of_bijective_algebraMap hu) hone)
  rw [copairing, ← he]
  simp

end Linear

section Values

variable {K : Type u} [Field K]

/-- A dual basis and its basis add up to the identity. -/
theorem dualTensorHom_sum_coord {W : Type u} [AddCommGroup W] [Module K W] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K W) :
    dualTensorHom K W W (∑ i, b.coord i ⊗ₜ[K] b i) = LinearMap.id := by
  ext x
  simp [dualTensorHom_apply, b.sum_repr]

/-- The coevaluation of a vector space, with its factors exchanged, in any basis. -/
theorem comm_coevaluation {W : Type u} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι K W) :
    TensorProduct.comm K W (Module.Dual K W) (coevaluation K W (1 : K)) =
      ∑ i, b.coord i ⊗ₜ[K] b i := by
  apply (dualTensorHomEquiv K W W).injective
  show dualTensorHom K W W _ = dualTensorHom K W W _
  rw [dualTensorHom_sum_coord b, coevaluation_apply_one, map_sum]
  exact dualTensorHom_sum_coord _

/-- Values: for finite-dimensional vector spaces `λ̄` is the sum of a dual basis, under `e⁻¹`, and
its basis, over the dimension. -/
theorem copairing_apply_one {U V : FGModuleCat.{u} K} {n : ℕ} (b : Module.Basis (Fin n) K V)
    (e : U ≅ Vᘁ) : (copairing K (Iso.refl _) e).hom.hom (1 : K) =
      (n : K)⁻¹ • ∑ i, e.inv.hom.hom (b.coord i) ⊗ₜ[K] b i := by
  have h0 : twistedCoevaluation (Iso.refl _) V = η_ V (Vᘁ : FGModuleCat K) ≫ (β_ V Vᘁ).hom := by
    simp [twistedCoevaluation]
  have h1 : (twistedCoevaluation (Iso.refl _) V).hom.hom (1 : K) = ∑ i, b.coord i ⊗ₜ[K] b i := by
    rw [h0]
    exact comm_coevaluation b
  rw [copairing, TensorCat.ribbonScalarDim, TensorCat.fgModuleCat_endScalar_ribbonDim_refl,
    Module.finrank_eq_card_basis b, Fintype.card_fin]
  show (n : K)⁻¹ • (e.inv ▷ V).hom.hom ((twistedCoevaluation (Iso.refl _) V).hom.hom (1 : K)) = _
  rw [h1]
  exact congrArg _ (map_sum _ _ _)

open TensorCat TensorCat.Pointed in
/-- Values: in a pointed category `λ̄` is the inverse of the number of `e`, for any twist. -/
theorem scalar_copairing {G : Type v} [AddCommGroup G] {b : Bicharacter G K}
    (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) {x y : Pointed b} (e : x ≅ yᘁ) :
    scalar (copairing K θ e) * scalar e.hom = 1 := by
  have h0 : ribbonScalarDim K θ y ≠ 0 := by
    have h : scalar (θ.hom.app y) * scalar (θ.inv.app y) = 1 := by
      rw [← scalar_comp, Iso.hom_inv_id_app, scalar_id]
    rw [ribbonScalarDim, endScalar_ribbonDim]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one h) (Units.ne_zero _)
  have h := congrArg scalar (copairing_comp_pairing e h0)
  simpa using h

end Values

end FurtherNotions.SurfaceGluing.CopairingTest

end
