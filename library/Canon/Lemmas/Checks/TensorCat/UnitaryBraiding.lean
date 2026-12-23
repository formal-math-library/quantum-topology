/-
Every braiding of a unitary fusion category is unitary.
-/
import Canon.Lemmas.TensorCat.UnitaryCentre

/-!
# Braidings of unitary fusion categories

Lan, Kong and Wen quote the theorem that every braiding of a unitary fusion category is unitary
(their Proposition 3.18, after Galindo and after Galindo, Hong and Rowell).  It is proved here for
`TensorCat.IsUnitaryFusion`.

* `dagger_braiding_of_isCStarFusion`, `isUnitaryBraidedFusion_of_isUnitaryFusion`: the theorem.
* `isUnitaryModular_iff_hasTrivialMugerCenter`: so a braided fusion category with a dagger is a
  unitary modular category exactly when it is a unitary fusion category with trivial Müger centre.

An object `X` with the half-braiding `c_{X,-}` is isomorphic in the Drinfeld centre to one with a
unitary half-braiding.  For a simple object `X` the isomorphism is a multiple of a unitary one, so
that `c_{X,-}` is unitary, and every object is a sum of simple ones.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace Checks.UnitaryBraiding

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C]

section CStar

variable [DaggerCategory C] [IsCStarFusion C]

/-- The braidings of a simple object with all objects are unitary. -/
theorem dagger_braiding_of_simple (X U : C) [Simple X] : dagger (β_ X U).hom = (β_ X U).inv := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  obtain ⟨Y, hY, ⟨e⟩⟩ := DrinfeldCenter.exists_unitary_halfBraiding_iso
    (show DrinfeldCenter C from (Center.ofBraided C).obj X)
  let γ := DrinfeldCenter.halfBraiding Y U
  let f : (DrinfeldCenter.forget C).obj Y ≅ X := (DrinfeldCenter.forget C).mapIso e
  have hf : f.hom ▷ U ≫ (β_ X U).hom = γ.hom ≫ U ◁ f.hom :=
    DrinfeldCenter.halfBraiding_comm e.hom U
  have hγ : dagger γ.hom = γ.inv := hY U
  -- the adjoint of `f` is a multiple of its inverse
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • 𝟙 X = dagger f.hom ≫ f.hom := by
    have hC : IsFusion ℂ C := inferInstance
    have : IsLocallyFinite ℂ C := hC.toIsLocallyFinite
    have := IsLocallyFinite.hasKernels ℂ C
    have := IsLocallyFinite.finite_hom (k := ℂ) X X
    exact endomorphism_simple_eq_smul_id ℂ _
  have h1 : dagger f.hom = c • f.inv := by
    rw [← cancel_mono f.hom, ← hc, Linear.smul_comp, Iso.inv_hom_id]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, dagger_eq_zero_iff] at h1
    exact id_nonzero X (by rw [← f.inv_hom_id, h1, comp_zero])
  have h2 : dagger f.inv = c⁻¹ • f.hom := by
    have h := dagger_hom_comp_dagger_inv f
    rw [h1, Linear.smul_comp] at h
    rw [← cancel_epi f.inv, Linear.comp_smul, Iso.inv_hom_id, ← h, smul_smul, inv_mul_cancel₀ hc0,
      one_smul]
  have h3 : (β_ X U).hom = f.inv ▷ U ≫ γ.hom ≫ U ◁ f.hom := by
    rw [← hf, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rw [← cancel_mono (β_ X U).hom, Iso.inv_hom_id, h3]
  simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_whiskerRight,
    hγ, h1, h2, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
  rw [inv_mul_cancel₀ hc0, one_smul]
  simp

/-- **Braidings are unitary**. -/
theorem dagger_braiding_of_isCStarFusion (X U : C) : dagger (β_ X U).hom = (β_ X U).inv := by
  have hC : IsFusion ℂ C := inferInstance
  have : IsSemisimple C := hC.toIsSemisimple
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject X
  have hsum : ∑ i, e.hom ≫ b.π i ≫ b.ι i ≫ e.inv = 𝟙 X := by
    have h : ∀ i, e.hom ≫ b.π i ≫ b.ι i ≫ e.inv = e.hom ≫ (b.π i ≫ b.ι i) ≫ e.inv := by simp
    rw [Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      IsBilimit.total hb, Category.id_comp, e.hom_inv_id]
  -- the adjoints of the braidings are natural in the first object
  have hnat : ∀ {Y : C} (f : X ⟶ Y),
      dagger (β_ X U).hom ≫ f ▷ U = U ◁ f ≫ dagger (β_ Y U).hom := by
    intro Y f
    have h := congrArg (fun t => dagger t)
      (BraidedCategory.braiding_naturality_left (dagger f) U)
    simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, dagger_dagger] at h
    exact h
  have hinv : ∀ {Y : C} (f : X ⟶ Y), (β_ X U).inv ≫ f ▷ U = U ◁ f ≫ (β_ Y U).inv := by
    intro Y f
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
      BraidedCategory.braiding_naturality_left]
  have key : ∀ i, dagger (β_ X U).hom ≫ (e.hom ≫ b.π i) ▷ U =
      (β_ X U).inv ≫ (e.hom ≫ b.π i) ▷ U := by
    intro i
    have := hS i
    rw [hnat, hinv, dagger_braiding_of_simple]
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    congrArg (fun t => t ≫ (b.ι i ≫ e.inv) ▷ U) (key i)
  simp only [Category.assoc, ← comp_whiskerRight] at h
  rwa [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← sum_whiskerRight, hsum, id_whiskerRight,
    Category.comp_id, Category.comp_id] at h

end CStar

section Unitary

variable (C)

/-- **Every braiding of a unitary fusion category is unitary** (Lan, Kong and Wen,
Proposition 3.18): a braided fusion category over `ℂ` with a dagger for which it is a unitary fusion
category is a unitary braided fusion category. -/
theorem isUnitaryBraidedFusion_of_isUnitaryFusion [DaggerCategory C] [IsUnitaryFusion C] :
    IsUnitaryBraidedFusion C :=
  have := FurtherNotions.isCStarFusion C
  { dagger_braiding := dagger_braiding_of_isCStarFusion }

/-- So a braided fusion category with a dagger is a unitary modular category exactly when it is a
unitary fusion category and only the multiples of the unit object are transparent. -/
theorem isUnitaryModular_iff_hasTrivialMugerCenter [DaggerCategory C] :
    IsUnitaryModular C ↔ IsUnitaryFusion C ∧ HasTrivialMugerCenter C :=
  ⟨fun h => ⟨h.toIsUnitaryFusion, h.hasTrivialMugerCenter⟩, fun ⟨_, h⟩ =>
    { isUnitaryBraidedFusion_of_isUnitaryFusion C with hasTrivialMugerCenter := h }⟩

end Unitary

end Checks.UnitaryBraiding
