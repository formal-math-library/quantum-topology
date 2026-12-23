/-
Closed morphisms of degree zero in a differential graded category.
-/
import Canon.CategoryTheory.Linear.ModuleOverCategory.Restrict
import Canon.Lemmas.CategoryTheory.Linear.QuasiIsoTensor

/-!
# Closed morphisms of degree `0`

Composition with a closed morphism of degree `0` keeps degrees and commutes with the differentials
and with unions.

## Main results

* `CategoryTheory.ChainDGCategory.d_comp_of_left`, `CategoryTheory.ChainDGCategory.d_comp_of_right`
* `CategoryTheory.ChainDGCategory.closedDegZero_inv`: inverses are closed.
* `CategoryTheory.ChainDGCategory.tensorHom_comp_of_left`,
  `CategoryTheory.ChainDGCategory.tensorHom_comp_of_right`: the interchange law without signs.
-/

universe w v u v' u'

namespace CategoryTheory

namespace ChainDGCategory

open DGSymmetricMonoidalCategory

/-- A linear map that keeps degrees commutes with taking homogeneous parts. -/
theorem decompose_map {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition ℳ]
    [DirectSum.Decomposition 𝒩] (F : M →ₗ[R] N) (hF : ∀ {n x}, x ∈ ℳ n → F x ∈ 𝒩 n) (x : M)
    (n : ℤ) :
    F (DirectSum.decompose ℳ x n) = DirectSum.decompose 𝒩 (F x) n := by
  induction x using DirectSum.Decomposition.inductionOn (ℳ := ℳ) with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous m x =>
    rw [DirectSum.decompose_coe, DirectSum.decompose_of_mem 𝒩 (hF x.2)]
    by_cases h : m = n
    · subst h
      simp
    · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

section Composition

variable {X Y Z : C} {n : ℤ}

theorem comp_mem_of_right {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ∈ homDeg X Y n) (hg : g ∈ homDeg Y Z 0) :
    f ≫ g ∈ homDeg X Z n := by
  have := comp_mem hf hg
  rwa [add_zero] at this

theorem comp_mem_of_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ∈ homDeg X Y 0) (hg : g ∈ homDeg Y Z n) :
    f ≫ g ∈ homDeg X Z n := by
  have := comp_mem hf hg
  rwa [zero_add] at this

theorem d_comp_of_right (f : X ⟶ Y) {g : Y ⟶ Z} (hg : closedDegZero C g) :
    d X Z (f ≫ g) = d X Y f ≫ g := by
  rw [d_comp f hg.1, hg.2, Limits.comp_zero, zero_add, Int.negOnePow_zero, one_smul]

theorem d_comp_of_left {f : X ⟶ Y} (hf : closedDegZero C f) (g : Y ⟶ Z) :
    d X Z (f ≫ g) = f ≫ d Y Z g := by
  induction g using DirectSum.Decomposition.inductionOn (ℳ := homDeg Y Z) with
  | zero => simp
  | add g g' hg hg' => simp only [Preadditive.comp_add, map_add, hg, hg']
  | homogeneous g => rw [d_comp f g.2, hf.2, Limits.zero_comp, smul_zero, add_zero]

/-- The inverse of a closed morphism of degree `0` is closed of degree `0`. -/
theorem closedDegZero_inv (f : X ⟶ Y) [IsIso f] (hf : closedDegZero C f) :
    closedDegZero C (inv f) := by
  refine ⟨?_, ?_⟩
  · have h := decompose_map (ℳ := homDeg Y X) (𝒩 := homDeg X X) (Linear.leftComp R X f)
      (comp_mem_of_left hf.1) (inv f) 0
    have h' : f ≫ (DirectSum.decompose (homDeg Y X) (inv f) 0 : Y ⟶ X) = 𝟙 X := by
      refine h.trans ?_
      rw [Linear.leftComp_apply, IsIso.hom_inv_id]
      exact DirectSum.decompose_of_mem_same _ (id_mem X)
    exact IsIso.eq_inv_of_hom_inv_id h' ▸ (DirectSum.decompose (homDeg Y X) (inv f) 0).2
  · have h := d_comp_of_left hf (inv f)
    rw [IsIso.hom_inv_id, ((closedDegZero C).id_mem X).2] at h
    exact (cancel_epi f).1 (h.symm.trans Limits.comp_zero.symm)

theorem closedDegZero_iso_inv (e : X ≅ Y) (he : closedDegZero C e.hom) : closedDegZero C e.inv := by
  have := closedDegZero_inv _ he
  rwa [IsIso.Iso.inv_hom] at this

end Composition

section Unions

variable [DGSymmetricMonoidalCategory R C] {X X' X'' Y Y' Y'' : C}

theorem tensorHom_comp_of_left {f : X ⟶ X'} (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
    (hf : f ∈ homDeg X X' 0) :
    tensorHom f g ≫ tensorHom f' g' = tensorHom (f ≫ f') (g ≫ g') := by
  induction g' using DirectSum.Decomposition.inductionOn (ℳ := homDeg Y' Y'') with
  | zero => simp
  | homogeneous m => rw [tensorHom_comp f' g hf m.2, zero_mul, Int.negOnePow_zero, one_smul]
  | add k k' hk hk' => simp only [map_add, Preadditive.comp_add, hk, hk']

theorem tensorHom_comp_of_right (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') {g' : Y' ⟶ Y''}
    (hg' : g' ∈ homDeg Y' Y'' 0) :
    tensorHom f g ≫ tensorHom f' g' = tensorHom (f ≫ f') (g ≫ g') := by
  induction f using DirectSum.Decomposition.inductionOn (ℳ := homDeg X X') with
  | zero => simp
  | homogeneous m => rw [tensorHom_comp f' g m.2 hg', mul_zero, Int.negOnePow_zero, one_smul]
  | add k k' hk hk' =>
    simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, hk, hk']

theorem isIso_tensorHom {f : X ⟶ X'} {g : Y ⟶ Y'} [IsIso f] [IsIso g] (hf : closedDegZero C f)
    (hg : closedDegZero C g) : IsIso (tensorHom f g) := by
  refine ⟨tensorHom (inv f) (inv g), ?_, ?_⟩
  · rw [tensorHom_comp_of_left _ _ _ hf.1, IsIso.hom_inv_id, IsIso.hom_inv_id, tensorHom_id]
  · rw [tensorHom_comp_of_right _ _ _ hg.1, IsIso.inv_hom_id, IsIso.inv_hom_id, tensorHom_id]

/-- The symmetry is natural for closed morphisms of degree `0`, without signs. -/
theorem tensorHom_comp_braiding {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : closedDegZero C f)
    (hg : closedDegZero C g) :
    tensorHom f g ≫ (braiding X' Y').hom = (braiding X Y).hom ≫ tensorHom g f := by
  rw [braiding_naturality hf.1 hg.1, mul_zero, Int.negOnePow_zero, one_smul]

/-- Identities are associative comparison maps. -/
theorem id_associativity (X Y Z : C) :
    tensorHom (𝟙 (tensorObj X Y)) (𝟙 Z) ≫ 𝟙 _ ≫ (associator X Y Z).hom =
      (associator X Y Z).hom ≫ tensorHom (𝟙 X) (𝟙 (tensorObj Y Z)) ≫ 𝟙 _ := by
  simp only [tensorHom_id, Category.id_comp, Category.comp_id]

end Unions

end ChainDGCategory

theorem DGSymmetricMonoidalFunctor.closedDegZero_map {R : Type w} [CommRing R] {A : Type u}
    [Category.{v} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
    [DGSymmetricMonoidalCategory R A] {B : Type u'} [Category.{v'} B] [Preadditive B] [Linear R B]
    [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B] (F : DGSymmetricMonoidalFunctor R A B)
    {X Y : A} {f : X ⟶ Y} (hf : ChainDGCategory.closedDegZero A f) :
    ChainDGCategory.closedDegZero B (F.map f) :=
  ⟨F.map_mem hf.1, by
    rw [← F.map_d, hf.2]
    exact map_zero (DGSymmetricMonoidalCategory.LeftModule.restrictScalarsMonoidalMap F X Y)⟩

end CategoryTheory
