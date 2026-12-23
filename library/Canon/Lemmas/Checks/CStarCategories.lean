/-
C*-categories as Cauchy complete dagger categories, and their functors.
-/
import Canon.Lemmas.TensorCat.CStar.OfPositive
import Canon.Lemmas.TensorCat.CStar.OrthogonalBiproduct
import Canon.Lemmas.TensorCat.UnitaryIso
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# C*-categories and isometries

Chen, *Standard λ-lattices, rigid C* tensor categories, and (bi)modules*, Definition 1.7.10, calls a
dagger category a C*-category when it is Cauchy complete and its endomorphism algebras are
C*-algebras.  A dagger category is Cauchy complete when it has orthogonal direct sums and its
projections split by isometries.  For `TensorCat.IsCStarFusion` this is a theorem.

* `Checks.CStarCategories.isCStarFusion_iff`: a fusion category with a proper tensor dagger is a
  C*-fusion category exactly when it has orthogonal direct sums.
* `Checks.CStarCategories.exists_isometry_of_projection`: then its projections split by isometries.
* `Checks.CStarCategories.isDaggerFunctor_iff`: a linear functor from such a category to a dagger
  category is a dagger functor, in the sense of `TensorCat.IsDaggerFunctor`, exactly when it sends
  isometries to isometries.
-/

universe v u v' u'

namespace Checks.CStarCategories

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

/-- A fusion category with a proper tensor dagger is a C*-fusion category exactly when any two
objects have an orthogonal direct sum. -/
theorem isCStarFusion_iff [IsUnitaryFusion C] :
    IsCStarFusion C ↔ ∀ X Y : C, ∃ (Z : C) (i : X ⟶ Z) (j : Y ⟶ Z), i ≫ dagger i = 𝟙 X ∧
      j ≫ dagger j = 𝟙 Y ∧ i ≫ dagger j = 0 ∧ dagger i ≫ i + dagger j ≫ j = 𝟙 Z := by
  refine ⟨fun h X Y ↦ ?_, fun h ↦ ⟨isCStarPositive_of_forall_simple_nonneg
    IsUnitaryFusion.eq_zero_of_dagger_comp_self fun S _ Y u ↦ ?_⟩⟩
  · have : IsCStarCat C := ⟨IsUnitaryFusion.eq_zero_of_dagger_comp_self, h.cstarPositive⟩
    exact exists_isometries_binary X Y
  · by_contra! hu
    obtain ⟨Z, i, j, hi, hj, hij, -⟩ := h S Y
    have hji : j ≫ dagger i = 0 := by
      rw [← dagger_dagger (j ≫ dagger i), dagger_comp, dagger_dagger, hij, map_zero]
    set r := (daggerInner u u).re
    set t := √(-r⁻¹)
    have ht : (t * t * r : ℂ) = -1 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by simpa using hu.le), ← Complex.ofReal_mul,
        neg_mul, inv_mul_cancel₀ hu.ne, Complex.ofReal_neg, Complex.ofReal_one]
    have h0 : (i + (t : ℂ) • (u ≫ j)) ≫ dagger (i + (t : ℂ) • (u ≫ j)) = 0 := by
      have h1 : (t : ℂ) • (t : ℂ) • (u ≫ dagger u) = -𝟙 S := by
        rw [comp_dagger_self_eq_re_smul u, smul_smul, smul_smul, ht, neg_one_smul]
      simp only [map_add, dagger_smul, dagger_comp, Preadditive.add_comp, Preadditive.comp_add,
        Linear.smul_comp, Linear.comp_smul, Category.assoc, Complex.conj_ofReal, hi, hji,
        reassoc_of% hij, reassoc_of% hj, Limits.zero_comp, Limits.comp_zero, smul_zero, add_zero,
        zero_add]
      rw [h1, add_neg_cancel]
    have h1 : i + (t : ℂ) • (u ≫ j) = 0 := by
      rw [← dagger_dagger (i + (t : ℂ) • (u ≫ j)), IsUnitaryFusion.eq_zero_of_dagger_comp_self
        (dagger (i + (t : ℂ) • (u ≫ j))) (by rwa [dagger_dagger]), map_zero]
    have h2 : (i + (t : ℂ) • (u ≫ j)) ≫ dagger i = 𝟙 S := by
      simp only [Preadditive.add_comp, Linear.smul_comp, Category.assoc, hi, hji, Limits.comp_zero,
        smul_zero, add_zero]
    rw [h1, Limits.zero_comp] at h2
    exact id_nonzero S h2.symm

/-- In a C*-fusion category every projection is the range projection of an isometry. -/
theorem exists_isometry_of_projection [IsCStarFusion C] {X : C} (p : X ⟶ X) (hp : p ≫ p = p)
    (hp' : dagger p = p) : ∃ (Y : C) (i : Y ⟶ X), i ≫ dagger i = 𝟙 Y ∧ dagger i ≫ i = p := by
  have := IsLocallyFinite.toAbelian ℂ C
  obtain ⟨Y, s, r, hsr, hrs⟩ := IsIdempotentComplete.idempotents_split X p hp
  have : FiniteDimensional ℂ (Y ⟶ Y) := IsLocallyFinite.finite_hom (k := ℂ) Y Y
  obtain ⟨g, hg⟩ := IsCStarFusion.cstarPositive (C := C) s
  have hd : dagger s ≫ dagger r = p := by rw [← dagger_comp, hrs, hp']
  let g' : Y ⟶ Y := dagger g ≫ dagger r ≫ r
  have h1 : g ≫ g' = 𝟙 Y := by
    rw [← Category.assoc, ← hg, Category.assoc, reassoc_of% hd, ← hrs, Category.assoc, hsr,
      Category.comp_id, hsr]
  have h2 : g' ≫ g = 𝟙 Y := comp_eq_id_of_comp_eq_id h1
  refine ⟨Y, g' ≫ s, ?_, ?_⟩
  · rw [dagger_comp, Category.assoc, reassoc_of% hg, reassoc_of% h2, ← dagger_comp, h2, dagger_id]
  · have h3 : dagger g' ≫ g' = dagger r ≫ r := by
      rw [← Category.assoc, ← dagger_comp, h1, dagger_id, Category.id_comp]
    rw [dagger_comp, Category.assoc, reassoc_of% h3, reassoc_of% hd, hrs, hp]

section Functor

variable [IsCStarFusion C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D]
  [DaggerCategory D]

/-- A linear functor from a C*-fusion category to a dagger category is a dagger functor exactly when
it sends isometries to isometries. -/
theorem isDaggerFunctor_iff (F : C ⥤ D) [F.Additive] [F.Linear ℂ] :
    IsDaggerFunctor F ↔
      ∀ ⦃X Y : C⦄ (i : X ⟶ Y), i ≫ dagger i = 𝟙 X → F.map i ≫ dagger (F.map i) = 𝟙 (F.obj X) := by
  refine ⟨fun h X Y i hi ↦ by rw [← h i, ← F.map_comp, hi, F.map_id], fun h ↦ ?_⟩
  -- `F` commutes with the dagger on isometries
  have hiso {X Y : C} (i : X ⟶ Y) (hi : i ≫ dagger i = 𝟙 X) :
      F.map (dagger i) = dagger (F.map i) := by
    have he : (dagger i ≫ i) ≫ dagger i ≫ i = dagger i ≫ i := by simp [reassoc_of% hi]
    have hs : dagger (dagger i ≫ i) = dagger i ≫ i := by rw [dagger_comp, dagger_dagger]
    set e := dagger i ≫ i
    have hu : (e + e - 𝟙 Y) ≫ (e + e - 𝟙 Y) = 𝟙 Y := by
      simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
        Preadditive.comp_sub, he, Category.comp_id, Category.id_comp]
      abel
    have hu' : F.map (e + e - 𝟙 Y) ≫ F.map (e + e - 𝟙 Y) = 𝟙 _ := by rw [← F.map_comp, hu, F.map_id]
    have h1 := h (e + e - 𝟙 Y) (by rw [map_sub, map_add, hs, dagger_id, hu])
    have h2 : dagger (F.map (e + e - 𝟙 Y)) = F.map (e + e - 𝟙 Y) := by
      rw [← Category.id_comp (dagger _), ← hu', Category.assoc, h1, Category.comp_id]
    have h3 : dagger (F.map e) = F.map e := by
      rw [F.map_sub, F.map_add, F.map_id, map_sub, map_add, dagger_id, sub_left_inj, ← two_smul ℂ,
        ← two_smul ℂ (F.map e)] at h2
      exact smul_right_injective _ (two_ne_zero (α := ℂ)) h2
    rw [F.map_comp, dagger_comp] at h3
    have h4 := congr(F.map i ≫ $h3)
    rw [reassoc_of% (h i hi), ← F.map_comp_assoc, hi, F.map_id, Category.id_comp] at h4
    rw [← h4, dagger_dagger]
  have : IsCStarCat C := ⟨IsUnitaryFusion.eq_zero_of_dagger_comp_self, IsCStarFusion.cstarPositive⟩
  -- hence on all morphisms out of simple objects
  have hsimple {S Y : C} [Simple S] (g : S ⟶ Y) : F.map (dagger g) = dagger (F.map g) := by
    by_cases hg : g = 0
    · rw [hg, map_zero, F.map_zero, F.map_zero, map_zero]
    · obtain ⟨c, hc, h1⟩ := exists_smul_isometry_of_ne_zero hg
      have h2 := hiso _ h1
      rw [dagger_smul, F.map_smul, F.map_smul, dagger_smul] at h2
      exact smul_right_injective _ (by simpa using hc) h2
  intro X Y f
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  have hf : ∑ a, dagger (d.v a) ≫ d.v a ≫ f = f := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, d.sum_dagger_comp, Category.id_comp]
  calc F.map (dagger f) = F.map (dagger (∑ a, dagger (d.v a) ≫ d.v a ≫ f)) := by rw [hf]
    _ = ∑ a, dagger (F.map (dagger (d.v a) ≫ d.v a ≫ f)) := by
      rw [map_sum, F.map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [dagger_comp, dagger_dagger, F.map_comp, hsimple, F.map_comp (dagger (d.v a)), hsimple,
        dagger_comp, dagger_dagger]
    _ = dagger (F.map f) := by rw [← map_sum, ← F.map_sum, hf]

end Functor

end Checks.CStarCategories
