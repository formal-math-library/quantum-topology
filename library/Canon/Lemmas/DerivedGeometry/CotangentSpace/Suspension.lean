import Canon.Lemmas.DerivedGeometry.CotangentSpacePoint
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit

/-!
# Suspensions of chain complexes

A chain complex is a degreewise split subcomplex of its cone, which is contractible, and the
quotient is its suspension.

## Main results

* `MainEquivalence.exists_suspension`.
-/

universe u

open CategoryTheory Limits EnrichedDGCategory InfinityCat DerivedGeometry

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- A complex is a degreewise split subcomplex of a contractible one, and the quotient is its
suspension. -/
theorem exists_suspension (L : ChainComplex (ModuleCat.{u} K) ℤ) :
    ∃ (D L₁ : ChainComplex (ModuleCat.{u} K) ℤ) (i : L ⟶ D) (p : D ⟶ L₁)
      (r : ∀ n, D.X n ⟶ L.X n), i ≫ p = 0 ∧
      (∀ n (T : ModuleCat.{u} K) (y : D.X n ⟶ T), i.f n ≫ y = 0 →
        ∃! z : L₁.X n ⟶ T, p.f n ≫ z = y) ∧
      (∀ n, i.f n ≫ r n = 𝟙 _) ∧ IsStronglyInitial (complexVertex D) ∧
      Nonempty (reindexUp _ L₁ ≅ (reindexUp _ L)⟦(1 : ℤ)⟧) := by
  let E := ChainComplex.cochainComplexEquivalence (ModuleCat.{u} K)
  let φ := 𝟙 (reindexUp _ L)
  let S := CochainComplex.mappingCone.triangleRotateShortComplex φ
  let s (n : ℤ) := CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ n
  let A := E.inverse.obj (E.functor.obj L)
  let D := E.inverse.obj S.X₂
  let L₁ := E.inverse.obj S.X₃
  let a : L ≅ A := E.unitIso.app L
  let f : A ⟶ D := E.inverse.map S.f
  let g : D ⟶ L₁ := E.inverse.map S.g
  let r (n : ℤ) : D.X n ⟶ A.X n := (s (-n)).r
  let q (n : ℤ) : L₁.X n ⟶ D.X n := (s (-n)).s
  have hfg : f ≫ g = 0 := (E.inverse.map_comp _ _).symm.trans
    ((congrArg E.inverse.map S.zero).trans (Functor.map_zero _ _ _))
  have ha (n : ℤ) : a.hom.f n ≫ a.inv.f n = 𝟙 _ := HomologicalComplex.congr_hom a.hom_inv_id n
  have ha' (n : ℤ) : a.inv.f n ≫ a.hom.f n = 𝟙 _ := HomologicalComplex.congr_hom a.inv_hom_id n
  have hr (n : ℤ) : f.f n ≫ r n = 𝟙 _ := (s (-n)).f_r
  have hs (n : ℤ) : q n ≫ g.f n = 𝟙 _ := (s (-n)).s_g
  have hid (n : ℤ) : r n ≫ f.f n + g.f n ≫ q n = 𝟙 _ := (s (-n)).id
  refine ⟨D, L₁, a.hom ≫ f, g, fun n => r n ≫ a.inv.f n, ?_, fun n T y hy => ?_, fun n => ?_, ?_,
    ⟨E.counitIso.app S.X₃⟩⟩
  · rw [Category.assoc, hfg, comp_zero]
  · have hy' : f.f n ≫ y = 0 := by
      rw [← Category.id_comp (f.f n), ← ha', Category.assoc, Category.assoc]
      exact (congrArg (a.inv.f n ≫ ·) ((Category.assoc _ _ _).symm.trans hy)).trans comp_zero
    refine ⟨q n ≫ y, ?_, fun z hz => ?_⟩
    · have h := congrArg (· ≫ y) (hid n)
      simp only [Preadditive.add_comp, Category.assoc, Category.id_comp] at h
      rwa [hy', comp_zero, zero_add] at h
    · rw [← hz, ← Category.assoc, hs, Category.id_comp]
  · rw [HomologicalComplex.comp_f, Category.assoc, ← Category.assoc (f.f n), hr, Category.id_comp,
      ha]
  · let c : reindexUp _ D ≅ CochainComplex.mappingCone φ := E.counitIso.app S.X₂
    let H := CochainComplex.mappingCone.homotopyToZeroOfId (reindexUp _ L)
    exact CotangentSpacePoint.isStronglyInitial_complexVertex
      ((Homotopy.ofEq (by simp)).trans (((H.compLeft c.hom).compRight c.inv).trans
        (Homotopy.ofEq (by simp))))

end MainEquivalence
end
