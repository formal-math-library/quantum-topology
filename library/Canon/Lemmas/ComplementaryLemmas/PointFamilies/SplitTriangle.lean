import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Equivalences of triangulated categories in which all maps split

In a triangulated category in which every map has a pseudo-inverse, such as the derived category of
a semisimple abelian category, a triangle is distinguished as soon as it gives exact sequences of
maps from all objects. So an equivalence with such a category that commutes with the shifts is
triangulated.

## Main results

* `ComplementaryLemmas.PointFamilies.distinguished_of_exact`
* `ComplementaryLemmas.PointFamilies.isTriangulated_of_isEquivalence`
-/

open CategoryTheory Limits Pretriangulated

namespace ComplementaryLemmas.PointFamilies

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- **A triangle that gives exact sequences is distinguished** if all maps split. -/
theorem distinguished_of_exact (hD : ∀ {X Y : D} (f : X ⟶ Y), ∃ r, f ≫ r ≫ f = f) {X Y Z : D}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} (hfg : f ≫ g = 0) (hgh : g ≫ h = 0)
    (hhf : h ≫ f⟦(1 : ℤ)⟧' = 0) (e₂ : ∀ {W} (a : W ⟶ Y), a ≫ g = 0 → ∃ b, a = b ≫ f)
    (e₃ : ∀ {W} (a : W ⟶ Z), a ≫ h = 0 → ∃ b, a = b ≫ g)
    (e₁ : ∀ {W} (a : W ⟶ X⟦(1 : ℤ)⟧), a ≫ f⟦(1 : ℤ)⟧' = 0 → ∃ b, a = b ≫ h) :
    Triangle.mk f g h ∈ distTriang D := by
  obtain ⟨Z', g', h', hT⟩ := distinguished_cocone_triangle f
  let T := Triangle.mk f g' h'
  have hgh' : g' ≫ h' = 0 := comp_distTriang_mor_zero₂₃ T hT
  have hhf' : h' ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ T hT
  obtain ⟨φ, hφ⟩ : ∃ φ : Z' ⟶ Z, g = g' ≫ φ := T.yoneda_exact₂ hT g hfg
  have hδ : g' ≫ (h' - φ ≫ h) = 0 := by
    rw [Preadditive.comp_sub, hgh', ← Category.assoc, ← hφ, hgh, sub_zero]
  obtain ⟨ε, hε⟩ : ∃ ε : X⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧, h' - φ ≫ h = h' ≫ ε :=
    T.yoneda_exact₃ hT _ hδ
  obtain ⟨r, hr⟩ := hD h'
  obtain ⟨ψ, hψ⟩ := e₁ (r ≫ (h' - φ ≫ h)) (by
    rw [Category.assoc, Preadditive.sub_comp, hhf', Category.assoc, hhf, comp_zero, sub_zero,
      comp_zero])
  have hgχ : g' ≫ (φ + h' ≫ ψ) = g := by
    rw [Preadditive.comp_add, ← hφ, ← Category.assoc, hgh', zero_comp, add_zero]
  have hχ : (φ + h' ≫ ψ) ≫ h = h' := by
    rw [Preadditive.add_comp, Category.assoc, ← hψ, hε, reassoc_of% hr, ← hε, add_sub_cancel]
  generalize φ + h' ≫ ψ = χ at hgχ hχ
  have hinj {W : D} (a : W ⟶ Z') (ha : a ≫ χ = 0) : a = 0 := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b ≫ g' := T.coyoneda_exact₃ hT a (by
      change a ≫ h' = 0
      rw [← hχ, reassoc_of% ha, zero_comp])
    obtain ⟨c, rfl⟩ := e₂ b (by rw [← hgχ, ← Category.assoc]; exact ha)
    rw [Category.assoc]
    exact (congrArg (c ≫ ·) (comp_distTriang_mor_zero₁₂ T hT)).trans comp_zero
  obtain ⟨a, ha⟩ : ∃ a : Z ⟶ Z', h = a ≫ h' := T.coyoneda_exact₁ hT h hhf
  obtain ⟨c, hc⟩ := e₃ (𝟙 _ - a ≫ χ) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hχ, ← ha, sub_self])
  have hs : (a + c ≫ g') ≫ χ = 𝟙 _ := by
    rw [Preadditive.add_comp, Category.assoc c, hgχ, ← hc, add_sub_cancel]
  let i : Z' ≅ Z := ⟨χ, a + c ≫ g', by
    rw [← sub_eq_zero]
    exact hinj _ (by rw [Preadditive.sub_comp, Category.assoc, hs, Category.comp_id,
      Category.id_comp, sub_self]), hs⟩
  exact isomorphic_distinguished _ hT _ (Triangle.isoMk (Triangle.mk f g h) T (Iso.refl _)
    (Iso.refl _) i.symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((i.comp_inv_eq.2 hgχ.symm).trans (Category.id_comp _).symm)
    ((congrArg (h ≫ ·) ((shiftFunctor D (1 : ℤ)).map_id X)).trans
      ((Category.comp_id h).trans (i.eq_inv_comp.2 hχ))))

/-- **An equivalence that commutes with the shifts is triangulated** if all maps split. -/
theorem isTriangulated_of_isEquivalence (hD : ∀ {X Y : D} (f : X ⟶ Y), ∃ r, f ≫ r ≫ f = f)
    (E : C ⥤ D) [E.CommShift ℤ] [E.IsEquivalence] : E.IsTriangulated where
  map_distinguished T hT := by
    have key {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
        (h : ∀ {W} (a : W ⟶ Y), a ≫ g = 0 → ∃ b, a = b ≫ f) {W : D} (a : W ⟶ E.obj Y)
        (ha : a ≫ E.map g = 0) : ∃ b, a = b ≫ E.map f := by
      obtain ⟨b, hb⟩ := h (E.preimage ((E.objObjPreimageIso W).hom ≫ a)) (by
        refine E.map_injective ?_
        rw [E.map_comp, E.map_preimage, Category.assoc, ha, comp_zero, E.map_zero])
      refine ⟨(E.objObjPreimageIso W).inv ≫ E.map b, ?_⟩
      rw [Category.assoc, ← E.map_comp, ← hb, E.map_preimage, Iso.inv_hom_id_assoc]
    let i := E.commShiftIso (1 : ℤ)
    have hi : E.map ((shiftFunctor C (1 : ℤ)).map T.mor₁) ≫ i.hom.app T.obj₂ =
        i.hom.app T.obj₁ ≫ (E.map T.mor₁)⟦(1 : ℤ)⟧' := i.hom.naturality T.mor₁
    refine distinguished_of_exact hD (f := E.map T.mor₁) (g := E.map T.mor₂)
      (h := E.map T.mor₃ ≫ i.hom.app T.obj₁) ?_ ?_ ?_
      (key (fun a ha => T.coyoneda_exact₂ hT a ha)) (fun a ha => ?_) fun a ha => ?_
    · rw [← E.map_comp, comp_distTriang_mor_zero₁₂ T hT, E.map_zero]
    · rw [← E.map_comp_assoc, comp_distTriang_mor_zero₂₃ T hT, E.map_zero, zero_comp]
    · rw [Category.assoc, ← hi, ← E.map_comp_assoc, comp_distTriang_mor_zero₃₁ T hT, E.map_zero,
        zero_comp]
    · refine key (fun a ha => T.coyoneda_exact₃ hT a ha) a ?_
      rw [← Category.assoc] at ha
      exact (cancel_mono (i.hom.app T.obj₁)).1 (ha.trans zero_comp.symm)
    · obtain ⟨b, hb⟩ := key (fun a ha => T.coyoneda_exact₁ hT a ha) (a ≫ i.inv.app T.obj₁)
        ((cancel_mono (i.hom.app T.obj₂)).1 (by
          rw [Category.assoc, Category.assoc, hi, Iso.inv_hom_id_app_assoc, ha, zero_comp]))
      exact ⟨b, by rw [← Category.assoc, ← hb, Category.assoc, Iso.inv_hom_id_app]; simp⟩

end ComplementaryLemmas.PointFamilies
