/-
Endomorphisms of unit objects of braided tensor categories killed by central algebras.
-/
import Canon.Lemmas.BraidedDualizability.UnitEnd
import Canon.BraidedDualizability.Product
import Canon.PrTensor.CenteredComposite
import Canon.PrTensor.CentralProduct
import Canon.PrTensor.RegularAlgebra
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Killed endomorphisms of units travel through products, composites and equivalences

A pair of morphisms is killed by a central algebra when the central functor sends it to zero.

* `BraidedDualizability.unitEndMap_associated`: the two bracketings of a triple product send an
  endomorphism of a unit to the same endomorphism.
* `BraidedDualizability.unitEndMap_of_isRightUnitProduct`,
  `BraidedDualizability.unitEndMap_of_isLeftUnitProduct`: unit constraints do not move it.
* `BraidedDualizability.functor_map_unit_product_congr_left`,
  `BraidedDualizability.functor_map_unit_product_congr_right`: a product treats alike what a
  factor treats alike.
* `BraidedDualizability.eq_zero_of_regular`: the regular central algebra kills only zero.
* `BraidedDualizability.functor_map_eq_zero_product_left`,
  `BraidedDualizability.functor_map_eq_zero_product_right`: a product kills what a factor kills.
* `BraidedDualizability.functor_map_eq_zero_composite_left`,
  `BraidedDualizability.functor_map_eq_zero_composite_right`: the composite kills a pair on one
  outer side that agrees in the middle with a pair killed by the other factor.
* `BraidedDualizability.functor_map_eq_of_invertible`,
  `BraidedDualizability.functor_map_eq_zero_of_invertible`: central algebras with an invertible
  centered bimodule between them identify and kill the same pairs.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

section Monoidal

variable {C₁ C₂ C₃ E₁₂ E₂₃ W : Type*} [Category C₁] [Category C₂] [Category C₃] [Category E₁₂]
  [Category E₂₃] [Category W] [MonoidalCategory C₁] [MonoidalCategory C₂] [MonoidalCategory C₃]
  [MonoidalCategory E₁₂] [MonoidalCategory E₂₃] [MonoidalCategory W]

/-- The two bracketings of a triple product send endomorphisms of the three units to the same
endomorphism of the unit. -/
theorem unitEndMap_associated {T₁₂ : C₁ × C₂ ⥤ E₁₂} {T₂₃ : C₂ × C₃ ⥤ E₂₃} {T : C₁ × E₂₃ ⥤ W}
    {T' : E₁₂ × C₃ ⥤ W} [T₁₂.Monoidal] [T₂₃.Monoidal] [T.Monoidal] [T'.Monoidal]
    (h : IsAssociatedProduct T₁₂ T₂₃ T T') (r : 𝟙_ C₁ ⟶ 𝟙_ C₁) (s : 𝟙_ C₂ ⟶ 𝟙_ C₂)
    (t : 𝟙_ C₃ ⟶ 𝟙_ C₃) :
    unitEndMap T (Prod.mkHom r (unitEndMap T₂₃ (Prod.mkHom s t))) =
      unitEndMap T' (Prod.mkHom (unitEndMap T₁₂ (Prod.mkHom r s)) t) := by
  obtain ⟨φ, hnat, -, hu⟩ := h
  let i : 𝟙_ W ≅ T'.obj (T₁₂.obj (𝟙_ C₁, 𝟙_ C₂), 𝟙_ C₃) :=
    Functor.Monoidal.εIso T' ≪≫
      T'.mapIso (Iso.prod (Functor.Monoidal.εIso T₁₂) (Iso.refl (𝟙_ C₃)))
  have h₁ : unitEndMap T (Prod.mkHom r (unitEndMap T₂₃ (Prod.mkHom s t))) ≫ i.hom =
      i.hom ≫ T'.map (Prod.mkHom (T₁₂.map (Prod.mkHom r s)) t) := by
    have hi : i.hom = ε T ≫ T.map (Prod.mkHom (𝟙 (𝟙_ C₁)) (ε T₂₃)) ≫
        (φ (𝟙_ C₁) (𝟙_ C₂) (𝟙_ C₃)).hom := hu.symm
    rw [hi, Category.assoc, Category.assoc, ← hnat r s t, ← Functor.map_comp_assoc]
    simp only [unitEndMap, Category.assoc, Functor.Monoidal.η_ε_assoc]
    rw [← Functor.map_comp_assoc]
    congr 3
    ext <;> first | (simp; done) | (simp; exact Category.comp_id _)
  have h₂ : unitEndMap T' (Prod.mkHom (unitEndMap T₁₂ (Prod.mkHom r s)) t) ≫ i.hom =
      i.hom ≫ T'.map (Prod.mkHom (T₁₂.map (Prod.mkHom r s)) t) := by
    simp only [i, Iso.trans_hom, Functor.Monoidal.εIso_hom, Functor.mapIso_hom, unitEndMap,
      Category.assoc, Functor.Monoidal.η_ε_assoc]
    rw [← T'.map_comp, ← T'.map_comp]
    congr 2
    ext <;> first | (simp; done) | (simp; exact Category.comp_id _)
  exact (cancel_mono i.hom).1 (h₁.trans h₂.symm)

variable {C V : Type*} [Category C] [Category V] [MonoidalCategory C] [MonoidalCategory V]

/-- A right unit constraint does not move an endomorphism of the unit. -/
theorem unitEndMap_of_isRightUnitProduct {U : C × V ⥤ C} [U.Monoidal]
    (h : IsRightUnitProduct U) (s : 𝟙_ C ⟶ 𝟙_ C) :
    unitEndMap U (Prod.mkHom s (𝟙 (𝟙_ V))) = s := by
  obtain ⟨ψ, hnat, -, hu⟩ := h
  have hψ : (ψ (𝟙_ C)).hom = η U :=
    (cancel_epi (ε U)).1 (hu.trans (Functor.Monoidal.ε_η U).symm)
  have h₁ := hnat s
  rw [hψ] at h₁
  change ε U ≫ U.map _ ≫ η U = s
  rw [h₁, Functor.Monoidal.ε_η_assoc]

/-- A left unit constraint does not move an endomorphism of the unit. -/
theorem unitEndMap_of_isLeftUnitProduct {U : V × C ⥤ C} [U.Monoidal]
    (h : IsLeftUnitProduct U) (s : 𝟙_ C ⟶ 𝟙_ C) :
    unitEndMap U (Prod.mkHom (𝟙 (𝟙_ V)) s) = s := by
  obtain ⟨ψ, hnat, -, hu⟩ := h
  have hψ : (ψ (𝟙_ C)).hom = η U :=
    (cancel_epi (ε U)).1 (hu.trans (Functor.Monoidal.ε_η U).symm)
  have h₁ := hnat s
  rw [hψ] at h₁
  change ε U ≫ U.map _ ≫ η U = s
  rw [h₁, Functor.Monoidal.ε_η_assoc]

end Monoidal

variable {k : Type u} [Field k]

/-- A zero map stays zero after composition on both sides. -/
theorem map_comp₃_eq_zero {C D : Type*} [Category C] [Category D] [HasZeroMorphisms D]
    (F : C ⥤ D) {W X Y Z : C} (a : W ⟶ X) {b : X ⟶ Y} (c : Y ⟶ Z) (h : F.map b = 0) :
    F.map (a ≫ b ≫ c) = 0 := by
  simp [h]

section Units

variable {C₁ C₂ D₁ D₂ P R : Type*} [Category C₁] [Category C₂] [Category D₁] [Category D₂]
  [Category P] [Category R] [MonoidalCategory C₁] [MonoidalCategory C₂] [MonoidalCategory D₁]
  [MonoidalCategory D₂] [MonoidalCategory P] [MonoidalCategory R]
  {E : Type*} [Category E] [MonoidalCategory E] [Preadditive E]

omit [MonoidalCategory R] in
/-- A functor of pairs into a centre that kills `(V s, 𝟙)` at pure objects kills the pair made
of the endomorphism of the unit. -/
theorem map_unitEndMap_left_eq_zero {F : P × R ⥤ Center E} (V : C₁ × C₂ ⥤ P) [V.Monoidal]
    (s : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂)) (r : R)
    (h : (F.map (Prod.mkHom (V.map s) (𝟙 r))).f = 0) :
    (F.map (Prod.mkHom (unitEndMap V s) (𝟙 r))).f = 0 := by
  have e : Prod.mkHom (unitEndMap V s) (𝟙 r) =
      Prod.mkHom (ε V) (𝟙 r) ≫ Prod.mkHom (V.map s) (𝟙 r) ≫ Prod.mkHom (η V) (𝟙 r) := by
    ext <;> simp [unitEndMap]
  rw [e]
  exact map_comp₃_eq_zero (F ⋙ Center.forget E) _ _ h

omit [MonoidalCategory R] in
/-- A functor of pairs into a centre that kills `(𝟙, V s)` at pure objects kills the pair made
of the endomorphism of the unit. -/
theorem map_unitEndMap_right_eq_zero {F : R × P ⥤ Center E} (V : C₁ × C₂ ⥤ P) [V.Monoidal]
    (s : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂)) (r : R)
    (h : (F.map (Prod.mkHom (𝟙 r) (V.map s))).f = 0) :
    (F.map (Prod.mkHom (𝟙 r) (unitEndMap V s))).f = 0 := by
  have e : Prod.mkHom (𝟙 r) (unitEndMap V s) =
      Prod.mkHom (𝟙 r) (ε V) ≫ Prod.mkHom (𝟙 r) (V.map s) ≫ Prod.mkHom (𝟙 r) (η V) := by
    ext <;> simp [unitEndMap]
  rw [e]
  exact map_comp₃_eq_zero (F ⋙ Center.forget E) _ _ h

omit [MonoidalCategory R] in
/-- The image of the identity pair in the second place may be replaced by the identity of the
unit. -/
theorem map_product_id_right_eq_zero {F : R × P ⥤ Center E} (V : C₁ × C₂ ⥤ P) [V.Monoidal]
    {r : R} (x : r ⟶ r) (h : (F.map (Prod.mkHom x (V.map (𝟙 (𝟙_ (C₁ × C₂)))))).f = 0) :
    (F.map (Prod.mkHom x (𝟙 (𝟙_ P)))).f = 0 := by
  have e : Prod.mkHom x (𝟙 (𝟙_ P)) = Prod.mkHom (𝟙 r) (ε V) ≫
      Prod.mkHom x (V.map (𝟙 (𝟙_ (C₁ × C₂)))) ≫ Prod.mkHom (𝟙 r) (η V) := by
    ext <;> simp
  rw [e]
  exact map_comp₃_eq_zero (F ⋙ Center.forget E) _ _ h

omit [MonoidalCategory R] in
/-- The image of the identity pair in the first place may be replaced by the identity of the
unit. -/
theorem map_product_id_left_eq_zero {F : P × R ⥤ Center E} (V : C₁ × C₂ ⥤ P) [V.Monoidal]
    {r : R} (x : r ⟶ r) (h : (F.map (Prod.mkHom (V.map (𝟙 (𝟙_ (C₁ × C₂)))) x)).f = 0) :
    (F.map (Prod.mkHom (𝟙 (𝟙_ P)) x)).f = 0 := by
  have e : Prod.mkHom (𝟙 (𝟙_ P)) x = Prod.mkHom (ε V) (𝟙 r) ≫
      Prod.mkHom (V.map (𝟙 (𝟙_ (C₁ × C₂)))) x ≫ Prod.mkHom (η V) (𝟙 r) := by
    ext <;> simp
  rw [e]
  exact map_comp₃_eq_zero (F ⋙ Center.forget E) _ _ h

omit [Preadditive E] in
/-- Two pairs of endomorphisms of pure units with the same image have the same image as pairs
of endomorphisms of the units. -/
theorem map_unitEndMap_pair_congr {F : P × R ⥤ Center E} (V : C₁ × C₂ ⥤ P) (V' : D₁ × D₂ ⥤ R)
    [V.Monoidal] [V'.Monoidal] (a : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂))
    (b : 𝟙_ (D₁ × D₂) ⟶ 𝟙_ (D₁ × D₂))
    (h : (F.map (Prod.mkHom (V.map a) (V'.map (𝟙 _)))).f =
      (F.map (Prod.mkHom (V.map (𝟙 _)) (V'.map b))).f) :
    (F.map (Prod.mkHom (unitEndMap V a) (𝟙 (𝟙_ R)))).f =
      (F.map (Prod.mkHom (𝟙 (𝟙_ P)) (unitEndMap V' b))).f := by
  have e₁ : Prod.mkHom (unitEndMap V a) (𝟙 (𝟙_ R)) = Prod.mkHom (ε V) (ε V') ≫
      Prod.mkHom (V.map a) (V'.map (𝟙 _)) ≫ Prod.mkHom (η V) (η V') := by
    ext <;> simp [unitEndMap]
  have e₂ : Prod.mkHom (𝟙 (𝟙_ P)) (unitEndMap V' b) = Prod.mkHom (ε V) (ε V') ≫
      Prod.mkHom (V.map (𝟙 _)) (V'.map b) ≫ Prod.mkHom (η V) (η V') := by
    ext <;> simp [unitEndMap]
  rw [e₁, e₂, F.map_comp, F.map_comp, F.map_comp, F.map_comp]
  change _ ≫ (F.map (Prod.mkHom (V.map a) (V'.map (𝟙 _)))).f ≫ _ =
    _ ≫ (F.map (Prod.mkHom (V.map (𝟙 _)) (V'.map b))).f ≫ _
  rw [h]

end Units

section Regular

variable {A : BrTensCat k}

/-- The two sides of the regular central algebra treat an endomorphism of the unit alike. -/
theorem regular_map_unit_left_eq_right (s : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier) :
    ((CentralAlg.regular A).functor.map (Prod.mkHom s (𝟙 (𝟙_ A.bop.carrier)))).f =
      ((CentralAlg.regular A).functor.map
        (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (s : 𝟙_ A.bop.carrier ⟶ 𝟙_ A.bop.carrier))).f := by
  change s ⊗ₘ 𝟙 (𝟙_ A.carrier) = 𝟙 (𝟙_ A.carrier) ⊗ₘ s
  rw [tensorHom_id, id_tensorHom, ← cancel_mono (λ_ (𝟙_ A.carrier)).hom,
    leftUnitor_naturality, unitors_equal, rightUnitor_naturality]

/-- An endomorphism of the unit killed by the regular central algebra on the left is zero. -/
theorem eq_zero_of_regular {s : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier}
    (h : ((CentralAlg.regular A).functor.map (Prod.mkHom s (𝟙 (𝟙_ A.bop.carrier)))).f = 0) :
    s = 0 := by
  change s ⊗ₘ 𝟙 (𝟙_ A.carrier) = 0 at h
  rw [tensorHom_id] at h
  rw [← cancel_epi (ρ_ (𝟙_ A.carrier)).hom, ← rightUnitor_naturality, h]
  simp

end Regular

section Product

variable {X X' XX Y Y' YY : BrTensCat k} {C : CentralAlg X Y} {C' : CentralAlg X' Y'}
  {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY} {E : CentralAlg XX YY}

/-- A product kills a pair of pairs whose first pair is killed by the first factor. -/
theorem functor_map_eq_zero_product_left (P : CentralAlg.Product C C' PX PY E)
    {p q : X.carrier × Y.bop.carrier} {p' q' : X'.carrier × Y'.bop.carrier}
    {f : p ⟶ q} (f' : p' ⟶ q') (h : (C.functor.map f).f = 0) :
    (E.functor.map (Prod.mkHom (PX.functor.map (Prod.mkHom f.1 f'.1))
      (PY.functor.map (Prod.mkHom f.2 f'.2)))).f = 0 := by
  have e := P.centralIso_naturality f f'
  have := (P.toProduct.isDeligneKellyProduct.isCocontinuousBilinear.2 (C'.functor.obj p').1).1
  have hz : P.toProduct.functor.map (Prod.mkHom (C.functor.map f).f
      (𝟙 (C'.functor.obj p').1)) = 0 := by
    rw [h]
    exact ((Functor.curry.obj P.toProduct.functor).flip.obj (C'.functor.obj p').1).map_zero _ _
  have hf : Prod.mkHom (C.functor.map f).f (C'.functor.map f').f =
      Prod.mkHom (C.functor.map f).f (𝟙 (C'.functor.obj p').1) ≫
        Prod.mkHom (𝟙 (C.functor.obj q).1) (C'.functor.map f').f := by
    ext <;> simp
  rw [hf, Functor.map_comp, hz] at e
  exact (cancel_epi (P.centralIso p p').hom).1 (e.symm.trans (by simp))

/-- A product kills a pair of pairs whose second pair is killed by the second factor. -/
theorem functor_map_eq_zero_product_right (P : CentralAlg.Product C C' PX PY E)
    {p q : X.carrier × Y.bop.carrier} {p' q' : X'.carrier × Y'.bop.carrier}
    (f : p ⟶ q) {f' : p' ⟶ q'} (h : (C'.functor.map f').f = 0) :
    (E.functor.map (Prod.mkHom (PX.functor.map (Prod.mkHom f.1 f'.1))
      (PY.functor.map (Prod.mkHom f.2 f'.2)))).f = 0 := by
  have e := P.centralIso_naturality f f'
  have := (P.toProduct.isDeligneKellyProduct.isCocontinuousBilinear.1 (C.functor.obj q).1).1
  have hz : P.toProduct.functor.map (Prod.mkHom (𝟙 (C.functor.obj q).1)
      (C'.functor.map f').f) = 0 := by
    rw [h]
    exact ((Functor.curry.obj P.toProduct.functor).obj (C.functor.obj q).1).map_zero _ _
  have hf : Prod.mkHom (C.functor.map f).f (C'.functor.map f').f =
      Prod.mkHom (C.functor.map f).f (𝟙 (C'.functor.obj p').1) ≫
        Prod.mkHom (𝟙 (C.functor.obj q).1) (C'.functor.map f').f := by
    ext <;> simp
  rw [hf, Functor.map_comp, hz] at e
  exact (cancel_epi (P.centralIso p p').hom).1 (e.symm.trans (by simp))

/-- Pairs of units on which the first factor agrees are treated alike by a product, also
after the units of the presentations. -/
theorem functor_map_unit_product_congr_left (P : CentralAlg.Product C C' PX PY E)
    {a : 𝟙_ X.carrier ⟶ 𝟙_ X.carrier} {b : 𝟙_ Y.bop.carrier ⟶ 𝟙_ Y.bop.carrier}
    (h : (C.functor.map (Prod.mkHom a (𝟙 (𝟙_ Y.bop.carrier)))).f =
      (C.functor.map (Prod.mkHom (𝟙 (𝟙_ X.carrier)) b)).f) :
    (E.functor.map (Prod.mkHom (unitEndMap PX.functor (Prod.mkHom a (𝟙 (𝟙_ X'.carrier))))
      (𝟙 (𝟙_ YY.bop.carrier)))).f =
      (E.functor.map (Prod.mkHom (𝟙 (𝟙_ XX.carrier))
        ((unitEndMap PY.functor (Prod.mkHom b (𝟙 (𝟙_ Y'.carrier)))) :
          𝟙_ YY.bop.carrier ⟶ 𝟙_ YY.bop.carrier))).f := by
  let p : X.carrier × Y.bop.carrier := (𝟙_ X.carrier, 𝟙_ Y.bop.carrier)
  let p' : X'.carrier × Y'.bop.carrier := (𝟙_ X'.carrier, 𝟙_ Y'.bop.carrier)
  let f : p ⟶ p := Prod.mkHom a (𝟙 (𝟙_ Y.bop.carrier))
  let g : p ⟶ p := Prod.mkHom (𝟙 (𝟙_ X.carrier)) b
  have hfg : (C.functor.map f).f = (C.functor.map g).f := h
  have ef := P.centralIso_naturality f (𝟙 p')
  have eg := P.centralIso_naturality g (𝟙 p')
  rw [hfg] at ef
  exact map_unitEndMap_pair_congr PX.functor PY.functor _ _
    ((cancel_epi (P.centralIso p p').hom).1 (ef.symm.trans eg))

/-- Pairs of units on which the second factor agrees are treated alike by a product, also
after the units of the presentations. -/
theorem functor_map_unit_product_congr_right (P : CentralAlg.Product C C' PX PY E)
    {a : 𝟙_ X'.carrier ⟶ 𝟙_ X'.carrier} {b : 𝟙_ Y'.bop.carrier ⟶ 𝟙_ Y'.bop.carrier}
    (h : (C'.functor.map (Prod.mkHom (𝟙 (𝟙_ X'.carrier)) b)).f =
      (C'.functor.map (Prod.mkHom a (𝟙 (𝟙_ Y'.bop.carrier)))).f) :
    (E.functor.map (Prod.mkHom (𝟙 (𝟙_ XX.carrier))
        ((unitEndMap PY.functor (Prod.mkHom (𝟙 (𝟙_ Y.carrier)) b)) :
          𝟙_ YY.bop.carrier ⟶ 𝟙_ YY.bop.carrier))).f =
      (E.functor.map (Prod.mkHom (unitEndMap PX.functor (Prod.mkHom (𝟙 (𝟙_ X.carrier)) a))
        (𝟙 (𝟙_ YY.bop.carrier)))).f := by
  let p : X.carrier × Y.bop.carrier := (𝟙_ X.carrier, 𝟙_ Y.bop.carrier)
  let p' : X'.carrier × Y'.bop.carrier := (𝟙_ X'.carrier, 𝟙_ Y'.bop.carrier)
  let f : p' ⟶ p' := Prod.mkHom (𝟙 (𝟙_ X'.carrier)) b
  let g : p' ⟶ p' := Prod.mkHom a (𝟙 (𝟙_ Y'.bop.carrier))
  have hfg : (C'.functor.map f).f = (C'.functor.map g).f := h
  have ef := P.centralIso_naturality (𝟙 p) f
  have eg := P.centralIso_naturality (𝟙 p) g
  rw [hfg] at ef
  exact (map_unitEndMap_pair_congr PX.functor PY.functor _ _
    ((cancel_epi (P.centralIso p p').hom).1 (eg.symm.trans ef))).symm

end Product

section Composite

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

variable {A B X : BrTensCat k} {C : CentralAlg A B} {D : CentralAlg B X} {E : CentralAlg A X}

/-- If the left action of `s` on `C` is its right action of `w` and `D` kills `w`, then a
composite of `C` and `D` kills `s`. -/
theorem functor_map_eq_zero_composite_left (c : CentralAlg.Composite C D E)
    {s : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier} {w : 𝟙_ B.carrier ⟶ 𝟙_ B.carrier}
    (hC : (C.functor.map (Prod.mkHom s (𝟙 (𝟙_ B.bop.carrier)))).f =
      (C.functor.map
        (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (w : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier))).f)
    (hD : (D.functor.map (Prod.mkHom w (𝟙 (𝟙_ X.bop.carrier)))).f = 0) :
    (E.functor.map (Prod.mkHom s (𝟙 (𝟙_ X.bop.carrier)))).f = 0 := by
  have := (C.isCocontinuousBilinear.1 (𝟙_ A.carrier)).1
  let n : D.carrier := (D.right.obj (𝟙_ X.bop.carrier)).1
  have key : ∀ m : C.carrier,
      (c.balanced.functor.map (m ◁ (C.right.map
        (w : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier)).f)).app n = 0 := by
    intro m
    have h := c.balanced.balancing_naturality (𝟙 m) w (𝟙 n)
    rw [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
        CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.id_comp] at h
    have h0 : (D.left.map w).f ▷ n = 0 := by
      have hw : (D.left.map w).f = 0 := hD
      rw [hw]
      have := D.toTensCat.isPrTensor.monoidalPreadditiveB
      exact MonoidalPreadditive.zero_whiskerRight
    have := (c.balanced.isRightExactBilinear.1 m).1
    have h0' : (c.balanced.functor.obj m).map (w ⊵ₗ n) = 0 := by
      change (c.balanced.functor.obj m).map ((D.left.map w).f ▷ n) = 0
      rw [h0, Functor.map_zero]
    rw [h0', comp_zero] at h
    exact (cancel_mono (c.balanced.balancing m (𝟙_ B.carrier) n).hom).1
      (h.trans zero_comp.symm)
  let Φ : (C.left.obj (𝟙_ A.carrier)).1 ⟶ (C.left.obj (𝟙_ A.carrier)).1 := (C.left.map s).f
  have hΦ : (c.balanced.functor.map Φ).app n = 0 := by
    have h1 : Φ = (λ_ (C.left.obj (𝟙_ A.carrier)).1).inv ≫
        (𝟙_ C.carrier ◁ (C.right.map (w : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier)).f) ≫
          (λ_ (C.left.obj (𝟙_ A.carrier)).1).hom := by
      have h2 : Φ = (C.right.map (w : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier)).f := hC
      rw [h2]
      exact ((Iso.inv_comp_eq _).2 (leftUnitor_naturality _)).symm
    have h3 := key (𝟙_ C.carrier)
    exact (congrArg (fun t => (c.balanced.functor.flip.obj n).map t) h1).trans
      (map_comp₃_eq_zero (c.balanced.functor.flip.obj n) _ _ h3)
  have e := c.centralIso.hom.naturality
    (Prod.mkHom s (𝟙 (𝟙_ X.bop.carrier)) : (𝟙_ A.carrier, 𝟙_ X.bop.carrier) ⟶
      (𝟙_ A.carrier, 𝟙_ X.bop.carrier))
  have h4 : (c.balanced.functor.map Φ).app n ≫
      (c.balanced.functor.obj (C.left.obj (𝟙_ A.carrier)).1).map
        (D.right.map (𝟙 (𝟙_ X.bop.carrier))).f = 0 := by
    rw [hΦ, zero_comp]
  refine (cancel_epi (c.centralIso.hom.app (𝟙_ A.carrier, 𝟙_ X.bop.carrier))).1 ?_
  refine (e.symm.trans ?_).trans comp_zero.symm
  refine Eq.trans (congrArg (fun t => t ≫ _) h4) zero_comp

/-- If the right action of `r` on `D` is its left action of `w` and `C` kills `w`, then a
composite of `C` and `D` kills `r`. -/
theorem functor_map_eq_zero_composite_right (c : CentralAlg.Composite C D E)
    {r : 𝟙_ X.bop.carrier ⟶ 𝟙_ X.bop.carrier} {w : 𝟙_ B.carrier ⟶ 𝟙_ B.carrier}
    (hD : (D.functor.map (Prod.mkHom (𝟙 (𝟙_ B.carrier)) r)).f =
      (D.functor.map (Prod.mkHom w (𝟙 (𝟙_ X.bop.carrier)))).f)
    (hC : (C.functor.map
      (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (w : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier))).f = 0) :
    (E.functor.map (Prod.mkHom (𝟙 (𝟙_ A.carrier)) r)).f = 0 := by
  let m : C.carrier := (C.left.obj (𝟙_ A.carrier)).1
  have := C.toTensCat.isPrTensor.monoidalPreadditiveB
  have key : ∀ n : D.carrier,
      (c.balanced.functor.obj m).map ((D.left.map w).f ▷ n) = 0 := by
    intro n
    have h := c.balanced.balancing_naturality (𝟙 m) w (𝟙 n)
    rw [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
        CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.id_comp] at h
    have h0 : m ◁ (C.right.map (w : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier)).f = 0 := by
      have hw : (C.right.map (w : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier)).f = 0 := hC
      rw [hw]
      exact MonoidalPreadditive.whiskerLeft_zero
    have hadd := (c.balanced.isRightExactBilinear.2 n).1
    have h0' : (c.balanced.functor.map (m ⊴ᵣ w)).app n = 0 := by
      change (c.balanced.functor.flip.obj n).map
        (m ◁ (C.right.map (w : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier)).f) = 0
      rw [h0, Functor.map_zero]
    rw [h0', zero_comp] at h
    exact ((cancel_epi (c.balanced.balancing m (𝟙_ B.carrier) n).hom).1
      (h.symm.trans comp_zero.symm))
  have hΦ : (c.balanced.functor.obj m).map (D.right.map r).f = 0 := by
    have h1 : (D.right.map r).f = (ρ_ (D.right.obj (𝟙_ X.bop.carrier)).1).inv ≫
        ((D.left.map w).f ▷ 𝟙_ D.carrier) ≫
          (ρ_ (D.right.obj (𝟙_ X.bop.carrier)).1).hom := by
      have h2 : (D.right.map r).f = (D.left.map w).f := hD
      rw [h2]
      exact ((Iso.inv_comp_eq _).2 (rightUnitor_naturality _)).symm
    have h3 := key (𝟙_ D.carrier)
    exact (congrArg (fun t => (c.balanced.functor.obj m).map t) h1).trans
      (map_comp₃_eq_zero (c.balanced.functor.obj m) _ _ h3)
  have e := c.centralIso.hom.naturality
    (Prod.mkHom (𝟙 (𝟙_ A.carrier)) r : (𝟙_ A.carrier, 𝟙_ X.bop.carrier) ⟶
      (𝟙_ A.carrier, 𝟙_ X.bop.carrier))
  have h4 : (c.balanced.functor.map (C.left.map (𝟙 (𝟙_ A.carrier))).f).app
        (D.right.obj (𝟙_ X.bop.carrier)).1 ≫
      (c.balanced.functor.obj m).map (D.right.map r).f = 0 := by
    rw [hΦ, comp_zero]
  refine (cancel_epi (c.centralIso.hom.app (𝟙_ A.carrier, 𝟙_ X.bop.carrier))).1 ?_
  refine (e.symm.trans ?_).trans comp_zero.symm
  refine Eq.trans (congrArg (fun t => t ≫ _) h4) zero_comp

end Composite

/-- The central functor vanishes on a pair whose first morphism is zero. -/
theorem functor_map_mkHom_zero {A B : BrTensCat k} (C : CentralAlg A B) {a a' : A.carrier}
    {b b' : B.bop.carrier} (g : b ⟶ b') :
    (C.functor.map (Prod.mkHom (0 : a ⟶ a') g)).f = 0 := by
  have := (C.isCocontinuousBilinear.2 b).1
  have e : Prod.mkHom (0 : a ⟶ a') g = Prod.mkHom (0 : a ⟶ a') (𝟙 b) ≫ Prod.mkHom (𝟙 a') g := by
    ext <;> simp
  have h : (C.functor.map (Prod.mkHom (0 : a ⟶ a') (𝟙 b))).f = 0 :=
    ((Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).flip.obj b).map_zero a a'
  rw [e, C.functor.map_comp]
  exact (congrArg (fun t => t ≫ _) h).trans zero_comp

section Equivalence

variable {A B : BrTensCat k} {C D : CentralAlg A B} {N : CenteredBimod D C}
  {M : CenteredBimod C D} {Q : CenteredBimod D D}

/-- Pairs identified by `C` are identified by `D` when a composite `N ⊠_C M` is equivalent to
the identity 2-morphism of `D`. -/
theorem functor_map_eq_of_invertible (c : CenteredBimod.Composite N M Q)
    (e : Bicategory.Equivalence Q (CenteredBimod.regular D))
    {p q : A.carrier × B.bop.carrier} {f g : p ⟶ q}
    (h : (C.functor.map f).f = (C.functor.map g).f) :
    (D.functor.map f).f = (D.functor.map g).f := by
  have hN : ∀ n : N.carrier, (D.functor.map f).f ⊵ₗ n = (D.functor.map g).f ⊵ₗ n := by
    intro n
    have e1 := CenteredBimod.actionHomLeft_comp_centering N f n
    have e2 := CenteredBimod.actionHomLeft_comp_centering N g n
    rw [h] at e1
    exact (cancel_mono (N.centering q n).hom).1 (e1.trans e2.symm)
  have := Q.toBimodCatB.isLocallyPresentable
  let L : D.carrier → (Q.carrier ⥤ Q.carrier) := fun d =>
    (MonoidalLeftAction.curriedAction D.carrier Q.carrier).obj d
  let α : L (D.functor.obj p).1 ⟶ L (D.functor.obj q).1 :=
    (MonoidalLeftAction.curriedAction D.carrier Q.carrier).map (D.functor.map f).f
  let β : L (D.functor.obj p).1 ⟶ L (D.functor.obj q).1 :=
    (MonoidalLeftAction.curriedAction D.carrier Q.carrier).map (D.functor.map g).f
  have hαβ : α = β :=
    c.toComposite.isRelativeDeligneKellyProduct.natTrans_ext_balanced
      (Q.toBimodCatB.leftAction_bilinear.1 _) (Q.toBimodCatB.leftAction_bilinear.1 _)
      (fun n m => by
        let _ := c.toComposite.bimoduleStructure.1.1 m
        have l := Functor.LaxLeftLinear.μₗ_naturality_left
          (c.toComposite.functor.functor.flip.obj m) (D.functor.map f).f n
        have l' := Functor.LaxLeftLinear.μₗ_naturality_left
          (c.toComposite.functor.functor.flip.obj m) (D.functor.map g).f n
        rw [hN n] at l
        exact (cancel_mono (Functor.LeftLinear.μₗIso
          (c.toComposite.functor.functor.flip.obj m) (D.functor.obj q).1 n).hom).1
            (l.trans l'.symm))
  let F := e.hom.toHom.toBimoduleFunctor
  let x : Q.carrier := e.inv.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ D.carrier)
  let ι : @Iso D.carrier _ (F.toFunctor.obj x) (𝟙_ D.carrier) :=
    { hom := e.counit.hom.1.app (𝟙_ D.carrier)
      inv := e.counit.inv.1.app (𝟙_ D.carrier)
      hom_inv_id := congrArg (fun t => t.1.app (𝟙_ D.carrier)) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.1.app (𝟙_ D.carrier)) e.counit.inv_hom_id }
  have hF : (D.functor.map f).f ▷ (F.toFunctor.obj x : D.carrier) =
      (D.functor.map g).f ▷ (F.toFunctor.obj x : D.carrier) := by
    have e1 := Functor.LaxLeftLinear.μₗ_naturality_left F.toFunctor (D.functor.map f).f x
    have e2 := Functor.LaxLeftLinear.μₗ_naturality_left F.toFunctor (D.functor.map g).f x
    have hx : (D.functor.map f).f ⊵ₗ x = (D.functor.map g).f ⊵ₗ x :=
      congrArg (fun t => NatTrans.app t x) hαβ
    rw [hx] at e1
    exact (cancel_mono (Functor.LeftLinear.μₗIso F.toFunctor (D.functor.obj q).1 x).hom).1
      (e1.trans e2.symm)
  have h1 : (D.functor.map f).f ▷ 𝟙_ D.carrier = (D.functor.map g).f ▷ 𝟙_ D.carrier := by
    refine (cancel_epi (whiskerLeftIso (D.functor.obj p).1 ι).hom).1 ?_
    exact ((whisker_exchange _ _).trans (congrArg (fun t => t ≫ _) hF)).trans
      (whisker_exchange _ _).symm
  rw [← cancel_epi (ρ_ (D.functor.obj p).1).hom, ← rightUnitor_naturality, h1,
    rightUnitor_naturality]

/-- A pair killed by `C` is killed by `D` when a composite `N ⊠_C M` is equivalent to the
identity 2-morphism of `D`. -/
theorem functor_map_eq_zero_of_invertible (c : CenteredBimod.Composite N M Q)
    (e : Bicategory.Equivalence Q (CenteredBimod.regular D))
    {p q : A.carrier × B.bop.carrier} {f : p ⟶ q} (h : (C.functor.map f).f = 0) :
    (D.functor.map f).f = 0 :=
  (functor_map_eq_of_invertible c e (g := Prod.mkHom 0 f.2)
    (h.trans (functor_map_mkHom_zero C f.2).symm)).trans (functor_map_mkHom_zero D f.2)

end Equivalence

end BraidedDualizability
