/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.Duality
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomExact
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Duality is exact

Duality is additive and turns distinguished triangles into distinguished triangles, reversed: the
complex of homomorphisms takes degreewise split short exact sequences to short exact ones.

## Main results

* `CategoryTheory.Pretriangulated.isTriangulated_preimage_op`,
  `DerivedCategory.exists_distinguished_map_op`, `DerivedCategory.additive_of_complexFunctor`:
  the general facts.
* `ClassicalLanglands.exists_distinguished_duality_map`: duality reverses triangles.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Opposite Pretriangulated

namespace CategoryTheory.Pretriangulated

open ZeroObject

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {C' : Type*} [Category C'] [HasZeroObject C'] [HasShift C' ℤ] [Preadditive C']
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']
  (D : Cᵒᵖ ⥤ C') [D.Additive]
  (hD : ∀ {T : Triangle C}, T ∈ distTriang C →
    ∃ h, Triangle.mk (D.map T.mor₂.op) (D.map T.mor₁.op) h ∈ distTriang C')

include hD in
/-- A contravariant functor reversing triangles anticommutes with the suspension on objects. -/
theorem nonempty_iso_obj_shift_one (X : C) :
    Nonempty (D.obj (op (X⟦(1 : ℤ)⟧)) ≅ (D.obj (op X))⟦(-1 : ℤ)⟧) := by
  obtain ⟨h, hh⟩ := hD (rot_of_distTriang _ (contractible_distinguished X))
  have hz : IsZero (D.obj (op (0 : C))) := D.map_isZero (isZero_zero C).op
  have : IsIso h := (Triangle.isZero₂_iff_isIso₃ _ hh).1 hz
  exact ⟨((shiftEquiv C' (1 : ℤ)).unitIso.app _) ≪≫
    (shiftFunctor C' (-1 : ℤ)).mapIso (asIso h).symm⟩

include hD in
/-- A contravariant functor reversing triangles anticommutes with all shifts on objects. -/
theorem nonempty_iso_obj_shift (X : C) (n : ℤ) :
    Nonempty (D.obj (op (X⟦n⟧)) ≅ (D.obj (op X))⟦-n⟧) := by
  induction n using Int.induction_on generalizing X with
  | zero =>
    exact ⟨D.mapIso ((shiftFunctorZero C ℤ).app X).symm.op ≪≫
      ((shiftFunctorZero' C' (-(0 : ℤ)) (by omega)).app _).symm⟩
  | succ n ih =>
    obtain ⟨a⟩ := nonempty_iso_obj_shift_one D hD (X⟦(n : ℤ)⟧)
    obtain ⟨b⟩ := ih X
    exact ⟨D.mapIso ((shiftFunctorAdd' C (n : ℤ) 1 (n + 1) rfl).app X).symm.op ≪≫ a ≪≫
      (shiftFunctor C' (-1 : ℤ)).mapIso b ≪≫
        ((shiftFunctorAdd' C' (-(n : ℤ)) (-1) (-(n + 1)) (by omega)).app _).symm⟩
  | pred n ih =>
    obtain ⟨a⟩ := nonempty_iso_obj_shift_one D hD (X⟦(-(n : ℤ) - 1)⟧)
    obtain ⟨b⟩ := ih X
    let c := D.mapIso ((shiftFunctorAdd' C (-(n : ℤ) - 1) 1 (-(n : ℤ)) (by omega)).app X).op ≪≫
      b
    exact ⟨((shiftEquiv C' (-1 : ℤ)).unitIso.app _) ≪≫
      (shiftFunctor C' (-(-1) : ℤ)).mapIso (a.symm ≪≫ c) ≪≫
        ((shiftFunctorAdd' C' (-(-(n : ℤ))) (-(-1)) (-(-(n : ℤ) - 1)) (by omega)).app _).symm⟩

include hD in
/-- The objects sent by a contravariant functor reversing triangles into a triangulated
subcategory form one. -/
theorem isTriangulated_preimage_op (P : ObjectProperty C') [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] :
    ObjectProperty.IsTriangulated (fun X : C => P (D.obj (op X))) where
  exists_zero := ⟨0, isZero_zero C, P.prop_of_isZero (D.map_isZero (isZero_zero C).op)⟩
  isStableUnderShiftBy n :=
    { le_shift := fun X hX =>
        P.prop_of_iso (nonempty_iso_obj_shift D hD X n).some.symm (P.le_shift (-n) _ hX) }
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ <| by
    obtain ⟨h, hh⟩ := hD hT
    exact P.ext_of_isTriangulatedClosed₂ _ hh h₃ h₁

end CategoryTheory.Pretriangulated

namespace DerivedCategory

variable {C : Type u'} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {C' : Type*} [Category.{v'} C'] [Abelian C'] [HasDerivedCategory.{w'} C']
  (D : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C')
  (F : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex C' ℤ) [F.Additive]
  (e : Q.op ⋙ D ≅ F ⋙ Q)

include e in
/-- A contravariant functor computed on complexes by one taking degreewise split sequences to
short exact ones takes distinguished triangles to distinguished triangles, reversed. -/
theorem exists_distinguished_map_op
    (hF : ∀ S : ShortComplex (CochainComplex C ℤ),
      (∀ p, (S.map (HomologicalComplex.eval _ _ p)).Splitting) → (S.op.map F).ShortExact)
    {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) :
    ∃ h, Triangle.mk (D.map T.mor₂.op) (D.map T.mor₁.op) h ∈ distTriang _ := by
  obtain ⟨K, L, φ, ⟨ι⟩⟩ := (mem_distTriang_iff _).1 (inv_rot_of_distTriang T hT)
  let ε : T ≅ Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ).rotate :=
    ((invRotCompRot (C := DerivedCategory C)).app T).symm ≪≫
      (rotate (DerivedCategory C)).mapIso ι ≪≫ Q.mapTriangleRotateIso.app _
  let S := CochainComplex.mappingCone.triangleRotateShortComplex φ
  have hS := hF S (CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ)
  let e₁ : D.obj (op T.obj₁) ≅ Q.obj (F.obj (op S.X₁)) :=
    D.mapIso (Triangle.π₁.mapIso ε).op.symm ≪≫ e.app (op S.X₁)
  let e₂ : D.obj (op T.obj₂) ≅ Q.obj (F.obj (op S.X₂)) :=
    D.mapIso (Triangle.π₂.mapIso ε).op.symm ≪≫ e.app (op S.X₂)
  let e₃ : D.obj (op T.obj₃) ≅ Q.obj (F.obj (op S.X₃)) :=
    D.mapIso (Triangle.π₃.mapIso ε).op.symm ≪≫ e.app (op S.X₃)
  have key : ∀ {A B : CochainComplex C ℤ} {U V : DerivedCategory C} (g : A ⟶ B) (m : U ⟶ V)
      (i : Q.obj A ⟶ U) (j : Q.obj B ⟶ V), Q.map g ≫ j = i ≫ m →
      D.map m.op ≫ D.map i.op ≫ e.hom.app (op A) =
        (D.map j.op ≫ e.hom.app (op B)) ≫ Q.map (F.map g.op) := fun {A B U V} g m i j h => by
    have h₂ := e.hom.naturality g.op
    dsimp at h₂
    rw [Category.assoc, ← h₂, ← D.map_comp_assoc, ← D.map_comp_assoc, ← op_comp, ← op_comp, h]
  have c₁ : D.map T.mor₁.op ≫ e₁.hom = e₂.hom ≫ Q.map (F.map S.f.op) :=
    key S.f T.mor₁ ε.inv.hom₁ ε.inv.hom₂ ε.inv.comm₁
  have c₂ : D.map T.mor₂.op ≫ e₂.hom = e₃.hom ≫ Q.map (F.map S.g.op) :=
    key S.g T.mor₂ ε.inv.hom₂ ε.inv.hom₃ ε.inv.comm₂
  refine ⟨e₁.hom ≫ triangleOfSESδ hS ≫ (shiftFunctor (DerivedCategory C') (1 : ℤ)).map e₃.inv,
    isomorphic_distinguished _ (triangleOfSES_distinguished hS) _
      (Triangle.isoMk _ _ e₃ e₂ e₁ c₂ c₁ ?_)⟩
  change (e₁.hom ≫ triangleOfSESδ hS ≫ (shiftFunctor (DerivedCategory C') (1 : ℤ)).map e₃.inv) ≫
      (shiftFunctor (DerivedCategory C') (1 : ℤ)).map e₃.hom =
    e₁.hom ≫ triangleOfSESδ hS
  rw [Category.assoc]
  exact congrArg (e₁.hom ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((shiftFunctor (DerivedCategory C') (1 : ℤ)).mapIso e₃).inv_hom_id).trans (Category.comp_id _)))

include e in
/-- A contravariant functor computed on complexes by an additive one is additive, when every
complex has a K-injective resolution. -/
theorem additive_of_complexFunctor
    (hres : ∀ K : CochainComplex C ℤ, ∃ (J : CochainComplex C ℤ) (η : K ⟶ J),
      QuasiIso η ∧ J.IsKInjective) : D.Additive := by
  have hQ : ∀ {K L : CochainComplex C ℤ} (f g : K ⟶ L), L.IsKInjective →
      D.map (Q.map f + Q.map g).op = D.map (Q.map f).op + D.map (Q.map g).op :=
    fun {K L} f g _ => by
    have h : ∀ f : K ⟶ L, D.map (Q.map f).op =
        e.hom.app (op L) ≫ Q.map (F.map f.op) ≫ e.inv.app (op K) := fun f => by
      have := e.hom.naturality f.op
      dsimp at this
      rw [← reassoc_of% this]
      simp
    rw [← Q.map_add, h, h, h, op_add, F.map_add, Q.map_add, Preadditive.add_comp,
      Preadditive.comp_add]
  refine ⟨fun {X Y} f g => ?_⟩
  obtain ⟨Z, ⟨b⟩⟩ : ∃ Z : CochainComplex C ℤ, Nonempty (Q.obj Z ≅ Y.unop) :=
    ⟨_, ⟨Q.objObjPreimageIso Y.unop⟩⟩
  obtain ⟨K, a, ha, hK⟩ : ∃ (K : CochainComplex C ℤ) (a : Q.obj K ≅ X.unop),
      True ∧ K.IsKInjective := by
    obtain ⟨J, η, hη, hJ⟩ := hres (Q.objPreimage X.unop)
    exact ⟨J, (asIso (Q.map η)).symm ≪≫ Q.objObjPreimageIso X.unop, trivial, hJ⟩
  have hsurj : ∀ h : Q.obj Z ⟶ Q.obj K, ∃ h' : Z ⟶ K, Q.map h' = h := fun h => by
    obtain ⟨h', hh'⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _ K).surjective
      ((quotientCompQhIso C).hom.app Z ≫ h ≫ (quotientCompQhIso C).inv.app K)
    obtain ⟨h'', rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective h'
    refine ⟨h'', ?_⟩
    have hn := (quotientCompQhIso C).hom.naturality h''
    dsimp at hn
    rw [hh', Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
      cancel_epi] at hn
    exact hn.symm
  obtain ⟨f', hf⟩ := hsurj (b.hom ≫ f.unop ≫ a.inv)
  obtain ⟨g', hg⟩ := hsurj (b.hom ≫ g.unop ≫ a.inv)
  have key : ∀ q : Y.unop ⟶ X.unop, D.map q.op =
      D.map a.hom.op ≫ D.map (b.hom ≫ q ≫ a.inv).op ≫ D.map b.inv.op := fun q => by
    rw [← D.map_comp, ← D.map_comp, ← op_comp, ← op_comp]
    simp
  change D.map (f.unop + g.unop).op = D.map f.unop.op + D.map g.unop.op
  rw [key, key f.unop, key g.unop, Preadditive.add_comp, Preadditive.comp_add, ← hf, ← hg,
    hQ f' g' hK, Preadditive.add_comp, Preadditive.comp_add]

end DerivedCategory

namespace ClassicalLanglands

open AlgebraicGeometry DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

instance (I : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ) :
    (dualComplexFunctor X I).Additive :=
  inferInstanceAs (SheafHomComplex.functor (φ := firstFactor X) (ψ := secondFactor X)
    (fun U => firstFactor_mul_secondFactor X U.unop) I).Additive

instance : (duality X).Additive :=
  DerivedCategory.additive_of_complexFunctor (duality X) _ (dualityQIso X) fun K => by
    have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
    obtain ⟨R, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
      (SheafOfModules.{u} (differentialOperatorSheaf X))
    exact ⟨R.obj K, η.app K, (h K).2.1, (h K).2.2.1⟩

/-- **Duality is exact**: it takes distinguished triangles to distinguished triangles, reversed. -/
theorem exists_distinguished_duality_map
    {T : Triangle (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))}
    (hT : T ∈ distTriang _) :
    ∃ h, Triangle.mk ((duality X).map T.mor₂.op) ((duality X).map T.mor₁.op) h ∈ distTriang _ :=
  DerivedCategory.exists_distinguished_map_op (duality X) _ (dualityQIso X)
    (fun S σ => SheafHomComplex.shortExact_map_op _ (dualityResolution X) S σ) hT

/-- The complexes whose duals lie in a triangulated subcategory form one. -/
theorem isTriangulated_duality_preimage
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    ObjectProperty.IsTriangulated
      (fun K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) =>
        P ((duality X).obj (op K))) :=
  isTriangulated_preimage_op (duality X) (exists_distinguished_duality_map X) P

end ClassicalLanglands

end
