/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Where a natural map of contravariant functors of complexes is a quasi-isomorphism

A natural map between contravariant functors of complexes which respect quasi-isomorphisms passes
to the derived category. The objects at which it is invertible form a class closed under retracts,
triangulated when both functors take degreewise split sequences to short exact ones.

## Main definitions

* `DerivedCategory.quasiIsoLocus`: this class of objects.
* `DerivedCategory.quasiIsoObjects`: the objects at which a natural map of functors to complexes
  is a quasi-isomorphism.

## Main results

* `DerivedCategory.quasiIsoLocus_Q_iff`, `DerivedCategory.isTriangulated_quasiIsoLocus`.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Opposite Pretriangulated ZeroObject

namespace CategoryTheory.NatTrans

/-- A natural transformation invertible at an object is invertible at its retracts. -/
theorem isIso_app_of_retract {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (τ : F ⟶ G)
    {A B : C} (r : Retract A B) (h : IsIso (τ.app B)) : IsIso (τ.app A) := by
  refine ⟨⟨G.map r.i ≫ inv (τ.app B) ≫ F.map r.r, ?_, ?_⟩⟩
  · rw [← τ.naturality_assoc r.i, IsIso.hom_inv_id_assoc, ← F.map_comp, r.retract, F.map_id]
  · rw [Category.assoc, Category.assoc, τ.naturality r.r, IsIso.inv_hom_id_assoc, ← G.map_comp,
      r.retract, G.map_id]

end CategoryTheory.NatTrans

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasDerivedCategory.{w'} C']
  {F G : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex C' ℤ}
  (hF : (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op.IsInvertedBy (F ⋙ Q))
  (hG : (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op.IsInvertedBy (G ⋙ Q))
  (τ : F ⟶ G)

/-- The natural map induced on the derived category. -/
def descendOpNatTrans :
    Localization.lift (F ⋙ Q) hF (Q (C := C)).op ⟶
      Localization.lift (G ⋙ Q) hG (Q (C := C)).op :=
  Localization.liftNatTrans (Q (C := C)).op
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op (F ⋙ Q) (G ⋙ Q) _ _
    (Functor.whiskerRight τ Q)

/-- The objects at which a natural map of contravariant functors is invertible. -/
def quasiIsoLocus : ObjectProperty (DerivedCategory C) :=
  fun A => IsIso ((descendOpNatTrans hF hG τ).app (op A))

/-- On a complex, the natural map is invertible when it is a quasi-isomorphism. -/
theorem quasiIsoLocus_Q_iff (K : CochainComplex C ℤ) :
    quasiIsoLocus hF hG τ (Q.obj K) ↔ QuasiIso (τ.app (op K)) := by
  change IsIso ((descendOpNatTrans hF hG τ).app ((Q (C := C)).op.obj (op K))) ↔ _
  rw [descendOpNatTrans, Localization.liftNatTrans_app, isIso_comp_left_iff,
    isIso_comp_right_iff]
  exact isIso_Q_map_iff_quasiIso (C := C') _

section Objects

variable {J : Type*} [Category J] {V W : Type*} [Category V] [Abelian V] [Category W] [Abelian W]

/-- The objects at which a natural map of functors to complexes is a quasi-isomorphism. -/
def quasiIsoObjects {F₁ F₂ : J ⥤ CochainComplex V ℤ} (α : F₁ ⟶ F₂) : ObjectProperty J :=
  fun X => QuasiIso (α.app X)

theorem quasiIsoObjects_whiskerRight_iff {F₁ F₂ : J ⥤ CochainComplex V ℤ} (α : F₁ ⟶ F₂)
    (P : CochainComplex V ℤ ⥤ CochainComplex W ℤ) (X : J) :
    quasiIsoObjects (Functor.whiskerRight α P) X ↔ QuasiIso (P.map (α.app X)) :=
  Iff.rfl

end Objects

/-- On a complex, the class is cut out by the objects where the map is a quasi-isomorphism. -/
theorem quasiIsoLocus_Q_iff_quasiIsoObjects (K : CochainComplex C ℤ) :
    quasiIsoLocus hF hG τ (Q.obj K) ↔ quasiIsoObjects τ (op K) :=
  quasiIsoLocus_Q_iff hF hG τ K

instance : (quasiIsoLocus hF hG τ).IsClosedUnderIsomorphisms where
  of_iso e h := (NatTrans.isIso_app_iff_of_iso _ e.op.symm).1 h

instance : (quasiIsoLocus hF hG τ).IsStableUnderRetracts where
  of_retract r h := NatTrans.isIso_app_of_retract _ r.op h

variable [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (hF' : ∀ S : ShortComplex (CochainComplex C ℤ),
    (∀ p, (S.map (HomologicalComplex.eval _ _ p)).Splitting) → (S.op.map F).ShortExact)
  (hG' : ∀ S : ShortComplex (CochainComplex C ℤ),
    (∀ p, (S.map (HomologicalComplex.eval _ _ p)).Splitting) → (S.op.map G).ShortExact)

include hF' hG'

/-- Two out of three objects of a distinguished triangle determine the third. -/
theorem quasiIsoLocus_of_two {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) :
    (quasiIsoLocus hF hG τ T.obj₁ → quasiIsoLocus hF hG τ T.obj₂ →
        quasiIsoLocus hF hG τ T.obj₃) ∧
      (quasiIsoLocus hF hG τ T.obj₁ → quasiIsoLocus hF hG τ T.obj₃ →
        quasiIsoLocus hF hG τ T.obj₂) ∧
      (quasiIsoLocus hF hG τ T.obj₂ → quasiIsoLocus hF hG τ T.obj₃ →
        quasiIsoLocus hF hG τ T.obj₁) := by
  obtain ⟨K, L, φ, ⟨ι⟩⟩ := (mem_distTriang_iff _).1 (inv_rot_of_distTriang T hT)
  let ε : T ≅ Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ).rotate :=
    ((invRotCompRot (C := DerivedCategory C)).app T).symm ≪≫
      (rotate (DerivedCategory C)).mapIso ι ≪≫ Q.mapTriangleRotateIso.app _
  let S := CochainComplex.mappingCone.triangleRotateShortComplex φ
  have σ := CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ
  let η := triangleOfSES.map (hF' S σ) (hG' S σ) (S.op.mapNatTrans τ)
  have h₁ : quasiIsoLocus hF hG τ T.obj₁ ↔ IsIso η.hom₃ :=
    ((quasiIsoLocus hF hG τ).prop_iff_of_iso (Triangle.π₁.mapIso ε)).trans
      ((quasiIsoLocus_Q_iff hF hG τ S.X₁).trans (isIso_Q_map_iff_quasiIso (C := C') _).symm)
  have h₂ : quasiIsoLocus hF hG τ T.obj₂ ↔ IsIso η.hom₂ :=
    ((quasiIsoLocus hF hG τ).prop_iff_of_iso (Triangle.π₂.mapIso ε)).trans
      ((quasiIsoLocus_Q_iff hF hG τ S.X₂).trans (isIso_Q_map_iff_quasiIso (C := C') _).symm)
  have h₃ : quasiIsoLocus hF hG τ T.obj₃ ↔ IsIso η.hom₁ :=
    ((quasiIsoLocus hF hG τ).prop_iff_of_iso (Triangle.π₃.mapIso ε)).trans
      ((quasiIsoLocus_Q_iff hF hG τ S.X₃).trans (isIso_Q_map_iff_quasiIso (C := C') _).symm)
  have d₁ := triangleOfSES_distinguished (hF' S σ)
  have d₂ := triangleOfSES_distinguished (hG' S σ)
  rw [h₁, h₂, h₃]
  exact ⟨fun a b => isIso₁_of_isIso₂₃ η d₁ d₂ b a, fun a b => isIso₂_of_isIso₁₃ η d₁ d₂ b a,
    fun a b => isIso₃_of_isIso₁₂ η d₁ d₂ b a⟩

/-- **The objects where a natural map of contravariant exact functors is invertible form a
triangulated class.** -/
theorem isTriangulated_quasiIsoLocus : (quasiIsoLocus hF hG τ).IsTriangulated := by
  have hz : IsZero (op (0 : CochainComplex C ℤ)) := (isZero_zero _).op
  have : IsIso (τ.app (op (0 : CochainComplex C ℤ))) :=
    (F.map_isZero hz).isIso (G.map_isZero hz) _
  have hzero := (quasiIsoLocus_Q_iff hF hG τ (0 : CochainComplex C ℤ)).2 inferInstance
  have h0 : ∀ Z, IsZero Z → quasiIsoLocus hF hG τ Z := fun Z hZ =>
    (quasiIsoLocus hF hG τ).prop_of_iso
      ((Q.map_isZero (isZero_zero (CochainComplex C ℤ))).iso hZ) hzero
  have h1 : ∀ Y, quasiIsoLocus hF hG τ Y → quasiIsoLocus hF hG τ (Y⟦(1 : ℤ)⟧) := fun Y hY =>
    (quasiIsoLocus_of_two hF hG τ hF' hG'
      (rot_of_distTriang _ (contractible_distinguished Y))).1 hY (h0 _ (isZero_zero _))
  have h2 : ∀ Y, quasiIsoLocus hF hG τ Y → quasiIsoLocus hF hG τ (Y⟦(-1 : ℤ)⟧) := fun Y hY =>
    (quasiIsoLocus_of_two hF hG τ hF' hG'
      (inv_rot_of_distTriang _ (inv_rot_of_distTriang _ (contractible_distinguished Y)))).2.2
        (h0 _ ((CategoryTheory.shiftFunctor (DerivedCategory C) (-1 : ℤ)).map_isZero
          (isZero_zero _))) hY
  refine
    { exists_zero := ⟨_, isZero_zero _, h0 _ (isZero_zero _)⟩
      isStableUnderShiftBy := fun n => { le_shift := fun Y hY => ?_ }
      ext₂' := fun T hT a b => ObjectProperty.le_isoClosure _ _
        ((quasiIsoLocus_of_two hF hG τ hF' hG' hT).2.1 a b) }
  induction n using Int.induction_on generalizing Y with
  | zero =>
    exact (quasiIsoLocus hF hG τ).prop_of_iso
      ((CategoryTheory.shiftFunctorZero _ ℤ).app Y).symm hY
  | succ n ih =>
    exact (quasiIsoLocus hF hG τ).prop_of_iso
      ((CategoryTheory.shiftFunctorAdd' _ (n : ℤ) 1 (n + 1) rfl).app Y).symm (h1 _ (ih _ hY))
  | pred n ih =>
    exact (quasiIsoLocus hF hG τ).prop_of_iso
      ((CategoryTheory.shiftFunctorAdd' _ (-(n : ℤ)) (-1) (-(n : ℤ) - 1) rfl).app Y).symm
        (h2 _ (ih _ hY))

end DerivedCategory

end
