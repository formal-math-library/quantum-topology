import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.BaseChange
import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.ComplexProjection
import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.Affine
import Mathlib.RingTheory.RingHom.Flat

/-!
# Base change for affine schemes

The derived categories of quasi-coherent sheaves on affine schemes satisfy base change along flat
morphisms, and the projection formula.
-/

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry Limits

noncomputable section

namespace ComplementaryLemmas.KernelConvolution

open TensorComplexes

section Adjoint

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

/-- Every K-flat complex has a universal map from the inverse image of a K-flat complex. -/
lemma exists_quasiIso_adjunct (N : (kFlat S).FullSubcategory) :
    ∃ (K : (kFlat R).FullSubcategory) (h : (kFlatExtend φ).obj K ⟶ N), QuasiIso (adjunct φ h) := by
  let L := ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj N.obj
  refine ⟨(kFlatResolution R).obj L, ObjectProperty.homMk
    ((ModuleCat.extendRestrictScalarsAdj φ).transposeComplexHom
      ((CochainComplex.SemifreeResolution.augmentation R).app L)), ?_⟩
  have e := (ModuleCat.extendRestrictScalarsAdj φ).untranspose_transpose
    ((CochainComplex.SemifreeResolution.augmentation R).app L)
  have := CochainComplex.SemifreeResolution.quasiIso_augmentation_app R L
  rw [← e] at this
  exact this

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} S)]

/-- Every object of the derived category is given by a K-flat complex. -/
lemma exists_kFlat_iso (X : DerivedCategory (ModuleCat.{u} S)) :
    ∃ N : (kFlat S).FullSubcategory, Nonempty ((kFlatQ S).obj N ≅ X) :=
  have := Localization.essSurj (kFlatQ S) (kFlatQuasiIso S)
  ⟨(kFlatQ S).objPreimage X, ⟨(kFlatQ S).objObjPreimageIso X⟩⟩

/-- The unit of the adjunction between inverse and direct images. -/
lemma unit_derivedAdjunction (X : DerivedCategory (ModuleCat.{u} R)) :
    (derivedAdjunction φ).unit.app X = (derivedUnit φ).app X :=
  (congrArg ((derivedUnit φ).app X ≫ ·) ((derivedPush φ).map_id _)).trans (Category.comp_id _)

/-- The adjoint of a map that is given by a map of complexes. -/
lemma homEquiv_derivedPullIso {K : (kFlat R).FullSubcategory} {N : (kFlat S).FullSubcategory}
    (h : (kFlatExtend φ).obj K ⟶ N) : (derivedAdjunction φ).homEquiv _ _
      ((derivedPullIso φ K).hom ≫ (kFlatQ S).map h) = DerivedCategory.Q.map (adjunct φ h) ≫
        (ModuleCat.restrictScalars φ).mapDerivedCategoryFactors.inv.app N.obj := by
  have e : (derivedPush φ).map (derivedPullIso φ K).inv ≫
      (derivedPush φ).map (derivedPullIso φ K).hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  refine Eq.trans ?_ ((ModuleCat.extendRestrictScalarsAdj φ).derivedUnitAt_comp h.hom)
  rw [Adjunction.homEquiv_unit, unit_derivedAdjunction, derivedUnit_app, Functor.map_comp,
    Category.assoc]
  exact congrArg (_ ≫ ·) ((reassoc_of% e) _)

end Adjoint

section Square

variable {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {α : R →+* S} {β : R →+* R'} {α' : R' →+* S'} {β' : S →+* S'}
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} S)]
  [HasDerivedCategory.{w} (ModuleCat.{u} R')] [HasDerivedCategory.{w} (ModuleCat.{u} S')]

/-- The base change of a map that is given by a map of complexes. -/
lemma derivedPull_baseChange (h : β'.comp α = α'.comp β) {K : (kFlat R).FullSubcategory}
    {N : (kFlat S).FullSubcategory} (k : (kFlatExtend α).obj K ⟶ N)
    (p : (derivedPull (α'.comp β)).obj ((kFlatQ R).obj K) ≅
      (derivedPull α').obj ((derivedPull β).obj ((kFlatQ R).obj K)))
    (q : (derivedPull (α'.comp β)).obj ((kFlatQ R).obj K) ⟶
      (derivedPull β').obj ((derivedPull α).obj ((kFlatQ R).obj K)))
    (hp : p.hom = (derivedPullIso (α'.comp β) K).hom ≫ (kFlatQ S').map (extendTwice rfl K) ≫
      (derivedPullIso α' _).inv ≫ (derivedPull α').map (derivedPullIso β K).inv)
    (hq : q = (derivedPullIso (α'.comp β) K).hom ≫ (kFlatQ S').map (extendTwice h K) ≫
      (derivedPullIso β' _).inv ≫ (derivedPull β').map (derivedPullIso α K).inv) :
    p.inv ≫ q ≫ (derivedPull β').map ((derivedPullIso α K).hom ≫ (kFlatQ S).map k) =
      (derivedPull α').map (derivedPullIso β K).hom ≫ ((derivedPullIso α' _).hom ≫
        (kFlatQ S').map (baseChangeHom h k)) ≫ (derivedPullIso β' N).inv := by
  have e₁ : (derivedPull α').map (derivedPullIso β K).inv ≫
      (derivedPull α').map (derivedPullIso β K).hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have e₂ : (derivedPull β').map (derivedPullIso α K).inv ≫
      (derivedPull β').map (derivedPullIso α K).hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have e₃ : extendTwice rfl K ≫ baseChangeHom h k = extendTwice h K ≫ (kFlatExtend β').map k :=
    (kFlatExtendComp β α').hom_inv_id_app_assoc K _
  have e₄ := derivedPullIso_inv_naturality β' k
  rw [Iso.inv_comp_eq, hp, hq]
  simp only [Category.assoc, Functor.map_comp]
  rw [reassoc_of% e₁, reassoc_of% e₂, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, e₃, e₄,
    Functor.map_comp_assoc]

end Square

variable [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The sheaf on an affine scheme that is given by a K-flat complex. -/
def sheafOf {Z : CommRingCat.{u}ᵒᵖ} (N : (kFlat Z.unop).FullSubcategory) : affineFormalism.D Z :=
  (kFlatQ Z.unop).obj N

/-- Every sheaf is given by a K-flat complex. -/
lemma exists_sheafOf_iso {Z : CommRingCat.{u}ᵒᵖ} (A : affineFormalism.D Z) :
    ∃ N : (kFlat Z.unop).FullSubcategory, Nonempty (sheafOf N ≅ A) :=
  exists_kFlat_iso (S := Z.unop) A

/-- A map of complexes is universal if its adjoint is a quasi-isomorphism. -/
lemma isUniversal_derivedPullIso {Z W : CommRingCat.{u}ᵒᵖ} (f : Z ⟶ W)
    {K : (kFlat W.unop).FullSubcategory} {N : (kFlat Z.unop).FullSubcategory}
    (h : (kFlatExtend f.unop.hom).obj K ⟶ N) (hh : QuasiIso (adjunct f.unop.hom h)) :
    IsUniversal affineFormalism f (B := sheafOf K) (A := sheafOf N)
      ((derivedPullIso f.unop.hom K).hom ≫ (kFlatQ Z.unop).map h) := by
  have e : IsIso ((derivedAdjunction f.unop.hom).homEquiv _ _
      ((derivedPullIso f.unop.hom K).hom ≫ (kFlatQ Z.unop).map h)) := by
    rw [homEquiv_derivedPullIso]
    have : IsIso (DerivedCategory.Q.map (adjunct f.unop.hom h)) :=
      Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
        hh
    infer_instance
  exact isUniversal_of_isIso e

/-- The comparison of inverse images of a K-flat complex. -/
lemma pullIso_affineFormalism {Z W V : CommRingCat.{u}ᵒᵖ} {f : Z ⟶ W} {g : W ⟶ V} {k : Z ⟶ V}
    (hk : f ≫ g = k) (hk' : f.unop.hom.comp g.unop.hom = k.unop.hom)
    (K : (kFlat V.unop).FullSubcategory) :
    (pullIso affineFormalism hk ((kFlatQ V.unop).obj K)).hom =
      (derivedPullIso k.unop.hom K).hom ≫ (kFlatQ Z.unop).map (extendTwice hk' K) ≫
        (derivedPullIso f.unop.hom _).inv ≫
          (derivedPull f.unop.hom).map (derivedPullIso g.unop.hom K).inv := by
  subst hk
  exact derivedPullComp_app g.unop.hom f.unop.hom K

/-- Base change for affine schemes along flat maps. -/
lemma isIso_baseChangeMap_affineFormalism {Z' Z W' W : CommRingCat.{u}ᵒᵖ} {φ' : Z' ⟶ Z}
    {w' : Z' ⟶ W'} {w : Z ⟶ W} {φ : W' ⟶ W} (sq : IsPullback φ' w' w φ)
    (hf : w.unop.hom.Flat ∨ φ.unop.hom.Flat) (A : affineFormalism.D Z) :
    IsIso (baseChangeMap affineFormalism sq.w A) := by
  obtain ⟨N, ⟨i⟩⟩ := exists_sheafOf_iso A
  obtain ⟨K, k, hk⟩ := exists_quasiIso_adjunct w.unop.hom N
  have hs : φ'.unop.hom.comp w.unop.hom = w'.unop.hom.comp φ.unop.hom :=
    congrArg (fun t => t.unop.hom) sq.w
  have h₁ := isUniversal_derivedPullIso w' (baseChangeHom hs k)
    (quasiIso_baseChangeHom hs sq.unop hf k hk)
  have h₂ := derivedPull_baseChange hs k (pullIso affineFormalism rfl (sheafOf K))
    (pullIso affineFormalism sq.w (sheafOf K)).hom
    (pullIso_affineFormalism rfl rfl K) (pullIso_affineFormalism sq.w hs K)
  let e : (affineFormalism.pull w).obj (sheafOf K) ⟶ sheafOf N :=
    (derivedPullIso w.unop.hom K).hom ≫ (kFlatQ Z.unop).map k
  have he : IsUniversal affineFormalism w e := isUniversal_derivedPullIso w k hk
  let j : (affineFormalism.pull φ).obj (sheafOf K) ≅ sheafOf ((kFlatExtend φ.unop.hom).obj K) :=
    derivedPullIso φ.unop.hom K
  let l : (affineFormalism.pull φ').obj (sheafOf N) ≅ sheafOf ((kFlatExtend φ'.unop.hom).obj N) :=
    derivedPullIso φ'.unop.hom N
  let m : (affineFormalism.pull w').obj (sheafOf ((kFlatExtend φ.unop.hom).obj K)) ⟶
      sheafOf ((kFlatExtend φ'.unop.hom).obj N) :=
    (derivedPullIso w'.unop.hom _).hom ≫ (kFlatQ Z'.unop).map (baseChangeHom hs k)
  have h₃ : (pullIso affineFormalism rfl (sheafOf K)).inv ≫
      (pullIso affineFormalism sq.w (sheafOf K)).hom ≫ (affineFormalism.pull φ').map e =
        (affineFormalism.pull w').map j.hom ≫ m ≫ l.inv := h₂
  refine isIso_baseChangeMap sq.w (he.comp_iso i.hom) ?_
  have h₄ := (IsUniversal.iso_comp (e := m) h₁ j.hom).comp_iso
    (l.inv ≫ (affineFormalism.pull φ').map i.hom)
  rw [Functor.map_comp, reassoc_of% h₃]
  rwa [Category.assoc] at h₄

open Functor.OplaxMonoidal

attribute [local instance] derivedMonoidal derivedSymmetric derivedPullBraided kFlatQBraided

/-- The projection formula for affine schemes. -/
lemma isIso_projectionMap_affineFormalism {Z W : CommRingCat.{u}ᵒᵖ} (w : Z ⟶ W)
    (M : affineFormalism.D W) (A : affineFormalism.D Z) :
    IsIso (projectionMap affineFormalism w M A) := by
  obtain ⟨N, ⟨i⟩⟩ := exists_sheafOf_iso A
  obtain ⟨P, ⟨j⟩⟩ := exists_sheafOf_iso M
  obtain ⟨K, k, hk⟩ := exists_quasiIso_adjunct w.unop.hom N
  let e : (affineFormalism.pull w).obj (sheafOf K) ⟶ sheafOf N :=
    (derivedPullIso w.unop.hom K).hom ≫ (kFlatQ Z.unop).map k
  have he : IsUniversal affineFormalism w e := isUniversal_derivedPullIso w k hk
  let m : (affineFormalism.pull w).obj (sheafOf (K ⊗ P)) ⟶
      sheafOf (N ⊗ (kFlatExtend w.unop.hom).obj P) :=
    (derivedPullIso w.unop.hom (K ⊗ P)).hom ≫ (kFlatQ Z.unop).map (projectionHom k P)
  have hm : IsUniversal affineFormalism w m :=
    isUniversal_derivedPullIso w (projectionHom k P) (quasiIso_projectionHom k P hk)
  let a : sheafOf K ⊗ sheafOf P ≅ sheafOf (K ⊗ P) := Functor.Monoidal.μIso (kFlatQ W.unop) K P
  let b : sheafOf (N ⊗ (kFlatExtend w.unop.hom).obj P) ≅
      sheafOf N ⊗ (affineFormalism.pull w).obj (sheafOf P) :=
    (Functor.Monoidal.μIso (kFlatQ Z.unop) N ((kFlatExtend w.unop.hom).obj P)).symm ≪≫
      (Iso.refl _ ⊗ᵢ (derivedPullIso w.unop.hom P).symm)
  have h₁ : δ (affineFormalism.pull w) (sheafOf K) (sheafOf P) ≫ (e ⊗ₘ 𝟙 _) =
      (affineFormalism.pull w).map a.hom ≫ m ≫ b.hom :=
    derivedPull_projection k P
  have h₂ : IsUniversal affineFormalism w
      (δ (affineFormalism.pull w) (sheafOf K) (sheafOf P) ≫ (e ⊗ₘ 𝟙 _)) := by
    rw [h₁]
    exact (hm.comp_iso b.hom).iso_comp a.hom
  have h₃ := (h₂.iso_comp (𝟙 _ ⊗ₘ j.inv)).comp_iso (i.hom ⊗ₘ (affineFormalism.pull w).map j.hom)
  refine isIso_projectionMap (he.comp_iso i.hom) (IsUniversal.braid ?_)
  convert h₃ using 1
  have h₄ := δ_natural (affineFormalism.pull w) (𝟙 (sheafOf K)) j.inv
  have h₅ : (affineFormalism.pull w).map j.inv ≫ (affineFormalism.pull w).map j.hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [← reassoc_of% h₄]
  simp only [tensorHom_comp_tensorHom, CategoryTheory.Functor.map_id, Category.id_comp, h₅,
    Category.assoc]

/-- Affine schemes satisfy base change along flat morphisms, and the projection formula. -/
theorem hasBaseChange_affineFormalism :
    HasBaseChange affineFormalism.{w} CommRingCat.flat.{u}.op where
  isIso_baseChangeMap sq h A := isIso_baseChangeMap_affineFormalism sq h A
  isIso_projectionMap w M A := isIso_projectionMap_affineFormalism w M A

omit [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The identities of rings are flat. -/
lemma containsIdentities_flat : CommRingCat.flat.{u}.ContainsIdentities :=
  ⟨fun R => RingHom.Flat.id R⟩

end ComplementaryLemmas.KernelConvolution
