import Canon.ClassicalLanglands.Picard.Maps.AbelJacobi
import Canon.Lemmas.CategoryTheory.Bicategory.GrothendieckEquivalence
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.ClassicalLanglands.Picard.InvertibleFactor

/-!
# Abel–Jacobi maps are unique up to isomorphism

Isomorphic families of line bundles give isomorphic morphisms to the Picard stack, and the line
bundle of the diagonal is determined by its tensor product with the ideal sheaf of the diagonal.
Here an Abel–Jacobi map is a morphism that the line bundle of the diagonal classifies.

## Main results

* `ClassicalLanglands.IsAbelJacobiMap.isInvertible`: the ideal sheaf of the diagonal is a line
  bundle if the line bundle of the diagonal classifies a morphism.
* `ClassicalLanglands.IsAbelJacobiMap.nonempty_iso`: morphisms that the line bundle of the diagonal
  classifies are isomorphic.
-/

universe u w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry LanglandsStatement
open scoped CategoryTheory.Bicategory

noncomputable section

namespace CategoryTheory.Pseudofunctor.Grothendieck

open Bicategory

section

variable {𝒮 : Type*} [Category* 𝒮] {F : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{v₂, u₂}}

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
attribute [local simp] PrelaxFunctor.map₂_eqToHom Strict.leftUnitor_eqToIso
  Strict.rightUnitor_eqToIso in
/-- Morphisms in two fibres that commute with morphisms over one map there also commute with them as
morphisms of points. -/
theorem comp_fibreInclusion_map {S T : 𝒮} {a a' : F.obj ⟨S⟩} {b b' : F.obj ⟨T⟩} (f : S ⟶ T)
    (u : (F.map f.toLoc).toFunctor.obj a ⟶ b) (u' : (F.map f.toLoc).toFunctor.obj a' ⟶ b')
    (g : a ⟶ a') (h : b ⟶ b') (eq : u ≫ h = (F.map f.toLoc).toFunctor.map g ≫ u') :
    (⟨f, u⟩ : (⟨S, a⟩ : ∫ F) ⟶ ⟨T, b⟩) ≫ (fibreInclusion F T).map h =
      (fibreInclusion F S).map g ≫ (⟨f, u'⟩ : (⟨S, a'⟩ : ∫ F) ⟶ ⟨T, b'⟩) := by
  refine Hom.ext _ _ ((Category.comp_id f).trans (Category.id_comp f).symm) ?_
  simp [F.mapComp_id_right_hom_app, F.mapComp_id_left_hom_app, eq]
  rw [← Functor.map_comp_assoc, show (F.mapId ⟨S⟩).inv.toNatTrans.app a ≫
      (F.mapId ⟨S⟩).hom.toNatTrans.app a = 𝟙 _ from
        (Cat.Hom.toNatIso (F.mapId ⟨S⟩)).inv_hom_id_app a]
  exact congrArg (eqToHom _ ≫ ·)
    ((congrArg (· ≫ _) (Functor.map_id _ _)).trans (Category.id_comp _)).symm

end

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (F : C ⥤ D) (G : LocallyDiscrete D ⥤ᵖ Cat.{w, w + 1}) {d₀ : D} {c c' : G.obj ⟨d₀⟩}
  {P : C ⥤ Type w} (ξ : ∀ p : P.Elements, d₀ ⟶ F.obj p.1)
  (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ F.map φ.1 = ξ q)

/-- Isomorphic objects classify isomorphic functors. -/
def ofElementsIso (g : c ≅ c') : ofElements F G c ξ hξ ≅ ofElements F G c' ξ hξ :=
  NatIso.ofComponents (fun p => (fibreInclusion (F.toPseudofunctor.comp G) p.1).mapIso
    ((G.map (ξ p).toLoc).toFunctor.mapIso g)) fun {p q} φ => comp_fibreInclusion_map φ.1 _ _ _ _
      ((G.mapComp' (ξ p).toLoc (F.map φ.1).toLoc (ξ q).toLoc
        (by rw [← Quiver.Hom.comp_toLoc, hξ φ])).inv.toNatTrans.naturality g.hom).symm

end CategoryTheory.Pseudofunctor.Grothendieck

namespace DerivedGeometry.ClassicalPrestack

/-- Isomorphic objects classify isomorphic morphisms of prestacks, with other names for all that is
involved. -/
theorem nonempty_iso_of_ofElements {k : Type u} [CommRing k] {D : Type (u + 1)} [Category.{u} D]
    (F : CommAlgCat.{u} k ⥤ D) (G : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1})
    {Φ : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}} (hΦ : F.toPseudofunctor.comp G = Φ)
    (hg : ∀ R, IsGroupoid (Φ.obj R)) {P : CommAlgCat.{u} k ⥤ Type u}
    {d₀ : D} {c c' : G.obj ⟨d₀⟩} (g : c ≅ c') (ξ : ∀ p : P.Elements, d₀ ⟶ F.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ F.map φ.1 = ξ q)
    {B B' : P.Elements ⥤ Pseudofunctor.Grothendieck Φ}
    (hB : B ≍ Pseudofunctor.Grothendieck.ofElements F G c ξ hξ)
    (hB' : B' ≍ Pseudofunctor.Grothendieck.ofElements F G c' ξ hξ)
    {W Z : ClassicalPrestack k} (hW : W = ClassicalPrestack.ofFunctor P)
    (hZ : Z = ClassicalPrestack.ofPseudofunctor Φ hg)
    {a a' : W.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (ha : a.toFunctor ≍ B) (ha' : a'.toFunctor ≍ B') : Nonempty (a ≅ a') := by
  subst hW hZ hΦ
  obtain ⟨A, w⟩ := a
  obtain ⟨A', w'⟩ := a'
  obtain rfl : A = B := eq_of_heq ha
  obtain rfl : A' = B' := eq_of_heq ha'
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hB'
  let i := Pseudofunctor.Grothendieck.ofElementsIso F G ξ hξ g
  exact ⟨BasedNatIso.mkNatIso i fun p =>
    IsHomLift.map (Pseudofunctor.Grothendieck.forget (F.toPseudofunctor.comp G)) (i.hom.app p)⟩

end DerivedGeometry.ClassicalPrestack

namespace ClassicalLanglands

variable {k : CommRingCat.{u}} {X : Over (Spec k)}
  {a a' : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- Isomorphic points of the Picard stack over `X` give isomorphic morphisms. -/
theorem nonempty_toPicardPrestack_iso {c c' : (picardStack X).obj ⟨op X⟩} (g : c ≅ c') :
    Nonempty (toPicardPrestack c ≅ toPicardPrestack c') :=
  ClassicalPrestack.nonempty_iso_of_ofElements (algSpec k).rightOp (picardStack X)
    (Φ := picardPoints X) rfl (isGroupoid_picardPoints X) (P := (Scheme.schemePoints k).obj X)
    (c := c) (c' := c') g (fun p => p.2.op) (fun φ => op_point_comp φ) (B := bundlesOfPoints c)
    (B' := bundlesOfPoints c') HEq.rfl HEq.rfl (W := schemePrestack X) (Z := picardPrestack X)
    rfl rfl HEq.rfl HEq.rfl

/-- The morphism to the Picard stack is classified by the line bundle of the diagonal, which is a
line bundle on `X × X` that is inverse to the ideal sheaf of the diagonal. -/
def IsDiagonalMap
    (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) : Prop :=
  ∃ (M : (X ⊗ X).left.Modules) (hM : M.IsInvertible),
    Nonempty (M.tensorObj (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left) ≅
      SheafOfModules.unit (X ⊗ X).left.ringCatSheaf) ∧
    Nonempty (a ≅ toPicardPrestack (⟨⟨M, hM⟩⟩ : (picardStack X).obj ⟨op X⟩))

/-- If the line bundle of the diagonal classifies a morphism, then the ideal sheaf of the diagonal
is a line bundle. -/
theorem IsAbelJacobiMap.isInvertible (ha : IsDiagonalMap a) :
    (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left).IsInvertible :=
  let ⟨_, hM, ⟨e⟩, _⟩ := ha
  hM.of_tensorObj_iso_unit e

/-- Being classified by the line bundle of the diagonal is invariant under isomorphism. -/
theorem IsAbelJacobiMap.of_iso (ha : IsDiagonalMap a) (i : a ≅ a') : IsDiagonalMap a' :=
  let ⟨M, hM, e, ⟨j⟩⟩ := ha
  ⟨M, hM, e, ⟨i.symm ≪≫ j⟩⟩

/-- **An Abel–Jacobi map is unique up to isomorphism**, as a morphism that the line bundle of the
diagonal classifies. -/
theorem IsAbelJacobiMap.nonempty_iso (ha : IsDiagonalMap a) (ha' : IsDiagonalMap a') :
    Nonempty (a ≅ a') := by
  have hI := IsAbelJacobiMap.isInvertible ha
  obtain ⟨M, hM, e, ⟨i⟩⟩ := ha
  obtain ⟨M', hM', e', ⟨i'⟩⟩ := ha'
  have h : Scheme.LineClass.mk M hM * Scheme.LineClass.mk _ hI = 1 :=
    Scheme.LineClass.mk_eq_one_iff.2 e
  have h' : Scheme.LineClass.mk M' hM' * Scheme.LineClass.mk _ hI = 1 :=
    Scheme.LineClass.mk_eq_one_iff.2 e'
  obtain ⟨f⟩ := Scheme.LineClass.mk_eq_mk_iff.1 (mul_right_cancel (h.trans h'.symm))
  obtain ⟨j⟩ := nonempty_toPicardPrestack_iso (X := X) (c := ⟨⟨M, hM⟩⟩) (c' := ⟨⟨M', hM'⟩⟩)
    (Core.isoMk (ObjectProperty.isoMk _ f))
  exact ⟨i ≪≫ j ≪≫ i'.symm⟩

end ClassicalLanglands
