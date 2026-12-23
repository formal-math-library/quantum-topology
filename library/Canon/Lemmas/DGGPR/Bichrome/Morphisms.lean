import Canon.Lemmas.DGGPR.Bichrome.BlueCylinder
import Canon.Lemmas.DGGPR.Bichrome.Cofillings

/-!
# Bichrome cobordisms in the category of all cobordisms

Bichrome cobordisms are morphisms of the symmetric monoidal category of all cobordisms with colours
of bichrome graphs. There the disjoint union of two fillings is the composite of one of them with a
cobordism which contains the other.

## Main definitions

* `DGGPR.BichromeCobordism.hom`: the morphism of a bichrome cobordism.
* `DGGPR.BichromeCobordism.beside`: two fillings side by side.

## Main results

* `DGGPR.BichromeCobordism.hom_eq_of_isDisjointUnion`
* `DGGPR.BichromeCobordism.exists_comp_eq_beside_left`, `exists_comp_eq_beside_right`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open SkeinStructure.GraphBasis GraphCob

universe v u

noncomputable section

namespace DGGPR

section Unit

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  {O : DecoratedSurface K}

/-- The inclusion into a disjoint union with an empty surface is natural. -/
theorem comp_ofIso_inl (hO : O = DecoratedSurface.empty) {S T : GraphCob K} (f : S ⟶ T)
    (g : SurfaceIso S.surface (S.surface.sum O)) (hg : ∀ x, g.toDiffeomorph x = Sum.inl x)
    (g' : SurfaceIso T.surface (T.surface.sum O)) (hg' : ∀ x, g'.toDiffeomorph x = Sum.inl x) :
    f ≫ ofIso (S := T) (T := T ⊗ ⟨O⟩) g' = ofIso (S := S) (T := S ⊗ ⟨O⟩) g ≫ f ▷ ⟨O⟩ := by
  subst hO
  obtain rfl : g = (SurfaceIso.sumEmpty S.surface).symm := SurfaceIso.ext_apply hg
  obtain rfl : g' = (SurfaceIso.sumEmpty T.surface).symm := SurfaceIso.ext_apply hg'
  exact rightUnitor_inv_naturality f

/-- The inclusion into a disjoint union with an empty surface is natural. -/
theorem comp_ofIso_inr (hO : O = DecoratedSurface.empty) {S T : GraphCob K} (f : S ⟶ T)
    (g : SurfaceIso S.surface (O.sum S.surface)) (hg : ∀ x, g.toDiffeomorph x = Sum.inr x)
    (g' : SurfaceIso T.surface (O.sum T.surface)) (hg' : ∀ x, g'.toDiffeomorph x = Sum.inr x) :
    f ≫ ofIso (S := T) (T := ⟨O⟩ ⊗ T) g' = ofIso (S := S) (T := ⟨O⟩ ⊗ S) g ≫ _ ◁ f := by
  subst hO
  obtain rfl : g = (SurfaceIso.emptySum S.surface).symm := SurfaceIso.ext_apply hg
  obtain rfl : g' = (SurfaceIso.emptySum T.surface).symm := SurfaceIso.ext_apply hg'
  exact leftUnitor_inv_naturality f

end Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {S T S' T' : DecoratedSurface C}

/-- A decorated surface with blue marked points, as an object of the category of cobordisms. -/
abbrev blueObj (S : DecoratedSurface C) : GraphCob (BichromeColour C) := ⟨S.blue⟩

/-- The morphism of a bichrome cobordism. -/
abbrev BichromeCobordism.hom (M : BichromeCobordism i S T) : blueObj S ⟶ blueObj T :=
  homMk M.toDecorated

variable (S T) in
/-- The blue marked points of a disjoint union. -/
abbrev blueSumIso : blueObj (S.sum T) ≅ blueObj S ⊗ blueObj T :=
  isoMk (S := blueObj (S.sum T)) (T := blueObj S ⊗ blueObj T) (SurfaceIso.blueSum S T)

/-- **Disjoint unions** are tensor products. -/
theorem BichromeCobordism.hom_eq_of_isDisjointUnion {M : BichromeCobordism i S T}
    {M' : BichromeCobordism i S' T'} {X : BichromeCobordism i (S.sum S') (T.sum T')}
    (h : M.toDecorated.IsDisjointUnion M'.toDecorated ((X.toDecorated.relabelIn
        (SurfaceIso.blueSum S S').symm).relabelOut (SurfaceIso.blueSum T T'))) :
    X.hom = (blueSumIso S S').hom ≫ (M.hom ⊗ₘ M'.hom) ≫ (blueSumIso T T').inv := by
  have e : M.hom ⊗ₘ M'.hom = (blueSumIso S S').inv ≫ X.hom ≫ (blueSumIso T T').hom :=
    (homMk_tensor (S := blueObj S) (T := blueObj T) (S' := blueObj S') (T' := blueObj T') h).trans
      (homMk_relabel (R := blueObj S ⊗ blueObj S') (S := blueObj (S.sum S'))
        (T := blueObj (T.sum T')) (U := blueObj T ⊗ blueObj T') X.toDecorated
        (SurfaceIso.blueSum S S').symm (SurfaceIso.blueSum T T'))
  rw [e, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

namespace BichromeCobordism

/-- The morphism of a composite. -/
theorem hom_comp {R : DecoratedSurface C} {M : BichromeCobordism i R S}
    {N : BichromeCobordism i S T} {X : BichromeCobordism i R T}
    (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) : M.hom ≫ N.hom = X.hom :=
  homMk_comp h

variable (i) in
/-- Isomorphisms of surfaces are admissible blue cobordisms. -/
theorem exists_hom_eq_ofIso (g : SurfaceIso S T) :
    ∃ A : DecoratedCobordism S T, A.IsAdmissible ∧ A.IsMappingCylinder g.toDiffeomorph ∧
      (ofBlue i A).hom = ofIso (S := blueObj S) (T := blueObj T) g.blue :=
  have ⟨A, hA, h⟩ := DecoratedCobordism.exists_isMappingCylinder g
  ⟨A, hA, h, (ofIso_eq_homMk (S := blueObj S) (T := blueObj T) g.blue h.blue).symm⟩

variable (S) in
/-- The inclusion of a surface into its disjoint union with the empty surface. -/
abbrev inlEmpty :
    SurfaceIso S.blue (S.blue.sum (DecoratedSurface.empty : DecoratedSurface C).blue) :=
  (SurfaceIso.sumEmpty S).symm.blue.trans (SurfaceIso.blueSum S DecoratedSurface.empty)

variable (S) in
/-- The inclusion of a surface into its disjoint union with the empty surface. -/
abbrev inrEmpty :
    SurfaceIso S.blue ((DecoratedSurface.empty : DecoratedSurface C).blue.sum S.blue) :=
  (SurfaceIso.emptySum S).symm.blue.trans (SurfaceIso.blueSum DecoratedSurface.empty S)

variable (C) in
/-- The empty surface, as an object of the category of cobordisms. -/
abbrev emptyObj : GraphCob (BichromeColour C) :=
  blueObj (DecoratedSurface.empty : DecoratedSurface C)

/-- Two fillings side by side. -/
def beside {X Y : GraphCob (BichromeColour C)} (f : emptyObj C ⟶ X) (g : emptyObj C ⟶ Y) :
    emptyObj C ⟶ X ⊗ Y :=
  ofIso (T := emptyObj C ⊗ emptyObj C) (inlEmpty DecoratedSurface.empty) ≫ (f ⊗ₘ g)

/-- Fillings side by side, followed by cobordisms side by side. -/
theorem beside_comp {X Y X' Y' : GraphCob (BichromeColour C)} (f : emptyObj C ⟶ X)
    (g : emptyObj C ⟶ Y) (f' : X ⟶ X') (g' : Y ⟶ Y') :
    beside f g ≫ (f' ⊗ₘ g') = beside (f ≫ f') (g ≫ g') := by
  rw [beside, beside, Category.assoc, tensorHom_comp_tensorHom]

/-- The second filling is put beside the surface that the first one fills. -/
theorem beside_eq_left (f : emptyObj C ⟶ blueObj S) (g : emptyObj C ⟶ blueObj T) :
    beside f g = f ≫ ofIso (T := blueObj S ⊗ emptyObj C) (inlEmpty S) ≫ (blueObj S ◁ g) := by
  have h := comp_ofIso_inl (S := emptyObj C) (T := blueObj S) DecoratedSurface.blue_empty f
    (inlEmpty DecoratedSurface.empty) (fun _ => rfl) (inlEmpty S) fun _ => rfl
  rw [beside, MonoidalCategory.tensorHom_def, reassoc_of% h]

/-- The first filling is put beside the surface that the second one fills. -/
theorem beside_eq_right (f : emptyObj C ⟶ blueObj S) (g : emptyObj C ⟶ blueObj T) :
    beside f g = g ≫ ofIso (T := emptyObj C ⊗ blueObj T) (inrEmpty T) ≫ (f ▷ blueObj T) := by
  have h := comp_ofIso_inr (S := emptyObj C) (T := blueObj T) DecoratedSurface.blue_empty g
    (inrEmpty DecoratedSurface.empty) (fun _ => rfl) (inrEmpty T) fun _ => rfl
  have e : inlEmpty (DecoratedSurface.empty : DecoratedSurface C) =
      inrEmpty DecoratedSurface.empty := SurfaceIso.ext_apply fun x =>
    isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) x
  rw [beside, MonoidalCategory.tensorHom_def', reassoc_of% h, e]

/-- **A filling beside a surface** is an admissible bichrome cobordism. -/
theorem exists_comp_eq_beside_left {N : BichromeCobordism i DecoratedSurface.empty T}
    (hN : N.IsAdmissible) : ∃ W : BichromeCobordism i S (S.sum T), W.IsAdmissible ∧
      ∀ f, f ≫ W.hom = beside f N.hom ≫ (blueSumIso S T).inv := by
  obtain ⟨A, hA, -, hA'⟩ := exists_hom_eq_ofIso i (.refl S)
  obtain ⟨B, hB, -, hB'⟩ := exists_hom_eq_ofIso i (SurfaceIso.sumEmpty S).symm
  obtain ⟨U, hU, h⟩ := (ofBlue i A).exists_isDisjointUnion N
  obtain ⟨W, hW⟩ := (ofBlue i B).exists_isGluing U
  refine ⟨W, (isAdmissible_ofBlue_iff.2 hB).of_isGluing (hU (isAdmissible_ofBlue_iff.2 hA) hN) hW,
    fun f => ?_⟩
  have e : (ofBlue i A).hom = 𝟙 _ := hA'.trans (ofIso_refl _)
  rw [beside_eq_left, ← hom_comp hW, hom_eq_of_isDisjointUnion h, e, hB', id_tensorHom, blueSumIso,
    isoMk_hom, ← ofIso_comp]
  simp only [Category.assoc]

/-- **A surface beside a filling** is an admissible bichrome cobordism. -/
theorem exists_comp_eq_beside_right {N : BichromeCobordism i DecoratedSurface.empty S}
    (hN : N.IsAdmissible) : ∃ W : BichromeCobordism i T (S.sum T), W.IsAdmissible ∧
      ∀ g, g ≫ W.hom = beside N.hom g ≫ (blueSumIso S T).inv := by
  obtain ⟨A, hA, -, hA'⟩ := exists_hom_eq_ofIso i (.refl T)
  obtain ⟨B, hB, -, hB'⟩ := exists_hom_eq_ofIso i (SurfaceIso.emptySum T).symm
  obtain ⟨U, hU, h⟩ := N.exists_isDisjointUnion (ofBlue i A)
  obtain ⟨W, hW⟩ := (ofBlue i B).exists_isGluing U
  refine ⟨W, (isAdmissible_ofBlue_iff.2 hB).of_isGluing (hU hN (isAdmissible_ofBlue_iff.2 hA)) hW,
    fun g => ?_⟩
  have e : (ofBlue i A).hom = 𝟙 _ := hA'.trans (ofIso_refl _)
  rw [beside_eq_right, ← hom_comp hW, hom_eq_of_isDisjointUnion h, e, hB', tensorHom_id, blueSumIso,
    isoMk_hom, ← ofIso_comp]
  simp only [Category.assoc]

end BichromeCobordism

end DGGPR

end
