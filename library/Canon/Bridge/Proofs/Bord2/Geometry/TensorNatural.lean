/-
The comparison of disjoint unions of slabs respects all composites.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.GraphClass
import Canon.Bridge.Proofs.Bord2.Geometry.TensorGlue

/-!
# Disjoint unions of slabs and composites of all lengths

The compatibility of the comparison of disjoint unions of slabs with composition is natural in
the first factors.  Lengthening these to a common length extends it from composites with first
factors of equal lengths to all composites.

## Main results

* `Bridge.Bord2.tensorMapComp_comp_cell`: the compatibility, as an equation of cells.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace Bridge.Bord2

/-- Two squares side by side are natural in the top and bottom of the first. -/
theorem paste_natural_left {B : Type*} [Bicategory B] {a b c a' b' c' : B} {j : a ⟶ a'}
    {k : b ⟶ b'} {l : c ⟶ c'} {f f₁ : a ⟶ b} {g : b ⟶ c} {f' f₁' : a' ⟶ b'} {g' : b' ⟶ c'}
    (P : f ≫ k ⟶ j ≫ f') (P₁ : f₁ ≫ k ⟶ j ≫ f₁') (Q : g ≫ l ⟶ k ≫ g') {η : f ⟶ f₁}
    {θ : f' ⟶ f₁'} (h : η ▷ k ≫ P₁ = P ≫ j ◁ θ) :
    (η ▷ g) ▷ l ≫ ((α_ f₁ g l).hom ≫ f₁ ◁ Q ≫ (α_ f₁ k g').inv ≫ P₁ ▷ g' ≫
        (α_ j f₁' g').hom) =
      ((α_ f g l).hom ≫ f ◁ Q ≫ (α_ f k g').inv ≫ P ▷ g' ≫ (α_ j f' g').hom) ≫
        j ◁ (θ ▷ g') := by
  simp only [Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
    associator_naturality_middle]

/-- An equation of a square passes back along a natural change of its edges, the change below
being invertible. -/
theorem paste_eq_of_natural {B : Type*} [Bicategory B] {a b a' b' : B} {j : a ⟶ a'}
    {k : b ⟶ b'} {u u₁ v v₁ : a ⟶ b} {u' u₁' v' v₁' : a' ⟶ b'} {s : u ⟶ u₁} {s' : u' ⟶ u₁'}
    {w : v ⟶ v₁} {w' : v' ⟶ v₁'} [IsIso w'] {T : u ⟶ v} {T₁ : u₁ ⟶ v₁} {D : u' ⟶ v'}
    {D₁ : u₁' ⟶ v₁'} {U : u ≫ k ⟶ j ≫ u'} {U₁ : u₁ ≫ k ⟶ j ≫ u₁'} {G : v ≫ k ⟶ j ≫ v'}
    {G₁ : v₁ ≫ k ⟶ j ≫ v₁'} (hT : s ≫ T₁ = T ≫ w) (hG : w ▷ k ≫ G₁ = G ≫ j ◁ w')
    (hU : s ▷ k ≫ U₁ = U ≫ j ◁ s') (hD : s' ≫ D₁ = D ≫ w')
    (h : T₁ ▷ k ≫ G₁ = U₁ ≫ j ◁ D₁) : T ▷ k ≫ G = U ≫ j ◁ D := by
  rw [← cancel_mono (j ◁ w'), Category.assoc, Category.assoc, ← hG, ← comp_whiskerRight_assoc,
    ← hT, comp_whiskerRight_assoc, h, reassoc_of% hU, ← whiskerLeft_comp, hD, whiskerLeft_comp]

open Canon BordismB BordismB.TwoBordism Oriented Oriented.CobBicat BordismPoints

variable {X Y Z X' Y' Z' : BordismPoints ℤˣ}

/-- The comparison of composites is natural in the first factor. -/
theorem orientedSquareClass_whiskerRight_comp_slabCompIso {M M₁ : X ⟶ Y} (x : M ⟶ M₁)
    (N : Y ⟶ Z) :
    (orientedSquareClass (x ▷ N) : slabHom (M.comp N) ⟶ slabHom (M₁.comp N)) ≫
        (slabCompIso M₁ N).hom =
      (slabCompIso M N).hom ≫
        Bicategory.whiskerRight (orientedSquareClass x : slabHom M ⟶ slabHom M₁) (slabHom N) := by
  refine (congrArg (fun t : slabHom (M.comp N) ⟶ slabHom (M₁.comp N) =>
    t ≫ (slabCompIso M₁ N).hom) (orientedSquareClass_whiskerRight x N)).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans
    (congrArg _ ((congrArg _ (slabCompIso M₁ N).inv_hom_id).trans (Category.comp_id _)))

/-- The disjoint union of two comparisons of composites is natural in the first factors. -/
theorem sum_slabCompIso_natural {M M₁ : X ⟶ Y} {M' M₁' : X' ⟶ Y'} (x : M ⟶ M₁) (y : M' ⟶ M₁')
    (N : Y ⟶ Z) (N' : Y' ⟶ Z') :
    (Class.sum (orientedSquareClass (x ▷ N)) (orientedSquareClass (y ▷ N')) :
        slabSumHom (M.comp N) (M'.comp N') ⟶ slabSumHom (M₁.comp N) (M₁'.comp N')) ≫
        ((Class.sum (slabCompIso M₁ N).hom (slabCompIso M₁' N').hom :
            slabSumHom (M₁.comp N) (M₁'.comp N') ⟶
              CobBicat.homSum (slabHom M₁ ≫ slabHom N) (slabHom M₁' ≫ slabHom N')) ≫
          (tensorMapComp (slabHom M₁) (slabHom N) (slabHom M₁') (slabHom N')).hom) =
      ((Class.sum (slabCompIso M N).hom (slabCompIso M' N').hom :
            slabSumHom (M.comp N) (M'.comp N') ⟶
              CobBicat.homSum (slabHom M ≫ slabHom N) (slabHom M' ≫ slabHom N')) ≫
          (tensorMapComp (slabHom M) (slabHom N) (slabHom M') (slabHom N')).hom) ≫
        Bicategory.whiskerRight
          (Class.sum (orientedSquareClass x) (orientedSquareClass y) :
            slabSumHom M M' ⟶ slabSumHom M₁ M₁') (slabSumHom N N') := by
  have ht := (tensor 0).map₂_whisker_right
    (a := (CobBicat.of (orientedPoints X), CobBicat.of (orientedPoints X')))
    (b := (CobBicat.of (orientedPoints Y), CobBicat.of (orientedPoints Y')))
    (c := (CobBicat.of (orientedPoints Z), CobBicat.of (orientedPoints Z')))
    (f := (slabHom M, slabHom M')) (g := (slabHom M₁, slabHom M₁'))
    ((orientedSquareClass x, orientedSquareClass y) :
      ((slabHom M, slabHom M') : _ × _) ⟶ (slabHom M₁, slabHom M₁'))
    (slabHom N, slabHom N')
  have hs := ((Class.sum_vcomp _ _ _ _).symm.trans (congrArg₂ Class.sum
      (orientedSquareClass_whiskerRight_comp_slabCompIso x N)
      (orientedSquareClass_whiskerRight_comp_slabCompIso y N'))).trans (Class.sum_vcomp _ _ _ _)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (fun t : slabSumHom (M.comp N) (M'.comp N') ⟶
    CobBicat.homSum (slabHom M₁ ≫ slabHom N) (slabHom M₁' ≫ slabHom N') => t ≫ _) hs)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg _ ?_)).trans (Category.assoc _ _ _).symm
  exact (congrArg (fun t => t ≫ _) ht).trans (((Category.assoc _ _ _).trans
    (congrArg _ (Category.assoc _ _ _))).trans (congrArg _ ((congrArg _
      (tensorMapComp (slabHom M₁) (slabHom N) (slabHom M₁') (slabHom N')).inv_hom_id).trans
        (Category.comp_id _))))

/-- The comparison of composites under the identification of slabs of disjoint unions, as an
equation of cells in the bordism bicategory. -/
theorem tensorMapComp_comp_cell (M : X ⟶ Y) (N : Y ⟶ Z) (M' : X' ⟶ Y') (N' : Y' ⟶ Z') :
    Bicategory.whiskerRight
        ((Class.sum (slabCompIso M N).hom (slabCompIso M' N').hom :
            slabSumHom (M.comp N) (M'.comp N') ⟶
              CobBicat.homSum (slabHom M ≫ slabHom N) (slabHom M' ≫ slabHom N')) ≫
          (tensorMapComp (slabHom M) (slabHom N) (slabHom M') (slabHom N')).hom)
        (companion (tightUnion Z Z')) ≫
        (cell (tightUnion X X') (tightUnion Z Z')
          (glueSquare (unionSquareDiffeo M M') (unionSquareDiffeo N N'))).hom =
      (cell (tightUnion X X') (tightUnion Z Z')
          (unionSquareDiffeo (M.comp N) (M'.comp N'))).hom ≫
        Bicategory.whiskerLeft (companion (tightUnion X X'))
          ((orientedSquareClass (BordismPoints.compDisjUnionIso M M' N N').hom :
              slabHom ((M.comp N).disjUnion (M'.comp N')) ⟶
                slabHom ((M.disjUnion M').comp (N.disjUnion N'))) ≫
            (slabCompIso (M.disjUnion M') (N.disjUnion N')).hom) := by
  let x := (padFstIso M M').hom
  let y := (padSndIso M M').hom
  let w : slabHom (M.disjUnion M') ⟶
      slabHom (MooreBordism.disjUnion (padFst M M') (padSnd M M')) :=
    orientedSquareClass (TwoCell.disjUnion x y)
  have hxy : IsIso (sumHom₂ x y) := inferInstance
  have hw : IsIso w := ⟨(orientedSquareClass (CategoryTheory.inv (sumHom₂ x y))),
    ((orientedSquareClass_comp _ _).symm.trans
      ((congrArg _ (IsIso.hom_inv_id (sumHom₂ x y))).trans (orientedSquareClass_id _))),
    ((orientedSquareClass_comp _ _).symm.trans
      ((congrArg _ (IsIso.inv_hom_id (sumHom₂ x y))).trans (orientedSquareClass_id _)))⟩
  have : IsIso (Bicategory.whiskerRight w (slabHom (N.disjUnion N'))) :=
    (whiskerRightIso (asIso w) _).isIso_hom
  refine paste_eq_of_natural (w' := Bicategory.whiskerRight w (slabHom (N.disjUnion N')))
    (sum_slabCompIso_natural x y N N') ?_
    (cell_unionSquare_natural (x ▷ N) (y ▷ N')) ?_
    (tensorMapComp_comp_cell_of_length_eq (padFst M M') N (padSnd M M') N'
      (BordismPoints.length_pad M M'))
  · exact (congrArg (fun t => _ ≫ t) (cell_glue _ _)).trans
      ((paste_natural_left _ _ _ (cell_unionSquare_natural x y)).trans
        (congrArg (fun t => t ≫ _) (cell_glue _ _).symm))
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ _)
      (((orientedSquareClass_comp _ _).symm.trans (congrArg _
        (BordismPoints.compDisjUnionIso_naturality_left x y N N'))).trans
          (orientedSquareClass_comp _ _)))).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg _
      (orientedSquareClass_whiskerRight_comp_slabCompIso _ _))).trans (Category.assoc _ _ _).symm

end Bridge.Bord2
