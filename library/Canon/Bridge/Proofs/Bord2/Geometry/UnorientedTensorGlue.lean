/-
The comparison of disjoint unions of unoriented slabs respects composites.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.TensorNatural
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedRelabel
import Canon.Lemmas.Bordism.Unoriented.TensorCompanions

/-!
# Disjoint unions of slabs and composites, without orientations

For signs of any kind the identification of the slab of a disjoint union with the disjoint union
of the slabs carries the comparison of composites in the Moore model to that of gluings of
unoriented collared bordisms, whatever the lengths of the bordisms.

## Main results

* `Bridge.Bord2.sum_vcomp_unorientedGlueSquare_of_length_eq`: first bordisms of equal lengths.
* `Bridge.Bord2.tensorMapComp_comp_unorientedCell`: the equation of cells for all composites.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace Bridge.Bord2

open Canon Unoriented Unoriented.BordismB Unoriented.BordismB.TwoBordism Unoriented.CobBicat
  BordismPoints

variable {ε : Type} [InvolutiveNeg ε] {X Y Z X' Y' Z' : BordismPoints ε}


/-- The class of an identification of Moore bordisms is the mapping cylinder of an isomorphism
which keeps the points. -/
theorem exists_squareClass_eqToHom_slabVal {M N : X ⟶ Y} (h : M = N) :
    ∃ p : CollarDiffeo (slab M) (slab N),
      (∀ k, slabVal (p k) = slabVal k) ∧ squareClass (eqToHom h) = Class.ofDiffeo p := by
  subst h
  exact ⟨CollarDiffeo.refl _, fun _ => rfl,
    (squareClass_id M).trans (Class.ofDiffeo_refl _).symm⟩

/-- Along every standard seam the slab of a composite is isomorphic to the gluing by a map of the
class of the chosen comparison. -/
theorem IsStandardSeam.exists_unorientedGlueDiffeo {M : MooreBordism X Y} {N : MooreBordism Y Z}
    {a b : ℝ → ℝ} (h : IsStandardSeam M N a b) :
    ∃ p : CollarDiffeo (slab (M.comp N)) (glue (slab M) (slab N)),
      (∀ z, p (h.left.map z) = glueL (slab M) (slab N) z) ∧
      (∀ z, p (h.right.map z) = glueR (slab M) (slab N) z) ∧
        Class.ofDiffeo p = Class.ofDiffeo (unorientedCompDiffeo M N) := by
  obtain ⟨a', b', h', h₁, h₂⟩ := exists_standardSeam_unorientedCompDiffeo M N
  obtain ⟨ψ, hψ₁, hψ₂, hψ⟩ := h.exists_change h'
  refine ⟨ψ.trans (unorientedCompDiffeo M N), fun z => (congrArg _ (hψ₁ z)).trans (h₁ z),
    fun z => (congrArg _ (hψ₂ z)).trans (h₂ z), ?_⟩
  rw [← Class.vcomp_ofDiffeo, hψ, Class.id_vcomp]

/-- The values of the square of a disjoint union of slabs. -/
theorem unorientedUnionSquareDiffeo_apply (M : MooreBordism X Y) (M' : MooreBordism X' Y')
    (x : Slab M ⊕ Slab M') : unorientedUnionSquareDiffeo M M' x = slabUnion M M' x :=
  squareDiffeo_apply (isCellMap_unorientedSlabUnion M M') x

/-- Where the first bordisms have equal lengths, the disjoint union of two comparisons of
composites, followed by the comparison of gluings, corresponds over the identifications of slabs of
disjoint unions to the comparison of the composite of the disjoint unions. -/
theorem sum_vcomp_unorientedGlueSquare_of_length_eq (M : X ⟶ Y) (N : Y ⟶ Z) (M' : X' ⟶ Y')
    (N' : Y' ⟶ Z') (h : MooreBordism.length M = MooreBordism.length M') :
    Class.vcomp
        ((Class.vcomp
          (Class.sum (Class.ofDiffeo (unorientedCompDiffeo M N))
            (Class.ofDiffeo (unorientedCompDiffeo M' N')))
          (Class.ofDiffeo (sumGlueDiffeo (slab M) (slab M') (slab N)
            (slab N')).symm)).relabelOut (unorientedTightUnion Z Z'))
        (Class.ofDiffeo (glueSquare (unorientedUnionSquareDiffeo M M')
            (unorientedUnionSquareDiffeo N N'))) =
      Class.vcomp (Class.ofDiffeo (unorientedUnionSquareDiffeo (M.comp N) (M'.comp N')))
        ((Class.vcomp (squareClass (BordismPoints.compDisjUnionIso M M' N N').hom)
          (Class.ofDiffeo (unorientedCompDiffeo (M.disjUnion M') (N.disjUnion N')))).relabelIn
            (unorientedTightUnion X X')) := by
  obtain ⟨a, b, hA, hB, hC⟩ := exists_standardSeam_disjUnion (N := N) (N' := N') h
  obtain ⟨p, hp₁, hp₂, hp⟩ := hA.exists_unorientedGlueDiffeo
  obtain ⟨p', hp₁', hp₂', hp'⟩ := hB.exists_unorientedGlueDiffeo
  obtain ⟨p'', hp₁'', hp₂'', hp''⟩ := hC.exists_unorientedGlueDiffeo
  have hiso : (BordismPoints.compDisjUnionIso M M' N N').hom =
      eqToHom (BordismPoints.disjUnion_comp_eq M M' N N' h).symm :=
    BordismPoints.lengthenedIso_hom_of_length_eq _ _ _ _ _ h
  obtain ⟨q, hqval, hq⟩ :=
    exists_squareClass_eqToHom_slabVal (BordismPoints.disjUnion_comp_eq M M' N N' h).symm
  rw [hiso, hq, ← hp, ← hp', ← hp'', Class.sum_ofDiffeo, Class.vcomp_ofDiffeo,
    Class.vcomp_ofDiffeo, Class.relabelOut_ofDiffeo, Class.relabelIn_ofDiffeo,
    Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
  show glueSquare (unorientedUnionSquareDiffeo M M') (unorientedUnionSquareDiffeo N N')
      ((sumGlueDiffeo (slab M) (slab M') (slab N) (slab N')).symm
        (p.sum p' x)) = p'' (q (unorientedUnionSquareDiffeo (M.comp N) (M'.comp N') x))
  rw [show unorientedUnionSquareDiffeo (M.comp N) (M'.comp N') x =
    slabUnion (M.comp N) (M'.comp N') x from unorientedUnionSquareDiffeo_apply _ _ x]
  -- the four pieces
  have hpieces : (∀ z, q (slabUnion (M.comp N) (M'.comp N') (Sum.map hA.left.map hB.left.map z)) =
        hC.left.map (slabUnion M M' z)) ∧
      ∀ z, q (slabUnion (M.comp N) (M'.comp N') (Sum.map hA.right.map hB.right.map z)) =
        hC.right.map (slabUnion N N' z) :=
    ⟨fun z => isSmoothDomain_slabVal.injective
        ((hqval _).trans (slabVal_slabUnion_map_left hA hB hC z)),
      fun z => isSmoothDomain_slabVal.injective
        ((hqval _).trans (slabVal_slabUnion_map_right hA hB hC z))⟩
  have hsym₁ : ∀ z, (sumGlueDiffeo (slab M) (slab M') (slab N)
      (slab N')).symm (p.sum p' (Sum.map hA.left.map hB.left.map z)) =
      glueL ((slab M).sum (slab M')) ((slab N).sum (slab N')) z := by
    intro z
    refine (congrArg _ ?_).trans (CollarDiffeo.symm_apply_apply _ _)
    refine Eq.trans ?_ (sumGlueDiffeo_glueL (slab M) (slab M') (slab N)
      (slab N') z).symm
    rcases z with z | z
    exacts [congrArg Sum.inl (hp₁ z), congrArg Sum.inr (hp₁' z)]
  have hsym₂ : ∀ z, (sumGlueDiffeo (slab M) (slab M') (slab N)
      (slab N')).symm (p.sum p' (Sum.map hA.right.map hB.right.map z)) =
      glueR ((slab M).sum (slab M')) ((slab N).sum (slab N')) z := by
    intro z
    refine (congrArg _ ?_).trans (CollarDiffeo.symm_apply_apply _ _)
    refine Eq.trans ?_ (sumGlueDiffeo_glueR (slab M) (slab M') (slab N)
      (slab N') z).symm
    rcases z with z | z
    exacts [congrArg Sum.inl (hp₂ z), congrArg Sum.inr (hp₂' z)]
  have hx : (∃ z, Sum.map hA.left.map hB.left.map z = x) ∨
      ∃ z, Sum.map hA.right.map hB.right.map z = x := by
    rcases x with x | x
    · rcases hA.isGluing.exists_eq x with
        ⟨z, rfl⟩ | ⟨z, rfl⟩
      exacts [Or.inl ⟨Sum.inl z, rfl⟩, Or.inr ⟨Sum.inl z, rfl⟩]
    · rcases hB.isGluing.exists_eq x with
        ⟨z, rfl⟩ | ⟨z, rfl⟩
      exacts [Or.inl ⟨Sum.inr z, rfl⟩, Or.inr ⟨Sum.inr z, rfl⟩]
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · refine ((congrArg _ (hsym₁ z)).trans (glueSquare_glueL _ _ _)).trans ?_
    refine Eq.trans ?_ ((congrArg _ (hpieces.1 z)).trans (hp₁'' (slabUnion M M' z))).symm
    exact congrArg _ (unorientedUnionSquareDiffeo_apply _ _ z)
  · refine ((congrArg _ (hsym₂ z)).trans (glueSquare_glueR _ _ _)).trans ?_
    refine Eq.trans ?_ ((congrArg _ (hpieces.2 z)).trans (hp₂'' (slabUnion N N' z))).symm
    exact congrArg _ (unorientedUnionSquareDiffeo_apply _ _ z)

/-- The comparison of composites under the identification of slabs of disjoint unions, as an
equation of cells in the bordism bicategory. -/
theorem tensorMapComp_comp_unorientedCell_of_length_eq (M : X ⟶ Y) (N : Y ⟶ Z) (M' : X' ⟶ Y')
    (N' : Y' ⟶ Z') (h : MooreBordism.length M = MooreBordism.length M') :
    Bicategory.whiskerRight
        ((Class.sum (unorientedSlabCompIso M N).hom (unorientedSlabCompIso M' N').hom :
            unorientedSlabSumHom (M.comp N) (M'.comp N') ⟶
              CobBicat.homSum (unorientedSlabHom M ≫ unorientedSlabHom N)
                (unorientedSlabHom M' ≫ unorientedSlabHom N')) ≫
          (tensorMapComp (unorientedSlabHom M) (unorientedSlabHom N) (unorientedSlabHom M')
              (unorientedSlabHom N')).hom)
        (companion (unorientedTightUnion Z Z')) ≫
        (cell (unorientedTightUnion X X') (unorientedTightUnion Z Z')
          (glueSquare (unorientedUnionSquareDiffeo M M') (unorientedUnionSquareDiffeo N N'))).hom =
      (cell (unorientedTightUnion X X') (unorientedTightUnion Z Z')
          (unorientedUnionSquareDiffeo (M.comp N) (M'.comp N'))).hom ≫
        Bicategory.whiskerLeft (companion (unorientedTightUnion X X'))
          ((squareClass (BordismPoints.compDisjUnionIso M M' N N').hom :
              unorientedSlabHom ((M.comp N).disjUnion (M'.comp N')) ⟶
                unorientedSlabHom ((M.disjUnion M').comp (N.disjUnion N'))) ≫
            (unorientedSlabCompIso (M.disjUnion M') (N.disjUnion N')).hom) :=
  cell_natural _ _ _ _ _ _ (sum_vcomp_unorientedGlueSquare_of_length_eq M N M' N' h)

/-- The comparison of composites is natural in the first factor. -/
theorem squareClass_whiskerRight_comp_unorientedSlabCompIso {M M₁ : X ⟶ Y} (x : M ⟶ M₁)
    (N : Y ⟶ Z) :
    (squareClass (x ▷ N) : unorientedSlabHom (M.comp N) ⟶ unorientedSlabHom (M₁.comp N)) ≫
        (unorientedSlabCompIso M₁ N).hom =
      (unorientedSlabCompIso M N).hom ≫
        Bicategory.whiskerRight (squareClass x : unorientedSlabHom M ⟶ unorientedSlabHom M₁)
            (unorientedSlabHom N) := by
  refine (congrArg (fun t : unorientedSlabHom (M.comp N) ⟶ unorientedSlabHom (M₁.comp N) =>
    t ≫ (unorientedSlabCompIso M₁ N).hom) (squareClass_whiskerRight x N)).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans
    (congrArg _ ((congrArg _ (unorientedSlabCompIso M₁ N).inv_hom_id).trans (Category.comp_id _)))

/-- The disjoint union of two comparisons of composites is natural in the first factors. -/
theorem sum_unorientedSlabCompIso_natural {M M₁ : X ⟶ Y} {M' M₁' : X' ⟶ Y'} (x : M ⟶ M₁)
    (y : M' ⟶ M₁') (N : Y ⟶ Z) (N' : Y' ⟶ Z') :
    (Class.sum (squareClass (x ▷ N)) (squareClass (y ▷ N')) :
        unorientedSlabSumHom (M.comp N) (M'.comp N') ⟶
          unorientedSlabSumHom (M₁.comp N) (M₁'.comp N')) ≫
        ((Class.sum (unorientedSlabCompIso M₁ N).hom (unorientedSlabCompIso M₁' N').hom :
            unorientedSlabSumHom (M₁.comp N) (M₁'.comp N') ⟶
              CobBicat.homSum (unorientedSlabHom M₁ ≫ unorientedSlabHom N)
                (unorientedSlabHom M₁' ≫ unorientedSlabHom N')) ≫
          (tensorMapComp (unorientedSlabHom M₁) (unorientedSlabHom N) (unorientedSlabHom M₁')
              (unorientedSlabHom N')).hom) =
      ((Class.sum (unorientedSlabCompIso M N).hom (unorientedSlabCompIso M' N').hom :
            unorientedSlabSumHom (M.comp N) (M'.comp N') ⟶
              CobBicat.homSum (unorientedSlabHom M ≫ unorientedSlabHom N)
                (unorientedSlabHom M' ≫ unorientedSlabHom N')) ≫
          (tensorMapComp (unorientedSlabHom M) (unorientedSlabHom N) (unorientedSlabHom M')
              (unorientedSlabHom N')).hom) ≫
        Bicategory.whiskerRight
          (Class.sum (squareClass x) (squareClass y) :
            unorientedSlabSumHom M M' ⟶ unorientedSlabSumHom M₁ M₁')
          (unorientedSlabSumHom N N') := by
  have ht := (tensor 0).map₂_whisker_right
    (a := (unorientedPoints X, unorientedPoints X'))
    (b := (unorientedPoints Y, unorientedPoints Y'))
    (c := (unorientedPoints Z, unorientedPoints Z'))
    (f := (unorientedSlabHom M, unorientedSlabHom M'))
    (g := (unorientedSlabHom M₁, unorientedSlabHom M₁'))
    ((squareClass x, squareClass y) :
      ((unorientedSlabHom M, unorientedSlabHom M') : _ × _) ⟶
        (unorientedSlabHom M₁, unorientedSlabHom M₁'))
    (unorientedSlabHom N, unorientedSlabHom N')
  have hs := ((Class.sum_vcomp _ _ _ _).symm.trans (congrArg₂ Class.sum
      (squareClass_whiskerRight_comp_unorientedSlabCompIso x N)
      (squareClass_whiskerRight_comp_unorientedSlabCompIso y N'))).trans (Class.sum_vcomp _ _ _ _)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (fun t :
    unorientedSlabSumHom (M.comp N) (M'.comp N') ⟶
      CobBicat.homSum (unorientedSlabHom M₁ ≫ unorientedSlabHom N)
        (unorientedSlabHom M₁' ≫ unorientedSlabHom N') => t ≫ _) hs)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg _ ?_)).trans (Category.assoc _ _ _).symm
  exact (congrArg (fun t => t ≫ _) ht).trans (((Category.assoc _ _ _).trans
    (congrArg _ (Category.assoc _ _ _))).trans (congrArg _ ((congrArg _
      (tensorMapComp (unorientedSlabHom M₁) (unorientedSlabHom N) (unorientedSlabHom M₁')
          (unorientedSlabHom N')).inv_hom_id).trans
        (Category.comp_id _))))

/-- The comparison of composites under the identification of slabs of disjoint unions, as an
equation of cells in the bordism bicategory. -/
theorem tensorMapComp_comp_unorientedCell (M : X ⟶ Y) (N : Y ⟶ Z) (M' : X' ⟶ Y') (N' : Y' ⟶ Z') :
    Bicategory.whiskerRight
        ((Class.sum (unorientedSlabCompIso M N).hom (unorientedSlabCompIso M' N').hom :
            unorientedSlabSumHom (M.comp N) (M'.comp N') ⟶
              CobBicat.homSum (unorientedSlabHom M ≫ unorientedSlabHom N)
                (unorientedSlabHom M' ≫ unorientedSlabHom N')) ≫
          (tensorMapComp (unorientedSlabHom M) (unorientedSlabHom N) (unorientedSlabHom M')
              (unorientedSlabHom N')).hom)
        (companion (unorientedTightUnion Z Z')) ≫
        (cell (unorientedTightUnion X X') (unorientedTightUnion Z Z')
          (glueSquare (unorientedUnionSquareDiffeo M M') (unorientedUnionSquareDiffeo N N'))).hom =
      (cell (unorientedTightUnion X X') (unorientedTightUnion Z Z')
          (unorientedUnionSquareDiffeo (M.comp N) (M'.comp N'))).hom ≫
        Bicategory.whiskerLeft (companion (unorientedTightUnion X X'))
          ((squareClass (BordismPoints.compDisjUnionIso M M' N N').hom :
              unorientedSlabHom ((M.comp N).disjUnion (M'.comp N')) ⟶
                unorientedSlabHom ((M.disjUnion M').comp (N.disjUnion N'))) ≫
            (unorientedSlabCompIso (M.disjUnion M') (N.disjUnion N')).hom) := by
  let x := (padFstIso M M').hom
  let y := (padSndIso M M').hom
  let w : unorientedSlabHom (M.disjUnion M') ⟶
      unorientedSlabHom (MooreBordism.disjUnion (padFst M M') (padSnd M M')) :=
    squareClass (TwoCell.disjUnion x y)
  have hxy : IsIso (sumHom₂ x y) := inferInstance
  have hw : IsIso w := ⟨(squareClass (CategoryTheory.inv (sumHom₂ x y))),
    ((squareClass_comp _ _).symm.trans
      ((congrArg _ (IsIso.hom_inv_id (sumHom₂ x y))).trans (squareClass_id _))),
    ((squareClass_comp _ _).symm.trans
      ((congrArg _ (IsIso.inv_hom_id (sumHom₂ x y))).trans (squareClass_id _)))⟩
  have : IsIso (Bicategory.whiskerRight w (unorientedSlabHom (N.disjUnion N'))) :=
    (whiskerRightIso (asIso w) _).isIso_hom
  refine paste_eq_of_natural (w' := Bicategory.whiskerRight w (unorientedSlabHom (N.disjUnion N')))
    (sum_unorientedSlabCompIso_natural x y N N') ?_
    (cell_unorientedUnionSquare_natural (x ▷ N) (y ▷ N')) ?_
    (tensorMapComp_comp_unorientedCell_of_length_eq (padFst M M') N (padSnd M M') N'
      (BordismPoints.length_pad M M'))
  · exact (congrArg (fun t => _ ≫ t) (cell_glue _ _)).trans
      ((paste_natural_left _ _ _ (cell_unorientedUnionSquare_natural x y)).trans
        (congrArg (fun t => t ≫ _) (cell_glue _ _).symm))
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ _)
      (((squareClass_comp _ _).symm.trans (congrArg _
        (BordismPoints.compDisjUnionIso_naturality_left x y N N'))).trans
          (squareClass_comp _ _)))).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg _
      (squareClass_whiskerRight_comp_unorientedSlabCompIso _ _))).trans (Category.assoc _ _ _).symm

end Bridge.Bord2
