/-
The comparison of disjoint unions of slabs respects composites.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Functor
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelGlue
import Canon.Bridge.Proofs.Bord2.Geometry.TensorSeams
import Canon.Bridge.Proofs.Bord2.Geometry.TensorSquare
import Canon.Lemmas.Bordism.Oriented.TensorCompanions
import Canon.Other.Proofs.TQFT.Extended.TensorFunctor

/-!
# Disjoint unions of slabs and composites

The identification of the slab of a disjoint union with the disjoint union of the slabs is
compatible with composition: it carries the comparison of composites in the Moore model of signed
points to that of gluings of collared bordisms.  This is the compatibility with composites of the
pseudonatural transformation between the two tensor products.

## Main results

* `Bridge.Bord2.sum_vcomp_glueSquare_of_length_eq`: first bordisms of equal lengths.
* `Bridge.Bord2.tensorMapComp_comp_cell_of_length_eq`: the same equation of cells.
-/

open scoped Manifold ContDiff CategoryTheory.Prod
open CategoryTheory Bicategory

noncomputable section

namespace Bridge.Bord2

open Canon BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

variable {X Y Z X' Y' Z' : BordismPoints ℤˣ}

/-- The class of an identification of Moore bordisms is the mapping cylinder of an isomorphism
which keeps the points. -/
theorem exists_ofDiffeo_eqToHom_slabVal {M N : X ⟶ Y} (h : M = N) :
    ∃ p : CollarDiffeo (orientedSlab M) (orientedSlab N),
      (∀ k, slabVal (p k) = slabVal k) ∧ orientedSquareClass (eqToHom h) = Class.ofDiffeo p := by
  subst h
  exact ⟨CollarDiffeo.refl _, fun _ => rfl,
    (orientedSquareClass_id M).trans (Class.ofDiffeo_refl _).symm⟩

/-- Along every standard seam the slab of a composite is isomorphic to the gluing by a map of the
class of the chosen comparison. -/
theorem IsStandardSeam.exists_glueDiffeo {M : MooreBordism X Y} {N : MooreBordism Y Z}
    {a b : ℝ → ℝ} (h : IsStandardSeam M N a b) :
    ∃ p : CollarDiffeo (orientedSlab (M.comp N)) (glue (orientedSlab M) (orientedSlab N)),
      (∀ z, p (h.left.map z) = glueL (orientedSlab M) (orientedSlab N) z) ∧
      (∀ z, p (h.right.map z) = glueR (orientedSlab M) (orientedSlab N) z) ∧
        Class.ofDiffeo p = Class.ofDiffeo (slabCompDiffeo M N) := by
  obtain ⟨a', b', h', h₁, h₂⟩ := exists_standardSeam_slabCompDiffeo M N
  obtain ⟨ψ, hψ₁, hψ₂, hψ⟩ := h.exists_orientedChange h'
  refine ⟨ψ.trans (slabCompDiffeo M N), fun z => (congrArg _ (hψ₁ z)).trans (h₁ z),
    fun z => (congrArg _ (hψ₂ z)).trans (h₂ z), ?_⟩
  rw [← Class.vcomp_ofDiffeo, hψ, Class.id_vcomp]

/-- The values of the square of a disjoint union of slabs. -/
theorem unionSquareDiffeo_apply (M : MooreBordism X Y) (M' : MooreBordism X' Y')
    (x : Slab M ⊕ Slab M') : unionSquareDiffeo M M' x = slabUnion M M' x :=
  squareDiffeo_apply (isCellMap_slabUnion M M') x

/-- Where the first bordisms have equal lengths, the disjoint union of two comparisons of
composites, followed by the comparison of gluings, corresponds over the identifications of slabs of
disjoint unions to the comparison of the composite of the disjoint unions. -/
theorem sum_vcomp_glueSquare_of_length_eq (M : X ⟶ Y) (N : Y ⟶ Z) (M' : X' ⟶ Y') (N' : Y' ⟶ Z')
    (h : MooreBordism.length M = MooreBordism.length M') :
    Class.vcomp
        ((Class.vcomp
          (Class.sum (Class.ofDiffeo (slabCompDiffeo M N)) (Class.ofDiffeo (slabCompDiffeo M' N')))
          (Class.ofDiffeo (sumGlueDiffeo (orientedSlab M) (orientedSlab M') (orientedSlab N)
            (orientedSlab N')).symm)).relabelOut (tightUnion Z Z'))
        (Class.ofDiffeo (glueSquare (unionSquareDiffeo M M') (unionSquareDiffeo N N'))) =
      Class.vcomp (Class.ofDiffeo (unionSquareDiffeo (M.comp N) (M'.comp N')))
        ((Class.vcomp (orientedSquareClass (BordismPoints.compDisjUnionIso M M' N N').hom)
          (Class.ofDiffeo (slabCompDiffeo (M.disjUnion M') (N.disjUnion N')))).relabelIn
            (tightUnion X X')) := by
  obtain ⟨a, b, hA, hB, hC⟩ := exists_standardSeam_disjUnion (N := N) (N' := N') h
  obtain ⟨p, hp₁, hp₂, hp⟩ := hA.exists_glueDiffeo
  obtain ⟨p', hp₁', hp₂', hp'⟩ := hB.exists_glueDiffeo
  obtain ⟨p'', hp₁'', hp₂'', hp''⟩ := hC.exists_glueDiffeo
  have hiso : (BordismPoints.compDisjUnionIso M M' N N').hom =
      eqToHom (BordismPoints.disjUnion_comp_eq M M' N N' h).symm :=
    BordismPoints.lengthenedIso_hom_of_length_eq _ _ _ _ _ h
  obtain ⟨q, hqval, hq⟩ :=
    exists_ofDiffeo_eqToHom_slabVal (BordismPoints.disjUnion_comp_eq M M' N N' h).symm
  rw [hiso, hq, ← hp, ← hp', ← hp'', Class.sum_ofDiffeo, Class.vcomp_ofDiffeo,
    Class.vcomp_ofDiffeo, Class.relabelOut_ofDiffeo, Class.relabelIn_ofDiffeo,
    Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
  show glueSquare (unionSquareDiffeo M M') (unionSquareDiffeo N N')
      ((sumGlueDiffeo (orientedSlab M) (orientedSlab M') (orientedSlab N) (orientedSlab N')).symm
        (p.sum p' x)) = p'' (q (unionSquareDiffeo (M.comp N) (M'.comp N') x))
  rw [show unionSquareDiffeo (M.comp N) (M'.comp N') x = slabUnion (M.comp N) (M'.comp N') x from
    unionSquareDiffeo_apply _ _ x]
  -- the four pieces
  have hpieces : (∀ z, q (slabUnion (M.comp N) (M'.comp N') (Sum.map hA.left.map hB.left.map z)) =
        hC.left.map (slabUnion M M' z)) ∧
      ∀ z, q (slabUnion (M.comp N) (M'.comp N') (Sum.map hA.right.map hB.right.map z)) =
        hC.right.map (slabUnion N N' z) :=
    ⟨fun z => isSmoothDomain_slabVal.injective
        ((hqval _).trans (slabVal_slabUnion_map_left hA hB hC z)),
      fun z => isSmoothDomain_slabVal.injective
        ((hqval _).trans (slabVal_slabUnion_map_right hA hB hC z))⟩
  have hsym₁ : ∀ z, (sumGlueDiffeo (orientedSlab M) (orientedSlab M') (orientedSlab N)
      (orientedSlab N')).symm (p.sum p' (Sum.map hA.left.map hB.left.map z)) =
      glueL ((orientedSlab M).sum (orientedSlab M')) ((orientedSlab N).sum (orientedSlab N')) z := by
    intro z
    refine (congrArg _ ?_).trans (CollarDiffeo.symm_apply_apply _ _)
    refine Eq.trans ?_ (sumGlueDiffeo_glueL (orientedSlab M) (orientedSlab M') (orientedSlab N)
      (orientedSlab N') z).symm
    rcases z with z | z
    exacts [congrArg Sum.inl (hp₁ z), congrArg Sum.inr (hp₁' z)]
  have hsym₂ : ∀ z, (sumGlueDiffeo (orientedSlab M) (orientedSlab M') (orientedSlab N)
      (orientedSlab N')).symm (p.sum p' (Sum.map hA.right.map hB.right.map z)) =
      glueR ((orientedSlab M).sum (orientedSlab M')) ((orientedSlab N).sum (orientedSlab N')) z := by
    intro z
    refine (congrArg _ ?_).trans (CollarDiffeo.symm_apply_apply _ _)
    refine Eq.trans ?_ (sumGlueDiffeo_glueR (orientedSlab M) (orientedSlab M') (orientedSlab N)
      (orientedSlab N') z).symm
    rcases z with z | z
    exacts [congrArg Sum.inl (hp₂ z), congrArg Sum.inr (hp₂' z)]
  have hx : (∃ z, Sum.map hA.left.map hB.left.map z = x) ∨
      ∃ z, Sum.map hA.right.map hB.right.map z = x := by
    rcases x with x | x
    · rcases (hA.left.isGluing_orientedSlab hA.right hA.isGluing).exists_eq x with
        ⟨z, rfl⟩ | ⟨z, rfl⟩
      exacts [Or.inl ⟨Sum.inl z, rfl⟩, Or.inr ⟨Sum.inl z, rfl⟩]
    · rcases (hB.left.isGluing_orientedSlab hB.right hB.isGluing).exists_eq x with
        ⟨z, rfl⟩ | ⟨z, rfl⟩
      exacts [Or.inl ⟨Sum.inr z, rfl⟩, Or.inr ⟨Sum.inr z, rfl⟩]
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · refine ((congrArg _ (hsym₁ z)).trans (glueSquare_glueL _ _ _)).trans ?_
    refine Eq.trans ?_ ((congrArg _ (hpieces.1 z)).trans (hp₁'' (slabUnion M M' z))).symm
    exact congrArg _ (unionSquareDiffeo_apply _ _ z)
  · refine ((congrArg _ (hsym₂ z)).trans (glueSquare_glueR _ _ _)).trans ?_
    refine Eq.trans ?_ ((congrArg _ (hpieces.2 z)).trans (hp₂'' (slabUnion N N' z))).symm
    exact congrArg _ (unionSquareDiffeo_apply _ _ z)

/-- The comparison of composites under the identification of slabs of disjoint unions, as an
equation of cells in the bordism bicategory. -/
theorem tensorMapComp_comp_cell_of_length_eq (M : X ⟶ Y) (N : Y ⟶ Z) (M' : X' ⟶ Y')
    (N' : Y' ⟶ Z') (h : MooreBordism.length M = MooreBordism.length M') :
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
            (slabCompIso (M.disjUnion M') (N.disjUnion N')).hom) :=
  cell_natural _ _ _ _ _ _ (sum_vcomp_glueSquare_of_length_eq M N M' N' h)

end Bridge.Bord2
