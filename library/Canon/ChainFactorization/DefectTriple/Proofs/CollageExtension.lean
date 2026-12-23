/-
Extensions from cubes to families of pieces with a parameter.
-/
import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Sifted
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Assembly
import Canon.HomologyTheories.Proofs.Parametrised.Extension

/-!
# The extension from cubes with a parameter

A family, in a parameter quasicategory, of maps on the numbers of cubes of the collage extends to
a family on all families of pieces with colimit cocones: the slice over a family and a parameter
has the active cubes over the family as a right anodyne part.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15; Ayala–Francis–Tanaka,
*Factorization homology of stratified spaces*, Theorem 2.15.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.collageBase`: the collage over finite pointed sets.
* `FieldTheoryResults.DefectTriple.exists_collage_extension`: the extension with a parameter.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories
open Canon (SegalGamma)
open Canon.RelativeExtension
open FactorizationHomology FactorizationHomology.CubeCollage

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The collage of cubes and families of pieces, in the universe of the values. -/
abbrev collage (n : ℕ) : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, 0}.obj (CubeCollage.nerve n)

/-- The collage over finite pointed sets. -/
abbrev collageBase (n : ℕ) : collage.{u} n ⟶ NFin.{u + 1} :=
  SSet.uliftFunctor.{u + 1, 0}.map (toGamma n).toNerve ≫ segalNerve.{u + 1}

/-- The collage lies over finite pointed sets as the families of pieces do. -/
theorem upToFrOp_proj_collageBase (n : ℕ) :
    upToFrOp.{u + 1} n ≫ FrOp.proj n = collageBase.{u} n :=
  upToFrOp_proj

/-- In a good symmetric monoidal quasicategory every diagram on a shape with a small sifted
weakly contractible right anodyne part has a colimit that all maps of the diagram keep. -/
theorem exists_isColimitCylinder_kept {S : Canon.SymmetricMonoidalQuasicategory.{u + 1}}
    (hS : S.IsGood) {K : SSet.{0}} (hK : IsSifted_o (SSet.uliftFunctor.{u, 0}.obj K))
    (hK' : Canon.IsWeakEquivalence (Limits.terminal.from K)) {L : SSet.{u + 1}}
    (i : SSet.uliftFunctor.{u + 1, 0}.obj K ⟶ L) (hi : rightAnodyne i) (a : SegalGamma)
    (d : L ⟶ S.diagram.obj a) :
    ∃ k z, ι₀ ≫ k = d ∧ ∀ (c : SegalGamma) (h : a ⟶ c),
      IsColimitCylinder (k ≫ S.diagram.map h) ((S.diagram.map h).app _ z) := by
  have := S.isQuasicategory
  obtain ⟨η, hη⟩ := hS.exists_isColimitCocone_level (m := a.card) hK (i ≫ d)
  obtain ⟨H, hH⟩ := coconeSpace_o.exists_ofHomotopy_eq η
  rw [← hH] at hη
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  obtain ⟨k, hk₀, hk₁, hk⟩ := exists_cylinder_extension_rightAnodyne i hi d H.h₀ H.h₁
  refine ⟨k, η.apex, hk₀, fun c h => ?_⟩
  have hc := hS.preservesColimitOf_map hK hK' h (i ≫ d) H.h η.apex H.h₀
    ((SSet.isColimitCylinder_iff H).2 hη)
  refine (IsColimitCylinder.precomp_iff_rightAnodyne ?_ i hi).1 ?_
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hk₁)).trans (const_comp _ _)
  · exact (congrArg (fun f => IsColimitCylinder f _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ S.diagram.map h) hk))).mpr hc

variable {n : ℕ} {C V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A family of maps on the numbers of cubes extends to the collage with the parameter, with
colimit cocones at every family of pieces and parameter. -/
theorem exists_collage_extension [Quasicategory C] (hq : InfinityCat.IsSymmetricMonoidal q)
    (hS : (symmetricMonoidal hq).IsGood)
    (g₀ : ((collage.{u} n ⊗ C).fullSubcomplex_o (prodVertices IsCubesPoint C) : SSet.{u + 1}) ⟶ V)
    (hg₀ : g₀ ≫ q = ((collage.{u} n ⊗ C).fullSubcomplex_o (prodVertices IsCubesPoint C)).ι ≫
      fst _ C ≫ collageBase n) :
    ∃ (l : ((collage.{u} n ⊗ C).fullSubcomplex_o (prodVertices IsCubesPoint C) : SSet.{u + 1}) ⟶
        elements q)
      (hl : l ≫ elementsBase q = ((collage.{u} n ⊗ C).fullSubcomplex_o
        (prodVertices IsCubesPoint C)).ι ≫ fst _ C ≫ collageBase n)
      (Φ : PartialSection ((fst _ C ≫ collageBase.{u} n) ≫ toSegalNerve)
        (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {_} _ ↦ True)
      (g : collage.{u} n ⊗ C ⟶ elements q),
      (∀ (a : SegalGamma) {m : SimplexCategoryᵒᵖ}
        (y : (Canon.RelativeExtension.over ((fst _ C ≫ collageBase.{u} n) ≫ toSegalNerve) a : SSet.{u + 1}).obj m)
        (h : under y ∈ ((collage.{u} n ⊗ C).fullSubcomplex_o
          (prodVertices IsCubesPoint C)).obj m),
          Φ.val a y trivial = (liftPartialSection _ l hl).val a y h) ∧
      (∀ z : (collage.{u} n ⊗ C) _⦋0⦌, ¬ prodVertices IsCubesPoint C z → ∀ (a : SegalGamma)
        (h : vertexObj ((fst _ C ≫ collageBase.{u} n) ≫ toSegalNerve) z ⟶ a),
        IsColimitCylinder (sliceCocone _ (P := prodVertices IsCubesPoint C) Φ z h)
          (vertexValue _ Φ z h)) ∧
      (g ≫ elementsToTotal q) ≫ q = fst _ C ≫ collageBase n ∧
      AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
        (g ≫ elementsToRelativeNerve q) (mapOfSection Φ) ∧
      AreNaturallyEquivalentOver q (((collage.{u} n ⊗ C).fullSubcomplex_o
        (prodVertices IsCubesPoint C)).ι ≫ g ≫ elementsToTotal q) g₀ := by
  have : Quasicategory (collage.{u} n) := quasicategory_uliftFunctor (CubeCollage.nerve n)
  refine exists_extension_over (π := fst _ C ≫ collageBase n) hq g₀ hg₀ fun l hl _ z hz => ?_
  obtain ⟨x, c⟩ := z
  obtain ⟨X, rfl⟩ := exists_eq_familyPoint x hz
  exact exists_isColimitCylinder_kept (S := symmetricMonoidal hq) hS (isSifted_activeSlice X)
    (isWeakEquivalence_terminal_activeSlice X) _
    (rightAnodyne_comp_sliceAt (C := C) IsCubesPoint (familyPoint X) c (activeIncl X)
      (rightAnodyne_activeIncl X)) _ _

end FieldTheoryResults.DefectTriple
