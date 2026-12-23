import Canon.TensorCat.SurfaceDefects.BimodulesOverPair

/-!
# The product of bimodules over a pair does not depend on the splitting

The product of two bimodules over a pair of Frobenius algebras is the image of an idempotent.  Any
two images differ by exactly one isomorphism that is compatible with the projections, and the
projection to the chosen one is the comparison of the underlying objects.

## Main results

* `Checks.PairProduct.existsUnique_tensorIso`
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj Functor.LaxMonoidal DefectTQFT
  DefectTQFT.BimodulesOverPair

namespace Checks.PairProduct

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

/-- Two splittings of the idempotent differ by exactly one isomorphism. -/
theorem existsUnique_splittingIso (X Y : Bimod (Mon.mk A) (Mon.mk B)) {Z : E} (i : Z ⟶ X.X ⊗ Y.X)
    (p : X.X ⊗ Y.X ⟶ Z) (hip : i ≫ p = 𝟙 Z) (hpi : p ≫ i = pairProjector X Y) :
    ∃! e : (tensor hA hB X Y).X ≅ Z, proj hA hB X Y ≫ e.hom = p := by
  refine ⟨⟨incl hA hB X Y ≫ p, i ≫ proj hA hB X Y, ?_, ?_⟩, ?_, fun e he => Iso.ext ?_⟩
  · rw [Category.assoc, reassoc_of% hpi, pairProjector_proj]
    exact incl_proj hA hB X Y
  · rw [Category.assoc, proj_incl_assoc, ← hpi, Category.assoc, hip, Category.comp_id, hip]
  · change proj hA hB X Y ≫ incl hA hB X Y ≫ p = p
    rw [proj_incl_assoc, ← hpi, Category.assoc, hip, Category.comp_id]
  · exact (incl_proj_assoc hA hB X Y e.hom).symm.trans (congrArg (_ ≫ ·) he)

/-- **The product is unique.** For every splitting of the idempotent by which the copairings act on
the two factors there is exactly one isomorphism from the product that is compatible with the
projections. -/
theorem existsUnique_tensorIso (X Y : BimodulesOverPair hA hB) {Z : E}
    (i : Z ⟶ ((bimod hA hB).obj X).X ⊗ ((bimod hA hB).obj Y).X)
    (p : ((bimod hA hB).obj X).X ⊗ ((bimod hA hB).obj Y).X ⟶ Z) (hip : i ≫ p = 𝟙 Z)
    (hpi : p ≫ i = pairProjector ((bimod hA hB).obj X) ((bimod hA hB).obj Y)) :
    ∃! e : (underlying hA hB).obj (X ⊗ Y) ≅ Z,
      Functor.LaxMonoidal.μ (underlying hA hB) X Y ≫ e.hom = p :=
  existsUnique_splittingIso hA hB _ _ i p hip hpi

end Checks.PairProduct
