/-
Extensions with colimit cocones over a parameter infinity-category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.Colimits
import Canon.HomologyTheories.Proofs.Parametrised.ExtensionComparison
import Canon.HomologyTheories.Proofs.Parametrised.SliceProduct

/-!
# Extensions over a parameter

Let `π : X ⟶ N(Fin_*)` be a quasicategory over finite pointed sets, `P` a property of its
vertices whose slices have small sifted right anodyne parts and `C` a quasicategory of
parameters.  A map over finite pointed sets from the part of `X ⊗ C` over `P` into a symmetric
monoidal infinity-category compatible with small sifted colimits extends to `X ⊗ C` by a map
whose section has colimit cocones at all vertices: the slice over `(x, c)` has the part of the
slice over `x`, put at `c`, as a right anodyne part, so no size of `C` enters.

## Main results

* `HomologyTheories.exists_parametrised_extension`

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension (over under vertexObj vertexValue sliceCocone slice PartialSection)
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace HomologyTheories

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A map over finite pointed sets from the part of `X ⊗ C` over a property of the vertices of
`X` extends to `X ⊗ C` by a map with colimit cocones at all vertices, as soon as the slices of
`X` over the other vertices have small sifted right anodyne parts and the target is compatible
with small sifted colimits.  With it come the partial section and the total section from which
it is made, which transformations out of it need. -/
theorem exists_parametrised_extension {X C : SSet.{u + 1}} [SSet.Quasicategory X]
    [SSet.Quasicategory C] (hq : IsSymmetricMonoidal q)
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    {π : X ⟶ NFin.{u + 1}} {P : X _⦋0⦌ → Prop}
    (hsmall : ∀ x, ¬ P x → ∃ (K : SSet.{u + 1}) (i : K ⟶ (slice P x : SSet.{u + 1})),
      (∀ m, Small.{u} (K.obj m)) ∧ InfinityCat.IsSifted K ∧ SSet.IsSifted_o K ∧
        SSet.rightAnodyne i)
    (g₀ : ((X ⊗ C).fullSubcomplex_o (prodVertices P C) : SSet.{u + 1}) ⟶ V)
    (hg₀ : g₀ ≫ q = ((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ fst X C ≫ π) :
    ∃ (l : ((X ⊗ C).fullSubcomplex_o (prodVertices P C) : SSet.{u + 1}) ⟶ elements q)
      (hl : l ≫ elementsBase q =
        ((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ fst X C ≫ π)
      (Φ : PartialSection ((fst X C ≫ π) ≫ toSegalNerve)
        (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {_} _ ↦ True)
      (g : X ⊗ C ⟶ elements q)
      (hg : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = fst X C ≫ π),
      (∀ (a : SegalGamma) {m : SimplexCategoryᵒᵖ}
        (y : (over ((fst X C ≫ π) ≫ toSegalNerve) a : SSet.{u + 1}).obj m)
        (h : under y ∈ ((X ⊗ C).fullSubcomplex_o (prodVertices P C)).obj m),
          Φ.val a y trivial = (liftPartialSection (fst X C ≫ π) l hl).val a y h) ∧
      (∀ z : (X ⊗ C) _⦋0⦌, ¬ prodVertices P C z → ∀ (a : SegalGamma)
        (h : vertexObj ((fst X C ≫ π) ≫ toSegalNerve) z ⟶ a),
        SSet.IsColimitCylinder (sliceCocone _ (P := prodVertices P C) Φ z h)
          (vertexValue _ Φ z h)) ∧
      AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
        (g ≫ elementsToRelativeNerve q) (mapOfSection Φ) ∧
      (g ≫ elementsToTotal q) ≫ q = fst X C ≫ π ∧
      (∀ z, HasSectionColimit (prodVertices P C) g hg z) ∧
      AreNaturallyEquivalentOver q
        (((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ g ≫ elementsToTotal q) g₀ ∧
      AreNaturallyEquivalentOver q (l ≫ elementsToTotal q) g₀ := by
  have hc := hq.isCoCartesianFibration
  have hin := hc.1
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  have hF : ∀ i, SSet.Quasicategory ((straighten q).obj i) := fun _ ↦
    quasicategory_straightenObj hc _
  have := quasicategory_relativeNerve_finPtd (straighten q) hF
  have := quasicategory_elements (I := FinPtd.{u + 1}) hc
  obtain ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hgΦ, hgA⟩ :=
    exists_extension_over (π := fst X C ≫ π) (P := prodVertices P C) hq g₀ hg₀
      fun l hl _ ⟨x, c⟩ hz ↦ by
        obtain ⟨K, i, hs, hK, hK', hi⟩ := hsmall x hz
        exact exists_isColimitCylinder_of_rightAnodyne hq _
          (rightAnodyne_comp_sliceAt (C := C) P x c i hi) hK' (hV K hs hK) _ _
  have hgb : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      fst X C ≫ π := by
    rw [Category.assoc, elementsToRelativeNerve_base (I := FinPtd.{u + 1}) (p := q)]
    exact (congrArg (g ≫ ·) (elementsToTotal_comp (I := FinPtd.{u + 1}) (p := q))).symm.trans
      ((Category.assoc _ _ _).symm.trans hgq)
  exact ⟨l, hl, Φ, g, hgb, hΦ, hΦc, hgΦ, hgq, hasSectionColimit_of_extension hq Φ hΦc hgb hgΦ,
    hgA, (AreNaturallyEquivalentOver.symm_of_nerve
      (areNaturallyEquivalentOver_restrict_extension hq hl Φ hΦ hgΦ)).trans_of_nerve hgA⟩

end HomologyTheories
