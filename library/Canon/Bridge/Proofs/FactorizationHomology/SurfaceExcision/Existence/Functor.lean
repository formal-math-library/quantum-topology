/-
The extension of a disk algebra to all surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.Colimits

/-!
# The extension of a disk algebra to all surfaces

A disk algebra with values in a symmetric monoidal infinity-category compatible with small
colimits extends to a map on all families of surfaces over finite pointed sets, with colimit
cylinders on the disks over every family that has a member which is no disjoint union of planes.

## Main results

* `FactorizationHomology.Mfld2Op.exists_extension_of_isDiskAlgebra`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension (over under vertexObj vertexValue)

noncomputable section

namespace FactorizationHomology.Mfld2Op

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A disk algebra extends to all families of surfaces over finite pointed sets, by colimits
over the disks over the families which are no families of disks. -/
theorem exists_extension_of_isDiskAlgebra (hq : IsSymmetricMonoidal q)
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (hS : ∀ M : Surface.{u} s, SSet.IsSifted_o (memberSlice M : SSet.{u + 1}))
    (A : (Disk2Op.{u} s false : SSet.{u + 1}) ⟶ V) (hA : IsDiskAlgebra s false q A) :
    ∃ (l : ((Mfld2Op.{u} s).1.fullSubcomplex_o (IsDisksVertex s) : SSet.{u + 1}) ⟶ elements q)
      (hl : l ≫ elementsBase q =
        ((Mfld2Op.{u} s).1.fullSubcomplex_o (IsDisksVertex s)).ι ≫ (Mfld2Op.{u} s).2)
      (Φ : Canon.RelativeExtension.PartialSection ((Mfld2Op.{u} s).2 ≫ toSegalNerve)
        (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {_} _ ↦ True)
      (g : (Mfld2Op.{u} s).1 ⟶ elements q),
      (∀ (c : SegalGamma) {m : SimplexCategoryᵒᵖ}
        (y : (over ((Mfld2Op.{u} s).2 ≫ toSegalNerve) c : SSet.{u + 1}).obj m)
        (h : under y ∈ ((Mfld2Op.{u} s).1.fullSubcomplex_o (IsDisksVertex s)).obj m),
          Φ.val c y trivial = (liftPartialSection (Mfld2Op.{u} s).2 l hl).val c y h) ∧
      (∀ x, ¬ IsDisksVertex s x → ∀ (c : SegalGamma)
        (h : vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) x ⟶ c),
        SSet.IsColimitCylinder
          (Canon.RelativeExtension.sliceCocone _ (P := IsDisksVertex s) Φ x h)
          (vertexValue _ Φ x h)) ∧
      (g ≫ elementsToTotal q) ≫ q = (Mfld2Op.{u} s).2 ∧
      AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
        (g ≫ elementsToRelativeNerve q)
        (Φ.toMap ≫ (segalReindexIso (straighten q)).hom) ∧
      AreNaturallyEquivalentOver q ((Disk2Op.{u} s false).ι ≫ g ≫ elementsToTotal q) A := by
  have := quasicategory.{u} s
  let e := fullSubcomplex_isDisksVertex.{u} s
  let g₀ := eqToHom (congrArg SSet.Subcomplex.toSSet e) ≫ A
  have key : ∀ {W : ((Mfld2Op.{u} s).1).Subcomplex} (e : W = Disk2Op.{u} s false),
      (eqToHom (congrArg SSet.Subcomplex.toSSet e) ≫ A) ≫ q = W.ι ≫ (Mfld2Op.{u} s).2 ∧
      ∀ F : (Mfld2Op.{u} s).1 ⟶ V, AreNaturallyEquivalentOver q (W.ι ≫ F)
          (eqToHom (congrArg SSet.Subcomplex.toSSet e) ≫ A) →
        AreNaturallyEquivalentOver q ((Disk2Op.{u} s false).ι ≫ F) A := by
    rintro W rfl
    simp only [eqToHom_refl, Category.id_comp]
    exact ⟨hA.2.1, fun _ => id⟩
  obtain ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hg, hgA⟩ := exists_extension_over hq g₀ (key e).1
    fun l hl _ x _ => exists_isColimitCylinder_disksSlice hq hV hS l hl x
  exact ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hg, (key e).2 _ hgA⟩

end FactorizationHomology.Mfld2Op
