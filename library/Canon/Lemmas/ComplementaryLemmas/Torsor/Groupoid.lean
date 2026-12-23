import Canon.AlgebraicGeometry.Group.Torsor.Associated
import Canon.Lemmas.ComplementaryLemmas.Torsor.Descent

/-!
# The points of a quotient stack form a groupoid

An object of `[X/G]` over `R` is a torsor with an equivariant map to `X`.  If the points of `G` glue
along faithfully flat maps, every map of such objects is invertible.

## Main results

* `ComplementaryLemmas.Torsor.isIso_quotientStack_hom`: maps of points of `[X/G]` are invertible.
-/

universe u

open CategoryTheory AlgebraicGeometry.Prestack

namespace ComplementaryLemmas.Torsor

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {X : CommAlgCat.{u} k ⥤ Type u} [∀ R, MulAction (G.obj R) (X.obj R)] {R : CommAlgCat.{u} k}

/-- A map of points of a quotient stack is invertible when the points of the group glue. -/
theorem isIso_quotientStack_hom (hG : GluesPoints (G ⋙ forget GrpCat.{u}))
    {a b : QuotientStack G X R} (f : a ⟶ b) : IsIso f := by
  have := a.isTorsor
  have := b.isTorsor
  have hf : ∀ S, Function.Bijective (f.hom.app S) :=
    bijective_app G hG f.hom_proj f.app_smul
  have : ∀ S, IsIso (f.hom.app S) := fun S ↦ (isIso_iff_bijective _).2 (hf S)
  have : IsIso f.hom := NatIso.isIso_of_isIso_app _
  refine ⟨⟨inv f.hom, ?_, ?_, fun S g e ↦ (hf S).1 ?_⟩, QuotientStack.Hom.ext ?_,
    QuotientStack.Hom.ext ?_⟩
  · rw [IsIso.inv_comp_eq]
    exact f.hom_proj.symm
  · rw [IsIso.inv_comp_eq]
    exact f.hom_map.symm
  · have h : ∀ e, f.hom.app S ((inv f.hom).app S e) = e := fun e ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id f.hom) S) e
    rw [h, f.app_smul, h]
  · exact IsIso.hom_inv_id f.hom
  · exact IsIso.inv_hom_id f.hom

end ComplementaryLemmas.Torsor
