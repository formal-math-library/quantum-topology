import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Transformation

/-!
# Isomorphic functors have equivalent stacks of line bundles

The stack of line bundles along a functor to schemes depends on the functor only up to
isomorphism.  In particular the Picard stack of the base is the classifying stack of the
multiplicative group.

## Main results

* `AlgebraicGeometry.lineBundleStack_isEquivalentTo`.
* `AlgebraicGeometry.picardStack_unit_isEquivalentTo`.
-/

universe w v u

open CategoryTheory MonoidalCategory Opposite
open scoped CategoryTheory.Bicategory

noncomputable section

namespace AlgebraicGeometry

/-- Inverse image along an isomorphism of schemes, as an equivalence of categories of modules. -/
def Scheme.Modules.pullbackEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) : Y.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pullback e.hom) (Scheme.Modules.pullback e.inv)
    ((Scheme.Modules.pullbackId Y).symm ≪≫ Scheme.Modules.pullbackCongr e.inv_hom_id.symm ≪≫
      (Scheme.Modules.pullbackComp e.inv e.hom).symm)
    (Scheme.Modules.pullbackComp e.hom e.inv ≪≫ Scheme.Modules.pullbackCongr e.hom_inv_id ≪≫
      Scheme.Modules.pullbackId X)

variable {C : Type w} [Category.{v} C] {F F' : C ⥤ Scheme.{u}}

/-- Isomorphic functors to schemes have equivalent stacks of line bundles. -/
theorem lineBundleStack_isEquivalentTo (e : F ≅ F') :
    (lineBundleStack F).IsEquivalentTo (lineBundleStack F') := by
  refine ⟨lineBundleStackPullback e.inv, fun c ↦ ?_⟩
  let E := Scheme.Modules.pullbackEquivalence (e.app c.as.unop).symm
  exact
    { faithful := ⟨fun {L L'} {φ ψ} h ↦ by
        apply Core.hom_ext
        apply ObjectProperty.hom_ext
        exact E.functor.map_injective (congrArg (fun t ↦ t.iso.hom.hom) h)⟩
      full := ⟨fun {L L'} t ↦ by
        refine ⟨⟨ObjectProperty.isoMk _
          (E.functor.preimageIso ((ObjectProperty.ι _).mapIso t.iso))⟩, ?_⟩
        apply Core.hom_ext
        apply ObjectProperty.hom_ext
        exact E.functor.map_preimage _⟩
      essSurj := ⟨fun N ↦ ⟨⟨⟨_, N.of.2.pullback (e.hom.app c.as.unop)⟩⟩,
        ⟨Core.isoMk (ObjectProperty.isoMk _ (E.counitIso.app N.of.1))⟩⟩⟩ }

/-- The Picard stack of the base is the classifying stack of the multiplicative group. -/
theorem picardStack_unit_isEquivalentTo (B : Scheme.{u}) :
    (picardStack (𝟙_ (Over B))).IsEquivalentTo (classifyingStackGm B) :=
  lineBundleStack_isEquivalentTo (Functor.isoWhiskerRight (leftUnitorNatIso (Over B)) _)

end AlgebraicGeometry

end
