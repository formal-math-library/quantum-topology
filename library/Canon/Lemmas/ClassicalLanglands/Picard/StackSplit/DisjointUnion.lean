import Canon.ClassicalLanglands.Picard.Prestack
import Canon.Lemmas.CategoryTheory.Bicategory.StrongTransPrecomp
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.DisjointUnion
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Transformation
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ProductMap

/-!
# The Picard stack of a disjoint union

Let `X` be the disjoint union of two open parts `X₁` and `X₂` over a base.  Then `X ×_B S` is the
disjoint union of `X₁ ×_B S` and `X₂ ×_B S` for each `S`, so a line bundle on it is a pair of line
bundles on these.

## Main definitions

* `AlgebraicGeometry.picardStackPullback c`, `ClassicalLanglands.picardPullback c`: inverse image of
  line bundles along `c`, between Picard stacks and between their prestacks.

## Main results

* `AlgebraicGeometry.isEquivalence_picardStackPullback_prod'`,
  `ClassicalLanglands.isEquivalence_prodLift_picardPullback`: the Picard stack of a disjoint union
  is the product of those of the parts.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open AlgebraicGeometry DerivedGeometry

noncomputable section

namespace AlgebraicGeometry

section

variable {C : Type w} [Category.{v} C] {F F₁ F₂ : C ⥤ Scheme.{u}} (τ₁ : F₁ ⟶ F) (τ₂ : F₂ ⟶ F)
  (c : C) [IsOpenImmersion (τ₁.app c)] [IsOpenImmersion (τ₂.app c)]

/-- Line bundles on a disjoint union are pairs of line bundles on the parts. -/
theorem isEquivalence_lineBundleStackPullback_prod'
    (h : IsCompl (τ₁.app c).opensRange (τ₂.app c).opensRange) :
    (((lineBundleStackPullback τ₁).app ⟨op c⟩).toFunctor.prod'
      ((lineBundleStackPullback τ₂).app ⟨op c⟩).toFunctor).IsEquivalence := by
  let E := (Scheme.Modules.pullback (τ₁.app c)).prod' (Scheme.Modules.pullback (τ₂.app c))
  have : E.IsEquivalence := Scheme.Modules.isEquivalence_prod'_pullback h
  refine {
    faithful := ⟨fun {L L' φ ψ} e => Core.hom_ext (ObjectProperty.hom_ext _
      (E.map_injective (Prod.ext (congrArg (fun t => t.1.iso.hom.hom) e)
        (congrArg (fun t => t.2.iso.hom.hom) e))))⟩
    full := ⟨fun {L L'} t => ?_⟩
    essSurj := ⟨fun ⟨N₁, N₂⟩ => ?_⟩ }
  · let e : E.obj L.of.obj ≅ E.obj L'.of.obj :=
      Iso.prod ((ObjectProperty.ι _).mapIso t.1.iso) ((ObjectProperty.ι _).mapIso t.2.iso)
    have he := E.map_preimage e.hom
    exact ⟨⟨ObjectProperty.isoMk _ (E.preimageIso e)⟩, Prod.ext
      (Core.hom_ext (ObjectProperty.hom_ext _ (congrArg Prod.fst he)))
      (Core.hom_ext (ObjectProperty.hom_ext _ (congrArg Prod.snd he)))⟩
  · let e := E.objObjPreimageIso (N₁.of.obj, N₂.of.obj)
    let e₁ := (CategoryTheory.Prod.fst _ _).mapIso e
    let e₂ := (CategoryTheory.Prod.snd _ _).mapIso e
    have hM := (Scheme.Modules.isInvertible_iff_of_isCompl h).2
      ⟨N₁.of.property.of_iso e₁.symm, N₂.of.property.of_iso e₂.symm⟩
    exact ⟨⟨⟨_, hM⟩⟩, ⟨Iso.prod (Core.isoMk (ObjectProperty.isoMk _ e₁))
      (Core.isoMk (ObjectProperty.isoMk _ e₂))⟩⟩

end

variable {B : Scheme.{u}} {X X₁ X₂ : Over B}

/-- For a map `c : X₁ ⟶ X` the square formed by `c ▷ S` and the projections is cartesian. -/
theorem isPullback_whiskerRight_left (c : X₁ ⟶ X) (S : Over B) :
    IsPullback (c ▷ S).left (fst X₁ S).left (fst X S).left c.left := by
  have h : IsPullback ((c ▷ S).left ≫ pullback.snd X.hom S.hom) (pullback.fst X₁.hom S.hom) S.hom
      (c.left ≫ X.hom) := by
    rw [Over.whiskerRight_left_snd, Over.w c]
    exact (IsPullback.of_hasPullback X₁.hom S.hom).flip
  exact IsPullback.of_right h (Over.whiskerRight_left_fst c)
    (IsPullback.of_hasPullback X.hom S.hom).flip

instance (c : X₁ ⟶ X) (S : Over B) [IsOpenImmersion c.left] : IsOpenImmersion (c ▷ S).left :=
  MorphismProperty.of_isPullback (isPullback_whiskerRight_left c S).flip inferInstance

/-- The range of `c ▷ S` lies over the range of `c`. -/
theorem opensRange_whiskerRight_left (c : X₁ ⟶ X) (S : Over B) [IsOpenImmersion c.left] :
    (c ▷ S).left.opensRange = (fst X S).left ⁻¹ᵁ c.left.opensRange := by
  rw [← Scheme.Hom.image_top_eq_opensRange, ← Scheme.Hom.image_top_eq_opensRange,
    ← IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (isPullback_whiskerRight_left c S).flip ⊤]
  rfl

/-- Inverse image along a morphism, between Picard stacks. -/
def picardStackPullback (c : X₁ ⟶ X) :
    Pseudofunctor.StrongTrans (picardStack X) (picardStack X₁) :=
  lineBundleStackPullback (Functor.whiskerRight ((tensoringLeft (Over B)).map c) (Over.forget B))

/-- **Line bundles on `X ×_B S` are pairs of line bundles on `X₁ ×_B S` and `X₂ ×_B S`** if `X` is
the disjoint union of `X₁` and `X₂`. -/
theorem isEquivalence_picardStackPullback_prod' (c : X₁ ⟶ X) (d : X₂ ⟶ X)
    [IsOpenImmersion c.left] [IsOpenImmersion d.left]
    (h : IsCompl c.left.opensRange d.left.opensRange) (S : Over B) :
    (((picardStackPullback c).app ⟨op S⟩).toFunctor.prod'
      ((picardStackPullback d).app ⟨op S⟩).toFunctor).IsEquivalence := by
  let τ {Y : Over B} (c : Y ⟶ X) : tensorLeft Y ⋙ Over.forget B ⟶ tensorLeft X ⋙ Over.forget B :=
    Functor.whiskerRight ((tensoringLeft (Over B)).map c) (Over.forget B)
  have : IsOpenImmersion ((τ c).app S) := inferInstanceAs (IsOpenImmersion (c ▷ S).left)
  have : IsOpenImmersion ((τ d).app S) := inferInstanceAs (IsOpenImmersion (d ▷ S).left)
  refine isEquivalence_lineBundleStackPullback_prod' (τ c) (τ d) S ?_
  change IsCompl (c ▷ S).left.opensRange (d ▷ S).left.opensRange
  rw [opensRange_whiskerRight_left, opensRange_whiskerRight_left]
  exact ⟨disjoint_iff_inf_le.2 fun x hx => h.disjoint.le_bot hx,
    codisjoint_iff_le_sup.2 fun x _ => h.codisjoint.top_le (TopologicalSpace.Opens.mem_top _)⟩

end AlgebraicGeometry

namespace ClassicalLanglands

variable {k : CommRingCat.{u}} {X X₁ X₂ : Over (Spec k)}

/-- Inverse image of line bundles along a morphism, as a map of prestacks. -/
def picardPullback (c : X₁ ⟶ X) :
    (picardPrestack X).toBasedCategory ⥤ᵇ (picardPrestack X₁).toBasedCategory :=
  ClassicalPrestack.ofPseudofunctorMap
    (Pseudofunctor.StrongTrans.compLeft (algSpec k).rightOp.toPseudofunctor (picardStackPullback c))

/-- **The Picard stack of a disjoint union is the product of those of the parts.** -/
theorem isEquivalence_prodLift_picardPullback (c : X₁ ⟶ X) (d : X₂ ⟶ X)
    [IsOpenImmersion c.left] [IsOpenImmersion d.left]
    (h : IsCompl c.left.opensRange d.left.opensRange) :
    (ClassicalPrestack.prodLift (picardPullback c) (picardPullback d)).toFunctor.IsEquivalence :=
  ClassicalPrestack.isEquivalence_prodLift_ofPseudofunctorMap _ _ fun R =>
    isEquivalence_picardStackPullback_prod' c d h ((algSpec k).obj (op R.as))

end ClassicalLanglands

end
