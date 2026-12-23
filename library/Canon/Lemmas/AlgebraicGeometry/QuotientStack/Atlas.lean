import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.Properties
import Canon.Lemmas.AlgebraicGeometry.QuotientStack.Diagonal
import Canon.Lemmas.CategoryTheory.FiberedCategory.TotalCategoryStack
import Canon.Lemmas.FurtherProofs.BasicBundle.SchematicDescent

/-!
# The atlas of a quotient stack

Let a smooth affine group scheme `G` act on a separated scheme `X`. The map from `X` to the quotient
stack is smooth and surjective. Hence the quotient stack is an algebraic stack, and a map to it is
smooth if and only if its base change to `X` is.

## Main results

* `AlgebraicGeometry.IsQuotientStack.isSchematicAt_total_id`: the space is an atlas.
* `AlgebraicGeometry.IsQuotientStack.isAlgebraicStack`: quotient stacks are algebraic stacks.
* `AlgebraicGeometry.IsQuotientStack.isSchematicAt_total_iff`: the points of the space that are
  smooth over the quotient stack.
-/

open CategoryTheory Bicategory Limits Opposite CartesianMonoidalCategory MonoidalCategory
open Pseudofunctor.CoGrothendieck
open scoped MonObj

noncomputable section

universe w u

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]

/-- The projection of the product of a scheme and a smooth group scheme is smooth and surjective. -/
theorem smooth_surjective_fst (T : Over S) [Smooth G.hom] :
    (@Smooth ⊓ @Surjective : MorphismProperty Scheme.{u}) (fst T G).left := by
  refine ⟨MorphismProperty.of_isPullback (P := @Smooth)
    (IsPullback.of_hasPullback T.hom G.hom).flip ‹_›,
    ⟨fun t ↦ ⟨(lift (𝟙 T) 1 : T ⟶ T ⊗ G).left t, ?_⟩⟩⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
  rfl

namespace IsQuotientStack

open ActionPoint

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, max u w}}
  {φ : Pseudofunctor.StrongTrans (actionPrestack.{w} G X) F} (hφ : IsQuotientStack φ)

include hφ

set_option backward.isDefEq.respectTransparency.types false in
/-- **The space is an atlas of the quotient stack**: the map from the space to the quotient stack is
smooth and surjective. -/
theorem isSchematicAt_total_id [IsAffineHom G.hom] [IsSeparated X.hom] :
    (forget F).IsSchematicAt (@Smooth ⊓ @Surjective) ((map φ).obj (total (𝟙 X))) := by
  have := hφ.isFiberedInGroupoids_forget
  have := hφ.smooth
  intro t
  obtain ⟨c, f, g, ⟨hc⟩⟩ := hφ.hasSchematicDiagonal.exists_product ((map φ).obj (total (𝟙 X))) t
  refine ⟨c, f, g, ⟨hc⟩, ?_⟩
  obtain ⟨R, hR, h⟩ := hφ.exists_hom_total t
  have key (i : (Sieve.overEquiv _ R).arrows.category) : ∃ (Z : Scheme.{u}) (z : Z ⟶ c.base.left)
      (q : Z ⟶ i.obj.left), IsPullback z q g.base.left i.obj.hom ∧
        (@Smooth ⊓ @Surjective : MorphismProperty Scheme.{u}) q := by
    obtain ⟨x, m, hm⟩ := h (SieveDescent.memberι i) ((Sieve.overEquiv_iff _ _).1 i.property)
    obtain ⟨hx⟩ := hφ.nonempty_isLimit x
    obtain ⟨n, hn, hn'⟩ := BinaryFan.IsLimit.lift' hc ((map φ).map (totalSnd x))
      ((map φ).map (totalFst x) ≫ m)
    refine ⟨_, n.base.left, (fst _ G).left, ?_, smooth_surjective_fst _⟩
    rw [show i.obj.hom = m.base.left from congr(($hm).left).symm]
    exact Functor.isPullback_map_left (p := forget F) hc (BinaryFan.isLimitFlip hx) m hn hn'
  have hR' := ClassicalLanglands.Bun.etaleTopology_le_fppfTopology _ hR
  exact ⟨SieveDescent.of_forall_isPullback @Smooth hR' _ fun i ↦
      have ⟨Z, z, q, h₁, h₂⟩ := key i; ⟨Z, z, q, h₁, h₂.1⟩,
    SieveDescent.of_forall_isPullback @Surjective hR' _ fun i ↦
      have ⟨Z, z, q, h₁, h₂⟩ := key i; ⟨Z, z, q, h₁, h₂.2⟩⟩

/-- **The quotient stack of a separated scheme by a smooth affine group scheme is an algebraic
stack.** -/
theorem isAlgebraicStack [IsAffineHom G.hom] [IsSeparated X.hom] : (forget F).IsAlgebraicStack where
  __ := have := hφ.isStack; isStackInGroupoids_forget hφ.isGroupoid _
  hasSchematicDiagonal a b h := by
    obtain ⟨c, f, g, h₁, -, h₂⟩ := hφ.hasSchematicDiagonal a b h
    exact ⟨c, f, g, h₁, trivial, h₂⟩
  exists_atlas := ⟨_, hφ.isSchematicAt_total_id⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- **Smooth maps to a quotient stack.** The map from `T` to the quotient stack that a point `x` of
the space gives is smooth if and only if its base change to the space, which takes `(t, g)` to
`g • x t`, is smooth. -/
theorem isSchematicAt_total_iff [IsAffineHom G.hom] [IsSeparated X.hom] {T : Over S} (x : T ⟶ X) :
    (forget F).IsSchematicAt @Smooth ((map φ).obj (total x)) ↔
      Smooth (snd T G • (fst T G ≫ x)).left := by
  have := hφ.isFiberedInGroupoids_forget
  obtain ⟨hx⟩ := hφ.nonempty_isLimit x
  refine ⟨fun h ↦ ?_, Functor.isSchematicAt_of_atlas hφ.isAlgebraicStack.hasSchematicDiagonal
    hφ.isSchematicAt_total_id hx⟩
  obtain ⟨c, f, g, ⟨hc⟩, hg⟩ := h ((map φ).obj (total (𝟙 X)))
  obtain ⟨n, hn, hn'⟩ := BinaryFan.IsLimit.lift' hc ((map φ).map (totalFst x))
    ((map φ).map (totalSnd x))
  exact MorphismProperty.of_isPullback (P := @Smooth) (Functor.isPullback_map_left
    (p := forget F) hc hx (𝟙 _) hn (hn'.trans (Category.comp_id _).symm)) hg

end IsQuotientStack

end AlgebraicGeometry
