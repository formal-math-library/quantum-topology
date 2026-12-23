import Canon.Lemmas.AlgebraicGeometry.QuotientStack.Points
import Canon.Lemmas.AlgebraicGeometry.StackCriterion.DiagonalLocal
import Canon.Lemmas.CategoryTheory.FiberedCategory.TotalCategoryGlue
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Members

/-!
# The diagonal of a quotient stack

Let an affine group scheme `G` act on a separated scheme `X`. The isomorphisms between two objects
of the quotient stack over one scheme are represented by an affine scheme: for two points of `X` it
consists of the elements of `G` that take the first point to the second one, and all objects are
locally given by points.

## Main results

* `AlgebraicGeometry.IsQuotientStack.hasSchematicDiagonal`: the diagonal is affine.
-/

open CategoryTheory Bicategory Limits Opposite CartesianMonoidalCategory MonoidalCategory
open Pseudofunctor.CoGrothendieck
open scoped MonObj

noncomputable section

universe w u

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]

/-- The elements of an affine group that take a point of a separated space to another one are the
points of an affine scheme. -/
theorem exists_transporter [IsAffineHom G.hom] [IsSeparated X.hom] {U : Over S} (x y : U ⟶ X) :
    ∃ (E : Over S) (e : E ⟶ U) (g : E ⟶ G), IsAffineHom e.left ∧ g • (e ≫ x) = e ≫ y ∧
      ∀ {T : Over S} (t : T ⟶ U) (h : T ⟶ G), h • (t ≫ x) = t ≫ y →
        ∃! l : T ⟶ E, l ≫ e = t ∧ l ≫ g = h := by
  let f : U ⊗ G ⟶ X := snd U G • (fst U G ≫ x)
  let f' : U ⊗ G ⟶ X := fst U G ≫ y
  have hf {T : Over S} (t : T ⟶ U) (h : T ⟶ G) : lift t h ≫ f = h • (t ≫ x) := by
    rw [ModObj.comp_smul, lift_snd, lift_fst_assoc]
  refine ⟨equalizer f f', equalizer.ι f f' ≫ fst U G, equalizer.ι f f' ≫ snd U G, ?_, ?_,
    fun t h ht ↦ ⟨equalizer.lift (lift t h) ?_, ⟨?_, ?_⟩, fun l ⟨h₁, h₂⟩ ↦ ?_⟩⟩
  · have : IsAffineHom (fst U G).left := MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback U.hom G.hom).flip ‹_›
    rw [Over.comp_left]
    infer_instance
  · rw [Category.assoc, ← ModObj.comp_smul, Category.assoc]
    exact equalizer.condition f f'
  · rw [hf, ht, lift_fst_assoc]
  · rw [equalizer.lift_ι_assoc, lift_fst]
  · rw [equalizer.lift_ι_assoc, lift_snd]
  · refine equalizer.hom_ext ?_
    rw [equalizer.lift_ι]
    ext1
    · rw [lift_fst, Category.assoc, h₁]
    · rw [lift_snd, Category.assoc, h₂]

namespace IsQuotientStack

open ActionPoint

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, max u w}}
  {φ : Pseudofunctor.StrongTrans (actionPrestack.{w} G X) F} (hφ : IsQuotientStack φ)

include hφ

/-- The isomorphisms between two points of the space over `U` are represented by an affine scheme
over `U`. -/
theorem exists_universalPair [IsAffineHom G.hom] [IsSeparated X.hom] {U : Over S} (x y : U ⟶ X) :
    ∃ (c : ∫ᶜ F) (f : c ⟶ (map φ).obj (total x)) (g : c ⟶ (map φ).obj (total y)),
      f.base = g.base ∧ IsAffineHom f.base.left ∧
        ∀ (z : ∫ᶜ F) (u : z ⟶ (map φ).obj (total x)) (v : z ⟶ (map φ).obj (total y)),
          u.base = v.base → ∃! m : z ⟶ c, m ≫ f = u ∧ m ≫ g = v := by
  obtain ⟨E, e, g, he, hg, hE⟩ := exists_transporter (G := G) x y
  have := hφ.full_map
  have := hφ.faithful_map
  let f' : total.{w} (G := G) (e ≫ x) ⟶ total x := ⟨e, ⟨1, one_smul _ _⟩⟩
  let g' : total.{w} (G := G) (e ≫ x) ⟶ total y := ⟨e, ⟨g, hg⟩⟩
  refine ⟨(map φ).obj (total (e ≫ x)), (map φ).map f', (map φ).map g', rfl, he, fun z u v huv ↦ ?_⟩
  obtain ⟨i⟩ := nonempty_iso_map_obj φ hφ.isGroupoid u
  obtain ⟨u', hu⟩ := (map φ).map_surjective (i.inv ≫ u)
  obtain ⟨v', hv⟩ := (map φ).map_surjective (i.inv ≫ v)
  have huv' : u'.base = v'.base := congr(($hu).base).trans
    ((congrArg (i.inv.base ≫ ·) huv).trans congr(($hv).base).symm)
  obtain ⟨u₁, u₂, hu₂⟩ := u'
  obtain ⟨v₁, v₂, hv₂⟩ := v'
  obtain rfl : u₁ = v₁ := huv'
  change u₂ • _ = u₁ ≫ x at hu₂
  change v₂ • _ = u₁ ≫ y at hv₂
  obtain ⟨l, ⟨h₁, h₂⟩, h₃⟩ := hE u₁ (v₂ * u₂⁻¹) (by
    rw [← hu₂, smul_smul, inv_mul_cancel_right, hv₂])
  let m : domainCartesianLift (total.{w} (G := G) x).fiber u.base ⟶ total (e ≫ x) :=
    ⟨l, ⟨u₂, hu₂.trans (by rw [← h₁, Category.assoc]; rfl)⟩⟩
  have e₁ : m ≫ f' = ⟨u₁, u₂, hu₂⟩ := total_hom_ext h₁ ((comp_val m f').trans
    ((congrArg (· * u₂) (MonObj.comp_one l)).trans (one_mul u₂)))
  have e₂ : m ≫ g' = ⟨u₁, v₂, hv₂⟩ := total_hom_ext h₁ ((comp_val m g').trans
    ((congrArg (· * u₂) h₂).trans (inv_mul_cancel_right v₂ u₂)))
  refine ⟨i.hom ≫ (map φ).map m, ⟨?_, ?_⟩, fun n ⟨hn, hn'⟩ ↦ ?_⟩
  · rw [Category.assoc, ← Functor.map_comp, e₁, hu, i.hom_inv_id_assoc]
  · rw [Category.assoc, ← Functor.map_comp, e₂, hv, i.hom_inv_id_assoc]
  · obtain ⟨n', hn''⟩ := (map φ).map_surjective (i.inv ≫ n)
    have e₃ : n' ≫ f' = ⟨u₁, u₂, hu₂⟩ := (map φ).map_injective (by
      rw [Functor.map_comp, hn'', Category.assoc, hn, hu])
    have e₄ : n' ≫ g' = ⟨u₁, v₂, hv₂⟩ := (map φ).map_injective (by
      rw [Functor.map_comp, hn'', Category.assoc, hn', hv])
    have e₅ : n'.fiber.1 = u₂ := ((congrArg (· * n'.fiber.1) (MonObj.comp_one n'.base)).trans
      (one_mul _)).symm.trans ((comp_val n' f').symm.trans congr(($e₃).fiber.1))
    have e₆ : (n'.base ≫ g) * n'.fiber.1 = v₂ :=
      (comp_val n' g').symm.trans congr(($e₄).fiber.1)
    rw [e₅] at e₆
    have e₇ : n' = m := total_hom_ext
      (h₃ n'.base ⟨congr(($e₃).base), eq_mul_inv_iff_mul_eq.2 e₆⟩) e₅
    rw [← e₇, hn'', i.hom_inv_id_assoc]

/-- **The diagonal of a quotient stack is affine**, if the group is affine and the space is
separated. -/
theorem hasSchematicDiagonal [IsAffineHom G.hom] [IsSeparated X.hom] :
    (forget F).HasSchematicDiagonal @IsAffineHom := by
  have := hφ.isFiberedInGroupoids_forget
  have := hφ.isStack
  intro a b (h : a.base = b.base)
  obtain ⟨R₁, hR₁, h₁⟩ := hφ.exists_hom_total a
  obtain ⟨R₂, hR₂, h₂⟩ := hφ.exists_hom_total b
  let R : Sieve a.base := R₁ ⊓ R₂.pullback (eqToHom h)
  have hR : R ∈ Scheme.etaleTopology.over S a.base :=
    GrothendieckTopology.intersection_covering _ hR₁ (GrothendieckTopology.pullback_stable _ _ hR₂)
  refine Functor.exists_universalPair_of_local (p := forget F) h
    ClassicalLanglands.Bun.etaleTopology_le_fppfTopology (gluesHom_forget _)
    (R := Sieve.overEquiv _ R) hR fun i ↦ ?_
  have hi : R (SieveDescent.memberι i) := (Sieve.overEquiv_iff _ _).1 i.property
  obtain ⟨x, α, hα⟩ := h₁ _ hi.1
  obtain ⟨y, β, hβ⟩ := h₂ _ hi.2
  obtain ⟨c, f, g, hfg, hf, hu⟩ := hφ.exists_universalPair x y
  refine ⟨c, f ≫ α, g ≫ β, f.base, congrArg (f.base ≫ ·) hα.symm, ?_, hf, fun z u v w hw huv ↦ ?_⟩
  · change (f.base ≫ α.base) ≫ eqToHom h = g.base ≫ β.base
    rw [Category.assoc, hα, hβ, hfg]
    rfl
  obtain ⟨u', hu₁, hu₂⟩ := Functor.exists_lift_of_fibered (p := forget F) α u w
    ((congrArg (w ≫ ·) hα).trans hw)
  obtain ⟨v', hv₁, hv₂⟩ := Functor.exists_lift_of_fibered (p := forget F) β v w
    ((congrArg (w ≫ ·) hβ).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eqToHom h) hw).trans huv)))
  obtain ⟨m, ⟨hm₁, hm₂⟩, hm⟩ := hu z u' v' (hu₁.trans hv₁.symm)
  refine ⟨m, ⟨?_, ?_, ?_⟩, fun n ⟨h₁, h₂, h₃⟩ ↦ hm n ⟨?_, ?_⟩⟩
  · rw [← Category.assoc, hm₁, hu₂]
  · rw [← Category.assoc, hm₂, hv₂]
  · exact congr(($hm₁).base).trans hu₁
  · exact Functor.hom_ext_of_fibered (p := forget F) α (h₃.trans hu₁.symm)
      ((Category.assoc _ _ _).trans (h₁.trans hu₂.symm))
  · exact Functor.hom_ext_of_fibered (p := forget F) β
      ((congrArg (n.base ≫ ·) hfg.symm).trans (h₃.trans hv₁.symm))
      ((Category.assoc _ _ _).trans (h₂.trans hv₂.symm))

end IsQuotientStack

end AlgebraicGeometry
