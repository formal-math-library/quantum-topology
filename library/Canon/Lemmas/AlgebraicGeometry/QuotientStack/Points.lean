import Canon.AlgebraicGeometry.Stack.Quotient
import Canon.Lemmas.CategoryTheory.FiberedCategory.TotalCategory

/-!
# Points of quotient stacks

Let a group scheme `G` act on a scheme `X`. A point of `X` over a scheme `T` gives an object of the
quotient stack over `T`. The morphisms between these objects are the points of `G` that take one
point of `X` to the other. The product of a point over `T` with the universal point, that is, the
fibre product of `T` and `X` over the quotient stack, is the product of `T` and `G`.

## Main definitions

* `AlgebraicGeometry.ActionPoint.total x`: a point of `X`, as an object of the prestack of action
  groupoids.

## Main results

* `AlgebraicGeometry.ActionPoint.comp_val`: the composition of morphisms.
* `AlgebraicGeometry.IsQuotientStack.nonempty_isLimit`: the product with the universal point.
-/

open CategoryTheory Bicategory Limits Opposite CartesianMonoidalCategory MonoidalCategory
open Pseudofunctor.CoGrothendieck
open scoped MonObj

noncomputable section

universe w u

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]

namespace ActionPoint

theorem eqToHom_val {T : Over S} {x y : ActionPoint.{w} G X T} (h : x = y) :
    (eqToHom h : x ⟶ y).1 = 1 := by
  subst h
  rfl

variable {a b c : ∫ᶜ (actionPrestack.{w} G X)}

/-- The point of the group that an identity is given by. -/
theorem id_val (a : ∫ᶜ (actionPrestack.{w} G X)) : (𝟙 a : a ⟶ a).fiber.1 = 1 :=
  eqToHom_val.{w} (x := .of a.fiber.point.down) (y := .of (𝟙 a.base ≫ a.fiber.point.down))
    (by rw [Category.id_comp])

/-- The point of the group that a composite is given by. -/
theorem comp_val (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).fiber.1 = (f.base ≫ g.fiber.1) * f.fiber.1 := by
  have h : (((actionPrestack.{w} G X).mapComp g.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app
      c.fiber).1 = 1 :=
    eqToHom_val.{w} (x := .of (f.base ≫ g.base ≫ c.fiber.point.down))
      (y := .of ((f.base ≫ g.base) ≫ c.fiber.point.down)) (by rw [Category.assoc])
  refine (congrArg (· * f.fiber.1) (congrArg (· * (f.base ≫ g.fiber.1)) h)).trans ?_
  rw [one_mul]

theorem total_hom_ext {f g : a ⟶ b} (h : f.base = g.base) (h' : f.fiber.1 = g.fiber.1) :
    f = g := by
  obtain ⟨f₁, f₂⟩ := f
  obtain ⟨g₁, g₂⟩ := g
  obtain rfl : f₁ = g₁ := h
  exact congrArg (Hom.mk f₁) (Subtype.ext h')

variable {T : Over S} (x : T ⟶ X)

/-- A point of the space, as an object of the prestack of action groupoids. -/
abbrev total : ∫ᶜ (actionPrestack.{w} G X) := ⟨T, .of x⟩

/-- The projection from the product of `T` and `G` to a point over `T`. -/
abbrev totalFst : total.{w} (G := G) (fst T G ≫ x) ⟶ total x := ⟨fst T G, ⟨1, one_smul _ _⟩⟩

/-- The projection from the product of `T` and `G` to the universal point: it translates the point
over `T`. -/
abbrev totalSnd : total.{w} (G := G) (fst T G ≫ x) ⟶ total (𝟙 X) :=
  ⟨snd T G • (fst T G ≫ x), ⟨snd T G, (Category.comp_id _).symm⟩⟩

/-- The product of a point over `T` with the universal point is the product of `T` and `G`. -/
theorem nonempty_isLimit :
    Nonempty (IsLimit (BinaryFan.mk (totalFst.{w} (G := G) x) (totalSnd x))) := by
  rw [BinaryFan.nonempty_isLimit_iff]
  rintro ⟨Z, z⟩ ⟨f, g, hg⟩ ⟨f', g', hg'⟩
  change g • z.point.down = f ≫ x at hg
  change g' • z.point.down = f' ≫ 𝟙 X at hg'
  have h₁ : lift f (g' * g⁻¹) ≫ (snd T G • (fst T G ≫ x)) = f' := by
    rw [ModObj.comp_smul, lift_snd, lift_fst_assoc, ← hg, smul_smul, inv_mul_cancel_right, hg',
      Category.comp_id]
  refine ⟨⟨lift f (g' * g⁻¹), ⟨g, hg.trans (lift_fst_assoc _ _ _).symm⟩⟩,
    ⟨total_hom_ext (lift_fst _ _) ?_, total_hom_ext h₁ ?_⟩, fun m ⟨h₂, h₃⟩ ↦ ?_⟩
  · rw [comp_val]
    exact (congrArg (· * g) (MonObj.comp_one _)).trans (one_mul g)
  · rw [comp_val]
    exact (congrArg (· * g) (lift_snd f (g' * g⁻¹))).trans (inv_mul_cancel_right g' g)
  · have h₄ := (comp_val m (totalFst x)).symm.trans congr(($h₂).fiber.1)
    have h₅ := (comp_val m (totalSnd x)).symm.trans congr(($h₃).fiber.1)
    have h₆ : m.fiber.1 = g := ((congrArg (· * m.fiber.1) (MonObj.comp_one m.base)).trans
      (one_mul _)).symm.trans h₄
    refine total_hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) h₆
    · exact congr(($h₂).base).trans (lift_fst _ _).symm
    · refine Eq.trans ?_ (lift_snd f (g' * g⁻¹)).symm
      rw [h₆] at h₅
      exact eq_mul_inv_iff_mul_eq.2 h₅

end ActionPoint

namespace IsQuotientStack

open ActionPoint

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, max u w}}
  {φ : Pseudofunctor.StrongTrans (actionPrestack.{w} G X) F} (hφ : IsQuotientStack φ)

include hφ

theorem isFiberedInGroupoids_forget : (forget F).IsFiberedInGroupoids :=
  Pseudofunctor.CoGrothendieck.isFiberedInGroupoids_forget hφ.isGroupoid

theorem full_map : (map φ).Full :=
  Pseudofunctor.CoGrothendieck.full_map φ fun T ↦ hφ.full T.as.unop

theorem faithful_map : (map φ).Faithful :=
  Pseudofunctor.CoGrothendieck.faithful_map φ fun T ↦ hφ.faithful T.as.unop

/-- Every object over `T` is locally given by a point of the space. -/
theorem exists_hom_total (b : ∫ᶜ F) : ∃ R ∈ (Scheme.etaleTopology.over S) b.base,
    ∀ ⦃T : Over S⦄ (f : T ⟶ b.base), R f →
      ∃ (x : T ⟶ X) (m : (map φ).obj (total x) ⟶ b), m.base = f := by
  obtain ⟨R, hR, h⟩ := hφ.locally_exists b.base b.fiber
  refine ⟨R, hR, fun T f hf ↦ ?_⟩
  obtain ⟨x, ⟨e⟩⟩ := h f hf
  exact ⟨x, ⟨f, e.hom⟩, rfl⟩

/-- The fibre product of `T` and `X` over the quotient stack, for a point of `X` over `T`, is the
product of `T` and `G`. -/
theorem nonempty_isLimit {T : Over S} (x : T ⟶ X) : Nonempty (IsLimit (BinaryFan.mk
    ((map φ).map (totalFst.{w} (G := G) x)) ((map φ).map (totalSnd x)))) :=
  have := hφ.full_map
  have := hφ.faithful_map
  BinaryFan.nonempty_isLimit_map (map φ)
    (fun f ↦ ⟨_, nonempty_iso_map_obj φ hφ.isGroupoid f⟩) (ActionPoint.nonempty_isLimit x)

end IsQuotientStack

end AlgebraicGeometry
