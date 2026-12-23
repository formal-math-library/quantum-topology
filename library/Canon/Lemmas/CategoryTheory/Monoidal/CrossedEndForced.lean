/-
The structure of the end of crossed relations is forced by its projections.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedRelation
import Mathlib.Data.ZMod.Basic

/-!
# The end of crossed relations and the conventions of braiding and twist

Crossed relations over a commutative group are braided without symmetry and have a nontrivial
twist.  An end of them whose projections are the pairs `(a y, y)` with `y` of degree `d` has the
structure of `AbelianCrossedRel.fullEnd`: the antipode inverts degree and element and the ribbon
morphism multiplies the element by the degree, not by its inverse.

## Main results

* `CategoryTheory.AbelianCrossedRel.hom_ext_degreeGraph`, `hom_ext_degreeGraph₂`.
* `CategoryTheory.AbelianCrossedRel.fullEnd_forced`.
* `CategoryTheory.AbelianCrossedRel.fullEnd_ribbon_ne_inv`, `fullEnd_antipode_ne_id`,
  `braiding_ne_inv`.
-/

open CategoryTheory MonoidalCategory RibbonCategory

namespace CategoryTheory.AbelianCrossedRel

variable {A : Type} [CommGroup A]

/-- The projections of the end are jointly monic. -/
theorem hom_ext_degreeGraph {M : AbelianCrossedRel A} {r s : M ⟶ fullObj A}
    (h : ∀ X, r ≫ degreeGraph X = s ≫ degreeGraph X) : r = s := by
  ext m ⟨d, a⟩
  have e := congrArg (fun t : M ⟶ orbit d ⊗ (orbit d)ᘁ => t.val.rel m (a, (1 : A))) (h (orbit d))
  simp at e
  exact e

/-- The pairs of projections of the end are jointly monic. -/
theorem hom_ext_degreeGraph₂ {M : AbelianCrossedRel A} {r s : M ⟶ fullObj A ⊗ fullObj A}
    (h : ∀ X Y, r ≫ (degreeGraph X ⊗ₘ degreeGraph Y) = s ≫ (degreeGraph X ⊗ₘ degreeGraph Y)) :
    r = s := by
  ext m ⟨⟨d, a⟩, e', b⟩
  have e := congrArg (fun t : M ⟶ (orbit d ⊗ (orbit d)ᘁ) ⊗ (orbit e' ⊗ (orbit e')ᘁ) =>
    t.val.rel m ((a, (1 : A)), (b, (1 : A)))) (h (orbit d) (orbit e'))
  simp at e
  exact e

/-- An end of crossed relations projected by the pairs `(a y, y)` with `y` of degree `d` has the
product, unit, coproduct, antipode and ribbon morphism of `fullEnd`. -/
theorem fullEnd_forced (E : LyubashenkoEnd (AbelianCrossedRel A)) (i : E.obj ≅ fullObj A)
    (hi : ∀ X, i.inv ≫ E.π X = degreeGraph X) :
    (i.inv ⊗ₘ i.inv) ≫ E.mul ≫ i.hom = (fullEnd A).mul ∧
      E.one ≫ i.hom = (fullEnd A).one ∧
      i.inv ≫ E.comul ≫ (i.hom ⊗ₘ i.hom) = (fullEnd A).comul ∧
      i.inv ≫ E.antipode ≫ i.hom = (fullEnd A).antipode ∧
      i.inv ≫ E.ribbon.hom ≫ i.hom = (fullEnd A).ribbon.hom := by
  have hπ : ∀ X, i.hom ≫ degreeGraph X = E.π X := fun X => by rw [← hi X, i.hom_inv_id_assoc]
  refine ⟨hom_ext_degreeGraph fun X => ?_, hom_ext_degreeGraph fun X => ?_,
    hom_ext_degreeGraph₂ fun X Y => ?_, hom_ext_degreeGraph fun X => ?_,
    hom_ext_degreeGraph fun X => ?_⟩
  · simp only [Category.assoc, hπ, E.mul_π, MonoidalCategory.tensorHom_comp_tensorHom_assoc, hi]
    exact ((fullEnd A).mul_π X).symm
  · rw [Category.assoc, hπ, E.one_π]
    exact ((fullEnd A).one_π X).symm
  · simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hπ, E.comul_π]
    rw [reassoc_of% (hi (X ⊗ Y))]
    exact ((fullEnd A).comul_π X Y).symm
  · refine (cancel_mono ((BalancedCategory.twist X).inv ▷ Xᘁ ≫ (β_ Xᘁ X).inv)).1 ?_
    have hc : ∀ {W : AbelianCrossedRel A} (r s : W ⟶ Xᘁ ⊗ X),
        r ≫ Xᘁ ◁ canonicalPivotal X = s ≫ Xᘁ ◁ canonicalPivotal X → r = s := fun {W} r s h => by
      ext w ⟨x, y⟩
      have q := congrArg (fun t : W ⟶ Xᘁ ⊗ (Xᘁ)ᘁ => t.val.rel w (x, y)) h
      simp at q
      exact q
    refine hc _ _ ?_
    have e := E.antipode_π X
    simp only [Category.assoc] at e ⊢
    rw [reassoc_of% (hπ X), e, hi]
    exact ((fullEnd A).antipode_π X).symm.trans (Category.assoc _ _ _).symm
  · rw [Category.assoc, Category.assoc, hπ, E.ribbon_π, reassoc_of% (hi X)]
    exact ((fullEnd A).ribbon_π X).symm

/-- The ribbon morphism of the end is not its inverse. -/
theorem fullEnd_ribbon_ne_inv :
    (fullEnd (Multiplicative (ZMod 3))).ribbon.hom ≠
      (fullEnd (Multiplicative (ZMod 3))).ribbon.inv := by
  intro h
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have e := congrArg (fun t : fullObj (Multiplicative (ZMod 3)) ⟶
    fullObj (Multiplicative (ZMod 3)) => t.val.rel (g, 1) (g, g)) h
  simp [fullEnd, g] at e
  revert e
  decide

/-- The antipode of the end is not the identity. -/
theorem fullEnd_antipode_ne_id :
    (fullEnd (Multiplicative (ZMod 3))).antipode ≠ 𝟙 _ := by
  intro h
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have e := congrArg (fun t : fullObj (Multiplicative (ZMod 3)) ⟶
    fullObj (Multiplicative (ZMod 3)) => t.val.rel (g, g) (g, g)) h
  simp [fullEnd, g] at e
  revert e
  decide

/-- The braiding of crossed relations is not symmetric. -/
theorem braiding_ne_inv :
    (β_ (orbit (Multiplicative.ofAdd (1 : ZMod 3)))
        (orbit (Multiplicative.ofAdd (1 : ZMod 3)))).hom ≠
      (β_ (orbit (Multiplicative.ofAdd (1 : ZMod 3)))
        (orbit (Multiplicative.ofAdd (1 : ZMod 3)))).inv := by
  intro h
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have e := congrArg (fun t : orbit g ⊗ orbit g ⟶ orbit g ⊗ orbit g =>
    t.val.rel (((1 : Multiplicative (ZMod 3)), (1 : Multiplicative (ZMod 3))))
      ((g, (1 : Multiplicative (ZMod 3))))) h
  simp [g] at e

end CategoryTheory.AbelianCrossedRel
