import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Pi.Basic

/-!
# A category that splits along a family of adjunctions

If the left adjoints of a family of adjunctions have invertible units, the right adjoints
preserve coproducts, kill the images of the other left adjoints and jointly reflect isomorphisms,
then the right adjoints are jointly an equivalence with the product.

## Main results

* `CategoryTheory.Functor.isEquivalence_pi'_of_adjunctions`
-/

namespace CategoryTheory

open Limits

variable {C : Type*} [Category C] {D : Type*} [Category D] {I : Type*}

/-- An injection into a coproduct all whose other terms are initial is an isomorphism. -/
theorem Limits.isIso_cofan_inj_of_isInitial {f : I → C} {c : Cofan f} (hc : IsColimit c) (j : I)
    (h : ∀ i, i ≠ j → Nonempty (IsInitial (f i))) : IsIso (c.inj j) := by
  classical
  refine ⟨Cofan.IsColimit.desc hc fun i =>
    if e : i = j then eqToHom (congrArg f e) else (h i e).some.to _, by simp, ?_⟩
  refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
  by_cases e : i = j
  · subst e
    simp
  · exact (h i e).some.hom_ext _ _

variable [HasCoproductsOfShape I D]

/-- **A family of adjunctions with orthogonal images and jointly conservative right adjoints splits
a category into a product.** -/
theorem Functor.isEquivalence_pi'_of_adjunctions (l : I → C ⥤ D) (r : I → D ⥤ C)
    (adj : ∀ i, l i ⊣ r i) [∀ i, PreservesColimitsOfShape (Discrete I) (r i)]
    (hunit : ∀ i c, IsIso ((adj i).unit.app c))
    (hzero : ∀ i j, i ≠ j → ∀ c, Nonempty (IsInitial ((r j).obj ((l i).obj c))))
    (hcons : ∀ {x y : D} (f : x ⟶ y), (∀ i, IsIso ((r i).map f)) → IsIso f) :
    (Functor.pi' r).IsEquivalence := by
  let e : ∀ (c : I → C) (d : D),
      ((∐ fun i => (l i).obj (c i)) ⟶ d) ≃ (c ⟶ (Functor.pi' r).obj d) := fun c d =>
    { toFun := fun g i => (adj i).homEquiv _ _ (Sigma.ι (fun i => (l i).obj (c i)) i ≫ g)
      invFun := fun g => Sigma.desc fun i => ((adj i).homEquiv _ _).symm (g i)
      left_inv := fun g => Sigma.hom_ext _ _ fun i => by simp
      right_inv := fun g => funext fun i => by
        simp only [Sigma.ι_desc]
        exact ((adj i).homEquiv _ _).apply_symm_apply (g i) }
  have he : ∀ (c : I → C) (d d' : D) (g : d ⟶ d') (h : (∐ fun i => (l i).obj (c i)) ⟶ d),
      e c d' (h ≫ g) = e c d h ≫ (Functor.pi' r).map g := fun c d d' g h => funext fun i =>
    (congrArg ((adj i).homEquiv _ _) (Category.assoc _ _ _).symm).trans
      ((adj i).homEquiv_naturality_right _ _)
  let a : Adjunction.leftAdjointOfEquiv e he ⊣ Functor.pi' r :=
    Adjunction.adjunctionOfEquivLeft e he
  have ha : ∀ c i, IsIso ((a.unit.app c) i) := fun c i => by
    have h₀ : (a.unit.app c) i = (adj i).homEquiv _ _
        (Sigma.ι (fun i => (l i).obj (c i)) i) := by
      refine congrArg ((adj i).homEquiv _ _) ?_
      exact Category.comp_id _
    have := hunit i (c i)
    have := isIso_cofan_inj_of_isInitial
      (isColimitCofanMkObjOfIsColimit (r i) _ _
        (coproductIsCoproduct fun i => (l i).obj (c i))) i fun j hj => hzero j i hj _
    rw [h₀, Adjunction.homEquiv_unit]
    exact IsIso.comp_isIso' (hunit i (c i)) this
  have hu : IsIso a.unit := by
    have : ∀ c, IsIso (a.unit.app c) := fun c => (isIso_pi_iff _).2 (ha c)
    exact NatIso.isIso_of_isIso_app _
  have hc : IsIso a.counit := by
    have : ∀ d, IsIso (a.counit.app d) := fun d => hcons _ fun i => by
      have : IsIso ((a.unit.app ((Functor.pi' r).obj d)) i) := ha _ i
      have h := congrFun (a.right_triangle_components d) i
      rw [Pi.comp_apply] at h
      exact (congrArg IsIso (IsIso.eq_inv_of_hom_inv_id h)).mpr IsIso.inv_isIso
    exact NatIso.isIso_of_isIso_app _
  exact a.toEquivalence.isEquivalence_inverse

end CategoryTheory
