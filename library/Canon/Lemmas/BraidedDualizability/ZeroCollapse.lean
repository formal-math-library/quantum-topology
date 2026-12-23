/-
Centered bimodules over a zero algebra, and relative products with a zero factor.
-/
import Canon.PrTensor.CenteredComposite
import Canon.PrTensor.HComposite
import Canon.Lemmas.PrTensor.CenteredZero
import Canon.Lemmas.PrTensor.ZeroCentral
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Collapse of centered bimodules

* `BraidedDualizability.isZero_of_isZero_tensorUnit_right`: a centered bimodule into a central
  algebra with zero unit has only zero objects.
* `BraidedDualizability.isZero_of_forall_isZero_pure`: a category presented as a relative
  Deligne–Kelly product all of whose pure objects vanish has only zero objects.
* `BraidedDualizability.isZero_of_composite_left`,
  `BraidedDualizability.isZero_of_composite_right`,
  `BraidedDualizability.isZero_of_hcomposite_left`: composites with a zero factor vanish.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

/-- A centered bimodule category whose right algebra has zero unit has only zero objects:
`m ≅ m ⊙ᵣ 𝟙` and the right action is additive in the algebra. -/
theorem isZero_of_isZero_tensorUnit_right {A B : BrTensCat k} {C D : CentralAlg A B}
    (M : CenteredBimod C D) (h : IsZero (𝟙_ D.carrier)) (m : M.carrier) : IsZero m := by
  have := (M.toBimodCatB.rightAction_bilinear.2 m).1
  have hz := ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).map_isZero h
  exact hz.of_iso (ρᵣ m).symm

/-- A centered bimodule category whose left algebra has zero unit has only zero objects. -/
theorem isZero_of_isZero_tensorUnit_left {A B : BrTensCat k} {C D : CentralAlg A B}
    (M : CenteredBimod C D) (h : IsZero (𝟙_ C.carrier)) (m : M.carrier) : IsZero m := by
  have := (M.toBimodCatB.leftAction_bilinear.2 m).1
  have hz := ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).map_isZero h
  exact hz.of_iso (λₗ m).symm

/-- If all objects `m ⊠ n` of a relative Deligne–Kelly product are zero objects, so is every
object of it: the identity and zero transformations agree on them. -/
theorem isZero_of_forall_isZero_pure {R : Type (u + 1)} [Category.{u} R] [MonoidalCategory R]
    {M N Q : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
    [Category.{u} N] [Preadditive N] [Linear k N] [Category.{u} Q] [Preadditive Q] [Linear k Q]
    [MonoidalRightAction R M] [MonoidalLeftAction R N] [IsLocallyPresentable.{u} Q]
    {b : TensorCat.BalancedFunctor k R M N Q} (h : IsRelativeDeligneKellyProduct k b)
    (hz : ∀ (m : M) (n : N), IsZero ((b.functor.obj m).obj n)) (q : Q) : IsZero q := by
  have hid : IsCocontinuousLinear k (𝟭 Q) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have e : 𝟙 (𝟭 Q) = 0 := h.natTrans_ext hid hid _ _ fun m n => (hz m n).eq_of_src _ _
  exact (IsZero.iff_id_eq_zero q).2 (congrArg (fun t => NatTrans.app t q) e)

/-- A composite along a central algebra whose first factor has only zero objects has only
zero objects. -/
theorem isZero_of_composite_left {A B : BrTensCat k} {C D E : CentralAlg A B}
    {M : CenteredBimod C D} {N : CenteredBimod D E} {Q : CenteredBimod C E}
    (c : CenteredBimod.Composite M N Q) (h : ∀ m : M.carrier, IsZero m) (q : Q.carrier) :
    IsZero q := by
  have := Q.toBimodCatB.isLocallyPresentable
  refine isZero_of_forall_isZero_pure c.toComposite.isRelativeDeligneKellyProduct
    (fun m n => ?_) q
  have := (c.toComposite.functor.isRightExactBilinear.2 n).1
  exact (c.toComposite.functor.functor.flip.obj n).map_isZero (h m)

/-- A composite along a central algebra whose second factor has only zero objects has only
zero objects. -/
theorem isZero_of_composite_right {A B : BrTensCat k} {C D E : CentralAlg A B}
    {M : CenteredBimod C D} {N : CenteredBimod D E} {Q : CenteredBimod C E}
    (c : CenteredBimod.Composite M N Q) (h : ∀ n : N.carrier, IsZero n) (q : Q.carrier) :
    IsZero q := by
  have := Q.toBimodCatB.isLocallyPresentable
  refine isZero_of_forall_isZero_pure c.toComposite.isRelativeDeligneKellyProduct
    (fun m n => ?_) q
  have := (c.toComposite.functor.isRightExactBilinear.1 m).1
  exact (c.toComposite.functor.functor.obj m).map_isZero (h n)

section HComposite

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃}
  {CC DD : CentralAlg A₁ A₃} {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q : CenteredBimod CC DD}

/-- A composite along an object whose first factor has only zero objects has only zero
objects. -/
theorem isZero_of_hcomposite_left (c : CenteredBimod.HComposite M N cC cD Q)
    (h : ∀ m : M.carrier, IsZero m) (q : Q.carrier) : IsZero q := by
  have := Q.toBimodCatB.isLocallyPresentable
  refine isZero_of_forall_isZero_pure c.isRelativeDeligneKellyProduct (fun m n => ?_) q
  have := (c.functor.isRightExactBilinear.2 n).1
  exact (c.functor.functor.flip.obj n).map_isZero (h m)

/-- A composite along an object whose second factor has only zero objects has only zero
objects. -/
theorem isZero_of_hcomposite_right (c : CenteredBimod.HComposite M N cC cD Q)
    (h : ∀ n : N.carrier, IsZero n) (q : Q.carrier) : IsZero q := by
  have := Q.toBimodCatB.isLocallyPresentable
  refine isZero_of_forall_isZero_pure c.isRelativeDeligneKellyProduct (fun m n => ?_) q
  have := (c.functor.isRightExactBilinear.1 m).1
  exact (c.functor.functor.obj m).map_isZero (h n)

end HComposite

/-- A centered bimodule category equivalent to one with only zero objects has only zero
objects. -/
theorem isZero_of_equivalence {A B : BrTensCat k} {C D : CentralAlg A B}
    {M N : CenteredBimod C D} (e : Bicategory.Equivalence M N)
    (h : ∀ m : M.carrier, IsZero m) (n : N.carrier) : IsZero n := by
  have := e.hom.toHom.toBimoduleFunctor.isRightExactLinear.1
  have hz : IsZero (e.hom.toHom.toBimoduleFunctor.toFunctor.obj
      (e.inv.toHom.toBimoduleFunctor.toFunctor.obj n)) :=
    e.hom.toHom.toBimoduleFunctor.toFunctor.map_isZero (h _)
  let F := e.hom.toHom.toBimoduleFunctor.toFunctor
  let G := e.inv.toHom.toBimoduleFunctor.toFunctor
  have i : F.obj (G.obj n) ≅ n :=
    { hom := e.counit.hom.1.app n
      inv := e.counit.inv.1.app n
      hom_inv_id := congrArg (fun t => t.1.app n) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.1.app n) e.counit.inv_hom_id }
  exact hz.of_iso i.symm

end BraidedDualizability
