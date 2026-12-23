/-
Centered bimodule categories between central algebras that separate an endomorphism of a unit.
-/
import Canon.PrTensor.Centered

/-!
# Centrings that separate endomorphisms of units

* `BraidedDualizability.composite_map_unit`: in a composite, an endomorphism of the unit of the
  source killed by the first factor stays killed on the left, and one taken to the identity by
  the second factor stays so on the right.
* `BraidedDualizability.isZero_of_centering_target`,
  `BraidedDualizability.isZero_of_centering_source`: a centered bimodule category between a
  central algebra that identifies two endomorphisms and one that sends them to zero and to the
  identity is zero.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

variable {X Y : BrTensCat k} {C : CentralAlg X Y} {D : CentralAlg Y X} {E : CentralAlg X X}

/-- An endomorphism of the unit of the source killed by the first factor is killed on the left by a
composite; one that the second factor takes to the identity on the right is taken there to the
identity by the composite. -/
theorem composite_map_unit (c : CentralAlg.Composite C D E) {s : 𝟙_ X.carrier ⟶ 𝟙_ X.carrier}
    (hC : (C.functor.map (Prod.mkHom s (𝟙 (𝟙_ Y.bop.carrier)))).f = 0)
    (hD : (D.functor.map
      (Prod.mkHom (𝟙 (𝟙_ Y.carrier)) (s : 𝟙_ X.bop.carrier ⟶ 𝟙_ X.bop.carrier))).f = 𝟙 _) :
    (E.functor.map (Prod.mkHom s (𝟙 (𝟙_ X.bop.carrier)))).f = 0 ∧
      (E.functor.map
        (Prod.mkHom (𝟙 (𝟙_ X.carrier)) (s : 𝟙_ X.bop.carrier ⟶ 𝟙_ X.bop.carrier))).f = 𝟙 _ := by
  let p : X.carrier × X.bop.carrier := (𝟙_ X.carrier, 𝟙_ X.bop.carrier)
  have el := c.centralIso.hom.naturality
    (Prod.mkHom s (𝟙 (𝟙_ X.bop.carrier)) : p ⟶ p)
  have er := c.centralIso.hom.naturality
    (Prod.mkHom (𝟙 (𝟙_ X.carrier)) (s : 𝟙_ X.bop.carrier ⟶ 𝟙_ X.bop.carrier) : p ⟶ p)
  constructor
  · refine (cancel_epi (c.centralIso.hom.app p)).1 ?_
    refine el.symm.trans ?_
    have := (c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 (D.right.obj p.2).1).1
    have hz : (Functor.uncurry.obj c.balanced.functor).map
        (Prod.mkHom ((C.left.map s).f) ((D.right.map (𝟙 p.2)).f)) = 0 := by
      have h : (C.left.map s).f = 0 := hC
      change (c.balanced.functor.map (C.left.map s).f).app _ ≫ _ = 0
      rw [h]
      have h0 := (c.balanced.functor.flip.obj (D.right.obj p.2).1).map_zero
        (C.left.obj p.1).1 (C.left.obj p.1).1
      change (c.balanced.functor.map 0).app _ = 0 at h0
      rw [h0, zero_comp]
    exact (congrArg (fun t => t ≫ _) hz).trans (zero_comp.trans comp_zero.symm)
  · refine (cancel_epi (c.centralIso.hom.app p)).1 ?_
    refine er.symm.trans ?_
    have h : (D.right.map (s : 𝟙_ X.bop.carrier ⟶ 𝟙_ X.bop.carrier)).f = 𝟙 _ := hD
    have hz : (Functor.uncurry.obj c.balanced.functor).map
        (Prod.mkHom ((C.left.map (𝟙 p.1)).f) ((D.right.map s).f)) = 𝟙 _ := by
      rw [h, CategoryTheory.Functor.map_id C.left]
      exact (Functor.uncurry.obj c.balanced.functor).map_id _
    exact (congrArg (fun t => t ≫ _) hz).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

variable {C' D' : CentralAlg X X}

/-- If two images of one endomorphism agree in the source and are zero and the identity in the
target, a centered bimodule category is zero. -/
theorem isZero_of_centering_target (M : CenteredBimod C' D')
    {p : X.carrier × X.bop.carrier} {f g : p ⟶ p}
    (hC : (C'.functor.map f).f = (C'.functor.map g).f) (hf : (D'.functor.map f).f = 0)
    (hg : (D'.functor.map g).f = 𝟙 _) (i : (D'.functor.obj p).1 ≅ 𝟙_ D'.carrier)
    (m : M.carrier) : IsZero m := by
  have ef := M.centering_naturality f (𝟙 m)
  have eg := M.centering_naturality g (𝟙 m)
  rw [hC] at ef
  have e := (cancel_epi (M.centering p m).hom).1 (ef.symm.trans eg)
  rw [hf, hg] at e
  have := (M.toBimodCatB.rightAction_bilinear.2 m).1
  have h0 : (𝟙 m ⊙ᵣₘ (0 : (D'.functor.obj p).1 ⟶ (D'.functor.obj p).1)) = 0 := by
    rw [MonoidalRightAction.id_actionHom]
    exact ((MonoidalRightAction.curriedAction D'.carrier M.carrier).flip.obj m).map_zero _ _
  rw [h0, MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHomRight_id] at e
  exact (((IsZero.iff_id_eq_zero _).2 e.symm).of_iso
    ((((MonoidalRightAction.curriedAction D'.carrier M.carrier).flip.obj m).mapIso i) ≪≫
      MonoidalRightAction.actionUnitIso m).symm)

/-- If two images of one endomorphism agree in the target and are zero and the identity in the
source, a centered bimodule category is zero. -/
theorem isZero_of_centering_source (M : CenteredBimod C' D')
    {p : X.carrier × X.bop.carrier} {f g : p ⟶ p}
    (hD : (D'.functor.map f).f = (D'.functor.map g).f) (hf : (C'.functor.map f).f = 0)
    (hg : (C'.functor.map g).f = 𝟙 _) (i : (C'.functor.obj p).1 ≅ 𝟙_ C'.carrier)
    (m : M.carrier) : IsZero m := by
  have ef := M.centering_naturality f (𝟙 m)
  have eg := M.centering_naturality g (𝟙 m)
  rw [hD] at ef
  have e := (cancel_mono (M.centering p m).hom).1 (ef.trans eg.symm)
  rw [hf, hg] at e
  have := (M.toBimodCatB.leftAction_bilinear.2 m).1
  have h0 : ((0 : (C'.functor.obj p).1 ⟶ (C'.functor.obj p).1) ⊙ₗₘ 𝟙 m) = 0 := by
    rw [MonoidalLeftAction.actionHom_id]
    exact ((MonoidalLeftAction.curriedAction C'.carrier M.carrier).flip.obj m).map_zero _ _
  rw [h0, MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft] at e
  exact (((IsZero.iff_id_eq_zero _).2 e.symm).of_iso
    ((((MonoidalLeftAction.curriedAction C'.carrier M.carrier).flip.obj m).mapIso i) ≪≫
      MonoidalLeftAction.actionUnitIso m).symm)

end BraidedDualizability
