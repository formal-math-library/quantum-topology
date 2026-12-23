/-
A bimodule category over a multifusion category that fixes the two regular restrictions is
free of rank one on one object from both sides.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FreeEndofunctors
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Simples
import Canon.Lemmas.BraidedDualizability.FreeBimodule
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CoreGenerators

/-!
# Endomorphisms of a loop that fix the point and the copoint

Let `C` be a multifusion category and `M` a `C`-`C`-bimodule category. If composing `M` after the
bimodule category of the unit `Vect → C`, free of rank one on the right, gives one free of rank
one on the right, then so is `M`; if composing it before one free of rank one on the left gives
one free of rank one on the left, a right generator may be chosen that generates on the left too.
The one-sided inverse that this produces in `C` is two-sided, as `C` has finitely many simples.

* `BraidedDualizability.LevelOne.exists_twoSided_generator`: the two-sided generator.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

section Generators

variable {k : Type u} [Field k]

/-- The underlying functors of an equivalence of centered bimodule categories are
equivalences. -/
theorem isEquivalence_toFunctor {A B : BrTensCat k} {C D : CentralAlg A B}
    {M N : CenteredBimod C D} (e : Bicategory.Equivalence M N) :
    e.hom.toHom.toBimoduleFunctor.toFunctor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk e.hom.toHom.toBimoduleFunctor.toFunctor
    e.inv.toHom.toBimoduleFunctor.toFunctor
    { hom := e.unit.hom.1
      inv := e.unit.inv.1
      hom_inv_id := congrArg Subtype.val e.unit.hom_inv_id
      inv_hom_id := congrArg Subtype.val e.unit.inv_hom_id }
    { hom := e.counit.hom.1
      inv := e.counit.inv.1
      hom_inv_id := congrArg Subtype.val e.counit.hom_inv_id
      inv_hom_id := congrArg Subtype.val e.counit.inv_hom_id }).isEquivalence_functor

variable {U V C : TensCat k}

variable (hC : ∃ h : Canon.IsAbelianCategory C.carrier,
  letI := h.abelian
  Canon.IsIndFiniteSemisimple k C.carrier)

include hC in
/-- If `M` is free of rank one on the right and its composite with a bimodule category free of
rank one on the left is free of rank one on the left, one object generates `M` on both sides. -/
theorem exists_twoSided_generator {M : BimodCatB C C} {N Q : BimodCatB C V}
    (c : BimodCatB.Composite M N Q) (p : M.carrier)
    [((MonoidalRightAction.curriedAction C.carrier M.carrier).flip.obj p).IsEquivalence]
    (q : N.carrier)
    [((MonoidalLeftAction.curriedAction C.carrier N.carrier).flip.obj q).IsEquivalence]
    (q' : Q.carrier)
    [((MonoidalLeftAction.curriedAction C.carrier Q.carrier).flip.obj q').IsEquivalence] :
    ∃ g : M.carrier,
      ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj g).IsEquivalence ∧
        ((MonoidalRightAction.curriedAction C.carrier M.carrier).flip.obj g).IsEquivalence := by
  obtain ⟨hab, hind⟩ := hC
  let := hab.abelian
  have := hind
  have := N.isLocallyPresentable
  have := C.isPrTensor.monoidalPreadditiveB
  have := C.isPrTensor.monoidalLinear
  obtain ⟨φ, hp⟩ := exists_isFreeOfType M p inferInstance
  let U := c.functor.functor
  have := isEquivalence_obj_generator c.isRelativeDeligneKellyProduct M.rightAction_bilinear
    N.leftAction_bilinear p
  let Rq := (MonoidalLeftAction.curriedAction C.carrier N.carrier).flip.obj q
  let Rq' := (MonoidalLeftAction.curriedAction C.carrier Q.carrier).flip.obj q'
  -- the generator of the composite comes from an object `a`, and a left inverse of it from `b`
  let n₀ := (U.obj p).objPreimage q'
  let a := Rq.objPreimage n₀
  let b := Rq'.objPreimage ((U.obj p).obj q)
  let eq' : (U.obj p).obj (a ⊙ₗ q) ≅ q' :=
    (U.obj p).mapIso (Rq.objObjPreimageIso n₀) ≪≫ (U.obj p).objObjPreimageIso q'
  obtain ⟨eb⟩ := hp.left_iso b
  let ε : φ b ⊗ a ≅ 𝟙_ C.carrier :=
    Rq.preimageIso ((U.obj p).preimageIso
      ((U.obj p).mapIso (αₗ (φ b) a q) ≪≫ (c.functor.balancing p (φ b) (a ⊙ₗ q)).symm ≪≫
        (U.flip.obj (a ⊙ₗ q)).mapIso eb.symm ≪≫
        (Functor.LeftLinear.μₗIso (U.flip.obj (a ⊙ₗ q)) b p).symm ≪≫
        (MonoidalLeftAction.actionLeft Q.carrier b).mapIso eq' ≪≫ Rq'.objObjPreimageIso _) ≪≫
      (λₗ q).symm)
  -- so `a` is invertible
  have : PreservesColimitsOfSize.{u, u} (tensorLeft (φ b)) :=
    C.isPrTensor.preservesColimits_tensorLeft _
  let i : tensorLeft a ⋙ tensorLeft (φ b) ≅ 𝟭 C.carrier :=
    (tensorLeftTensor (φ b) a).symm ≪≫ (curriedTensor C.carrier).mapIso ε ≪≫
      leftUnitorNatIso C.carrier
  have := TwoCells.isEquivalence_of_comp_iso k (tensorLeft (φ b)) (tensorLeft a) i
  have := Functor.isEquivalence_of_iso i.symm
  have : (tensorLeft a).IsEquivalence :=
    Functor.isEquivalence_of_comp_right (tensorLeft a) (tensorLeft (φ b))
  -- hence `p ⊙ᵣ a` is a generator on both sides
  let g : M.carrier := p ⊙ᵣ a
  let Rg := (MonoidalRightAction.curriedAction C.carrier M.carrier).flip.obj g
  have hRg : Rg.IsEquivalence := Functor.isEquivalence_of_iso
    (F := tensorLeft a ⋙ (MonoidalRightAction.curriedAction C.carrier M.carrier).flip.obj p)
    (NatIso.ofComponents (fun d => αᵣ p a d) fun f =>
      by
        change p ⊴ᵣ (a ◁ f) ≫ _ = _ ≫ (p ⊙ᵣ a) ⊴ᵣ f
        rw [MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id])
  refine ⟨g, ?_, hRg⟩
  have := isEquivalence_obj_generator c.isRelativeDeligneKellyProduct M.rightAction_bilinear
    N.leftAction_bilinear g
  let L := U.flip.obj q
  have : L.IsEquivalence :=
    have : (Rg ⋙ L).IsEquivalence := Functor.isEquivalence_of_iso (F := Rq ⋙ U.obj g)
      (NatIso.ofComponents (fun d => (c.functor.balancing g d q).symm) fun {d d'} f => by
        have h : (U.map (g ⊴ᵣ f)).app q ≫ (c.functor.balancing g d' q).hom =
            (c.functor.balancing g d q).hom ≫ (U.obj g).map (f ⊵ₗ q) := by
          simpa [U] using c.functor.balancing_naturality (𝟙 g) f (𝟙 q)
        change (U.obj g).map (f ⊵ₗ q) ≫ (c.functor.balancing g d' q).inv =
          (c.functor.balancing g d q).inv ≫ (U.map (g ⊴ᵣ f)).app q
        exact (Iso.comp_inv_eq _).2
          ((Category.assoc _ _ _).trans (((Iso.inv_comp_eq _).2 h))).symm)
    Functor.isEquivalence_of_comp_left Rg L
  let r : L.obj g ≅ q' := c.functor.balancing p a q ≪≫ eq'
  have : ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj g ⋙ L).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := Rq')
      ((MonoidalLeftAction.curriedAction C.carrier Q.carrier).flip.mapIso r.symm ≪≫
        NatIso.ofComponents (fun x => Functor.LeftLinear.μₗIso L x g) fun f =>
          Functor.LaxLeftLinear.μₗ_naturality_left L f g)
  exact Functor.isEquivalence_of_comp_right _ L

end Generators

end BraidedDualizability.LevelOne
