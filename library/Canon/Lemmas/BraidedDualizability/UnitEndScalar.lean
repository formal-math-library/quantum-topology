/-
Endomorphisms of the unit of a braided tensor category that has an equivalence with the vector
spaces.
-/
import Canon.Lemmas.BraidedDualizability.BilinearBalancing
import Canon.Lemmas.BraidedDualizability.ZeroCollapse
import Canon.Lemmas.PrTensor.BalancedExtension
import Canon.Lemmas.PrTensor.CentralLeftAction
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.PrTensor.RegularAlgebra

/-!
# Endomorphisms of units across composites over the vector spaces

* `BraidedDualizability.congr_of_composite_vect`: what a composite over the vector spaces
  identifies, every cocontinuous bilinear functor identifies.
* `BraidedDualizability.exists_functor_not_isZero_of_invertible`: a central algebra of the
  vector spaces with an invertible centered bimodule to the regular one has a cocontinuous
  linear functor to the vector spaces that does not vanish at the unit.
* `BraidedDualizability.exists_smul_of_composites`: if `C ⊠ D` over the vector spaces has the
  same action of `r` from the left and from the right and `D ⊠ C` has an invertible centered
  bimodule to the regular central algebra of the vector spaces, then `r` acts on `C` by a
  scalar.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open Functor.LaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

/-- Two pairs of morphisms with the same image in a composite of central algebras over the
vector spaces have the same image under every cocontinuous bilinear functor into a locally
presentable category. -/
theorem congr_of_composite_vect {A X : BrTensCat k} {C : CentralAlg A (BrTensCat.vect k)}
    {D : CentralAlg (BrTensCat.vect k) X} {E : CentralAlg A X} (c : CentralAlg.Composite C D E)
    {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] {H : C.carrier ⥤ D.carrier ⥤ L}
    (hH : IsCocontinuousBilinear k H) {m m' : C.carrier} {n n' : D.carrier} {f f' : m ⟶ m'}
    {g g' : n ⟶ n'}
    (h : (c.balanced.functor.map f).app n ≫ (c.balanced.functor.obj m').map g =
      (c.balanced.functor.map f').app n ≫ (c.balanced.functor.obj m').map g') :
    (H.map f).app n ≫ (H.obj m').map g = (H.map f').app n ≫ (H.obj m').map g' := by
  let : MonoidalRightAction (ModuleCat.{u} k) C.carrier := C.rightAction
  let : MonoidalLeftAction (ModuleCat.{u} k) D.carrier := D.leftAction
  obtain ⟨B, hB⟩ := exists_balancedFunctor_of_bilinear (k := k) (M := C.carrier) (N := D.carrier)
    (fun x => C.rightAction_isCocontinuousBilinear.2 x)
    (fun y => (PrTensorLemmas.leftAction_isCocontinuousBilinear D).2 y) hH
  subst hB
  have hU := c.isRelativeDeligneKellyProduct
  let Φ : (cocontinuousBalanced k (BrTensCat.vect k).carrier C.carrier D.carrier L).FullSubcategory :=
    ⟨B, hH⟩
  have h' := congrArg (fun t => (hU.extend.obj Φ).map t) h
  simp only [Functor.map_comp] at h'
  have key : ∀ (a : m ⟶ m') (b : n ⟶ n'),
      (hU.extend.obj Φ).map ((c.balanced.functor.map a).app n) ≫
          (hU.extend.obj Φ).map ((c.balanced.functor.obj m').map b) ≫
            (hU.extendIso Φ m' n').hom =
        (hU.extendIso Φ m n).hom ≫ (B.functor.map a).app n ≫ (B.functor.obj m').map b := by
    intro a b
    rw [hU.extendIso_naturality_right, hU.extendIso_naturality_left_assoc]
  refine (cancel_epi (hU.extendIso Φ m n).hom).1 ?_
  rw [← key f g, ← key f' g', reassoc_of% h']

/-- A central algebra of the vector spaces with an invertible centered bimodule to the regular
one carries a cocontinuous linear functor to the vector spaces whose value at the unit is not
zero. -/
theorem exists_functor_not_isZero_of_invertible
    {F : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}
    {M : CenteredBimod F (CentralAlg.regular (BrTensCat.vect k))}
    {N : CenteredBimod (CentralAlg.regular (BrTensCat.vect k)) F}
    {Q : CenteredBimod (CentralAlg.regular (BrTensCat.vect k))
      (CentralAlg.regular (BrTensCat.vect k))}
    (c : CenteredBimod.Composite N M Q)
    (e : Bicategory.Equivalence Q
      (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k)))) :
    ∃ W : F.carrier ⥤ ModuleCat.{u} k,
      IsCocontinuousLinear k W ∧ ¬ IsZero (W.obj (𝟙_ F.carrier)) := by
  have := Q.toBimodCatB.isLocallyPresentable
  let G : Q.carrier ≌ ModuleCat.{u} k :=
    CategoryTheory.Equivalence.mk e.hom.toHom.toBimoduleFunctor.toFunctor
      e.inv.toHom.toBimoduleFunctor.toFunctor
      { hom := e.unit.hom.1
        inv := e.unit.inv.1
        hom_inv_id := congrArg (fun t => t.1) e.unit.hom_inv_id
        inv_hom_id := congrArg (fun t => t.1) e.unit.inv_hom_id }
      { hom := e.counit.hom.1
        inv := e.counit.inv.1
        hom_inv_id := congrArg (fun t => t.1) e.counit.hom_inv_id
        inv_hom_id := congrArg (fun t => t.1) e.counit.inv_hom_id }
  have hG : IsCocontinuousLinear k G.functor :=
    ⟨e.hom.toHom.toBimoduleFunctor.isRightExactLinear.1,
      e.hom.toHom.toBimoduleFunctor.isRightExactLinear.2.1, inferInstance⟩
  obtain ⟨n, m, hnm⟩ : ∃ n m, ¬ IsZero ((c.toComposite.functor.functor.obj n).obj m) := by
    by_contra! h
    exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k (isZero_of_equivalence e
      (isZero_of_forall_isZero_pure c.toComposite.isRelativeDeligneKellyProduct h) _)
  refine ⟨(MonoidalRightAction.curriedAction F.carrier N.carrier).flip.obj n ⋙
    c.toComposite.functor.functor.flip.obj m ⋙ G.functor,
    (N.toBimodCatB.rightAction_bilinear.2 n).comp k
      ((c.toComposite.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 m).comp k hG),
    fun hz => hnm ?_⟩
  refine IsZero.of_iso ?_ ((c.toComposite.functor.functor.flip.obj m).mapIso
    (MonoidalRightAction.actionUnitIso n : n ⊙ᵣ 𝟙_ F.carrier ≅ n).symm)
  rw [IsZero.iff_id_eq_zero]
  have := hG.1
  apply G.functor.map_injective
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact hz.eq_of_src _ _

/-- An endomorphism of the unit of the vector spaces is a scalar. -/
theorem exists_eq_smul_id_moduleCat (g : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k)) :
    ∃ z : k, g = z • 𝟙 (𝟙_ (ModuleCat.{u} k)) :=
  ⟨g.hom (1 : k), ModuleCat.hom_ext (LinearMap.ext_ring (mul_one (g.hom (1 : k) : k)).symm)⟩

/-- A nonzero vector space has the unit as a retract. -/
theorem exists_retract_of_not_isZero {V : ModuleCat.{u} k} (h : ¬ IsZero V) :
    ∃ (v : 𝟙_ (ModuleCat.{u} k) ⟶ V) (l : V ⟶ 𝟙_ (ModuleCat.{u} k)), v ≫ l = 𝟙 _ := by
  obtain ⟨x, hx⟩ : ∃ x : V, x ≠ 0 := by
    by_contra! hV
    have : Subsingleton V := ⟨fun a b => (hV a).trans (hV b).symm⟩
    exact h (ModuleCat.isZero_of_subsingleton V)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton k V x)
    (LinearMap.ker_toSpanSingleton k hx)
  exact ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k V x), ModuleCat.ofHom φ,
    ModuleCat.hom_ext hφ⟩

/-- If an endomorphism `σ` acts on a nonzero `V` as `m ◁ φ` does for an endomorphism `φ` of `V`,
then it is a scalar. -/
theorem exists_eq_smul_id_of_actionHom_eq {C : Type (u + 1)} [Category.{u} C] [Preadditive C]
    [Linear k C] [MonoidalRightAction (ModuleCat.{u} k) C] {m : C}
    (hm : IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction (ModuleCat.{u} k) C).flip.obj m))
    {σ : m ⟶ m} {V : ModuleCat.{u} k} (hV : ¬ IsZero V) {φ : V ⟶ V}
    (h : σ ⊵ᵣ V = m ⊴ᵣ φ) : ∃ z : k, σ = z • 𝟙 m := by
  obtain ⟨v, l, hvl⟩ := exists_retract_of_not_isZero hV
  obtain ⟨z, hz⟩ := exists_eq_smul_id_moduleCat (v ≫ φ ≫ l)
  refine ⟨z, ?_⟩
  have := hm.1
  have := hm.2.1
  let A := (MonoidalRightAction.curriedAction (ModuleCat.{u} k) C).flip.obj m
  have h1 : σ ⊵ᵣ 𝟙_ (ModuleCat.{u} k) = A.map (v ≫ φ ≫ l) := by
    change _ = m ⊴ᵣ (v ≫ φ ≫ l)
    rw [MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_comp, ← h,
      MonoidalRightAction.action_exchange_assoc, ← MonoidalRightAction.actionHomRight_comp, hvl,
      MonoidalRightAction.actionHomRight_id, Category.comp_id]
  rw [hz, Functor.map_smul, CategoryTheory.Functor.map_id] at h1
  have h2 : σ = (ρᵣ m).inv ≫ (σ ⊵ᵣ 𝟙_ (ModuleCat.{u} k)) ≫ (ρᵣ m).hom := by simp
  rw [h2, h1]
  change (ρᵣ m).inv ≫ (z • 𝟙 (m ⊙ᵣ 𝟙_ (ModuleCat.{u} k))) ≫ (ρᵣ m).hom = _
  rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]

variable {P : BrTensCat k} {C : CentralAlg P (BrTensCat.vect k)}
  {D : CentralAlg (BrTensCat.vect k) P} {E : CentralAlg P P}
  {F : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}

/-- Let `E` be a composite of `C` and `D` over the vector spaces on which `r` acts alike from
the two sides and let `F`, a composite of `D` and `C`, have an invertible centered bimodule to
the regular central algebra. Then `r` acts on `C` by a scalar. -/
theorem exists_smul_of_composites (cE : CentralAlg.Composite C D E)
    (cF : CentralAlg.Composite D C F) (r : 𝟙_ P.carrier ⟶ 𝟙_ P.carrier)
    (hr : (E.functor.map (Prod.mkHom r (𝟙 (𝟙_ P.bop.carrier)))).f =
      (E.functor.map
        (Prod.mkHom (𝟙 (𝟙_ P.carrier)) (r : 𝟙_ P.bop.carrier ⟶ 𝟙_ P.bop.carrier))).f)
    {M : CenteredBimod F (CentralAlg.regular (BrTensCat.vect k))}
    {N : CenteredBimod (CentralAlg.regular (BrTensCat.vect k)) F}
    {Q : CenteredBimod (CentralAlg.regular (BrTensCat.vect k))
      (CentralAlg.regular (BrTensCat.vect k))}
    (c : CenteredBimod.Composite N M Q)
    (e : Bicategory.Equivalence Q
      (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k)))) :
    ∃ z : k, (C.functor.map
      (Prod.mkHom (r - z • 𝟙 (𝟙_ P.carrier))
        (𝟙 (𝟙_ (BrTensCat.vect k).bop.carrier)))).f = 0 := by
  obtain ⟨W, hW, hW1⟩ := exists_functor_not_isZero_of_invertible c e
  let c1 : C.carrier := (C.left.obj (𝟙_ P.carrier)).1
  let d1 : D.carrier := (D.right.obj (𝟙_ P.bop.carrier)).1
  let W' : D.carrier ⥤ ModuleCat.{u} k := cF.balanced.functor.flip.obj c1 ⋙ W
  have hW' : IsCocontinuousLinear k W' :=
    (cF.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 c1).comp k hW
  have hV : ¬ IsZero (W'.obj d1) := fun h => hW1 (h.of_iso (W.mapIso
    (Functor.Monoidal.εIso (Functor.uncurry.obj cF.balanced.functor) ≪≫
      (Functor.uncurry.obj cF.balanced.functor).mapIso
        (Iso.prod ((Center.forget D.carrier).mapIso (Functor.Monoidal.εIso D.functor))
          ((Center.forget C.carrier).mapIso (Functor.Monoidal.εIso C.functor))))))
  have := C.toTensCat.isPrTensor.locallyPresentable
  let H : C.carrier ⥤ D.carrier ⥤ C.carrier :=
    (W' ⋙ MonoidalRightAction.curriedAction (BrTensCat.vect k).carrier C.carrier).flip
  have hH : IsCocontinuousBilinear k H :=
    ⟨fun x => hW'.comp k (C.rightAction_isCocontinuousBilinear.2 x),
      fun y => C.rightAction_isCocontinuousBilinear.1 (W'.obj y)⟩
  have hrE := congrArg (fun t => cE.centralIso.hom.app (𝟙_ P.carrier, 𝟙_ P.bop.carrier) ≫ t) hr
  have n1 := cE.centralIso.hom.naturality (Prod.mkHom r (𝟙 (𝟙_ P.bop.carrier)))
  have n2 := cE.centralIso.hom.naturality
    (Prod.mkHom (𝟙 (𝟙_ P.carrier)) (r : 𝟙_ P.bop.carrier ⟶ 𝟙_ P.bop.carrier))
  have hpure := (cancel_mono _).1 ((n1.trans hrE).trans n2.symm)
  have hH' := congr_of_composite_vect cE hH (m := c1) (m' := c1) (n := d1) (n' := d1)
    (f := (C.left.map r).f) (g := (D.right.map (𝟙 (𝟙_ P.bop.carrier))).f)
    (f' := (C.left.map (𝟙 (𝟙_ P.carrier))).f)
    (g' := (D.right.map (r : 𝟙_ P.bop.carrier ⟶ 𝟙_ P.bop.carrier)).f) hpure
  have hC : (C.left.map (𝟙 (𝟙_ P.carrier))).f = 𝟙 c1 :=
    congrArg Center.Hom.f (C.left.map_id _)
  have hD : (D.right.map (𝟙 (𝟙_ P.bop.carrier))).f = 𝟙 d1 :=
    congrArg Center.Hom.f (D.right.map_id _)
  rw [hC, hD, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id, Category.id_comp] at hH'
  let : MonoidalRightAction (ModuleCat.{u} k) C.carrier := C.rightAction
  obtain ⟨z, hz⟩ := exists_eq_smul_id_of_actionHom_eq (k := k)
    (C.rightAction_isCocontinuousBilinear.2 c1) hV hH'
  refine ⟨z, ?_⟩
  have hadd := (C.isCocontinuousBilinear.2 (𝟙_ (BrTensCat.vect k).bop.carrier)).1
  have hlin := (C.isCocontinuousBilinear.2 (𝟙_ (BrTensCat.vect k).bop.carrier)).2.1
  let L := (Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).flip.obj
    (𝟙_ (BrTensCat.vect k).bop.carrier)
  change L.map (r - z • 𝟙 _) = 0
  rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id]
  change (C.left.map r).f - z • 𝟙 c1 = 0
  rw [hz, sub_self]

end BraidedDualizability
