/-
Endomorphisms of a base point fixing the counit are identities.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CopointSurjective
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PairedAdjunction
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointClass
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Whiskers

/-!
# Endomorphisms fixing the counit of a base point

Let `p` be the product algebra of the vector spaces and `Y` and `ε` a 2-morphism out of `q ≫ p`,
free of rank one on the left along the second factor. If `t : p ⟶ p` fixes `ε` under whiskering
by `q`, the left module category of `t` is that of `ε` restricted to the second factor, so it has
a left generator; by the balance of a loop at a product algebra it also has a right generator and
is the identity.

* `BraidedDualizability.LevelOne.exists_rightGenerator_loop`: the passage to the right.
* `BraidedDualizability.LevelOne.eq_id_of_whiskerLeft_counit`: the statement in the bicategory.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k]

/-- A left generator of a loop at a product algebra is a right generator. -/
theorem exists_rightGenerator_loop {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W}
    {C : CentralAlg X Y} (hC : C = TwoCells.productAlg π) (J : CenteredBimod C C) (g : J.carrier)
    [hg : ((MonoidalLeftAction.curriedAction C.carrier J.carrier).flip.obj g).IsEquivalence] :
    ((MonoidalRightAction.curriedAction C.carrier J.carrier).flip.obj g).IsEquivalence := by
  subst hC
  obtain ⟨θ, -, -, -⟩ := TwoCells.exists_balance J g
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ θ.symm hg

/-- If composing with a whiskered cell fixes a cell free of rank one along the second factor,
the cell that is whiskered has a left generator. -/
theorem exists_leftGenerator_of_fixes {A₁ A₃ : BrTensCat k}
    {Cq : CentralAlg A₁ (BrTensCat.vect k)} {Cp : CentralAlg (BrTensCat.vect k) A₃}
    {EP F : CentralAlg A₁ A₃} {J : CenteredBimod Cp Cp} {cP : CentralAlg.Composite Cq Cp EP}
    {Q : CenteredBimod EP EP} {M R : CenteredBimod EP F}
    (h : CenteredBimod.HComposite (CenteredBimod.regular Cq) J cP cP Q)
    (c : BimodCatB.Composite Q.toBimodCatB M.toBimodCatB R.toBimodCatB) (m : M.carrier)
    (hm : (cP.balanced.functor.obj (𝟙_ Cq.carrier) ⋙
      (MonoidalLeftAction.curriedAction EP.carrier M.carrier).flip.obj m).IsEquivalence)
    (f : Bicategory.Equivalence M R) :
    ∃ g : J.carrier,
      ((MonoidalLeftAction.curriedAction Cp.carrier J.carrier).flip.obj g).IsEquivalence := by
  let F' := f.hom.toHom.toBimoduleFunctor.toFunctor
  have : F'.IsEquivalence := isEquivalence_toFunctor f
  obtain ⟨Φ, hΦ, -, ⟨l⟩⟩ := exists_leftLinear_composite_whiskerLeft h c m hm
  let := Canon.restrictLeftAction (sndInclusion cP) R.carrier
  let δ := cP.balanced.functor.obj (𝟙_ Cq.carrier)
  let δ' : Cp.carrier ⥤ R.carrier :=
    δ ⋙ (MonoidalLeftAction.curriedAction EP.carrier R.carrier).flip.obj (F'.obj m)
  have := hm
  have : δ'.IsEquivalence :=
    Functor.isEquivalence_of_iso
      (Functor.associator δ _ F' ≪≫ Functor.isoWhiskerLeft δ (actionRightCompIso F' m))
  let i : (MonoidalLeftAction.curriedAction Cp.carrier R.carrier).flip.obj (F'.obj m) ≅ δ' :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} f => by
      change ((cP.balanced.functor.map (𝟙 (𝟙_ _))).app x ≫ δ.map f) ⊵ₗ _ ≫ 𝟙 _ =
        𝟙 _ ≫ δ.map f ⊵ₗ _
      simp
  have := Functor.isEquivalence_of_iso i.symm
  exact ⟨Φ.obj (F'.obj m), Functor.isEquivalence_of_iso (actionRightCompIso Φ (F'.obj m))⟩

variable {S : SubBrTens k} (hS : S.IsBrFus)
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Reading.Comparison P.complete B}

include hS

open Reading in
/-- An endomorphism of a base point that fixes a free counit is the identity. -/
theorem eq_id_of_whiskerLeft_counit {j : (oneLabels P).Bicat C₀} {W : BrTensCat k}
    (π : BrTensCat.Product (BrTensCat.vect k) j.val.1.bop W) {p : vectObj P C₀ ⟶ j}
    (hp : ((oneLabels P).label C₀ p).1 = TwoCells.productAlg π) {q : j ⟶ vectObj P C₀}
    {r : j ⟶ j} {ε : q ≫ p ⟶ r} (hε : FreeOutOfSnd ε) (t : p ⟶ p)
    (ht : q ◁ t ≫ ε = ε) : t = 𝟙 p := by
  obtain ⟨M, m, rfl, hm⟩ := hε
  obtain ⟨J, rfl⟩ := exists_twoMor_eq P t
  obtain ⟨Q, ⟨h⟩, hQ⟩ := exists_whiskerLeft P C₀ q J
  rw [hQ] at ht
  obtain ⟨f⟩ := exists_equivalence_of_twoClass_eq P (congrArg ((oneLabels P).cellHom C₀)
    (ht.symm.trans (twoMor_comp P (M := Q) (N := M) (twoComposite Q M).2)))
  obtain ⟨g, hg⟩ := exists_leftGenerator_of_fixes h (twoComposite Q M).2.toComposite m hm f
  exact eq_of_hasRightGenerator_productAlg hS P π hp
    ⟨J, rfl, g, exists_rightGenerator_loop hp J.1 g⟩ (hasRightGenerator_id P p)

end BraidedDualizability.LevelOne

end
