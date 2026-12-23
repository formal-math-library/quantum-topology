/-
Adjoints of labelled endomorphisms of the vector spaces.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.GeneratorInverse
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopPoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.UnitRestrictions
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Whiskers
import Canon.Lemmas.BraidedDualizability.AdjointAlongBase
import Canon.Lemmas.BraidedDualizability.UnitScalars
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjoints of loops of the vector spaces

In the bicategory of labels of a presentation of `BrFus` every endomorphism `f` of the vector
spaces is a left adjoint. With `g` an opposite of `f`, the unit and the counit of the pairing are
free along both factors, so a point before either zigzag has a right generator and a copoint after
it a left one, once the unitors are twisted to have generators on both sides. A loop with these
two properties is invertible.

* `BraidedDualizability.LevelOne.nonempty_adjunction_loop`: paired loops are adjoint.
* `BraidedDualizability.LevelOne.isLeftAdjoint_loop`: every loop has a right adjoint.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

open Reading UnitScalars

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  {f g : vectObj P C₀ ⟶ vectObj P C₀}

section Factors

/-- A 2-morphism free along the first factor of `f ≫ g`, followed by `f` whiskered with a
2-morphism that has a left generator, has a right generator. -/
theorem hasRightGenerator_comp_whiskerLeft {h : vectObj P C₀ ⟶ vectObj P C₀}
    (M : S.Two ((oneLabels P).label C₀ h) ((oneLabels P).label C₀ (f ≫ g))) (m : M.1.carrier)
    (hm : ((oneComposite S ((oneLabels P).label C₀ f)
        ((oneLabels P).label C₀ g)).2.balanced.functor.flip.obj
        (𝟙_ ((oneLabels P).label C₀ g).1.carrier) ⋙
      (MonoidalRightAction.curriedAction ((oneLabels P).label C₀ (f ≫ g)).1.toTensCat.carrier
        M.1.toBimodCatB.carrier).flip.obj m).IsEquivalence)
    {φ : g ⟶ 𝟙 (vectObj P C₀)} (hφ : HasLeftGenerator P φ) :
    HasRightGenerator P (twoMor P C₀ M ≫ f ◁ φ) := by
  obtain ⟨N, rfl, n, hn⟩ := hφ
  obtain ⟨Q, ⟨c⟩, hQ⟩ := exists_whiskerLeft P C₀ f N
  rw [hQ]
  have := hn
  have hτ : ((oneComposite S ((oneLabels P).label C₀ f)
      ((oneLabels P).label C₀ (𝟙 (vectObj P C₀)))).2.balanced.functor.flip.obj
        (𝟙_ ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1.carrier)).IsEquivalence :=
    isEquivalence_compositeRegularFst _
  let one : (regularTwo P C₀ f).1.carrier := 𝟙_ ((oneLabels P).label C₀ f).1.carrier
  have : ((MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ f).1.carrier
      (regularTwo P C₀ f).1.carrier).flip.obj one).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (rightUnitorNatIso ((oneLabels P).label C₀ f).1.carrier).symm
      CategoryTheory.Equivalence.refl.isEquivalence_functor
  have : ((MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ (f ≫ g)).1.toTensCat.carrier
      Q.1.toBimodCatB.carrier).flip.obj ((c.functor.functor.obj
          (𝟙_ ((oneLabels P).label C₀ f).1.carrier)).obj n)).IsEquivalence :=
    hcomposite_left_generator c one n
  exact ⟨_, (twoMor_comp P (twoComposite M Q).2).symm, _,
    @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ _ _ hτ
        (@composite_right_generator_along k _ _ _ _ M.1.toBimodCatB Q.1.toBimodCatB _
      (twoComposite M Q).2.toComposite _ inferInstance _ _ _ _ (hcompositeRegularFstIso c n) m hm)⟩

/-- A 2-morphism free along the second factor of `f ≫ g`, followed by a 2-morphism with a left
generator whiskered with `g`, has a right generator. -/
theorem hasRightGenerator_comp_whiskerRight {h : vectObj P C₀ ⟶ vectObj P C₀}
    (M : S.Two ((oneLabels P).label C₀ h) ((oneLabels P).label C₀ (f ≫ g))) (m : M.1.carrier)
    (hm : ((oneComposite S ((oneLabels P).label C₀ f)
        ((oneLabels P).label C₀ g)).2.balanced.functor.obj
        (𝟙_ ((oneLabels P).label C₀ f).1.carrier) ⋙
      (MonoidalRightAction.curriedAction ((oneLabels P).label C₀ (f ≫ g)).1.toTensCat.carrier
        M.1.toBimodCatB.carrier).flip.obj m).IsEquivalence)
    {φ : f ⟶ 𝟙 (vectObj P C₀)} (hφ : HasLeftGenerator P φ) :
    HasRightGenerator P (twoMor P C₀ M ≫ φ ▷ g) := by
  obtain ⟨N, rfl, n, hn⟩ := hφ
  obtain ⟨Q, ⟨c⟩, hQ⟩ := exists_whiskerRight P C₀ N g
  rw [hQ]
  have := hn
  have hτ : ((oneComposite S ((oneLabels P).label C₀ (𝟙 (vectObj P C₀)))
      ((oneLabels P).label C₀ g)).2.balanced.functor.obj
        (𝟙_ ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1.carrier)).IsEquivalence :=
    isEquivalence_compositeRegularSnd _
  let one : (regularTwo P C₀ g).1.carrier := 𝟙_ ((oneLabels P).label C₀ g).1.carrier
  have : ((MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ g).1.carrier
      (regularTwo P C₀ g).1.carrier).flip.obj one).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (rightUnitorNatIso ((oneLabels P).label C₀ g).1.carrier).symm
      CategoryTheory.Equivalence.refl.isEquivalence_functor
  have : ((MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ (f ≫ g)).1.toTensCat.carrier
      Q.1.toBimodCatB.carrier).flip.obj ((c.functor.functor.obj n).obj
          (𝟙_ ((oneLabels P).label C₀ g).1.carrier))).IsEquivalence :=
    hcomposite_left_generator c n one
  exact ⟨_, (twoMor_comp P (twoComposite M Q).2).symm, _,
    @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ _ _ hτ
        (@composite_right_generator_along k _ _ _ _ M.1.toBimodCatB Q.1.toBimodCatB _
      (twoComposite M Q).2.toComposite _ inferInstance _ _ _ _ (hcompositeRegularSndIso c n) m hm)⟩

/-- `g` whiskered with a 2-morphism that has a right generator, followed by a 2-morphism free
along the first factor of `g ≫ f`, has a left generator. -/
theorem hasLeftGenerator_whiskerLeft_comp {h : vectObj P C₀ ⟶ vectObj P C₀}
    (M : S.Two ((oneLabels P).label C₀ (g ≫ f)) ((oneLabels P).label C₀ h)) (m : M.1.carrier)
    (hm : ((oneComposite S ((oneLabels P).label C₀ g)
        ((oneLabels P).label C₀ f)).2.balanced.functor.flip.obj
        (𝟙_ ((oneLabels P).label C₀ f).1.carrier) ⋙
      (MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ (g ≫ f)).1.toTensCat.carrier
        M.1.toBimodCatB.carrier).flip.obj m).IsEquivalence)
    {ψ : 𝟙 (vectObj P C₀) ⟶ f} (hψ : HasRightGenerator P ψ) :
    HasLeftGenerator P (g ◁ ψ ≫ twoMor P C₀ M) := by
  obtain ⟨N, rfl, n, hn⟩ := hψ
  obtain ⟨Q, ⟨c⟩, hQ⟩ := exists_whiskerLeft P C₀ g N
  rw [hQ]
  have := hn
  have hτ : ((oneComposite S ((oneLabels P).label C₀ g)
      ((oneLabels P).label C₀ (𝟙 (vectObj P C₀)))).2.balanced.functor.flip.obj
        (𝟙_ ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1.carrier)).IsEquivalence :=
    isEquivalence_compositeRegularFst _
  let one : (regularTwo P C₀ g).1.carrier := 𝟙_ ((oneLabels P).label C₀ g).1.carrier
  have : ((MonoidalRightAction.curriedAction ((oneLabels P).label C₀ g).1.carrier
      (regularTwo P C₀ g).1.carrier).flip.obj one).IsEquivalence :=
    (isFreeOfType_regular ((oneLabels P).label C₀ g).1.toTensCat).generator
  have : ((MonoidalRightAction.curriedAction ((oneLabels P).label C₀ (g ≫ f)).1.toTensCat.carrier
      Q.1.toBimodCatB.carrier).flip.obj ((c.functor.functor.obj
          (𝟙_ ((oneLabels P).label C₀ g).1.carrier)).obj n)).IsEquivalence :=
    hcomposite_right_generator c one n
  exact ⟨_, (twoMor_comp P (twoComposite Q M).2).symm, _,
    @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ _ _ hτ
        (@composite_left_generator_along k _ _ _ _ Q.1.toBimodCatB M.1.toBimodCatB _
      (twoComposite Q M).2.toComposite _ inferInstance _ _ _ _ (hcompositeRegularFstIso c n).symm m
          hm)⟩

/-- A 2-morphism with a right generator whiskered with `f`, followed by a 2-morphism free along
the second factor of `g ≫ f`, has a left generator. -/
theorem hasLeftGenerator_whiskerRight_comp {h : vectObj P C₀ ⟶ vectObj P C₀}
    (M : S.Two ((oneLabels P).label C₀ (g ≫ f)) ((oneLabels P).label C₀ h)) (m : M.1.carrier)
    (hm : ((oneComposite S ((oneLabels P).label C₀ g)
        ((oneLabels P).label C₀ f)).2.balanced.functor.obj
        (𝟙_ ((oneLabels P).label C₀ g).1.carrier) ⋙
      (MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ (g ≫ f)).1.toTensCat.carrier
        M.1.toBimodCatB.carrier).flip.obj m).IsEquivalence)
    {ψ : 𝟙 (vectObj P C₀) ⟶ g} (hψ : HasRightGenerator P ψ) :
    HasLeftGenerator P (ψ ▷ f ≫ twoMor P C₀ M) := by
  obtain ⟨N, rfl, n, hn⟩ := hψ
  obtain ⟨Q, ⟨c⟩, hQ⟩ := exists_whiskerRight P C₀ N f
  rw [hQ]
  have := hn
  have hτ : ((oneComposite S ((oneLabels P).label C₀ (𝟙 (vectObj P C₀)))
      ((oneLabels P).label C₀ f)).2.balanced.functor.obj
        (𝟙_ ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1.carrier)).IsEquivalence :=
    isEquivalence_compositeRegularSnd _
  let one : (regularTwo P C₀ f).1.carrier := 𝟙_ ((oneLabels P).label C₀ f).1.carrier
  have : ((MonoidalRightAction.curriedAction ((oneLabels P).label C₀ f).1.carrier
      (regularTwo P C₀ f).1.carrier).flip.obj one).IsEquivalence :=
    (isFreeOfType_regular ((oneLabels P).label C₀ f).1.toTensCat).generator
  have : ((MonoidalRightAction.curriedAction ((oneLabels P).label C₀ (g ≫ f)).1.toTensCat.carrier
      Q.1.toBimodCatB.carrier).flip.obj ((c.functor.functor.obj n).obj
          (𝟙_ ((oneLabels P).label C₀ f).1.carrier))).IsEquivalence :=
    hcomposite_right_generator c n one
  exact ⟨_, (twoMor_comp P (twoComposite Q M).2).symm, _,
    @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ _ _ hτ
        (@composite_left_generator_along k _ _ _ _ Q.1.toBimodCatB M.1.toBimodCatB _
      (twoComposite Q M).2.toComposite _ inferInstance _ _ _ _ (hcompositeRegularSndIso c n).symm m
          hm)⟩

end Factors

section Twist

variable {s : 𝟙 (vectObj P C₀) ⟶ 𝟙 (vectObj P C₀)}
  (hr : HasRightGenerator P ((Bicategory.rightUnitor (𝟙 (vectObj P C₀))).hom ≫ s))
  (hl : HasLeftGenerator P ((Bicategory.rightUnitor (𝟙 (vectObj P C₀))).hom ≫ s))

include hr in
/-- The twisted right unitor has a right generator. -/
theorem hasRightGenerator_rightUnitorTwist {p : 𝟙 (vectObj P C₀) ⟶ f}
    (hp : HasRightGenerator P p) : HasRightGenerator P (rightUnitorTwist s f) :=
  (hp.whiskerRight _).of_comp (by rw [whiskerRight_rightUnitorTwist]; exact hr.comp hp)

include hr in
/-- The twisted left unitor has a right generator. -/
theorem hasRightGenerator_leftUnitorTwist {p : 𝟙 (vectObj P C₀) ⟶ f}
    (hp : HasRightGenerator P p) : HasRightGenerator P (leftUnitorTwist s f) :=
  (hp.whiskerLeft _).of_comp (by rw [whiskerLeft_leftUnitorTwist]; exact hr.comp hp)

include hl in
/-- The twisted right unitor has a left generator. -/
theorem hasLeftGenerator_rightUnitorTwist {q : f ⟶ 𝟙 (vectObj P C₀)}
    (hq : HasLeftGenerator P q) : HasLeftGenerator P (rightUnitorTwist s f) :=
  hq.of_comp (by rw [rightUnitorTwist_comp]; exact (hq.whiskerRight _).comp hl)

include hl in
/-- The twisted left unitor has a left generator. -/
theorem hasLeftGenerator_leftUnitorTwist {q : f ⟶ 𝟙 (vectObj P C₀)}
    (hq : HasLeftGenerator P q) : HasLeftGenerator P (leftUnitorTwist s f) :=
  hq.of_comp (by rw [leftUnitorTwist_comp]; exact (hq.whiskerLeft _).comp hl)

end Twist

variable [CharZero k] (hS : S.IsBrFus)

include hS

/-- An endomorphism of a loop is invertible when a point before it has a right generator and a
copoint after it a left one. -/
theorem isIso_of_point_copoint {φ : f ⟶ f} {p : 𝟙 (vectObj P C₀) ⟶ f}
    {q : f ⟶ 𝟙 (vectObj P C₀)} (hp : HasRightGenerator P p) (hq : HasLeftGenerator P q)
    (hpφ : HasRightGenerator P (p ≫ φ)) (hφq : HasLeftGenerator P (φ ≫ q)) : IsIso φ := by
  obtain ⟨M, rfl, m, hm⟩ := hp.of_comp hpφ
  obtain ⟨N, rfl, n, hn⟩ := hq
  obtain ⟨q', hq'⟩ := hφq.generator (twoMor_comp P (twoComposite M N).2).symm
  obtain ⟨hab, hind⟩ := (Closure.isOne_iff ((oneLabels P).label C₀ f).1).1
    ((hS.2.2.1 ((oneLabels P).label C₀ f).1).1 ((oneLabels P).label C₀ f).2)
  obtain ⟨x, hl, hr⟩ := exists_twoSided_generator (k := k) ⟨hab, by
    let := hab.abelian
    exact hind.toIsIndFiniteSemisimple⟩ (M := M.1.toBimodCatB) (N := N.1.toBimodCatB)
    (twoComposite M N).2.toComposite m n q'
  exact isIso_twoMor_of_generator hS M x hl hr

/-- Some invertible 2-morphism from the square of the identity to the identity has generators on
both sides. -/
theorem exists_unitTwist :
    ∃ s : 𝟙 (vectObj P C₀) ⟶ 𝟙 (vectObj P C₀), IsIso s ∧
      HasRightGenerator P ((Bicategory.rightUnitor (𝟙 (vectObj P C₀))).hom ≫ s) ∧
        HasLeftGenerator P ((Bicategory.rightUnitor (𝟙 (vectObj P C₀))).hom ≫ s) := by
  let o := vectObj P C₀
  obtain ⟨M, g, hg⟩ := exists_loop_point hS ((oneLabels P).label C₀ (𝟙 o ≫ 𝟙 o))
  let c := (oneComposite S ((oneLabels P).label C₀ (𝟙 o)) ((oneLabels P).label C₀ (𝟙 o))).2
  let R := (MonoidalRightAction.curriedAction ((oneLabels P).label C₀ (𝟙 o ≫ 𝟙 o)).1.carrier
    M.1.carrier).flip.obj g
  let T := c.balanced.functor.flip.obj (𝟙_ (CentralAlg.regular (BrTensCat.vect k)).carrier)
  let L : ModuleCat.{u} k ⥤ M.1.carrier :=
    (MonoidalLeftAction.curriedAction (CentralAlg.regular (BrTensCat.vect k)).carrier
      M.1.carrier).flip.obj g
  let L' : ModuleCat.{u} k ⥤ M.1.carrier := T ⋙ R
  have hT : T.IsEquivalence := isEquivalence_compositeRegularFst c
  have hL : PrTensor.IsCocontinuousLinear k L := M.1.toBimodCatB.leftAction_bilinear.2 g
  have hL' : PrTensor.IsCocontinuousLinear k L' :=
    (c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 _).comp k
      (M.1.toBimodCatB.rightAction_bilinear.2 g)
  have := hL.1
  have := hL.2.1
  have := hL.2.2
  have := hL'.1
  have := hL'.2.1
  have := hL'.2.2
  let u₁ : T.obj (𝟙_ _) ≅ 𝟙_ _ :=
    (@Functor.Monoidal.εIso _ _ _ _ _ _ (Functor.uncurry.obj c.balanced.functor) c.monoidal).symm
  obtain ⟨i⟩ := PrTensorLemmas.nonempty_iso_of_iso_app_unit (k := k) (G := L') (G' := L)
    (R.mapIso u₁ ≪≫ ρᵣ g ≪≫ (λₗ g).symm)
  have hl : ((MonoidalLeftAction.curriedAction (CentralAlg.regular
      (BrTensCat.vect k)).toTensCat.carrier
      M.1.toBimodCatB.carrier).flip.obj g).IsEquivalence :=
    have : L'.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ T R hT hg
    Functor.isEquivalence_of_iso (F := L') i
  have hr : HasRightGenerator P (twoMor P C₀ (f := 𝟙 o) (g := 𝟙 o ≫ 𝟙 o) M) := ⟨M, rfl, g, hg⟩
  have hl' : HasLeftGenerator P (twoMor P C₀ (f := 𝟙 o) (g := 𝟙 o ≫ 𝟙 o) M) := ⟨M, rfl, g, hl⟩
  have := isIso_twoMor_of_generator hS (f := 𝟙 o) (g := 𝟙 o ≫ 𝟙 o) M g hl hg
  refine ⟨(Bicategory.rightUnitor (𝟙 o)).inv ≫ inv (twoMor P C₀ (f := 𝟙 o) (g := 𝟙 o ≫ 𝟙 o) M),
      inferInstance,
    ?_, ?_⟩
  · rw [Iso.hom_inv_id_assoc]; exact hr.inv
  · rw [Iso.hom_inv_id_assoc]; exact hl'.inv

/-- Loops paired by an equivalence are adjoint. -/
theorem nonempty_adjunction_loop
    (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
      (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence] :
    Nonempty (f ⊣ g) := by
  let o := vectObj P C₀
  obtain ⟨s, hs, hsr, hsl⟩ := exists_unitTwist (P := P) (C₀ := C₀) hS
  obtain ⟨U, u₀, hU₁, hU₂⟩ := exists_unit_restrictions hS h
    (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)).2
  obtain ⟨V, v₀, hV₁, hV₂⟩ := exists_counit_restrictions hS h
    (oneComposite S ((oneLabels P).label C₀ g) ((oneLabels P).label C₀ f)).2
  let η : 𝟙 o ⟶ f ≫ g := twoMor P C₀ (f := 𝟙 o) (g := f ≫ g) U
  let ε : g ≫ f ⟶ 𝟙 o := twoMor P C₀ (f := g ≫ f) (g := 𝟙 o) V
  obtain ⟨Mp, hp⟩ := exists_loop_point hS ((oneLabels P).label C₀ f)
  obtain ⟨Mq, hq⟩ := exists_loop_copoint hS ((oneLabels P).label C₀ f)
  obtain ⟨Mp', hp'⟩ := exists_loop_point hS ((oneLabels P).label C₀ g)
  obtain ⟨Mq', hq'⟩ := exists_loop_copoint hS ((oneLabels P).label C₀ g)
  have pf : HasRightGenerator P (twoMor P C₀ (f := 𝟙 o) (g := f) Mp) := ⟨Mp, rfl, hp⟩
  have qf : HasLeftGenerator P (twoMor P C₀ (f := f) (g := 𝟙 o) Mq) := ⟨Mq, rfl, hq⟩
  have pg : HasRightGenerator P (twoMor P C₀ (f := 𝟙 o) (g := g) Mp') := ⟨Mp', rfl, hp'⟩
  have qg : HasLeftGenerator P (twoMor P C₀ (f := g) (g := 𝟙 o) Mq') := ⟨Mq', rfl, hq'⟩
  -- what follows the unit and what precedes the counit
  have ηl : ∀ {φ : g ⟶ 𝟙 o}, HasLeftGenerator P φ → HasRightGenerator P (η ≫ f ◁ φ) :=
    fun hφ => hasRightGenerator_comp_whiskerLeft (f := f) (g := g) (h := 𝟙 o) U u₀ hU₁ hφ
  have ηr : ∀ {φ : f ⟶ 𝟙 o}, HasLeftGenerator P φ → HasRightGenerator P (η ≫ φ ▷ g) :=
    fun hφ => hasRightGenerator_comp_whiskerRight (f := f) (g := g) (h := 𝟙 o) U u₀ hU₂ hφ
  have εl : ∀ {ψ : 𝟙 o ⟶ f}, HasRightGenerator P ψ → HasLeftGenerator P (g ◁ ψ ≫ ε) :=
    fun hψ => hasLeftGenerator_whiskerLeft_comp (f := f) (g := g) (h := 𝟙 o) V v₀ hV₁ hψ
  have εr : ∀ {ψ : 𝟙 o ⟶ g}, HasRightGenerator P ψ → HasLeftGenerator P (ψ ▷ f ≫ ε) :=
    fun hψ => hasLeftGenerator_whiskerRight_comp (f := f) (g := g) (h := 𝟙 o) V v₀ hV₂ hψ
  have : IsIso (ThreeCells.zigzag η ε) := by
    refine isIso_of_point_copoint hS pf qf ?_ ?_
    · rw [comp_zigzag s, ← Category.assoc]
      exact (ηl ((hasLeftGenerator_rightUnitorTwist hsl qg).inv.comp (εl pf))).comp
        (hasRightGenerator_rightUnitorTwist hsr pf)
    · rw [zigzag_comp s]
      refine (hasLeftGenerator_leftUnitorTwist hsl qf).inv.comp (εr ?_)
      rw [← Category.assoc]
      exact (ηr qf).comp (hasRightGenerator_leftUnitorTwist hsr pg)
  have : IsIso (ThreeCells.cozigzag η ε) := by
    refine isIso_of_point_copoint hS pg qg ?_ ?_
    · rw [comp_cozigzag s, ← Category.assoc]
      exact (ηr ((hasLeftGenerator_leftUnitorTwist hsl qf).inv.comp (εr pg))).comp
        (hasRightGenerator_leftUnitorTwist hsr pg)
    · rw [cozigzag_comp s]
      refine (hasLeftGenerator_rightUnitorTwist hsl qg).inv.comp (εl ?_)
      rw [← Category.assoc]
      exact (ηl qg).comp (hasRightGenerator_rightUnitorTwist hsr pf)
  exact ThreeCells.nonempty_adjunction_of_isIso_zigzags η ε

/-- Every loop of the vector spaces is a left adjoint. -/
theorem isLeftAdjoint_loop (f : vectObj P C₀ ⟶ vectObj P C₀) : IsLeftAdjoint f := by
  let o : S.Obj := ⟨BrTensCat.vect k, S.obj_vect⟩
  let G : S.One o o := ⟨mopAlg ((oneLabels P).label C₀ f).1,
    one_mop hS ((oneLabels P).label C₀ f)⟩
  obtain ⟨a⟩ := nonempty_adjunction_loop hS (f := f) (g := G)
    (mopAlgPairing ((oneLabels P).label C₀ f).1)
  exact .mk a

end BraidedDualizability.LevelOne

end
