/-
Pushforwards along the projections from two factors of a product commute.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.CompositeSwap
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Natural
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackIso
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardPoint

/-!
# Pushforwards along the projections from two factors of a product commute

Projecting `Y × (X × Z)` first to `X × Z` and then to `Z` gives, up to the reindexing
`X × (Y × Z) ⟶ Y × (X × Z)` that exchanges the first two factors, the projection first to
`Y × Z` and then to `Z`.  The sections of a module over a pair of charts and an open of `Z` are
the same in both orders, so the iterated Čech complexes agree up to signs and the derived
pushforwards are isomorphic, naturally in the complex.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Map.exchange`: the reindexing.
* `AlgebraicGeometry.GradedRingDiagram.sndSystemExchangeIso`: the values at pairs of sets agree.
* `AlgebraicGeometry.GradedRingDiagram.derivedPushforwardSndExchangeIso`: **Fubini** for the
  derived pushforwards.
-/

open CategoryTheory CategoryTheory.Linear Limits TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R] (X : GradedRingDiagram P)
  (Y : GradedRingDiagram Q) (Z : GradedRingDiagram R)

namespace Map

/-- The reindexing `X × (Y × Z) ⟶ Y × (X × Z)` that exchanges the first two factors. -/
def exchange : Map (X.prod (Y.prod Z)) (Y.prod (X.prod Z)) :=
  lift ((snd X (Y.prod Z)).comp (fst Y Z))
    (lift (fst X (Y.prod Z)) ((snd X (Y.prod Z)).comp (snd Y Z)))

theorem exchange_app_tmul (U : P × (Q × R)) (b : Y.ring U.2.1) (a : X.ring U.1)
    (c : Z.ring U.2.2) :
    (exchange X Y Z).app U (b ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] c)) = a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c) := by
  show ((1 : X.ring U.1) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (1 : Z.ring U.2.2))) *
    ((a ⊗ₜ[ℂ] ((1 : Y.ring U.2.1) ⊗ₜ[ℂ] (1 : Z.ring U.2.2))) *
      ((1 : X.ring U.1) ⊗ₜ[ℂ] ((1 : Y.ring U.2.1) ⊗ₜ[ℂ] c))) = _
  simp

theorem bijective_exchange_app (U : P × (Q × R)) :
    Function.Bijective ((exchange X Y Z).app U) := by
  let e := TensorProduct.leftComm ℂ (Y.ring U.2.1) (X.ring U.1) (Z.ring U.2.2)
  have h : ((exchange X Y Z).app U).toLinearMap = e.toLinearMap :=
    TensorProduct.ext (LinearMap.ext fun b => TensorProduct.ext' fun a c =>
      exchange_app_tmul X Y Z U b a c)
  exact (funext (LinearMap.congr_fun h) : ⇑((exchange X Y Z).app U) = e) ▸ e.bijective

/-- The functor of opens and weights of `exchange`. -/
abbrev exchangeFunctor : (X.prod (Y.prod Z)).Site ⥤ (Y.prod (X.prod Z)).Site :=
  (exchange X Y Z).siteFunctor (bijective_exchange_app X Y Z)

/-- Exchanging factors carries arrows of `Z` placed over two opens to arrows placed over them in
the other order. -/
theorem exchangeFunctor_map_siteHom {u u' : P} (hu : u ≤ u') {v v' : Q} (hv : v ≤ v')
    {A B : Z.Site} (f : A ⟶ B) :
    (exchangeFunctor X Y Z).map (siteHom (X := X) hu (siteHom (X := Y) hv f)) =
      siteHom (X := Y) hv (siteHom (X := X) hu f) :=
  Subtype.ext <| (bijective_exchange_app X Y Z (u', (v', B.pos))).1 <|
    ((exchange X Y Z).siteFunctor_map_app (bijective_exchange_app X Y Z)
      (siteHom (X := X) hu (siteHom (X := Y) hv f))).trans
      (exchange_app_tmul X Y Z (u', (v', B.pos)) (1 : Y.ring v') (1 : X.ring u') f.1).symm

end Map

section System

variable {X Y Z} {ι κ : Type} (posX : Finset ι → P)
  (hposX : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → posX S ≤ posX T) (posY : Finset κ → Q)
  (hposY : ∀ {S T : Finset κ}, S.Nonempty → S ⊆ T → posY S ≤ posY T)

variable (X Y Z) in
/-- Modules on `Y × (X × Z)` as modules on `X × (Y × Z)`. -/
abbrev exchangeModules : (Y.prod (X.prod Z)).Modules ⥤ (X.prod (Y.prod Z)).Modules :=
  RightModule.restrict (k := ℂ) (Map.exchangeFunctor X Y Z)

/-- The sections over two sets of charts and an open of `Z`, in the two orders. -/
def exchangeSections (M : (Y.prod (X.prod Z)).Modules) (s : Finset ι) (t : Finset κ)
    (A : Z.Site) :
    (sndObj posX (sndObj posY M t) s).obj.obj A ≅
      (sndObj posY (sndObj posX ((exchangeModules X Y Z).obj M) s) t).obj.obj A :=
  LinearEquiv.toModuleIso
    { toFun := fun x ht hs => x hs ht
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x hs ht => x ht hs
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The values at two sets agree in the two orders, as modules on `Z`. -/
def exchangeObjIso (M : (Y.prod (X.prod Z)).Modules) (s : Finset ι) (t : Finset κ) :
    sndObj posX (sndObj posY M t) s ≅
      sndObj posY (sndObj posX ((exchangeModules X Y Z).obj M) s) t :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (exchangeSections posX posY M s t)
    fun {_ _} f => ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun ht => funext fun hs =>
      (congrArg (fun g => M.obj.map g (x hs ht))
        (Map.exchangeFunctor_map_siteHom X Y Z (le_refl (posX s)) (le_refl (posY t)) f)).symm)

/-- The comparison of values is compatible with enlarging the set of charts of the second
factor. -/
theorem sndMap_comp_exchangeObjIso (M : (Y.prod (X.prod Z)).Modules) (s : Finset ι)
    {t t' : Finset κ} (h : t ⊆ t') :
    sndMap posX (sndTrans posY hposY M h) s ≫ (exchangeObjIso posX posY M s t').hom =
      (exchangeObjIso posX posY M s t).hom ≫
        sndTrans posY hposY (sndObj posX ((exchangeModules X Y Z).obj M) s) h := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => ModuleCat.hom_ext
    (LinearMap.ext fun (x : (sndObj posX (sndObj posY M t) s).obj.obj A) => ?_)))
  refine sndAt_ext fun ht' => funext fun hs => ?_
  show sndAt ((sndTrans posY hposY M h).hom.app (siteAt X Z (posX s) A) (sndAt x hs.down)) ht' =
    sndAt ((sndTrans posY hposY (sndObj posX ((exchangeModules X Y Z).obj M) s) h).hom.app A
      ((exchangeSections posX posY M s t A).hom x)) ht' hs
  by_cases ht : t.Nonempty
  · refine (sndTrans_apply posY hposY M h ht ht' _ (sndAt x hs.down)).trans ?_
    refine Eq.trans ?_ (congrFun (sndTrans_apply posY hposY
      (sndObj posX ((exchangeModules X Y Z).obj M) s) h ht ht' A _) hs).symm
    refine congrArg (fun g => M.obj.map g (x hs ⟨ht⟩)) ?_
    exact (congrArg (siteHom (hposY ht h)) (siteHom_id (X := X) (posX s) A).symm).trans
      (Map.exchangeFunctor_map_siteHom X Y Z (le_refl (posX s)) (hposY ht h) (𝟙 A)).symm
  · refine (sndTrans_apply_of_empty posY hposY M h ht ht' _ _).trans ?_
    exact (congrFun (sndTrans_apply_of_empty posY hposY
      (sndObj posX ((exchangeModules X Y Z).obj M) s) h ht ht' A _) hs).symm

/-- The comparison of values is compatible with enlarging the set of charts of the first
factor. -/
theorem sndTrans_comp_exchangeObjIso (M : (Y.prod (X.prod Z)).Modules) {s s' : Finset ι}
    (h : s ⊆ s') (t : Finset κ) :
    sndTrans posX hposX (sndObj posY M t) h ≫ (exchangeObjIso posX posY M s' t).hom =
      (exchangeObjIso posX posY M s t).hom ≫
        sndMap posY (sndTrans posX hposX ((exchangeModules X Y Z).obj M) h) t := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => ModuleCat.hom_ext
    (LinearMap.ext fun (x : (sndObj posX (sndObj posY M t) s).obj.obj A) => ?_)))
  refine sndAt_ext fun ht => funext fun hs' => ?_
  show sndAt ((sndTrans posX hposX (sndObj posY M t) h).hom.app A x) hs'.down ⟨ht⟩ =
    sndAt ((sndTrans posX hposX ((exchangeModules X Y Z).obj M) h).hom.app
      (siteAt Y Z (posY t) A)
        (sndAt ((exchangeSections posX posY M s t A).hom x) ht)) hs'.down
  by_cases hs : s.Nonempty
  · refine (congrFun (sndTrans_apply posX hposX (sndObj posY M t) h hs hs'.down A x) ⟨ht⟩).trans ?_
    refine Eq.trans ?_ (sndTrans_apply posX hposX ((exchangeModules X Y Z).obj M) h hs hs'.down
      (siteAt Y Z (posY t) A) (sndAt ((exchangeSections posX posY M s t A).hom x) ht)).symm
    refine congrArg (fun g => M.obj.map g (x ⟨hs⟩ ⟨ht⟩)) ?_
    exact (Map.exchangeFunctor_map_siteHom X Y Z (hposX hs h) (le_refl (posY t)) (𝟙 A)).symm.trans
      (congrArg (fun g => (Map.exchangeFunctor X Y Z).map (siteHom (hposX hs h) g))
        (siteHom_id (X := Y) (posY t) A))
  · refine (congrFun (sndTrans_apply_of_empty posX hposX (sndObj posY M t) h hs hs'.down A x)
      ⟨ht⟩).trans ?_
    exact (sndTrans_apply_of_empty posX hposX ((exchangeModules X Y Z).obj M) h hs hs'.down
      (siteAt Y Z (posY t) A) (sndAt ((exchangeSections posX posY M s t A).hom x) ht)).symm

/-- **The values at pairs of sets of charts agree in the two orders**, naturally in the module. -/
def sndSystemExchangeIso :
    (sndSystem (X := Y) (Y := X.prod Z) posY hposY ⋙
        (Functor.whiskeringRight _ _ _).obj (sndSystem (X := X) (Y := Z) posX hposX)) ⋙
          flipFunctor _ _ _ ≅
      (exchangeModules X Y Z ⋙ sndSystem (X := X) (Y := Y.prod Z) posX hposX) ⋙
        (Functor.whiskeringRight _ _ _).obj (sndSystem (X := Y) (Y := Z) posY hposY) :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents
      (fun s => NatIso.ofComponents (exchangeObjIso posX posY M s)
        fun h => sndMap_comp_exchangeObjIso posX posY hposY M s (leOfHom h))
      fun h => NatTrans.ext <| funext fun t =>
        sndTrans_comp_exchangeObjIso posX hposX posY M (leOfHom h) t)
    fun _ => NatTrans.ext <| funext fun _ => NatTrans.ext <| funext fun _ =>
      ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
        ModuleCat.hom_ext <| LinearMap.ext fun _ => rfl

end System

section Derived

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {κ : Type} [LinearOrder κ]
  [Fintype κ] [Nonempty κ] {R : Type} [Preorder R]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Y : GradedRingDiagram {t : Finset κ // t.Nonempty}) (Z : GradedRingDiagram R)

/-- The iterated Čech complexes in the two orders are isomorphic. -/
def pushforwardComplexExchangeIso :
    pushforwardComplex Y (X.prod Z) ⋙ pushforwardComplex X Z ≅
      ((exchangeModules X Y Z).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        pushforwardComplex X (Y.prod Z)) ⋙ pushforwardComplex Y Z :=
  AlternatingCech.compositeSwapIso
      (sndSystem chartPos fun hS h => chartPos_mono hS h)
      (sndSystem chartPos fun hS h => chartPos_mono hS h)
      (AlternatingCech.isUpperFamily_nonemptyFamily κ)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι)
      (exchangeModules X Y Z ⋙ sndSystem chartPos fun hS h => chartPos_mono hS h)
      (sndSystem chartPos fun hS h => chartPos_mono hS h)
      (sndSystemExchangeIso chartPos (fun hS h => chartPos_mono hS h) chartPos
        fun hS h => chartPos_mono hS h) ≪≫
    Functor.isoWhiskerRight (AlternatingCech.totalOnPrecompIso _ _ _).symm _

/-- **Fubini for derived pushforwards**: pushing forward from `Y × (X × Z)` along the second
projection to `X × Z` and then to `Z` is pulling back along the exchange of the first two
factors and pushing forward to `Y × Z` and then to `Z`. -/
def derivedPushforwardSndExchangeIso :
    derivedPushforwardSnd Y (X.prod Z) ⋙ derivedPushforwardSnd X Z ≅
      derivedPullback (Map.exchange X Y Z) ⋙ derivedPushforwardSnd X (Y.prod Z) ⋙
        derivedPushforwardSnd Y Z :=
  (CochainComplex.descendComp (pushforwardComplex Y (X.prod Z)) (pushforwardComplex X Z)).symm ≪≫
    CochainComplex.descendNatIso (pushforwardComplexExchangeIso X Y Z) ≪≫
    CochainComplex.descendComp _ (pushforwardComplex Y Z) ≪≫
    Functor.isoWhiskerRight
      (CochainComplex.descendComp _ (pushforwardComplex X (Y.prod Z)) ≪≫
        Functor.isoWhiskerRight (CochainComplex.descendMapIso (exchangeModules X Y Z) ≪≫
          (derivedPullbackIsoRestrict (Map.exchange X Y Z)
            (Map.bijective_exchange_app X Y Z)).symm) _) _ ≪≫
    Functor.associator _ _ _

end Derived

end AlgebraicGeometry.GradedRingDiagram

end
