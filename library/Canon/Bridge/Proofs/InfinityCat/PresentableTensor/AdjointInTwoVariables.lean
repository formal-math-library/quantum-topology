import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FamilyTransposition
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.InducedFunctor
import Canon.InfinityFoundations.AdjointFunctor.Proofs
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Adjoints in two variables

Let `b : C ⊗ D ⟶ T` have right adjoints in each variable.  The right adjoints of the `b (c, -)`
make up a functor `Θ : Cᵒᵖ ⊗ T ⟶ D`, built from their universal arrows in the opposites.
Exchanging the ends carries its family to a universal family of arrows `d ⟶ Θ (c, b (c, d))`, and
for each `t` the right adjoints of the `b (-, d)` give `Θ (-, t)` a left adjoint.

See more: Lurie, *Higher algebra*, Propositions 4.8.1.17 and 5.2.1.11.

## Main results

* `InfinityCat.exists_adjointInTwoVariables_of_isLeftAdjoint`: from pointwise right adjoints.
* `InfinityCat.exists_adjointInTwoVariables`: for presentable quasicategories.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.edgewiseSubdivision (toOp toSelf)

noncomputable section

namespace InfinityCat

open SSet.TwistedArrow

variable {C D T : SSet.{u}} [Quasicategory C] [Quasicategory D] [Quasicategory T]

/-- **Adjoints in two variables**, from right adjoints in each variable. -/
theorem exists_adjointInTwoVariables_of_isLeftAdjoint (b : C ⊗ D ⟶ T)
    (hc : ∀ c : C _⦋0⦌, ∃ R, IsLeftAdjoint (lift (SSet.const c) (𝟙 D) ≫ b) R)
    (hd : ∀ d : D _⦋0⦌, ∃ R, IsLeftAdjoint (lift (𝟙 C) (SSet.const d) ≫ b) R) :
    ∃ (Θ : C.op ⊗ T ⟶ D) (φ : edgewiseSubdivision.obj (C ⊗ D) ⟶ edgewiseSubdivision.obj D),
      IsArrowFamily (snd C D) (evalPair Θ) b φ ∧ IsUniversalFamily (snd C D) (evalPair Θ) b φ ∧
        ∀ t : T _⦋0⦌, ∃ L : D ⟶ C.op, IsLeftAdjoint L (lift (𝟙 C.op) (SSet.const t) ≫ Θ) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory D.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory T.op := SSet.JoyalHorn.quasicategory_op
  -- the right adjoints of the `b (c, -)`, made up in the opposites
  let g' : D.op ⊗ (C ⊗ T.op).op ⟶ T.op :=
    lift (snd _ _ ≫ opFunctor.map (fst C T.op)) (fst _ _) ≫ opTensor C D ≫ opFunctor.map b
  have hg' : ∀ y : (C ⊗ T.op : SSet.{u}) _⦋0⦌,
      sliceAt g' y = opFunctor.map (lift (SSet.const y.1) (𝟙 D) ≫ b) := fun y => by
    simp only [sliceAt, g', Functor.map_comp, ← Category.assoc, comp_lift, lift_fst, lift_snd]
    refine congrArg (· ≫ _) ?_
    simp only [const_comp]
    rfl
  obtain ⟨V, ψ, hψ, hψu⟩ := exists_arrowFamily (f := snd C T.op) (g := g') fun y => by
    obtain ⟨R, hR⟩ := hc y.1
    obtain ⟨u, -, -, hu⟩ := hR.op
    obtain ⟨e, -, he⟩ := hu y.2
    rw [hg']
    exact ⟨_, e, he⟩
  let Θ : C.op ⊗ T ⟶ D :=
    C.op ◁ toOpOp T ≫ opTensor C T.op ≫ opFunctor.map V ≫ opFunctorCompOpFunctorIso.hom.app D
  obtain ⟨χ, hχ⟩ := hψu.exists_isEquivalenceOver hψ
  let P₁ := pullback D.op.twistedDiagonal (opFunctor.map V ▷ D.op)
  let p₁ : P₁ ⟶ (C ⊗ T.op).op ⊗ D.op := pullback.snd _ _
  let E₂ := arrowsBetween (snd C T.op) g'
  let q₂ := arrowsBetween.proj (snd C T.op) g' ≫ (β_ D.op (C ⊗ T.op).op).hom
  have hp₁ : leftFibrations p₁ := MorphismProperty.of_isPullback
    (P := leftHornInclusions.{u}.rlp) (IsPullback.of_hasPullback _ _)
    (TwistedArrow.leftFibrations_twistedDiagonal _)
  have hq₂ : leftFibrations q₂ :=
    (MorphismProperty.cancel_right_of_respectsIso leftHornInclusions.{u}.rlp _ _).2
      leftFibrations_arrowsBetween
  obtain ⟨G, hG, hG'⟩ : ∃ G : E₂ ⟶ P₁, G ≫ p₁ = q₂ ∧ IsEquivalenceOver q₂ p₁ G := by
    obtain ⟨G, hG, h₁, h₂⟩ := hχ.2
    exact ⟨G, hG, hG, χ, hχ.1, CatTransfer.areNaturallyEquivalentOver_symm hq₂.isCoCartesianFibration h₂,
      CatTransfer.areNaturallyEquivalentOver_symm hp₁.isCoCartesianFibration h₁⟩
  -- the exchange of the ends
  let κ : T ⊗ (C ⊗ D).op ⟶ (C ⊗ T.op).op ⊗ D.op :=
    lift (lift (snd _ _ ≫ opFunctor.map (fst C D)) (fst _ _ ≫ toOpOp T) ≫ opTensor C T.op)
      (snd _ _ ≫ opFunctor.map (snd C D))
  let E₁ := arrowsBetween (snd C D) (evalPair Θ)
  have hD := (IsPullback.of_hasPullback D.twistedDiagonal
    (lift (snd T (C ⊗ D).op ≫ opFunctor.map (snd C D)) (evalPair Θ))).paste_horiz
    (isPullback_flipIso_inv D)
  have eD : lift (snd T (C ⊗ D).op ≫ opFunctor.map (snd C D)) (evalPair Θ) ≫
      lift (snd D.op D ≫ toOpOp D) (fst D.op D) = κ ≫ opFunctor.map V ▷ D.op := by
    have hc' : opFunctorCompOpFunctorIso.hom.app D ≫ toOpOp D = 𝟙 _ :=
      Iso.hom_inv_id_app opFunctorCompOpFunctorIso D
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [κ, Θ, evalPair, Category.assoc, lift_fst, lift_snd_assoc, whiskerRight_fst,
        lift_fst_assoc, lift_whiskerLeft_assoc]
      rw [hc']
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))
    · simp only [κ, Category.assoc, lift_snd, whiskerRight_snd, lift_fst]
  rw [eD] at hD
  let J₁ : E₁ ⟶ P₁ := pullback.lift (pullback.fst _ _ ≫ (flipIso D).inv)
    (arrowsBetween.proj _ _ ≫ κ) (hD.w.trans (Category.assoc _ _ _).symm)
  have hY : IsPullback J₁ (arrowsBetween.proj (snd C D) (evalPair Θ)) p₁ κ :=
    IsPullback.of_right (by rw [pullback.lift_fst]; exact hD) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
  let P := pullback T.twistedDiagonal (opFunctor.map b ▷ T)
  let p : P ⟶ T ⊗ (C ⊗ D).op := pullback.snd _ _ ≫ (β_ (C ⊗ D).op T).hom
  have hp : leftFibrations p :=
    (MorphismProperty.cancel_right_of_respectsIso leftHornInclusions.{u}.rlp _ _).2
      (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
        (IsPullback.of_hasPullback _ _) (TwistedArrow.leftFibrations_twistedDiagonal T))
  have hT := ((IsPullback.of_horiz_isIso (fst := 𝟙 P) (snd := p)
    (f := pullback.snd T.twistedDiagonal (opFunctor.map b ▷ T)) (g := (β_ (C ⊗ D).op T).inv)
      ⟨by simp [p]⟩).paste_horiz (IsPullback.of_hasPullback _ _)).paste_horiz
    (isPullback_flipIso_inv T)
  let κ₂ : T ⊗ (C ⊗ D).op ⟶ D.op ⊗ (C ⊗ T.op).op := κ ≫ (β_ D.op (C ⊗ T.op).op).inv
  have eT : ((β_ (C ⊗ D).op T).inv ≫ opFunctor.map b ▷ T) ≫
      lift (snd T.op T ≫ toOpOp T) (fst T.op T) =
      κ₂ ≫ lift (snd D.op (C ⊗ T.op).op ≫ opFunctor.map (snd C T.op)) g' := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [κ₂, κ, Category.assoc, lift_fst, whiskerRight_snd_assoc,
        braiding_inv_snd_assoc, lift_fst_assoc]
      rw [opTensor_snd, lift_snd]
    · simp only [κ₂, κ, g', Category.assoc, lift_snd, whiskerRight_fst,
        braiding_inv_fst_assoc]
      simp only [← Category.assoc]
      refine congrArg (· ≫ opFunctor.map b) ?_
      simp only [Category.assoc, comp_lift_assoc, lift_snd, lift_fst_assoc,
        braiding_inv_fst,
        braiding_inv_snd_assoc]
      rw [opTensor_fst, lift_fst]
      rfl
  rw [eT] at hT
  let J₂ : P ⟶ E₂ := pullback.lift ((𝟙 P ≫ pullback.fst _ _) ≫ (flipIso T).inv) (p ≫ κ₂)
    (hT.w.trans (Category.assoc _ _ _).symm)
  have hX : IsPullback J₂ p (arrowsBetween.proj (snd C T.op) g') κ₂ :=
    IsPullback.of_right (by rw [pullback.lift_fst]; exact hT) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
  have hX' : IsPullback J₂ p q₂ κ := by
    have h := hX.paste_horiz (IsPullback.of_horiz_isIso (fst := 𝟙 E₂)
      (snd := arrowsBetween.proj (snd C T.op) g') (f := q₂)
      (g := (β_ D.op (C ⊗ T.op).op).hom) ⟨Category.id_comp _⟩)
    simpa [κ₂] using h
  let i : P ⟶ E₁ := hY.lift (J₂ ≫ G) p (by rw [Category.assoc, hG]; exact hX'.w)
  have hi : i ≫ arrowsBetween.proj _ _ = p := hY.lift_snd _ _ _
  have hw : ∀ s, HigherCat.IsWeakEquivalence (leftFibrations.onFibre i hi s) :=
    isWeakEquivalence_onFibre_of_isPullback hG hG'.isWeakEquivalence_onFibre hX' hY hi
      (hY.lift_fst _ _ _)
  obtain ⟨φ, hφ, hφu⟩ := exists_isUniversalFamily_of_twisted i hi hw
  refine ⟨Θ, φ, hφ, hφu, fun t => ?_⟩
  -- the left adjoint of `Θ (-, t)`
  let Θt : C.op ⟶ D := lift (𝟙 C.op) (SSet.const t) ≫ Θ
  let Θ' : (⟨C.op, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨D, inferInstance⟩ :=
    ObjectProperty.homMk Θt
  suffices h : ∀ d : D _⦋0⦌, ∃ v : (underObjects Θt d) _⦋0⦌, IsStronglyInitial v by
    obtain ⟨L, hL⟩ := exists_isLeftAdjoint_of_underObjects Θ' h
    exact ⟨L.hom, hL⟩
  intro d
  let a : C.op ⟶ T ⊗ (C ⊗ D).op :=
    lift (SSet.const t) (lift (𝟙 C.op) (SSet.const (opObjEquiv.symm d)) ≫ opTensor C D)
  have ha : a ≫ snd _ _ ≫ opFunctor.map (snd C D) = SSet.const (opObjEquiv.symm d) := by
    rw [lift_snd_assoc, Category.assoc, opTensor_snd, lift_snd]
  have hag : a ≫ evalPair Θ = Θt := by
    rw [evalPair, ← Category.assoc]
    refine congrArg (· ≫ Θ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [a, Category.assoc, lift_fst, lift_snd_assoc]
      rw [opTensor_fst, lift_fst]
    · simp only [a, Category.assoc, lift_snd, lift_fst]
  let a' : C.op ⟶ D.op ⊗ (C ⊗ T.op).op := a ≫ κ₂
  have ha' : a' ≫ snd _ _ ≫ opFunctor.map (snd C T.op) =
      SSet.const (opObjEquiv.symm (opObjEquiv.symm t : T.op _⦋0⦌)) := by
    simp only [a', a, κ₂, κ, Category.assoc, braiding_inv_snd_assoc, lift_fst_assoc]
    rw [opTensor_snd, lift_snd, lift_fst_assoc, const_comp]
    rfl
  have hag' : a' ≫ g' = opFunctor.map (lift (𝟙 C) (SSet.const d) ≫ b) := by
    simp only [a', a, κ₂, κ, g', Functor.map_comp, Category.assoc, comp_lift_assoc,
      braiding_inv_fst, braiding_inv_snd_assoc, lift_fst_assoc, lift_snd,
      lift_snd_assoc]
    simp only [← Category.assoc]
    refine congrArg (· ≫ opFunctor.map b) ?_
    simp only [Category.assoc]
    rw [opTensor_fst, opTensor_fst, opTensor_snd, lift_snd, lift_fst]
    simp only [lift_fst]
    rfl
  obtain ⟨R, hR⟩ := hd d
  obtain ⟨u, -, -, hu⟩ := hR.op
  obtain ⟨e, -, he⟩ := hu (opObjEquiv.symm t)
  obtain ⟨e', he'⟩ : ∃ (e' : Edge (opObjEquiv.symm t : T.op _⦋0⦌)
      ((a' ≫ g').app _ ((opFunctor.map R).app _ (opObjEquiv.symm t)))),
      IsUniversalArrow (a' ≫ g') e' := by
    rw [hag']
    exact ⟨e, he⟩
  obtain ⟨v, hv⟩ := arrowsBetween.exists_isStronglyInitial_fibre a' ha' he'
  let k := ((IsPullback.of_hasPullback p a).paste_horiz hX).isoIsPullback _ _
    (IsPullback.of_hasPullback (arrowsBetween.proj (snd C T.op) g') a')
  have hv₀ : IsStronglyInitial (k.inv.app _ v) :=
    (leftFibrations.isStronglyInitial_app_iff_of_rlp (MorphismProperty.of_isIso _ k.inv) v).2 hv
  let Φ : pullback p a ⟶ pullback (arrowsBetween.proj (snd C D) (evalPair Θ)) a :=
    pullback.map _ _ _ _ i (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hi.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hΦ : Φ ≫ pullback.snd _ _ = pullback.snd p a :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  let z := Φ.app _ (k.inv.app _ v)
  have hz : IsStronglyInitial z := (leftFibrations.isStronglyInitial_app_iff
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (IsPullback.of_hasPullback p a) hp)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (IsPullback.of_hasPullback _ a) leftFibrations_arrowsBetween) Φ hΦ
    (isWeakEquivalence_onFibre_of_isPullback hi hw (IsPullback.of_hasPullback p a)
      (IsPullback.of_hasPullback _ a) hΦ (pullback.lift_fst _ _ _)) _).2 hv₀
  let π : pullback (arrowsBetween.proj (snd C D) (evalPair Θ)) a ⟶ edgewiseSubdivision.obj D :=
    pullback.fst _ _ ≫ pullback.fst _ _
  let c := (pullback.snd (arrowsBetween.proj (snd C D) (evalPair Θ)) a).app _ z
  have hs : π ≫ toOp D = SSet.const (opObjEquiv.symm d) := by
    simp only [π, Category.assoc]
    rw [(arrowsBetween.ends _).1, pullback.condition_assoc, ha, comp_const]
  have ht : π ≫ toSelf D = pullback.snd _ _ ≫ a ≫ evalPair Θ := by
    simp only [π, Category.assoc]
    rw [(arrowsBetween.ends _).2, pullback.condition_assoc]
  let η : Edge d ((a ≫ evalPair Θ).app _ c) := Edge.mk (edge (π.app _ z)).edge
    ((edge _).src_eq.trans ((congrArg opObjEquiv
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hs _) z).trans
        (const_app_vertex _ _))).trans (opObjEquiv.apply_symm_apply d)))
    ((edge _).tgt_eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app ht _) z))
  have hη : IsUniversalArrow (a ≫ evalPair Θ) η :=
    arrowsBetween.isUniversalArrow_of_isStronglyInitial_fibre a ha hz rfl rfl
  rw [← hag]
  exact ⟨underObjects.ofEdge η, underObjects.isStronglyInitial_of_isUniversalArrow hη⟩

/-- **A map preserving colimits in each variable has an adjoint in two variables.** -/
theorem exists_adjointInTwoVariables {C D T : SSet.{w + 1}} [Quasicategory C] [Quasicategory D]
    [Quasicategory T] (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D)
    (hT : IsPresentable.{w} T) (b : C ⊗ D ⟶ T)
    (hb : diagramVertex b ∈ separatelyCocontinuousMaps.{w} C D T) :
    ∃ (Θ : C.op ⊗ T ⟶ D) (φ : edgewiseSubdivision.obj (C ⊗ D) ⟶ edgewiseSubdivision.obj D),
      IsArrowFamily (snd C D) (evalPair Θ) b φ ∧ IsUniversalFamily (snd C D) (evalPair Θ) b φ ∧
        ∀ t : T _⦋0⦌, ∃ L : D ⟶ C.op, IsLeftAdjoint L (lift (𝟙 C.op) (SSet.const t) ≫ Θ) := by
  have hb' : _ ∧ _ := hb
  rw [homOfVertex_diagramVertex_eq] at hb'
  exact exists_adjointInTwoVariables_of_isLeftAdjoint b
    (fun c => ((InfinityFoundations.adjointFunctorTheorem_proved.1 D T hD hT _).1).2 (hb'.2 c))
    fun d => ((InfinityFoundations.adjointFunctorTheorem_proved.1 C T hC hT _).1).2 (hb'.1 d)

end InfinityCat
