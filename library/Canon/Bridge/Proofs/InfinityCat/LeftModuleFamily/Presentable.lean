import Canon.Bridge.Proofs.InfinityCat.FunctorModule.Presentable
import Canon.Bridge.Proofs.InfinityCat.TensorPairing.Bilinear
import Canon.Bridge.Proofs.InfinityCat.TensorPairing.UnderlyingLinear
import Canon.InfinityCat.LeftModules.Proofs
import Canon.Lemmas.InfinityCat.LeftModuleFamily.Segal
import Canon.Lemmas.InfinityCat.Monadicity.ForgetModulesConservative

/-!
# Left modules in a presentable module form a presentable module

A module with a linear functor to a presentable one that is conservative and preserves small
colimits on underlying infinity-categories is presentable as soon as its underlying
infinity-category is: the action followed by the functor is the action of the target.  For the
underlying functor of left modules the underlying infinity-category is that of the left modules
over the algebra, which is presentable (Lurie, *Higher algebra*, Corollary 4.2.3.7).

## Main results

* `InfinityCat.IsPresentablyLeftTensored.of_conservative`
* `InfinityCat.leftModuleFamily.isPresentableCommutativeModule`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Presentability of a tensored infinity-category passes back along a linear functor that is
conservative and preserves small colimits on underlying infinity-categories, to a presentable
source. -/
theorem IsPresentablyLeftTensored.of_conservative {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {r : M ⟶ A} {r' : N ⟶ A} (h : IsPresentablyLeftTensored.{w} p r)
    (h' : IsLeftTensored p r') [Quasicategory (tensoredUnderlying p r' : SSet.{u})]
    (hN : IsPresentable.{w} (tensoredUnderlying p r' : SSet.{u})) (θ : N ⟶ M) (hθr : θ ≫ r = r')
    (hθc : ∀ e, IsCoCartesianEdge (r' ≫ p) e → IsCoCartesianEdge (r ≫ p) (θ.app _ e))
    (hθp : θ ≫ r ≫ p = r' ≫ p)
    (hcons : IsConservative (fibreMap θ hθp (NDelta.pt fun _ : Fin 1 => ⦋0⦌)))
    (hθ₀ : SSet.PreservesSmallColimits.{w} (fibreMap θ hθp (NDelta.pt fun _ : Fin 1 => ⦋0⦌))) :
    IsPresentablyLeftTensored.{w} p r' := by
  obtain ⟨hl, ⟨hU, -⟩, hT⟩ := h
  refine ⟨h', ⟨inferInstance, hN⟩, ?_⟩
  rintro T' ⟨F', D', hF', hD', hFD'⟩
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have := hl.isDeltaMonoidal.isCoCartesianFibration.1
  have := hl.isCoCartesianFibration.1
  have := h'.isCoCartesianFibration.1
  have := quasicategory_fibre p (NDelta.pt fun _ : Fin 1 => ⦋1⦌)
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := hU
  obtain ⟨F, hF⟩ := hl.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2)))
  obtain ⟨D, hD⟩ := hl.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2)))
  obtain ⟨-, -, G, hG, -⟩ := id (hl.isEquivalence_lift_one hF)
  let T := G ≫ D
  have hTD : AreNaturallyEquivalent D
      (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T) := by
    simpa only [T, Category.assoc, Category.id_comp] using hG.comp_right D
  have hTp := hT T ⟨F, D, hF, hD, hTD⟩
  let t₁ := fibreMap θ hθp (NDelta.pt fun _ : Fin 1 => ⦋1⦌)
  let t₀ := fibreMap θ hθp (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  have key : ∀ {i : Fin 2} {X : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
      tensoredUnderlying p r} {X' : (fibre (r' ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
      tensoredUnderlying p r'},
      IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ i)) X →
      IsAssociatedFunctor (r' ≫ p) (NDelta.edgeOf (SimplexCategory.δ i)) X' →
      AreNaturallyEquivalent (X' ≫ t₀) (t₁ ≫ X) := fun {i X X'} hX hX' => by
    obtain ⟨g, ⟨hgp, hgc⟩, hg₀, hg₁⟩ := hX'
    refine areNaturallyEquivalent_of_areEquivalentMaps
      (hX.areEquivalentMaps_of_transformation hl.isCoCartesianFibration (G := g ≫ θ)
        ⟨?_, fun k => ?_⟩ ?_ ?_)
    · exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hθp).trans hgp)
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hθc _ (hgc k)
    · rw [reassoc_of% hg₀]
      exact (Subcomplex.lift_ι _ _).symm
    · rw [reassoc_of% hg₁]
      exact (congrArg (X' ≫ ·) (Subcomplex.lift_ι _ _).symm).trans (Category.assoc _ _ _).symm
  have hr₁ : t₁ ≫ fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌) =
      fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌) := by
    rw [← cancel_mono (fibre p _).ι]
    simp only [t₁, fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hθr]
  -- the action followed by the functor is the action of the target
  refine PreservesColimitsInEachVariable.of_isConservative (U := t₀)
    (W := (_ ◁ t₀) ≫ T) ?_ hcons ⟨fun y => ?_, fun x => ?_⟩ hθ₀ hN.1
  · refine AreNaturallyEquivalent.cancel_isEquivalence_left (h'.isEquivalence_lift_one hF') ?_
    have hT' := (hFD'.comp_right t₀).symm
    replace hT' := (congrArg (AreNaturallyEquivalent · (D' ≫ t₀))
      (Category.assoc (lift (fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F') T' t₀)).mp hT'
    refine hT'.trans ((key hD hD').trans ((hTD.comp_left t₁).trans ?_))
    have h₂ := ((key hF hF').symm.lift (fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌))).comp_right
      T
    rw [← Category.assoc t₁, comp_lift, hr₁]
    exact (congrArg (AreNaturallyEquivalent _) (lift_whiskerLeft_assoc _ _ _ _)).mpr h₂
  · refine (congrArg SSet.PreservesSmallColimits.{w}
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) ?_))).mpr (hTp.1 (t₀.app _ y))
    exact (lift_whiskerLeft _ _ _).trans (congrArg (lift _) (const_comp _ _))
  · refine (congrArg SSet.PreservesSmallColimits.{w} ?_).mpr
      (PresentableObj.preservesSmallColimits_comp hθ₀ (hTp.2 x))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T) ?_).trans (Category.assoc _ _ _))
    refine (lift_whiskerLeft _ _ _).trans ((congrArg (lift _) (Category.id_comp _)).trans ?_)
    exact ((comp_lift _ _ _).trans (congrArg₂ lift (comp_const _ _) (Category.comp_id _))).symm

/-- A module over a module that is presentable, by a conservative linear functor preserving small
colimits on underlying infinity-categories, is presentable if its underlying infinity-category
is. -/
theorem IsPresentableCommutativeModule.of_conservative {V M N : SSet.{u}} {q : V ⟶ NFin.{u}}
    {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V} {s' : N ⟶ NMarked.{u} Unit} {r' : N ⟶ V}
    (hM : IsPresentableCommutativeModule.{w} q s r) (hN : IsCommutativeModule q s' r')
    [Quasicategory (fibre s' (NMarked.pt 0) : SSet.{u})]
    (hNp : IsPresentable.{w} (fibre s' (NMarked.pt 0) : SSet.{u}))
    {U : N ⟶ M} (hU : IsCocontinuousModuleFunctor.{w} s' r' s r U) (hUs : U ≫ s = s')
    (hcons : IsConservative (fibreMap U hUs (NMarked.pt 0))) :
    IsPresentableCommutativeModule.{w} q s' r' := by
  obtain ⟨h, hpres⟩ := hM
  obtain ⟨hUr, _, hUc, hUp⟩ := hU
  refine ⟨hN, ?_⟩
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  let θ : commutativeModuleRestriction s' ⟶ commutativeModuleRestriction s :=
    pullback.map s' NMarked.cut.{u} s NMarked.cut.{u} U (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hUs.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hθs : θ ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hθf : θ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ U := pullback.lift_fst _ _ _
  have hrM : commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q =
      pullback.snd _ _ := pullback.lift_snd _ _ _
  have hrN : commutativeModuleRestrictionToMonoidal q s' r' hN.comp_eq ≫ associativeMonoidal q =
      pullback.snd _ _ := pullback.lift_snd _ _ _
  have hθr : θ ≫ commutativeModuleRestrictionToMonoidal q s r h.comp_eq =
      commutativeModuleRestrictionToMonoidal q s' r' hN.comp_eq := by
    refine pullback.hom_ext ?_ ?_
    · simp only [θ, commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, hUr]
    · simp only [θ, commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_snd,
        Category.comp_id]
  have hθp : θ ≫ commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q =
      commutativeModuleRestrictionToMonoidal q s' r' hN.comp_eq ≫ associativeMonoidal q := by
    rw [hrM, hrN, hθs]
  have sqM : IsPullback (pullback.fst s NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q) s
      NMarked.cut := hrM.symm ▸ IsPullback.of_hasPullback _ _
  have sqN : IsPullback (pullback.fst s' NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q s' r' hN.comp_eq ≫ associativeMonoidal q) s'
      NMarked.cut := hrN.symm ▸ IsPullback.of_hasPullback _ _
  have hv : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌) = NMarked.pt 0 :=
    ComposableArrows.ext₀ rfl
  obtain ⟨eN, heN⟩ := exists_fibre_iso_of_isPullback sqN hv
  obtain ⟨eM, heM⟩ := exists_fibre_iso_of_isPullback sqM hv
  have := hN.isLeftTensored.isCoCartesianFibration.1
  have := h.isCoCartesianFibration.1
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre (commutativeModuleRestrictionToMonoidal q s' r' hN.comp_eq ≫
    associativeMonoidal q) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  have hθ₀ : fibreMap θ hθp (NDelta.pt fun _ : Fin 1 => ⦋0⦌) =
      (eN.hom ≫ fibreMap U hUs (NMarked.pt 0)) ≫ eM.inv := by
    rw [Iso.eq_comp_inv, ← cancel_mono (fibre s _).ι]
    simp only [Category.assoc, fibreMap, Subcomplex.lift_ι, heM, Subcomplex.lift_ι_assoc, hθf]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ U) heN.symm).trans (Category.assoc _ _ _))
  refine hpres.of_conservative hN.isLeftTensored
    ((isEquivalence_of_isIso eN.hom).isPresentable_iff.2 hNp) θ hθr (fun e he => ?_) hθp ?_ ?_
  · rw [hrN] at he
    rw [hrM]
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
    rw [← NatTrans.comp_app_apply, hθf]
    exact hUc _ (hN.isCoCartesianFibration.isCoCartesianEdge_app_of_isPullback
      (IsPullback.of_hasPullback _ _) he)
  · rw [hθ₀]
    refine Monadicity.isConservative_comp_inv (fun x y e he => ?_) eM
    exact (isEquivalence_of_isIso eN.hom).isInvertibleEdge_of_map e (hcons _ he)
  · rw [hθ₀]
    obtain ⟨_, hQ⟩ := hpres.2.1
    exact PresentableObj.preservesSmallColimits_comp
      (PresentableObj.preservesSmallColimits_comp
        (isEquivalence_of_isIso eN.hom).preservesSmallColimits hUp)
      (isEquivalence_of_isIso eM.inv).preservesSmallColimits

namespace leftModuleFamily

variable (C : SymmetricMonoidalInfinityCategory.{w + 1}) {M : SSet.{w + 1}}
  {s : M ⟶ NMarked.{w + 1} Unit} {r : M ⟶ C.total}
  (A : (algebraObjects (associativeMonoidal C.proj)) _⦋0⦌)

/-- Over a presentably symmetric monoidal infinity-category the left modules in a presentable
module have a presentable infinity-category over the set without points. -/
theorem isPresentable_fibre_zero (hC : C.IsPresentablySymmetricMonoidal.{w})
    (hM : IsPresentableCommutativeModule.{w} C.proj s r)
    [Quasicategory (fibre (toBase C.proj s r A) (NMarked.pt 0) : SSet.{w + 1})] :
    IsPresentable.{w} (fibre (toBase C.proj s r A) (NMarked.pt 0) : SSet.{w + 1}) := by
  obtain ⟨h, hP⟩ := hM
  obtain ⟨Ψ, -, -, -, -, -, hΨ⟩ := exists_isEquivalence_fibre_zero A h
  have := hΨ.2.1
  obtain ⟨_, _, _, hp, -⟩ :=
    (algebras_and_modules_are_presentable_proved.{w, w + 1} C hC (restrictionMap h) hP).2.2.1 A
  exact hΨ.isPresentable_iff.2 hp

/-- **The left modules in a presentable module form a presentable module.** -/
theorem isPresentableCommutativeModule (hC : C.IsPresentablySymmetricMonoidal.{w})
    (hM : IsPresentableCommutativeModule.{w} C.proj s r) :
    IsPresentableCommutativeModule.{w} C.proj (toBase C.proj s r A) (toAlgebra C.proj s r A) := by
  obtain ⟨h, -⟩ := id hM
  obtain ⟨U, hU⟩ := exists_underlyingFunctor (A := A) h
  have hN := isCommutativeModule A h
  have := hN.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{w + 1} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre (toBase C.proj s r A) (NMarked.pt 0)
  exact hM.of_conservative hN (isPresentable_fibre_zero C A hC hM)
    (hU.isCocontinuousModuleFunctor hM) hU.comp_base (hU.isConservative_fibreMap h)

end leftModuleFamily

end InfinityCat
