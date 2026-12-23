import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ModuleColimits
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.LeftModuleFamily.UnderlyingComparison
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Colimits of left modules in a presentable module

In a module in presentable infinity-categories the left modules over the set without points
have small colimits, and the underlying object preserves them.

See more: Lurie, *Higher algebra*, Corollary 4.2.3.5.

## Main results

* `InfinityCat.leftModuleFamily.areNaturallyEquivalent_underlyingMap`
* `InfinityCat.leftModuleFamily.hasColimitsOfShape_fibre_zero`
* `InfinityCat.leftModuleFamily.preservesSmallColimits_underlyingMap`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat.leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- The underlying infinity-category of the restriction is that of the module. -/
theorem exists_restrictionUnderlying_iso (h : IsCommutativeModule q s r) :
    ∃ e : (tensoredUnderlying (associativeMonoidal q) (restrictionMap h) : SSet.{u}) ≅
        fibre s (NMarked.pt 0),
      e.hom ≫ (fibre s (NMarked.pt 0)).ι =
        (tensoredUnderlying (associativeMonoidal q) (restrictionMap h)).ι ≫ pullback.fst _ _ := by
  have hsq : IsPullback (pullback.fst s NMarked.cut.{u})
      (restrictionMap h ≫ associativeMonoidal q) s NMarked.cut := by
    rw [show restrictionMap h ≫ associativeMonoidal q = pullback.snd s NMarked.cut.{u} from
      pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  exact exists_fibre_iso_of_isPullback hsq (ComposableArrows.ext₀ rfl)

/-- **The comparison with the modules over the algebra keeps the underlying objects**, up to
natural equivalence. -/
theorem areNaturallyEquivalent_underlyingMap (h : IsCommutativeModule q s r)
    {Ψ : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ restrictedModules A h}
    {H : (NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) ⊗ Δ[1] ⟶
      commutativeModuleRestriction s}
    (hH₀ : ι₀ ≫ H = zeroValue q s r A) (hH₁ : ι₁ ≫ H = (NDelta.{u} 1 ◁ Ψ) ≫ restrictedFamily A h)
    (hHr : H ≫ restrictionMap h = algebraCylinder q s r A) (hH : IsInvertibleTransformation H)
    (e : (tensoredUnderlying (associativeMonoidal q) (restrictionMap h) : SSet.{u}) ≅
      fibre s (NMarked.pt 0))
    (he : e.hom ≫ (fibre s (NMarked.pt 0)).ι =
      (tensoredUnderlying (associativeMonoidal q) (restrictionMap h)).ι ≫ pullback.fst _ _) :
    AreNaturallyEquivalent (underlyingMap (q := q) (s := s) (r := r) A)
      (Ψ ≫ leftModulesForget (associativeMonoidal q) (restrictionMap h) A ≫ e.hom) := by
  let F : SSet.{u} := (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})
  let c : F ⟶ NDelta.{u} 1 ⊗ F := lift (SSet.const (NDelta.pt fun _ => ⦋0⦌)) (𝟙 F)
  let W : F ⊗ Δ[1] ⟶ M := (c ▷ Δ[1]) ≫ H ≫ pullback.fst _ _
  have hsnd : H ≫ pullback.snd _ _ = fst _ _ ≫ fst _ _ := by
    have := congrArg (· ≫ pullback.snd q (NDelta.cut.{u} 1)) hHr
    simpa only [Category.assoc, commutativeModuleRestrictionToMonoidal, pullback.lift_snd]
      using this
  have hW : W ≫ s = SSet.const (NMarked.pt 0) := by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hsnd,
      whiskerRight_fst_assoc, lift_fst_assoc, const_comp, comp_const]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  refine ⟨Subcomplex.lift W (range_le_fibre _ _ _ hW), ?_, ?_, fun x => ?_⟩
  · refine (cancel_mono (fibre s (NMarked.pt 0)).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, underlyingMap, Subcomplex.lift_ι]
    refine Eq.trans (?_ : ι₀ ≫ W = c ≫ (ι₀ ≫ H) ≫ pullback.fst _ _) ?_
    · rfl
    · rw [hH₀, pullback.lift_fst]
      rfl
  · refine (cancel_mono (fibre s (NMarked.pt 0)).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, Category.assoc, Category.assoc, he]
    refine Eq.trans (?_ : ι₁ ≫ W = c ≫ (ι₁ ≫ H) ≫ pullback.fst _ _) ?_
    · rfl
    · rw [hH₁, restrictedFamily, MonoidalClosed.uncurry_eq]
      rfl
  · have : Quasicategory M := h.isIsofibration.1
    have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
    have := h.isLeftTensored.isIsofibration.1
    refine isInvertibleEdge_fibre_of_map h.isCoCartesianFibration _ ?_
    refine Eq.mpr (congrArg _ ?_) (LocalizationExistence.isInvertibleEdge_app
      (pullback.fst s NMarked.cut.{u})
      ((isInvertibleEdge_iff_edge _).1 (hH (NDelta.pt (fun _ => ⦋0⦌), x))))
    refine (congrArg SSet.yonedaEquiv (?_ : lift (SSet.const x) (𝟙 Δ[1]) ≫ W = (lift (SSet.const
      ((NDelta.pt fun _ => ⦋0⦌, x) : (NDelta.{u} 1 ⊗ F) _⦋0⦌)) (𝟙 Δ[1]) ≫ H) ≫
        pullback.fst s NMarked.cut.{u})).trans (SSet.yonedaEquiv_comp _ _)
    rfl

/-- The left modules over the set without points have small colimits. -/
theorem hasColimitsOfShape_fibre_zero (hM : IsPresentableCommutativeModule.{w} q s r)
    {K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n)) :
    HasColimitsOfShape K (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) := by
  obtain ⟨h, hP⟩ := hM
  obtain ⟨Ψ, -, -, -, -, -, hΨ⟩ := exists_isEquivalence_fibre_zero A h
  have := hΨ.1
  have := hΨ.2.1
  refine hasColimitsOfShape_of_isCocomplete (?_ : IsCocomplete.{w} _) hK
  refine hΨ.hasSmallColimits_iff.2 fun L hL p => ?_
  obtain ⟨k, x, hk₀, hk⟩ := hP.hasColimitsOfShape_leftModulesOver hL A p
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) k x hk₀ hk.1
  rw [← hc, ← ha] at hk
  exact ⟨c, hk.sset⟩

/-- **The underlying object of a left module preserves small colimits.** -/
theorem preservesSmallColimits_underlyingMap (hM : IsPresentableCommutativeModule.{w} q s r) :
    PreservesSmallColimits.{w} (underlyingMap (q := q) (s := s) (r := r) A) := by
  obtain ⟨h, hP⟩ := id hM
  obtain ⟨Ψ, H, hH₀, hH₁, hHr, hH, hΨ⟩ := exists_isEquivalence_fibre_zero A h
  obtain ⟨e, he⟩ := exists_restrictionUnderlying_iso h
  have := hΨ.1
  have := hΨ.2.1
  obtain ⟨_, hQ⟩ := hP.2.1
  have := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt 0)
  refine preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => (hQ.hasColimitsOfShape hK).of_iso e) ?_
    (areNaturallyEquivalent_underlyingMap A h hH₀ hH₁ hHr hH e he).symm
  exact PresentableObj.preservesSmallColimits_comp hΨ.preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp
    ((preservesSmallColimits_iff _).2 fun K hK =>
      hP.preservesColimitsOfShape_leftModulesForget hK A)
    (isEquivalence_of_isIso e.hom).preservesSmallColimits)

end InfinityCat.leftModuleFamily
