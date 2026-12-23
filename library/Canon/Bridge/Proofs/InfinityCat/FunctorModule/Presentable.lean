import Canon.Bridge.Proofs.InfinityCat.FunctorModule.Basic
import Canon.Bridge.Proofs.InfinityCat.FunctorModule.Comparison
import Canon.InfinityCat.ModuleExteriorProduct
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges

/-!
# Restriction of presentable modules along colimit-preserving functors

A module in presentable infinity-categories restricts, along a symmetric monoidal functor that
preserves small colimits on underlying infinity-categories, to such a module over the source.
In particular a colimit-preserving symmetric monoidal functor to a presentably symmetric monoidal
infinity-category makes its target a presentable module over the source.

See more: Lurie, *Higher algebra*, Sections 4.2.3 and 4.8.4.

## Main results

* `InfinityCat.IsPresentableCommutativeModule.restrictAlong`
* `InfinityCat.functorModule.isPresentableCommutativeModule`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V W M : SSet.{u}} {q : V ⟶ NFin.{u}} {qW : W ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}
  {r : M ⟶ V} {f : W ⟶ V}

/-- **Restriction of a presentable module.** -/
theorem IsPresentableCommutativeModule.restrictAlong
    (h : IsPresentableCommutativeModule.{w} q s r) (hW : IsSymmetricMonoidal qW)
    (hF : IsSymMonFunctor qW q f)
    (hf₁ : SSet.PreservesSmallColimits.{w} (fibreMap f hF.1 (NFin.pt.{u} 1))) :
    IsPresentableCommutativeModule.{w} qW (pullback.fst r f ≫ s) (pullback.snd r f) := by
  obtain ⟨hM, hpres⟩ := h
  have hm := hM.restrictAlong hW hF
  refine ⟨hm, ?_⟩
  obtain ⟨hf, hfc⟩ := hF
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  let t : pullback r f ⟶ M := pullback.fst r f
  let θ : commutativeModuleRestriction (t ≫ s) ⟶ commutativeModuleRestriction s :=
    pullback.map (t ≫ s) NMarked.cut.{u} s NMarked.cut.{u} t (𝟙 _) (𝟙 _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  let φ : pullback qW (NDelta.cut.{u} 1) ⟶ pullback q (NDelta.cut.{u} 1) :=
    pullback.map qW (NDelta.cut.{u} 1) q (NDelta.cut.{u} 1) f (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hf.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hrP : commutativeModuleRestrictionToMonoidal qW (t ≫ s) (pullback.snd r f) hm.comp_eq ≫
      associativeMonoidal qW = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hrM : commutativeModuleRestrictionToMonoidal q s r hM.comp_eq ≫ associativeMonoidal q =
      pullback.snd _ _ := pullback.lift_snd _ _ _
  have hθs : θ ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hθf : θ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ t := pullback.lift_fst _ _ _
  have hφs : φ ≫ associativeMonoidal q = associativeMonoidal qW :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hmapM : ∀ e, IsCoCartesianEdge (t ≫ s) e → IsCoCartesianEdge s (t.app _ e) := fun e he =>
    isCoCartesianEdge_app_of_exists_lift hM.isCoCartesianFibration.1 hm.isCoCartesianFibration.1 _
      (fun x e hx => by
        obtain ⟨e', h₁, h₂, h₃, -, h₅⟩ := hM.exists_edge_restrictAlong hW hfc x e hx hf
        exact ⟨e', h₁, h₂, h₃, h₅⟩) he
  have hθp : θ ≫ commutativeModuleRestrictionToMonoidal q s r hM.comp_eq ≫ associativeMonoidal q =
      commutativeModuleRestrictionToMonoidal qW (t ≫ s) (pullback.snd r f) hm.comp_eq ≫
        associativeMonoidal qW := (congrArg (θ ≫ ·) hrM).trans (hθs.trans hrP.symm)
  refine hpres.of_comparison hm.isLeftTensored θ φ ?_ hφs (fun e he => ?_) hθp ?_ ?_
  · refine pullback.hom_ext ?_ ?_
    · simp only [θ, φ, t, commutativeModuleRestrictionToMonoidal, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc]
      rw [pullback.condition]
    · simp only [θ, φ, t, commutativeModuleRestrictionToMonoidal, Category.assoc,
        pullback.lift_snd, Category.comp_id]
  · rw [hrP] at he
    rw [hrM]
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
    rw [← NatTrans.comp_app_apply, hθf]
    exact hmapM _ (hm.isCoCartesianFibration.isCoCartesianEdge_app_of_isPullback
      (IsPullback.of_hasPullback _ _) he)
  · have sqM : IsPullback (pullback.fst s NMarked.cut.{u})
        (commutativeModuleRestrictionToMonoidal q s r hM.comp_eq ≫ associativeMonoidal q) s
        NMarked.cut := hrM.symm ▸ IsPullback.of_hasPullback _ _
    have sqP : IsPullback (pullback.fst (t ≫ s) NMarked.cut.{u})
        (commutativeModuleRestrictionToMonoidal qW (t ≫ s) (pullback.snd r f) hm.comp_eq ≫
          associativeMonoidal qW) (t ≫ s) NMarked.cut := hrP.symm ▸ IsPullback.of_hasPullback _ _
    have hv : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌) = NMarked.pt 0 :=
      ComposableArrows.ext₀ rfl
    obtain ⟨eP, heP⟩ := exists_fibre_iso_of_isPullback sqP hv
    obtain ⟨eM, heM⟩ := exists_fibre_iso_of_isPullback sqM hv
    have h₀ := hM.isEquivalence_fibreMap_restrictAlong hW ⟨hf, hfc⟩
    refine (congrArg IsEquivalence ?_).mp (h₀.iso_comp_iso eP eM.symm)
    rw [Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq, ← cancel_mono (fibre s _).ι]
    simp only [Category.assoc, fibreMap, Subcomplex.lift_ι, heM,
      Subcomplex.lift_ι_assoc, hθf]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ t) heP).trans (Category.assoc _ _ _))
  · have hv : (NDelta.cut.{u} 1).app _ (NDelta.pt fun _ : Fin 1 => ⦋1⦌) = NFin.pt 1 :=
      ComposableArrows.ext₀ rfl
    have sqW : IsPullback (pullback.fst qW (NDelta.cut.{u} 1)) (associativeMonoidal qW) qW
        (NDelta.cut.{u} 1) := IsPullback.of_hasPullback _ _
    have sqV : IsPullback (pullback.fst q (NDelta.cut.{u} 1)) (associativeMonoidal q) q
        (NDelta.cut.{u} 1) := IsPullback.of_hasPullback _ _
    obtain ⟨cW, hcW⟩ := exists_fibre_iso_of_isPullback sqW hv
    obtain ⟨cV, hcV⟩ := exists_fibre_iso_of_isPullback sqV hv
    have := hW.isCoCartesianFibration.1
    have := hM.isSymmetricMonoidal.isCoCartesianFibration.1
    have := Straightening.innerFibration_of_isPullback sqW hW.isCoCartesianFibration.1
    have := Straightening.innerFibration_of_isPullback sqV
      hM.isSymmetricMonoidal.isCoCartesianFibration.1
    have := quasicategory_fibre qW (NFin.pt.{u} 1)
    have := quasicategory_fibre q (NFin.pt.{u} 1)
    have := quasicategory_fibre (associativeMonoidal qW) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)
    have := quasicategory_fibre (associativeMonoidal q) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)
    have hp := PresentableObj.preservesSmallColimits_comp
      (isEquivalence_of_isIso cW.hom).preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp hf₁
        (isEquivalence_of_isIso cV.inv).preservesSmallColimits)
    refine (congrArg SSet.PreservesSmallColimits.{w} ?_).mp hp
    rw [← Category.assoc, Iso.comp_inv_eq, ← cancel_mono (fibre q _).ι]
    simp only [Category.assoc, fibreMap, Subcomplex.lift_ι, reassoc_of% hcW, hcV,
      Subcomplex.lift_ι_assoc]
    exact congrArg ((fibre (associativeMonoidal qW) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).ι ≫ ·)
      (pullback.lift_fst _ _ _).symm

/-- A colimit-preserving symmetric monoidal functor to a presentably symmetric monoidal
infinity-category makes the target a presentable module over the source. -/
theorem functorModule.isPresentableCommutativeModule {q : W ⟶ NFin.{u}}
    (hW : IsSymmetricMonoidal q) (C : SymmetricMonoidalInfinityCategory.{u})
    (hC : C.IsPresentablySymmetricMonoidal.{w}) {g : W ⟶ C.total}
    (hg : IsSymMonFunctor q C.proj g)
    (hg₁ : SSet.PreservesSmallColimits.{w} (fibreMap g hg.1 (NFin.pt.{u} 1))) :
    IsPresentableCommutativeModule.{w} q (functorModule.toBase C.proj g)
      (functorModule.toAlgebra C.proj g) :=
  (selfModule.isPresentableCommutativeModule C hC).restrictAlong hW hg hg₁

end InfinityCat
