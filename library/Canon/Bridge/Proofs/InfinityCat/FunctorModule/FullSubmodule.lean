import Canon.Bridge.Proofs.InfinityCat.FunctorModule.Comparison
import Canon.Lemmas.InfinityCat.CommutativeModules.FullSubmodule
import Canon.Lemmas.InfinityCat.Proofs.ConservativeRestriction
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges

/-!
# Presentable full submodules

Let a full subcategory of the underlying infinity-category of a presentable module over a symmetric
monoidal infinity-category be presentable and closed under the action and under small colimits.
Then the full submodule that it spans is presentable.

See more: Lurie, *Higher algebra*, Sections 4.2.3 and 4.8.4.

## Main results

* `InfinityCat.IsPresentableCommutativeModule.fullSubmodule`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {Q : Set (M _⦋0⦌)}

/-- **A part closed under the action and under small colimits spans a presentable full
submodule** when it is presentable. -/
theorem IsPresentableCommutativeModule.fullSubmodule
    (h : IsPresentableCommutativeModule.{w} q s r)
    (hiso : ∀ {x y : M _⦋0⦌} (g : Edge x y), s.app _ x = NMarked.pt 0 → IsInvertibleEdge g →
      x ∈ Q → y ∈ Q)
    (hact : ∀ e e' : M _⦋1⦌, s.app _ e = (nerve.edgeMk (MarkedFin.forgetPoints.{u} 1)).edge →
      s.app _ e' = (nerve.edgeMk MarkedFin.markOne.{u}).edge → IsCoCartesianEdge s e →
      IsCoCartesianEdge s e' → M.δ 1 e = M.δ 1 e' → M.δ 0 e ∈ Q → M.δ 0 e' ∈ Q)
    (hcol : ∀ (L : SSet.{u}), (∀ n, Small.{w} (L.obj n)) →
      ∀ (c : L ⊗ Δ[1] ⟶ (fibre s (NMarked.pt 0) : SSet.{u}))
        (x : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌), IsColimitCocone c x →
        (∀ l : L _⦋0⦌, ((ι₀ ≫ c).app _ l).1 ∈ Q) → x.1 ∈ Q)
    (hpres : ∀ hq : Quasicategory (fullSubcomplex (fibre s (NMarked.pt 0) : SSet.{u})
        {x | x.1 ∈ Q} : SSet.{u}),
      @IsPresentable.{w} (fullSubcomplex (fibre s (NMarked.pt 0) : SSet.{u})
        {x | x.1 ∈ Q} : SSet.{u}) hq) :
    IsPresentableCommutativeModule.{w} q ((fullSubcomplex M (objectsOverUnderlying s Q)).ι ≫ s)
      ((fullSubcomplex M (objectsOverUnderlying s Q)).ι ≫ r) := by
  obtain ⟨hM, hl⟩ := h
  have hm := hM.fullSubmodule hiso hact
  refine ⟨hm, ?_⟩
  let P := objectsOverUnderlying s Q
  let t : (fullSubcomplex M P : SSet.{u}) ⟶ M := (fullSubcomplex M P).ι
  have hP := isPushforwardClosed_objectsOverUnderlying (Q := Q) hM.isCoCartesianFibration hiso hact
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have := hM.isCoCartesianFibration.1
  have := hM.isSymmetricMonoidal.isCoCartesianFibration.1
  let θ : commutativeModuleRestriction (t ≫ s) ⟶ commutativeModuleRestriction s :=
    pullback.map (t ≫ s) NMarked.cut.{u} s NMarked.cut.{u} t (𝟙 _) (𝟙 _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hrP : commutativeModuleRestrictionToMonoidal q (t ≫ s) (t ≫ r) hm.comp_eq ≫
      associativeMonoidal q = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hrM : commutativeModuleRestrictionToMonoidal q s r hM.comp_eq ≫ associativeMonoidal q =
      pullback.snd _ _ := pullback.lift_snd _ _ _
  have hθs : θ ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hθf : θ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ t := pullback.lift_fst _ _ _
  have hθr : θ ≫ commutativeModuleRestrictionToMonoidal q s r hM.comp_eq =
      commutativeModuleRestrictionToMonoidal q (t ≫ s) (t ≫ r) hm.comp_eq ≫ 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [θ, commutativeModuleRestrictionToMonoidal, Category.assoc, Category.id_comp,
        pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [θ, commutativeModuleRestrictionToMonoidal, Category.assoc,
        pullback.lift_snd, Category.comp_id]
  have hθp : θ ≫ commutativeModuleRestrictionToMonoidal q s r hM.comp_eq ≫ associativeMonoidal q =
      commutativeModuleRestrictionToMonoidal q (t ≫ s) (t ≫ r) hm.comp_eq ≫
        associativeMonoidal q := (congrArg (θ ≫ ·) hrM).trans (hθs.trans hrP.symm)
  have sqM : IsPullback (pullback.fst s NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q s r hM.comp_eq ≫ associativeMonoidal q) s
      NMarked.cut := hrM.symm ▸ IsPullback.of_hasPullback _ _
  have sqP : IsPullback (pullback.fst (t ≫ s) NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q (t ≫ s) (t ≫ r) hm.comp_eq ≫
        associativeMonoidal q) (t ≫ s) NMarked.cut := hrP.symm ▸ IsPullback.of_hasPullback _ _
  have hv : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌) = NMarked.pt 0 :=
    ComposableArrows.ext₀ rfl
  obtain ⟨eP, heP⟩ := exists_fibre_iso_of_isPullback sqP hv
  obtain ⟨eM, heM⟩ := exists_fibre_iso_of_isPullback sqM hv
  let S₀ : Set ((fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌) := {x | x.1 ∈ P}
  have hS : S₀ = {x | x.1 ∈ Q} := Set.ext fun z => hM.mem_objectsOverUnderlying_zero_iff hiso
    ((congrArg (fun φ => φ.app (op ⦋0⦌) z) (fibre_ι_comp s (NMarked.pt 0))).trans
      (SSet.const_app_vertex _ _))
  obtain ⟨θ₀, hθ₀, hθ₀'⟩ := exists_isIso_fibre_fullSubfamily s P (NMarked.pt 0)
  have := hθ₀
  let U := fullSubcomplex (fibre s (NMarked.pt 0) : SSet.{u}) S₀
  have hUq : Quasicategory (U : SSet.{u}) := quasicategory_fullSubcomplex S₀
  have hUp : @IsPresentable.{w} (U : SSet.{u}) hUq := by
    have key : ∀ Z : Set ((fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌), Z = {x | x.1 ∈ Q} →
        ∀ hq : Quasicategory (fullSubcomplex _ Z : SSet.{u}),
          @IsPresentable.{w} (fullSubcomplex _ Z : SSet.{u}) hq := by
      rintro _ rfl
      exact hpres
    exact key S₀ hS hUq
  let d : (fibre (commutativeModuleRestrictionToMonoidal q (t ≫ s) (t ≫ r) hm.comp_eq ≫
      associativeMonoidal q) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) : SSet.{u}) ≅ (U : SSet.{u}) :=
    eP ≪≫ asIso θ₀
  have hd : fibreMap θ hθp (NDelta.pt fun _ : Fin 1 => ⦋0⦌) = d.hom ≫ U.ι ≫ eM.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (fibre s _).ι]
    simp only [d, U, S₀, Iso.trans_hom, asIso_hom, Category.assoc, fibreMap, heM,
      Subcomplex.lift_ι_assoc, hθ₀', hθf]
    exact (congrArg (· ≫ t) heP).symm.trans (Category.assoc _ _ _)
  obtain ⟨hl', ⟨hU₁, hU₂⟩, hT⟩ := hl
  have : Quasicategory (fibre s (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre s _
  have hU₀ : Quasicategory (fibre (commutativeModuleRestrictionToMonoidal q s r hM.comp_eq ≫
      associativeMonoidal q) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) : SSet.{u}) := hU₁
  have hM₀ : InfinityCat.IsPresentable.{w} (fibre s (NMarked.pt 0) : SSet.{u}) :=
    (isEquivalence_of_isIso eM.hom).isPresentable_iff.1 hU₂
  have hcl : ∀ (L : SSet.{u}) (_ : ∀ n, Small.{w} (L.obj n))
      (c : L ⊗ Δ[1] ⟶ (fibre s (NMarked.pt 0) : SSet.{u}))
      (x : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌), IsColimitCocone c x →
      (∀ l : L _⦋0⦌, (ι₀ ≫ c).app _ l ∈ S₀) → x ∈ S₀ := fun L hL c x hc hv => by
    rw [hS] at hv ⊢
    exact hcol L hL c x hc hv
  have hι : SSet.PreservesSmallColimits.{w} U.ι := (preservesSmallColimits_iff _).2 fun L hL =>
    preservesColimitsOfShape_fullSubcomplex_ι (hM₀.hasColimitsOfShape hL) (hcl L hL)
  have := quasicategory_of_iso d.symm
  refine IsPresentablyLeftTensored.of_comparison_of_reflects ⟨hl', ⟨hU₁, hU₂⟩, hT⟩
    hm.isLeftTensored θ (𝟙 _) hθr (Category.id_comp _) (fun e he => ?_) hθp
    ⟨inferInstance, (isEquivalence_of_isIso d.hom).isPresentable_iff.2 hUp⟩ ?_
    (fun {X} _ f hf => ?_) ?_
  · rw [hrP] at he
    rw [hrM]
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
    rw [← NatTrans.comp_app_apply, hθf]
    exact isCoCartesianEdge_of_fullSubfamily hM.isCoCartesianFibration hP
      (hm.isCoCartesianFibration.isCoCartesianEdge_app_of_isPullback
        (IsPullback.of_hasPullback _ _) he)
  · rw [hd]
    exact PresentableObj.preservesSmallColimits_comp
      (isEquivalence_of_isIso d.hom).preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp hι
        (isEquivalence_of_isIso eM.inv).preservesSmallColimits)
  · rw [hd, ← Category.assoc, ← Category.assoc] at hf
    exact preservesSmallColimits_of_comp_isEquivalence (isEquivalence_of_isIso d.hom)
      ((preservesSmallColimits_fullSubcomplex_lift_iff
        (fun L hL => hM₀.hasColimitsOfShape hL) S₀ hcl (f ≫ d.hom)).2
        (preservesSmallColimits_of_comp_isEquivalence (isEquivalence_of_isIso eM.inv) hf))
  · have : InnerFibration (associativeMonoidal q) := Straightening.innerFibration_of_isPullback
      (IsPullback.of_hasPullback q (NDelta.cut.{u} 1))
      hM.isSymmetricMonoidal.isCoCartesianFibration.1
    have := quasicategory_fibre (associativeMonoidal q) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)
    exact (isEquivalence_of_isIso (𝟙 (fibre (associativeMonoidal q)
      (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}))).preservesSmallColimits

end InfinityCat
