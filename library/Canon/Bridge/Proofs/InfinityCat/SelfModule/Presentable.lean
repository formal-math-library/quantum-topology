import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.EquivalentMaps
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Basic
import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.FurtherNotions.ModuleUnit.Underlying

/-!
# A presentably symmetric monoidal infinity-category is a presentable module over itself

Restricted along the cut functor, a symmetric monoidal infinity-category over itself acts by the
tensor product: forgetting the one step keeps the marked entry of the source, letting it act
multiplies the two entries.  So an action functor is the tensor product, read through the
equivalence of the fibre over the empty set with the underlying infinity-category.

See more: Lurie, *Higher algebra*, Sections 4.5.1 and 4.8.4.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.exists_isTensorProduct_of_isPresentable`
* `InfinityCat.selfModule.isPresentableCommutativeModule`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Maps that agree after an equivalence, up to natural equivalence, are naturally equivalent. -/
theorem AreNaturallyEquivalent.cancel_isEquivalence_left {W X Y : SSet.{u}} [Quasicategory Y]
    {E : W ⟶ X} (hE : IsEquivalence E) {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent (E ≫ f) (E ≫ g)) : AreNaturallyEquivalent f g := by
  obtain ⟨-, hX, G, -, h₂⟩ := hE
  have hf : AreNaturallyEquivalent (G ≫ E ≫ f) f := by
    simpa only [Category.assoc, Category.id_comp] using h₂.comp_right f
  have hg : AreNaturallyEquivalent (G ≫ E ≫ g) g := by
    simpa only [Category.assoc, Category.id_comp] using h₂.comp_right g
  exact hf.symm.trans ((h.comp_left G).trans hg)

/-- A map that preserves small colimits after an equivalence preserves them. -/
theorem preservesSmallColimits_of_comp_isEquivalence {X Y Z : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] [Quasicategory Z] {b : Y ⟶ Z} (hb : IsEquivalence b) {f : X ⟶ Y}
    (h : SSet.PreservesSmallColimits.{w} (f ≫ b)) : SSet.PreservesSmallColimits.{w} f := by
  rw [preservesSmallColimits_iff] at h ⊢
  intro K hK c x hc
  have hx : ι₁ ≫ c ≫ f = SSet.const (f.app _ x) := by
    rw [← Category.assoc, hc.1, const_comp]
  exact (hb.isColimitCocone_comp_iff hx).1 (by
    simpa only [Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply] using
      h K hK c x hc)

/-- A functor of two variables that is, read through equivalences of all three, one that
preserves colimits in each variable preserves them. -/
theorem PreservesColimitsInEachVariable.of_isEquivalence {A M B Y Z Z' : SSet.{u}}
    [Quasicategory A] [Quasicategory M] [Quasicategory Z] [Quasicategory Z']
    (hZ' : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Z')
    {T' : B ⊗ Y ⟶ Z'} (hT' : PreservesColimitsInEachVariable.{w} T') {T : A ⊗ M ⟶ Z}
    {a : A ⟶ B} (ha : IsEquivalence a) {b : M ⟶ Y} (hb : IsEquivalence b) {c : Z ⟶ Z'}
    (hc : IsEquivalence c) (h : AreNaturallyEquivalent (T ≫ c) ((a ⊗ₘ b) ≫ T')) :
    PreservesColimitsInEachVariable.{w} T := by
  have : Quasicategory B := ha.2.1
  have : Quasicategory Y := hb.2.1
  refine ⟨fun m => preservesSmallColimits_of_comp_isEquivalence hc ?_,
    fun x => preservesSmallColimits_of_comp_isEquivalence hc ?_⟩
  · have e : lift (𝟙 A) (SSet.const m) ≫ (a ⊗ₘ b) ≫ T' =
        a ≫ lift (𝟙 B) (SSet.const (b.app _ m)) ≫ T' := by
      rw [lift_map_assoc, ← Category.assoc a, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    have := h.comp_left (lift (𝟙 A) (SSet.const m))
    rw [e, ← Category.assoc] at this
    exact preservesSmallColimits_of_areNaturallyEquivalent hZ'
      (PresentableObj.preservesSmallColimits_comp ha.preservesSmallColimits (hT'.1 _)) this.symm
  · have e : lift (SSet.const x) (𝟙 M) ≫ (a ⊗ₘ b) ≫ T' =
        b ≫ lift (SSet.const (a.app _ x)) (𝟙 Y) ≫ T' := by
      rw [lift_map_assoc, ← Category.assoc b, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    have := h.comp_left (lift (SSet.const x) (𝟙 M))
    rw [e, ← Category.assoc] at this
    exact preservesSmallColimits_of_areNaturallyEquivalent hZ'
      (PresentableObj.preservesSmallColimits_comp hb.preservesSmallColimits (hT'.2 _)) this.symm

/-- Letting the one point act multiplies it with the marked point. -/
theorem MarkedFin.withMarked_map_act :
    MarkedFin.withMarked.map
        (fun _ => MarkedPos.marked () : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0) =
      FinPtd.fold 2 := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [MarkedFin.withMarked, MarkedPos.keepMap, Fin.lastCases_last]; rfl
  | cast j => simp only [MarkedFin.withMarked, MarkedPos.keepMap, Fin.lastCases_castSucc]; rfl

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The functors associated to the two projections of `{*, 1, 2}` form an equivalence. -/
theorem IsSymmetricMonoidal.isEquivalence_lift_rho_two (hq : IsSymmetricMonoidal q)
    {G : Fin 2 → ((fibre q (NFin.pt 2) : SSet.{u}) ⟶ underlying q)}
    (hG : ∀ i, IsAssociatedFunctor q (NFin.rho 2 i) (G i)) :
    IsEquivalence (lift (G 0) (G 1)) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := fun m => quasicategory_fibre q (NFin.pt m)
  have h₀ : (MarkedPos.forgetKept 1 : FinPtd.of.{u} (1 + 1) ⟶ FinPtd.of 1) = FinPtd.rho 2 0 := by
    funext i
    fin_cases i <;> rfl
  rw [isEquivalence_iff_isCategoricalEquivalence]
  exact hq.isCategoricalEquivalence_splitLast 1 (h₀ ▸ hG 0) (hG 1)

/-- A symmetric monoidal infinity-category has a tensor product. -/
theorem SymmetricMonoidalInfinityCategory.exists_isTensorProduct_of_isPresentable
    (C : SymmetricMonoidalInfinityCategory.{u}) : ∃ T, C.IsTensorProduct T := by
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := fun m => quasicategory_fibre C.proj (NFin.pt m)
  choose G hG using fun i => hc.exists_isAssociatedFunctor (NFin.rho.{u} 2 i)
  obtain ⟨F, hF⟩ := hc.exists_isAssociatedFunctor (NFin.fold.{u} 2)
  obtain ⟨-, -, E', h₁, -⟩ := C.isSymmetricMonoidal.isEquivalence_lift_rho_two hG
  refine ⟨E' ≫ F, F, G, hF, hG, ?_⟩
  simpa only [Category.assoc, Category.id_comp] using h₁.comp_right F

namespace selfModule

/-- On the families of one entry and a marked one, forgetting the entry keeps the marked entry
of the source and letting it act multiplies the two. -/
theorem exists_areNaturallyEquivalent_tensor (C : SymmetricMonoidalInfinityCategory.{u})
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}
    (hT : C.IsTensorProduct T)
    {S : (fibre (toBase C.proj) (NMarked.pt 0) : SSet.{u}) ⟶ underlying C.proj}
    (hS : S ≫ (underlying C.proj).ι =
      (fibre (toBase C.proj) (NMarked.pt 0)).ι ≫ arrow C.proj ≫ arrowEnd C.total 0)
    {F D : (fibre (toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶
      fibre (toBase C.proj) (NMarked.pt 0)}
    (hF : IsAssociatedFunctor (toBase C.proj) (NMarked.forgetEdge Unit 1) F)
    (hD : IsAssociatedFunctor (toBase C.proj) NMarked.actEdge D) :
    ∃ P : (fibre (toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶ underlying C.proj,
      P ≫ (underlying C.proj).ι = (fibre (toBase C.proj) (NMarked.pt 1)).ι ≫ toAlgebra C.proj ∧
        AreNaturallyEquivalent (D ≫ S) (lift P (F ≫ S) ≫ T) := by
  obtain ⟨A, G, hA, hG, hAG⟩ := hT
  have hq := C.isSymmetricMonoidal
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := fun m => quasicategory_fibre C.proj (NFin.pt m)
  have hw : (nerveMap MarkedFin.withMarked.{u}).app _ (NMarked.pt 1) = NFin.pt 2 :=
    ComposableArrows.ext₀ rfl
  let S₁ := TransformationArrows.fibreStart (p := C.proj) (α := MarkedFin.forgetMarked) _ _ hw
  have hS₁ : S₁ ≫ (fibre C.proj (NFin.pt 2)).ι =
      (fibre (toBase C.proj) (NMarked.pt 1)).ι ≫ arrow C.proj ≫ arrowEnd C.total 0 :=
    TransformationArrows.fibreStart_ι _ _ _
  have hv : NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) 1) = NFin.pt 1 :=
    ComposableArrows.ext₀ rfl
  let P : (fibre (toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶ underlying C.proj :=
    Subcomplex.lift ((fibre (toBase C.proj) (NMarked.pt 1)).ι ≫ toAlgebra C.proj)
      ((range_fibreOver_le NMarked.collapse (toAlgebra C.proj) (toAlgebra_comp C.proj)
        (NMarked.pt 1)).trans_eq (congrArg (fibre C.proj) hv))
  have hP : P ≫ (underlying C.proj).ι =
      (fibre (toBase C.proj) (NMarked.pt 1)).ι ≫ toAlgebra C.proj :=
    Subcomplex.lift_ι _ _
  refine ⟨P, hP, ?_⟩
  -- the value of a functor associated to an edge, read at the source
  have key : ∀ (φ : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)
      (ψ : FinPtd.of.{u} 2 ⟶ FinPtd.of 1), MarkedFin.withMarked.map φ = ψ →
      ∀ {A' : (fibre C.proj (NFin.pt 2) : SSet.{u}) ⟶ underlying C.proj},
      IsAssociatedFunctor C.proj (nerve.edgeMk ψ : Edge (NFin.pt 2) (NFin.pt 1)) A' →
      ∀ {F' : (fibre (toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶
        fibre (toBase C.proj) (NMarked.pt 0)},
      IsAssociatedFunctor (toBase C.proj)
        (nerve.edgeMk φ : Edge (NMarked.pt 1) (NMarked.pt 0)) F' →
      AreEquivalentMaps (F' ≫ S) (S₁ ≫ A') := by
    intro φ ψ e A' hA' F' hF'
    obtain ⟨h, hh, hh₀, hh₁⟩ := hF'
    refine hA'.areEquivalentMaps_of_transformation hc
      (G := h ≫ arrow C.proj ≫ arrowEnd C.total 0) ?_ ?_ ?_
    · have e' : (nerveMap MarkedFin.withMarked.{u}).app _
          (nerve.edgeMk φ : Edge (NMarked.pt 1) (NMarked.pt 0)).edge =
          (nerve.edgeMk ψ : Edge (NFin.pt 2) (NFin.pt 1)).edge :=
        (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ e)
      exact e' ▸ TransformationArrows.isCoCartesianTransformation_start hc hh
    · rw [reassoc_of% hh₀]
      exact hS₁.symm
    · rw [reassoc_of% hh₁]
      exact congrArg (F' ≫ ·) hS.symm
  have h₁ : AreEquivalentMaps P (S₁ ≫ G 0) := by
    refine (hG 0).areEquivalentMaps_of_transformation hc
      (G := (fibre (toBase C.proj) (NMarked.pt 1)).ι ▷ Δ[1] ≫ homotopy C.proj) ?_ ?_ ?_
    · have e : MarkedFin.forgetMarked.app (MarkedFin.of.{u} 1) = FinPtd.rho 2 0 := by
        funext i
        induction i using Fin.lastCases with
        | last =>
          simp [MarkedFin.forgetMarked, MarkedPos.forgetKept, FinPtd.rho]
          rfl
        | cast j =>
          obtain rfl : j = 0 := Subsingleton.elim _ _
          simp [MarkedFin.forgetMarked, MarkedPos.forgetKept, FinPtd.rho]
          rfl
      have := TransformationArrows.isCoCartesianTransformation_fibre (p := C.proj)
        (α := MarkedFin.forgetMarked) (MarkedFin.of.{u} 1)
      rw [e] at this
      exact this
    · rw [ι₀_comp_assoc]
      exact (congrArg ((fibre (toBase C.proj) (NMarked.pt 1)).ι ≫ ·)
        (TransformationArrows.ι₀_homotopy C.proj _)).trans hS₁.symm
    · rw [ι₁_comp_assoc]
      exact (congrArg ((fibre (toBase C.proj) (NMarked.pt 1)).ι ≫ ·)
        (ι₁_homotopy C.proj)).trans hP.symm
  have h₂ : AreEquivalentMaps (F ≫ S) (S₁ ≫ G 1) :=
    key _ _ (MarkedFin.withMarked_map_forget 1) (hG 1) hF
  have h₃ : AreEquivalentMaps (D ≫ S) (S₁ ≫ A) := key _ _ MarkedFin.withMarked_map_act hA hD
  refine (areNaturallyEquivalent_of_areEquivalentMaps h₃).trans ((hAG.comp_left S₁).trans ?_)
  refine areNaturallyEquivalent_of_areEquivalentMaps ?_
  refine (congrArg (AreEquivalentMaps · _)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) (comp_lift S₁ (G 0) (G 1))))).mpr ?_
  exact ((SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod
    (p := lift (S₁ ≫ G 0) (S₁ ≫ G 1)) (q := lift P (F ≫ S))
    ((congrArg₂ AreEquivalentMaps (lift_fst _ _) (lift_fst _ _)).mpr h₁.symm)
    ((congrArg₂ AreEquivalentMaps (lift_snd _ _) (lift_snd _ _)).mpr h₂.symm))).postcomp T

/-- **A presentably symmetric monoidal infinity-category is a presentable module over itself.** -/
theorem isPresentableCommutativeModule (C : SymmetricMonoidalInfinityCategory.{u})
    (hC : C.IsPresentablySymmetricMonoidal.{w}) :
    IsPresentableCommutativeModule.{w} C.proj (toBase C.proj) (toAlgebra C.proj) := by
  obtain ⟨⟨hU, hUp⟩, hCT⟩ := hC
  have hq := C.isSymmetricMonoidal
  have hm := isCommutativeModule hq
  refine ⟨hm, hm.isLeftTensored, ?_⟩
  obtain ⟨S, hSe, hS⟩ := exists_isEquivalence_underlying hq
  let r' := commutativeModuleRestrictionToMonoidal C.proj (toBase C.proj) (toAlgebra C.proj)
    hm.comp_eq
  have sq : IsPullback (pullback.fst (toBase C.proj) NMarked.cut.{u})
      (r' ≫ associativeMonoidal C.proj) (toBase C.proj) NMarked.cut := by
    rw [show r' ≫ associativeMonoidal C.proj = pullback.snd _ _ from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have sqq := IsPullback.of_hasPullback C.proj (NDelta.cut.{u} 1)
  have hv₀ : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌) = NMarked.pt 0 :=
    ComposableArrows.ext₀ rfl
  have hv₁ : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋1⦌) = NMarked.pt 1 :=
    ComposableArrows.ext₀ rfl
  have hv : (NDelta.cut.{u} 1).app _ (NDelta.pt fun _ : Fin 1 => ⦋1⦌) = NFin.pt 1 :=
    ComposableArrows.ext₀ rfl
  obtain ⟨e₀, he₀⟩ := exists_fibre_iso_of_isPullback sq hv₀
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sq hv₁
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback sqq hv
  have hl := hm.isLeftTensored
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have := hl.isCoCartesianFibration.1
  have : Quasicategory (fibre (toBase C.proj) (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u}) := hSe.1
  have hQ : Quasicategory (tensoredUnderlying (associativeMonoidal C.proj) r' : SSet.{u}) :=
    quasicategory_fibre _ _
  have hb : IsEquivalence (e₀.hom ≫ S) :=
    (@isEquivalence_of_isIso _ _ e₀.hom inferInstance hQ).comp hSe
  have hK : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (underlying C.proj : SSet.{u}) :=
    fun K hK => hUp.hasColimitsOfShape hK
  refine ⟨⟨hQ, hb.isPresentable_iff.2 hUp⟩, ?_⟩
  rintro T ⟨F, D, hF, hD, hFD⟩
  obtain ⟨TC, hTC⟩ := C.exists_isTensorProduct_of_isPresentable
  have hA : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) := by
    have : InnerFibration (associativeMonoidal C.proj) :=
      Straightening.innerFibration_of_isPullback sqq hq.isCoCartesianFibration.1
    exact quasicategory_fibre _ _
  refine PreservesColimitsInEachVariable.of_isEquivalence hK (hCT TC hTC)
    (a := c.hom) (@isEquivalence_of_isIso _ _ c.hom inferInstance hA) hb hb ?_
  have hF' := exists_isAssociatedFunctor_app_of_isPullback sq hm.isCoCartesianFibration _
    (NMarked.forgetEdge Unit 1) map_cut_endEdge e₁ he₁ e₀ he₀ hv₁ hv₀ hF
  have hD' := exists_isAssociatedFunctor_app_of_isPullback sq hm.isCoCartesianFibration _
    NMarked.actEdge map_cut_startEdge e₁ he₁ e₀ he₀ hv₁ hv₀ hD
  obtain ⟨P, hP, hDP⟩ := exists_areNaturallyEquivalent_tensor C hTC hS hF' hD'
  have hPe : fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ≫ c.hom = e₁.hom ≫ P := by
    refine (cancel_mono (underlying C.proj).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (fibreMap r' rfl _ ≫ ·) hc).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (e₁.hom ≫ ·) hP).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toAlgebra C.proj) he₁))))).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst C.proj (NDelta.cut.{u} 1))
      (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).trans ?_))
    exact congrArg ((fibre _ _).ι ≫ ·) (pullback.lift_fst _ _ _)
  obtain ⟨F₁, hF₁, hE⟩ := hl.segal 1
  have hseg : IsEquivalence (lift (fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F) := by
    have h : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) := by
      ext i; fin_cases i; rfl
    rw [h] at hF
    have := hE.2.1
    obtain ⟨g, hg, hg₀, hg₁⟩ := hF
    have hu : AreEquivalentMaps F (𝟙 _ ≫ F₁) :=
      hF₁.areEquivalentMaps_of_transformation hl.isCoCartesianFibration hg (a := 𝟙 _)
        (hg₀.trans (Category.id_comp _).symm) hg₁
    exact hE.of_areNaturallyEquivalent (areNaturallyEquivalent_of_areEquivalentMaps
      (SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod
        ((congrArg₂ AreEquivalentMaps (lift_fst _ _) (lift_fst _ _)).mpr (.of_eq rfl))
        ((congrArg₂ AreEquivalentMaps (lift_snd _ _) (lift_snd _ _)).mpr
          ((Category.id_comp F₁) ▸ hu.symm))))
  refine AreNaturallyEquivalent.cancel_isEquivalence_left hseg ?_
  have h₄ : AreNaturallyEquivalent (D ≫ e₀.hom ≫ S)
      (lift (fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ (c.hom ⊗ₘ (e₀.hom ≫ S)) ≫
        TC) := by
    have := hDP.comp_left e₁.hom
    rw [← Category.assoc e₁.hom (lift _ _), comp_lift, ← hPe] at this
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at this
    exact (congrArg (AreNaturallyEquivalent _) (lift_map_assoc _ _ _ _ _)).mpr this
  refine AreNaturallyEquivalent.trans ?_ h₄
  exact (congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mp
    (hFD.symm.comp_right (e₀.hom ≫ S))

end selfModule

end InfinityCat
