import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.CommutativeModules.RightAdjointLinear

/-!
# Functors of modules over a commutative algebra are linear functors

A module over a symmetric monoidal infinity-category is restricted along the cut functor to an
infinity-category left tensored over the underlying monoidal one.  A map of modules over the
algebra is a colimit-preserving functor of modules exactly when its restriction is a
colimit-preserving linear functor.

## Main results

* `Checks.RestrictedModuleFunctors.isCoCartesianEdge_of_restrict`
* `Checks.RestrictedModuleFunctors.isCocontinuousModuleFunctor_iff`
* `Checks.RestrictedModuleFunctors.mem_cocontinuousModuleFunctors_iff`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CategoryTheory.SegalAction InfinityCat InfinityCat.SegalFibration

noncomputable section

namespace Checks.RestrictedModuleFunctors

variable {V N T : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V} {F : N ⟶ T}

/-- The restriction along the cut functor of a map over the sets with a marked point. -/
abbrev restrict (hs : F ≫ sT = sN) :
    commutativeModuleRestriction sN ⟶ commutativeModuleRestriction sT :=
  Limits.pullback.lift (Limits.pullback.fst _ _ ≫ F) (Limits.pullback.snd _ _)
    (by rw [Category.assoc, hs, Limits.pullback.condition])

/-- A map of modules whose restriction preserves coCartesian edges preserves them. -/
theorem isCoCartesianEdge_of_restrict (hN : IsCommutativeModule q sN rN)
    (hT : IsCommutativeModule q sT rT) (hs : F ≫ sT = sN) (hr : F ≫ rT = rN)
    (h : ∀ e, IsCoCartesianEdge (Limits.pullback.snd sN NMarked.cut.{u}) e →
      IsCoCartesianEdge (Limits.pullback.snd sT NMarked.cut.{u}) ((restrict hs).app _ e))
    (e : N _⦋1⦌) (he : IsCoCartesianEdge sN e) : IsCoCartesianEdge sT (F.app _ e) := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hN.isCoCartesianFibration.1
  have := hT.isCoCartesianFibration.1
  let N' : SSet.QCat.{u} := ⟨N, quasicategory_of_innerFibration sN⟩
  let T' : SSet.QCat.{u} := ⟨T, quasicategory_of_innerFibration sT⟩
  let G : N' ⟶ T' := ObjectProperty.homMk F
  let p : Limits.pullback q (NMarked.collapse.{u} (ι := Unit)) ⟶
      nerve (MarkedFin.{u} Unit) := Limits.pullback.snd _ _
  have sq : IsPullback (Limits.pullback.fst q NMarked.collapse) p q NMarked.collapse :=
    IsPullback.of_hasPullback _ _
  have hp : IsCoCartesianFibration p :=
    hN.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback sq
  let r : T'.obj ⟶ Limits.pullback q (NMarked.collapse.{u} (ι := Unit)) :=
    Limits.pullback.lift rT sT hT.comp_eq
  let r' : N'.obj ⟶ Limits.pullback q (NMarked.collapse.{u} (ι := Unit)) :=
    Limits.pullback.lift rN sN hN.comp_eq
  have hrT : r ≫ p = sT := Limits.pullback.lift_snd _ _ _
  have hrN : r' ≫ p = sN := Limits.pullback.lift_snd _ _ _
  have hG : G.hom ≫ r = r' := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst]
      exact hr
    · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
      exact hs
  have hrc : IsCoCartesianFibration (r ≫ p) := by rw [hrT]; exact hT.isCoCartesianFibration
  have hrc' : IsCoCartesianFibration (r' ≫ p) := by rw [hrN]; exact hN.isCoCartesianFibration
  have hP : mapHo G.hom ⋙ mapHo r = mapHo r' := by rw [← mapHo_comp, hG]
  have hmap' : ∀ e, IsCoCartesianEdge (r' ≫ p) e → IsCoCartesianEdge p (r'.app _ e) := by
    intro e he
    refine IsCoCartesianEdge.of_isPullback sq ?_
    rw [← NatTrans.comp_app_apply, Limits.pullback.lift_fst]
    exact hN.isCoCartesianEdge_map e (hrN ▸ he)
  have hcut : ∀ (a : NDelta.{u} 1 _⦋1⦌) (e : N _⦋1⦌), IsCoCartesianEdge (r' ≫ p) e →
      (r' ≫ p).app _ e = NMarked.cut.app _ a → IsCoCartesianEdge (r ≫ p) (F.app _ e) := by
    intro a e he hb
    rw [hrN] at he hb
    rw [hrT]
    have sqN := IsPullback.of_hasPullback sN NMarked.cut.{u}
    have sqT := IsPullback.of_hasPullback sT NMarked.cut.{u}
    obtain ⟨e', h₁, h₂⟩ := exists_app_of_isPullback sqN e a hb
    have := (Straightening.isCoCartesianEdge_app_iff_of_isPullback hT.isCoCartesianFibration sqT
      _).2 (h e' (IsCoCartesianEdge.of_isPullback sqN (h₁.symm ▸ he)))
    rwa [← NatTrans.comp_app_apply, Limits.pullback.lift_fst, NatTrans.comp_app_apply, h₁] at this
  have key : ∀ e, IsCoCartesianEdge (r' ≫ p) e → IsCoCartesianEdge (r ≫ p) (G.hom.app _ e) := by
    refine isCoCartesianEdge_map_of_homotopyCategory hrc (fun {R S} f {Y Y'} φ hφ => ?_) hrc'
    refine isStronglyCocartesian_map_of_vertices
      (hT.isTensored_homotopyOver sq hrT (Limits.pullback.lift_fst _ _ _))
      (hN.isTensored_homotopyOver sq hrN (Limits.pullback.lift_fst _ _ _))
      (mapHo G.hom) ?_ ?_ (fun d => ⟨fun _ => .base, fun _ => rfl⟩) ?_ ?_ f φ hφ
    · intro R S f Y Y' φ h
      rw [← hP] at h
      exact @isHomLift_map_of_comp _ _ _ _ _ _ (mapHo G.hom) (mapHo r ⋙ indexFunctor p) _ _ f _ _
        φ h
    · intro R S f Y Y' φ h
      have key : ∀ P : _ ⥤ ((truncation 2).obj _).HomotopyCategory, mapHo r' = P →
          (indexFunctor p).IsStronglyCocartesian f (P.map φ) := by
        rintro P rfl
        exact map_cocartesian hrc' hp hmap' f φ h
      exact key _ hP.symm
    · rintro ⟨d⟩ t ht Y z c hc
      obtain ⟨n, rfl⟩ : ∃ n, DeltaN.numCells (fun _ : Fin 1 => ⦋n⦌) = d :=
        ⟨d, Fin.prod_univ_one _⟩
      obtain rfl : t = fun _ => MarkedPos.base := funext ht
      exact isStronglyCocartesian_map_of_edges hrc hrc' hG _ (fun e he hb =>
        hcut (NDelta.lastVertexEdge n).edge e he (hb.trans (map_cut_lastVertexEdge n).symm)) c hc
    · intro d s
      obtain ⟨ψ, hψ, hψt⟩ := exists_factor_cut s
      refine ⟨_, ψ, _, _, isForgetPoints_map_cut_lastVertex, hψt, hψ, fun {Y z} c hc => ?_⟩
      exact isStronglyCocartesian_map_of_edges hrc hrc' hG _ (fun e he hb => hcut _ e he
        (hb.trans (InfinityCat.nerveMap_app_mk₁ MarkedFin.cut _).symm)) c hc
  exact hrT ▸ key e (hrN.symm ▸ he)

/-- The restriction of a map of modules, on the underlying infinity-categories: up to
isomorphisms it is the map itself. -/
theorem exists_iso_fibreMap_restrict (hN : IsCommutativeModule q sN rN)
    (hT : IsCommutativeModule q sT rT) (hs : F ≫ sT = sN)
    (h : restrict hs ≫ commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq ≫
      associativeMonoidal q = commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq ≫
        associativeMonoidal q) :
    ∃ (a : (fibre (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq ≫
          associativeMonoidal q) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) : SSet.{u}) ≅
        fibre sN (NMarked.pt 0))
      (b : (fibre (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq ≫
          associativeMonoidal q) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) : SSet.{u}) ≅
        fibre sT (NMarked.pt 0)),
      fibreMap (restrict hs) h _ = a.hom ≫ fibreMap F hs (NMarked.pt 0) ≫ b.inv := by
  have sN' : IsPullback (Limits.pullback.fst sN NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq ≫ associativeMonoidal q) sN
      NMarked.cut := by
    rw [show commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq ≫ associativeMonoidal q =
      Limits.pullback.snd _ _ from Limits.pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have sT' : IsPullback (Limits.pullback.fst sT NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq ≫ associativeMonoidal q) sT
      NMarked.cut := by
    rw [show commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq ≫ associativeMonoidal q =
      Limits.pullback.snd _ _ from Limits.pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨a, ha⟩ := exists_fibre_iso_of_isPullback sN' (s := NDelta.pt fun _ : Fin 1 => ⦋0⦌)
    (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  obtain ⟨b, hb⟩ := exists_fibre_iso_of_isPullback sT' (s := NDelta.pt fun _ : Fin 1 => ⦋0⦌)
    (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  refine ⟨a, b, ?_⟩
  rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (fibre sT _).ι, Category.assoc, hb, fibreMap,
    Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, fibreMap, Subcomplex.lift_ι,
    reassoc_of% ha, Limits.pullback.lift_fst]

/-- **Functors of modules are linear functors.**  A map of modules over a symmetric monoidal
infinity-category is a colimit-preserving functor of modules exactly when its restriction to the
underlying monoidal infinity-category is a colimit-preserving linear functor. -/
theorem isCocontinuousModuleFunctor_iff (hN : IsCommutativeModule q sN rN)
    (hT : IsCommutativeModule q sT rT) (hs : F ≫ sT = sN) (hr : F ≫ rT = rN) :
    IsCocontinuousModuleFunctor.{w} sN rN sT rT F ↔
      ∃ h : IsLinearFunctor (associativeMonoidal q)
          (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq)
          (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq) (restrict hs),
        SSet.PreservesSmallColimits.{w} h.underlying := by
  have hN' : commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq ≫ associativeMonoidal q =
      Limits.pullback.snd _ _ := Limits.pullback.lift_snd _ _ _
  have hT' : commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq ≫ associativeMonoidal q =
      Limits.pullback.snd _ _ := Limits.pullback.lift_snd _ _ _
  have hF : restrict hs ≫ commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq =
      commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq := by
    apply Limits.pullback.hom_ext
    · rw [commutativeModuleRestrictionToMonoidal, commutativeModuleRestrictionToMonoidal,
        Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst,
        Limits.pullback.lift_fst_assoc, Category.assoc, hr]
    · rw [commutativeModuleRestrictionToMonoidal, commutativeModuleRestrictionToMonoidal,
        Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        Limits.pullback.lift_snd]
  have hq := hN.isLeftTensored.isCoCartesianFibration.quasicategory_nDelta
  have := hN.isLeftTensored.isCoCartesianFibration.1
  have := hT.isLeftTensored.isCoCartesianFibration.1
  have := hN.isCoCartesianFibration.1
  have := hT.isCoCartesianFibration.1
  have := quasicategory_fibre sN (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre sT (NMarked.pt.{u} (ι := Unit) 0)
  obtain ⟨a, b, hab⟩ := exists_iso_fibreMap_restrict hN hT hs (by rw [reassoc_of% hF])
  constructor
  · rintro ⟨-, _, hc, hcol⟩
    refine ⟨⟨hF, fun e he => ?_⟩, ?_⟩
    · rw [hN'] at he
      rw [hT']
      have sqT := IsPullback.of_hasPullback sT NMarked.cut.{u}
      refine IsCoCartesianEdge.of_isPullback sqT ?_
      rw [← NatTrans.comp_app_apply, Limits.pullback.lift_fst, NatTrans.comp_app_apply]
      exact hc _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hN.isCoCartesianFibration
        (IsPullback.of_hasPullback sN NMarked.cut.{u}) e).2 he)
    · refine (congrArg SSet.PreservesSmallColimits.{w} hab).mpr ?_
      exact PresentableObj.preservesSmallColimits_comp
        (isEquivalence_of_isIso a.hom).preservesSmallColimits
        (PresentableObj.preservesSmallColimits_comp hcol
          (isEquivalence_of_isIso b.inv).preservesSmallColimits)
  · rintro ⟨⟨_, hc⟩, hcol⟩
    refine ⟨hr, hs, isCoCartesianEdge_of_restrict hN hT hs hr (hN' ▸ hT' ▸ hc), ?_⟩
    have : fibreMap F hs (NMarked.pt 0) = a.inv ≫ fibreMap (restrict hs)
        (by rw [reassoc_of% hF]) _ ≫ b.hom := by
      rw [hab, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Iso.inv_hom_id_assoc]
    rw [this]
    exact PresentableObj.preservesSmallColimits_comp
      (isEquivalence_of_isIso a.inv).preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp hcol
        (isEquivalence_of_isIso b.hom).preservesSmallColimits)

/-- The same for the infinity-categories of functors: a map of modules is a vertex of the
colimit-preserving functors of modules exactly when its restriction is a vertex of the
colimit-preserving linear functors. -/
theorem mem_cocontinuousModuleFunctors_iff (hN : IsCommutativeModule q sN rN)
    (hT : IsCommutativeModule q sT rT) (hs : F ≫ sT = sN) (hr : F ≫ rT = rN) :
    homVertexEquiv N T F ∈ (cocontinuousModuleFunctors.{w} sN rN sT rT).obj (op ⦋0⦌) ↔
      homVertexEquiv _ _ (restrict hs) ∈ (cocontinuousLinearFunctors.{w} (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq)
        (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq)).obj (op ⦋0⦌) := by
  have hm : homVertexEquiv N T F ∈ (cocontinuousModuleFunctors.{w} sN rN sT rT).obj (op ⦋0⦌) ↔
      IsCocontinuousModuleFunctor.{w} sN rN sT rT F := by
    refine Iff.trans (and_iff_right_of_imp fun _ => (vertex_mem_fibre_iff _ _ _).2 ?_)
      ((vertex_mem_fullSubcomplex_iff _).trans ?_)
    · change homVertexEquiv _ _ (F ≫ lift sT rT) = _
      rw [comp_lift, hs, hr]
    · rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  rw [hm, isCocontinuousModuleFunctor_iff hN hT hs hr]
  constructor
  · rintro ⟨h, hcol⟩
    refine ⟨⟨(vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) h.1),
      (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    · rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
      exact ⟨h, hcol⟩
  · intro h
    have := (vertex_mem_fullSubcomplex_iff _).1 h.2
    rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at this

end Checks.RestrictedModuleFunctors
