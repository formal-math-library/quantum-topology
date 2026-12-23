import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.FreeUnit
import Canon.Bridge.Proofs.InfinityCat.TensorPairing.FreeValues
import Canon.InfinityCat.TensorPairing.Proofs.UniversalOverEmpty

/-!
# The pairing is free on free modules

For free left modules in `q` and in a module, left adjoint over both bases to underlying
functors, a pairing sends the pair of the free module on an object `c` and an object `m` to the
free module on `c ⊗ m`: the component of the unit, followed by the natural equivalence between
the action on the underlying objects and the underlying object of the pairing, is a universal
arrow to the underlying functor.  Over the set without points the witness of the free module
carries over, and coCartesian edges forgetting all points reduce to that case (Lurie, *Higher
algebra*, Theorem 4.8.4.6).

## Main results

* `InfinityCat.selfDomain.exists_unit_witness`
* `InfinityCat.pairingPairs.IsTensor.exists_transformation_universal_zero`
* `InfinityCat.pairingPairs.IsTensor.exists_transformation_universal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- The image of a component of a transformation that a map makes constant is degenerate. -/
theorem app_component_of_comp_fst {K X Y : SSet.{u}} {φ : K ⊗ Δ[1] ⟶ X} {g : X ⟶ Y} {f : K ⟶ Y}
    (hφ : φ ≫ g = fst _ _ ≫ f) (k : K _⦋0⦌) :
    g.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ φ)) = Y.σ 0 (f.app _ k) := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hφ]
  exact component_fst_comp f k

/-- Renamings carry the identity of the set without points to that of the set without points. -/
theorem NMarked.relabel_σ_pt_zero {ι κ : Type} (φ : ι → Option κ) :
    (NMarked.relabel φ).app (op ⦋1⦌) ((NMarked.{u} ι).σ 0 (NMarked.pt 0)) =
      (NMarked.{u} κ).σ 0 (NMarked.pt 0) :=
  (σ_naturality_apply _ 0 _).trans (congrArg _ (ComposableArrows.ext₀ rfl))

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- **The witness of the unit in the pairs.**  Over the set without points the component of the
unit, followed by the inverse of the path from the value at `[0]` to the underlying object, has an
invertible second variable and a free first one. -/
theorem selfDomain.exists_unit_witness [hSq : Quasicategory (selfModule q)]
    [hNq : Quasicategory (algebraModules q A)]
    {F₁ : (⟨selfModule q, hSq⟩ : SSet.QCat.{u}) ⟶ ⟨algebraModules q A, hNq⟩}
    {U₁ : (⟨algebraModules q A, hNq⟩ : SSet.QCat.{u}) ⟶ ⟨selfModule q, hSq⟩}
    {adj₁ : InfinityCat.Adjunction F₁ U₁} (h : IsCommutativeModule q s r)
    (hV : IsCommutativeModule q (selfModule.toBase q) (selfModule.toAlgebra q))
    (hU₁ : leftModuleFamily.IsUnderlyingFunctor q (selfModule.toBase q) (selfModule.toAlgebra q)
      A U₁.hom)
    (hadj₁ : adj₁.IsOver (lift (selfModule.toBase q) (selfModule.toAlgebra q))
      (lift (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
        (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A)))
    {HV : algebraModules q A ⊗ Δ[1] ⟶ selfModule q}
    (hVs : HV ≫ selfModule.toBase q =
      fst _ _ ≫ leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
    (hV₀ : ι₀ ≫ HV =
      leftModuleFamily.valueAtZero q (selfModule.toBase q) (selfModule.toAlgebra q) A)
    (hVc : ∀ x, IsCoCartesianEdge (selfModule.toBase q)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ HV)))
    (hHV : ι₁ ≫ HV = U₁.hom)
    {Z : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ selfDomain q s r}
    {H : (NDelta.{u} 1 ⊗ pairingPairs q s r A) ⊗ Δ[1] ⟶ M}
    (hZ₁ : Z ≫ selfDomain.fstVar q s r = (NDelta.{u} 1 ◁ pairingPairs.module q s r A) ≫
      algebraModules.evaluation q A ≫ fst _ _)
    (hHc : ∀ k, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
    {bT : pairingPairs q s r A ⊗ Δ[1] ⟶ selfDomain q s r}
    (hb₀ : ι₀ ≫ bT = leftModuleFamily.atZero _ ≫ Z)
    (hb₁ : ι₁ ≫ bT = bilinearDomain.mapFst s r U₁.hom
      (bilinearDomain.components_of_over hadj₁.2.1).1
      (bilinearDomain.components_of_over hadj₁.2.1).2)
    (hbf : bT ≫ selfDomain.fstVar q s r = pairingPairs.module q s r A ▷ Δ[1] ≫ HV)
    (hbs : bT ≫ selfDomain.sndVar q s r = leftModuleFamily.atZero _ ▷ Δ[1] ≫ H)
    (hbb : bT ≫ selfDomain.toBase q s r = fst _ _ ≫ pairingPairs.set q s r A)
    (z : (selfDomain q s r) _⦋0⦌) (hz : (selfDomain.toBase q s r).app _ z = NMarked.pt 0) :
    let J := bilinearDomain.mapFst s r F₁.hom (bilinearDomain.components_of_over hadj₁.1).1
      (bilinearDomain.components_of_over hadj₁.1).2
    let J' := bilinearDomain.mapFst s r U₁.hom (bilinearDomain.components_of_over hadj₁.2.1).1
      (bilinearDomain.components_of_over hadj₁.2.1).2
    let unit := bilinearDomain.mapFstFamily s r adj₁.unit
      (bilinearDomain.components_of_comp_lift hadj₁.2.2.1).1
      (bilinearDomain.components_of_comp_lift hadj₁.2.2.1).2
    ∃ ez : Edge z (Z.app _ (atOrdinal _ 0 (J.app _ z))),
      (selfDomain.toBase q s r).app _ ez.edge = (NMarked (Fin 2)).σ 0 (NMarked.pt 0) ∧
      IsInvertibleEdge (ez.map (selfDomain.sndVar q s r)) ∧
      (∀ (un : Edge z (J'.app _ (J.app _ z)))
        (bp : Edge (Z.app _ (atOrdinal _ 0 (J.app _ z))) (J'.app _ (J.app _ z))),
        un.edge = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ unit) →
        bp.edge = SSet.yonedaEquiv (lift (SSet.const (J.app _ z)) (𝟙 Δ[1]) ≫ bT) →
        HomotopyCategory.homMk ez.toTruncated ≫ HomotopyCategory.homMk bp.toTruncated =
          HomotopyCategory.homMk un.toTruncated) ∧
      ∃ (N : (fibre (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
          (NMarked.pt 0) : SSet.{u}) _⦋0⦌)
        (x₁ : (commutativeModuleRestriction (selfModule.toBase q)) _⦋0⦌)
        (e₁ : Edge x₁ ((leftModuleFamily.zeroValue q (selfModule.toBase q) (selfModule.toAlgebra q)
          A).app _ (atOrdinal _ 0 N))),
        N.1 = (pairingPairs.module q s r A).app _ (J.app _ z) ∧
        (restrictionFst (selfModule.toBase q)).app _ e₁.edge =
          (selfDomain.fstVar q s r).app _ ez.edge ∧
        IsFreeArrow (associativeMonoidal q) (leftModuleFamily.restrictionMap hV)
          (leftModuleFamily.zeroValue q (selfModule.toBase q) (selfModule.toAlgebra q) A) N e₁ := by
  intro J J' unit
  have : InnerFibration (selfModule.toBase q) := hV.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have : InnerFibration (selfDomain.toBase q s r) := (selfDomain.isCoCartesianFibration h).1
  have : Quasicategory (selfDomain q s r) :=
    quasicategory_of_innerFibration (selfDomain.toBase q s r)
  have : Quasicategory M := h.quasicategory
  have hdn := (bilinearDomain.isCoCartesianFibration_toBase
    (leftModuleFamily.toAlgebra_comp q (selfModule.toBase q) (selfModule.toAlgebra q) A)
    (leftModuleFamily.isCoCartesianFibration_toBase A hV)
    (leftModuleFamily.isCoCartesianEdge_toAlgebra A hV) h).1
  have : Quasicategory (pairingPairs q s r A) :=
    @quasicategory_of_innerFibration _ _ _ hdn inferInstance
  have hadjs₁ : adj₁.IsOver (selfModule.toBase q)
      (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A) := by
    simpa only [lift_fst] using hadj₁.comp_base (fst _ _)
  let p : (pairingPairs q s r A : SSet.{u}) _⦋0⦌ := J.app _ z
  let k₀ := atOrdinal (pairingPairs q s r A : SSet.{u}) 0 p
  have hJ : J ≫ pairingPairs.set q s r A = selfDomain.toBase q s r :=
    bilinearDomain.mapFst_toBase s r F₁.hom _ _
  have hp : (pairingPairs.set q s r A).app _ p = NMarked.pt 0 := by
    rw [← hz, ← hJ, NatTrans.comp_app_apply]
  let adjJ := bilinearDomain.mapFstAdjunction s r hadj₁
  let un : Edge z (J'.app _ p) := MapEdge.component unit (f := 𝟙 _) (g := J ≫ J') adjJ.ι₀_unit
    adjJ.ι₁_unit z
  let bp : Edge (Z.app _ k₀) (J'.app _ p) := MapEdge.component bT hb₀ hb₁ p
  have hbpb : (selfDomain.toBase q s r).app _ bp.edge =
      (NMarked (Fin 2)).σ 0 (NMarked.pt 0) :=
    (app_component_of_comp_fst hbb p).trans (congrArg _ hp)
  have hzk : (selfDomain.toBase q s r).app _ (Z.app _ k₀) = NMarked.pt 0 := by
    rw [← bp.src_eq, δ_naturality_apply, hbpb]
    exact δ_comp_σ_succ'_apply (i := (0 : Fin 1)) rfl _
  have hbpi : IsInvertibleEdge bp := by
    have hcb : IsCoCartesianEdge (selfDomain.toBase q s r) bp.edge := by
      refine selfDomain.isCoCartesianEdge h ?_ ?_
      · change IsCoCartesianEdge _ ((selfDomain.fstVar q s r).app _ (SSet.yonedaEquiv _))
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hbf, lift_whiskerRight_assoc, const_comp]
        exact hVc _
      · change IsCoCartesianEdge _ ((selfDomain.sndVar q s r).app _ (SSet.yonedaEquiv _))
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hbs, lift_whiskerRight_assoc, const_comp]
        exact hHc _
    obtain ⟨I⟩ := hcb.invStruct_of_degenerate hbpb
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' bp.edge) rfl
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  have := (isInvertibleEdge_iff_isIso_class bp).1 hbpi
  obtain ⟨ez, hez⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk un.toTruncated ≫ inv (HomotopyCategory.homMk bp.toTruncated))
  have hunb : HomotopyCategory.homMk ez.toTruncated ≫ HomotopyCategory.homMk bp.toTruncated =
      HomotopyCategory.homMk un.toTruncated := by
    rw [hez, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hes : (selfDomain.toBase q s r).app _ ez.edge =
      (NMarked (Fin 2)).σ 0 (NMarked.pt 0) := by
    refine ((app_edge_eq_of_degenerate (selfDomain.toBase q s r) hunb).1
      (hbpb.trans (congrArg _ hzk.symm))).symm.trans ?_
    exact (app_component_of_comp_fst (bilinearDomain.mapFstFamily_toBase s r _ _ _) z).trans
      (congrArg _ hz)
  have hsnd : IsInvertibleEdge (ez.map (selfDomain.sndVar q s r)) := by
    have hi : IsInvertibleEdge (un.map (selfDomain.sndVar q s r)) :=
      isInvertibleEdge_of_edge_eq (f := Edge.id _)
        ((Edge.id_edge _).trans
          (app_component_of_comp_fst (bilinearDomain.mapFstFamily_sndVar s r _ _ _) z).symm)
        (isInvertibleEdge_id _)
    have := (isInvertibleEdge_iff_isIso_class _).1 hi
    have := (isInvertibleEdge_iff_isIso_class _).1 (hbpi.map (selfDomain.sndVar q s r))
    refine (isInvertibleEdge_iff_isIso_class _).2 ?_
    exact IsIso.of_isIso_fac_right
      (homMk_map_triangle (selfDomain.sndVar q s r) hunb (a₁ := ez.map _) (b₁ := bp.map _)
        (c₁ := un.map _) rfl rfl rfl)
  refine ⟨ez, hes, hsnd, fun un' bp' hun hbp => ?_, ?_⟩
  · obtain rfl : un' = un := Edge.ext hun
    obtain rfl : bp' = bp := Edge.ext hbp
    exact hunb
  -- the first variable is free
  let c : (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u}) _⦋0⦌ :=
    ⟨(selfDomain.fstVar q s r).app _ z, (vertex_mem_fibre_iff _ _ _).2
      ((congrArg (fun φ : selfDomain q s r ⟶ NMarked.{u} Unit => φ.app _ z)
        (bilinearDomain.fstVar_comp _ _ s r)).trans
          ((congrArg ((NMarked.relabel NMarked.keepFst).app _) hz).trans
            (ComposableArrows.ext₀ rfl)))⟩
  let N : (fibre (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
      (NMarked.pt 0) : SSet.{u}) _⦋0⦌ :=
    (fibreMap F₁.hom hadjs₁.1 (NMarked.pt 0)).app _ c
  have hJm : J ≫ pairingPairs.module q s r A = selfDomain.fstVar q s r ≫ F₁.hom :=
    bilinearDomain.mapFst_fstVar s r F₁.hom _ _
  have hN : N.1 = (pairingPairs.module q s r A).app _ p := by
    change F₁.hom.app _ ((selfDomain.fstVar q s r).app _ z) = _
    rw [← NatTrans.comp_app_apply, ← hJm, NatTrans.comp_app_apply]
  have hvN : (selfDomain.fstVar q s r).app _ (Z.app _ k₀) =
      (leftModuleFamily.value q (selfModule.toBase q) (selfModule.toAlgebra q) A).app _
        (atOrdinal _ 0 N.1) := by
    rw [hN]
    exact congrArg (fun φ : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ selfModule q => φ.app _ k₀) hZ₁
  let eV : Edge c.1 ((leftModuleFamily.value q (selfModule.toBase q) (selfModule.toAlgebra q)
      A).app _ (atOrdinal _ 0 N.1)) :=
    Edge.mk ((selfDomain.fstVar q s r).app _ ez.edge) (ez.map (selfDomain.fstVar q s r)).src_eq
      ((ez.map (selfDomain.fstVar q s r)).tgt_eq.trans hvN)
  have heV : (selfModule.toBase q).app _ eV.edge = (NMarked.{u} Unit).σ 0 (NMarked.pt 0) :=
    (congrArg (fun φ : selfDomain q s r ⟶ NMarked.{u} Unit => φ.app _ ez.edge)
      (bilinearDomain.fstVar_comp _ _ s r)).trans
        ((congrArg ((NMarked.relabel NMarked.keepFst).app _) hes).trans
          (NMarked.relabel_σ_pt_zero _))
  obtain ⟨x₁, e₁, he₁, he₁'⟩ := leftModuleFamily.exists_zeroValue_edge (y := N) eV heV
  obtain ⟨u₁, hu₁, -⟩ := adj₁.isUnitTransformation.2.2 c.1
  refine ⟨N, x₁, e₁, hN, he₁,
    leftModuleFamily.isFreeArrow_of_unit hV hU₁ hadjs₁ hVs hV₀ hVc hHV e₁ he₁' (e := eV) he₁.symm
      u₁ hu₁ ?_⟩
  refine homMk_map_triangle (selfDomain.fstVar q s r) hunb rfl ?_ ?_
  · change SSet.yonedaEquiv _ = (selfDomain.fstVar q s r).app _ (SSet.yonedaEquiv _)
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hbf, lift_whiskerRight_assoc, const_comp, ← hN]
    rfl
  · refine hu₁.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ (selfDomain.fstVar q s r)))
    rw [Category.assoc, bilinearDomain.mapFstFamily_fstVar, lift_whiskerRight_assoc, const_comp]

namespace pairingPairs.IsTensor

variable [hMq : Quasicategory M] [hTq : Quasicategory (leftModuleFamily q s r A : SSet.{u})]
  {F : (⟨M, hMq⟩ : SSet.QCat.{u}) ⟶ ⟨leftModuleFamily q s r A, hTq⟩}
  {U : (⟨leftModuleFamily q s r A, hTq⟩ : SSet.QCat.{u}) ⟶ ⟨M, hMq⟩}
  {adj : InfinityCat.Adjunction F U}
  {P : pairingPairs q s r A ⟶ leftModuleFamily q s r A} {act : selfDomain q s r ⟶ M}

/-- The action on a witness of a free module, followed by the natural equivalence to the values
of the pairing and the edge to the underlying object, is universal to the underlying functor. -/
theorem isUniversalArrow_of_witness (h : IsCommutativeModule q s r)
    (hV : IsCommutativeModule q (selfModule.toBase q) (selfModule.toAlgebra q))
    (hP : pairingPairs.IsTensor h P) (ha : IsSelfAction h act)
    (hU : leftModuleFamily.IsUnderlyingFunctor q s r A U.hom)
    (hadjs : adj.IsOver s (leftModuleFamily.toBase q s r A))
    {HU : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M}
    (hUs : HU ≫ s = fst _ _ ≫ leftModuleFamily.toBase q s r A)
    (hU₀ : ι₀ ≫ HU = leftModuleFamily.valueAtZero q s r A)
    (hUc : ∀ x, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ HU)))
    (hHU : ι₁ ≫ HU = U.hom)
    {Z : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ selfDomain q s r}
    {H : (NDelta.{u} 1 ⊗ pairingPairs q s r A) ⊗ Δ[1] ⟶ M}
    (hZ : Z ≫ selfDomain.toBase q s r = pairingPairs.stepSets q s r A)
    (hZ₁ : Z ≫ selfDomain.fstVar q s r = (NDelta.{u} 1 ◁ pairingPairs.module q s r A) ≫
      algebraModules.evaluation q A ≫ fst _ _)
    (hH₀ : ι₀ ≫ H = Z ≫ selfDomain.sndVar q s r)
    (hH₁ : ι₁ ≫ H = snd _ _ ≫ pairingPairs.object q s r A)
    (hHs : H ≫ s = lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry
      ((NDelta.{u} 1 ◁ pairingPairs.set q s r A) ≫ nervePairArrow MarkedFin.forgetStepsRight))
    (hHc : ∀ k, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
    {Θ : (NDelta.{u} 1 ⊗ pairingPairs q s r A) ⊗ Δ[1] ⟶ M} (hΘ₀ : ι₀ ≫ Θ = Z ≫ act)
    (hΘ₁ : ι₁ ≫ Θ = (NDelta.{u} 1 ◁ P) ≫ leftModuleFamily.evaluation q s r A ≫ fst _ _)
    (hΘ : Θ ≫ h.toAlgebraOver = fst _ _ ≫ Z ≫ act ≫ h.toAlgebraOver)
    (hΘi : IsInvertibleTransformation Θ)
    (p : (pairingPairs q s r A : SSet.{u}) _⦋0⦌)
    (hp : (pairingPairs.set q s r A).app _ p = NMarked.pt 0)
    {z : (selfDomain q s r) _⦋0⦌} (ez : Edge z (Z.app _ (atOrdinal _ 0 p)))
    (hes : (selfDomain.toBase q s r).app _ ez.edge = (NMarked (Fin 2)).σ 0 (NMarked.pt 0))
    (hsnd : IsInvertibleEdge (ez.map (selfDomain.sndVar q s r)))
    {N : (fibre (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
      (NMarked.pt 0) : SSet.{u}) _⦋0⦌} (hN : N.1 = (pairingPairs.module q s r A).app _ p)
    {x₁ : (commutativeModuleRestriction (selfModule.toBase q)) _⦋0⦌}
    (e₁ : Edge x₁ ((leftModuleFamily.zeroValue q (selfModule.toBase q) (selfModule.toAlgebra q)
      A).app _ (atOrdinal _ 0 N)))
    (he₁ : (restrictionFst (selfModule.toBase q)).app _ e₁.edge =
      (selfDomain.fstVar q s r).app _ ez.edge)
    (hfree₁ : IsFreeArrow (associativeMonoidal q) (leftModuleFamily.restrictionMap hV)
      (leftModuleFamily.zeroValue q (selfModule.toBase q) (selfModule.toAlgebra q) A) N e₁)
    (e : Edge (act.app _ z) (U.hom.app _ (P.app _ p)))
    (he : HomotopyCategory.homMk e.toTruncated =
      (HomotopyCategory.homMk (ez.map act).toTruncated ≫
        HomotopyCategory.homMk (MapEdge.component Θ hΘ₀ hΘ₁ (atOrdinal _ 0 p)).toTruncated) ≫
        HomotopyCategory.homMk (leftModuleFamily.underlyingEdge HU hU₀ hHU
          (P.app _ p)).toTruncated) :
    IsUniversalArrow U.hom e := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨ec, hec⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (ez.map act).toTruncated ≫
      HomotopyCategory.homMk (MapEdge.component Θ hΘ₀ hΘ₁ (atOrdinal _ 0 p)).toTruncated)
  have hpt : (NMarked.relabel NMarked.keepBoth).app (op ⦋0⦌) (NMarked.pt.{u} (ι := Fin 2) 0) =
      NMarked.pt 0 := ComposableArrows.ext₀ rfl
  have hb : ∀ {n : ℕ} (w : (selfDomain q s r) _⦋n⦌), s.app _ (act.app _ w) =
      (NMarked.relabel NMarked.keepBoth).app _ ((selfDomain.toBase q s r).app _ w) :=
    fun w => congrArg (fun k : selfDomain q s r ⟶ NMarked.{u} Unit => k.app _ w) ha.comp_base
  have hPp : (leftModuleFamily.toBase q s r A).app _ (P.app _ p) = NMarked.pt 0 :=
    (congrArg (fun φ : pairingPairs q s r A ⟶ NMarked.{u} Unit => φ.app _ p) hP.1.1).trans
      ((congrArg ((NMarked.relabel NMarked.keepBoth).app _) hp).trans hpt)
  have h1 : s.app _ (ez.map act).edge = (NMarked.{u} Unit).σ 0 (NMarked.pt 0) :=
    (hb ez.edge).trans ((congrArg ((NMarked.relabel NMarked.keepBoth).app _) hes).trans
      (NMarked.relabel_σ_pt_zero _))
  have hz : s.app _ (act.app _ z) = NMarked.pt 0 := by
    rw [← (ez.map act).src_eq, δ_naturality_apply, h1]
    exact δ_comp_σ_succ'_apply (i := (0 : Fin 1)) rfl _
  have hzk : s.app _ ((Z ≫ act).app _ (atOrdinal _ 0 p)) = NMarked.pt 0 := by
    refine (congrArg (s.app _) (ez.map act).tgt_eq.symm).trans ?_
    rw [δ_naturality_apply, h1]
    exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _
  have hecs : s.app _ ec.edge = (NMarked.{u} Unit).σ 0 (NMarked.pt 0) := by
    have hθs : Θ ≫ s = fst _ _ ≫ (Z ≫ act) ≫ s := by
      refine (congrArg (Θ ≫ ·) h.toAlgebraOver_snd).symm.trans ?_
      rw [← Category.assoc, hΘ]
      simp only [Category.assoc, h.toAlgebraOver_snd]
    refine ((app_edge_eq_of_degenerate s hec.symm).2 (h1.trans (congrArg _ hzk.symm))).trans ?_
    exact (app_component_of_comp_fst hθs _).trans (congrArg _ hzk)
  let y : (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌ :=
    ⟨P.app _ p, (vertex_mem_fibre_iff _ _ _).2 hPp⟩
  let ec' : Edge (act.app _ z) ((leftModuleFamily.value q s r A).app _ (atOrdinal _ 0 y.1)) :=
    Edge.mk ec.edge ec.src_eq ec.tgt_eq
  obtain ⟨x₂, e₂, he₂, he₂'⟩ := leftModuleFamily.exists_zeroValue_edge (y := y) ec' hecs
  have hfree₂ := hP.isFreeArrow_zeroValue h hV ha hZ hZ₁ hH₀ hH₁ hHs hHc hΘ₀ hΘ₁ hΘ hΘi p hp hN
    (y := y) rfl ez (hes.trans (congrArg _ hp.symm)) hsnd e₁ he₁ hfree₁ e₂ he₂' ec hec.symm he₂
  have key : HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk ec'.toTruncated ≫
      HomotopyCategory.homMk (leftModuleFamily.underlyingEdge HU hU₀ hHU y.1).toTruncated :=
    he.trans (congrArg (· ≫ _) hec.symm)
  have hes' : s.app _ e.edge = (NMarked.{u} Unit).σ 0 (NMarked.pt 0) := by
    have hv : s.app _ ((leftModuleFamily.value q s r A).app _ (atOrdinal _ 0 y.1)) =
        NMarked.pt 0 := by
      rw [← ec'.tgt_eq, δ_naturality_apply, show ec'.edge = ec.edge from rfl, hecs]
      exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _
    refine ((app_edge_eq_of_degenerate s key.symm).2
      (hecs.trans (congrArg _ hv.symm))).trans ?_
    exact (app_component_of_comp_fst hUs y.1).trans (congrArg _ hPp)
  exact leftModuleFamily.isUniversalArrow_of_isFreeArrow h hU hadjs hUs hU₀ hUc hHU
    (y := ⟨act.app _ z, (vertex_mem_fibre_iff _ _ _).2 hz⟩) hfree₂ (e := ec') he₂.symm e hes' key

variable [hSq : Quasicategory (selfModule q)] [hNq : Quasicategory (algebraModules q A)]
  {F₁ : (⟨selfModule q, hSq⟩ : SSet.QCat.{u}) ⟶ ⟨algebraModules q A, hNq⟩}
  {U₁ : (⟨algebraModules q A, hNq⟩ : SSet.QCat.{u}) ⟶ ⟨selfModule q, hSq⟩}
  {adj₁ : InfinityCat.Adjunction F₁ U₁}

/-- A natural equivalence over both bases from the action on underlying objects to the underlying
object of the pairing, whose composites with the unit are universal arrows over the set without
points. -/
theorem exists_transformation_universal_zero (h : IsCommutativeModule q s r)
    (hP : pairingPairs.IsTensor h P) (ha : IsSelfAction h act)
    (hU : leftModuleFamily.IsUnderlyingFunctor q s r A U.hom)
    (hU₁ : leftModuleFamily.IsUnderlyingFunctor q (selfModule.toBase q) (selfModule.toAlgebra q)
      A U₁.hom)
    (hadj : adj.IsOver (lift s r)
      (lift (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra q s r A)))
    (hadj₁ : adj₁.IsOver (lift (selfModule.toBase q) (selfModule.toAlgebra q))
      (lift (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
        (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A))) :
    let J := bilinearDomain.mapFst s r F₁.hom (bilinearDomain.components_of_over hadj₁.1).1
      (bilinearDomain.components_of_over hadj₁.1).2
    let J' := bilinearDomain.mapFst s r U₁.hom (bilinearDomain.components_of_over hadj₁.2.1).1
      (bilinearDomain.components_of_over hadj₁.2.1).2
    let unit := bilinearDomain.mapFstFamily s r adj₁.unit
      (bilinearDomain.components_of_comp_lift hadj₁.2.2.1).1
      (bilinearDomain.components_of_comp_lift hadj₁.2.2.1).2
    ∃ θ : pairingPairs q s r A ⊗ Δ[1] ⟶ M,
      θ ≫ lift s r = fst _ _ ≫ lift
          (pairingPairs.set q s r A ≫ NMarked.relabel NMarked.keepBoth)
          (bilinearDomain.toAlgebra _ _ s r) ∧
        ι₀ ≫ θ = J' ≫ act ∧ ι₁ ≫ θ = P ≫ U.hom ∧ IsInvertibleTransformation θ ∧
        ∀ (z : (selfDomain q s r) _⦋0⦌), (selfDomain.toBase q s r).app _ z = NMarked.pt 0 →
          ∀ (a : Edge (act.app _ z) (act.app _ (J'.app _ (J.app _ z))))
            (b : Edge (act.app _ (J'.app _ (J.app _ z))) (U.hom.app _ (P.app _ (J.app _ z))))
            (e : Edge (act.app _ z) (U.hom.app _ (P.app _ (J.app _ z)))),
            a.edge = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ unit ≫ act) →
            b.edge = SSet.yonedaEquiv (lift (SSet.const (J.app _ z)) (𝟙 Δ[1]) ≫ θ) →
            HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
                HomotopyCategory.homMk e.toTruncated →
              IsUniversalArrow U.hom e := by
  intro J J' unit
  have hs := h.isCoCartesianFibration.1
  have hV := selfModule.isCommutativeModule h.isSymmetricMonoidal
  have : InnerFibration (selfModule.toBase q) := hV.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have : InnerFibration (selfDomain.toBase q s r) := (selfDomain.isCoCartesianFibration h).1
  have : Quasicategory (selfDomain q s r) :=
    quasicategory_of_innerFibration (selfDomain.toBase q s r)
  have hdn := (bilinearDomain.isCoCartesianFibration_toBase
    (leftModuleFamily.toAlgebra_comp q (selfModule.toBase q) (selfModule.toAlgebra q) A)
    (leftModuleFamily.isCoCartesianFibration_toBase A hV)
    (leftModuleFamily.isCoCartesianEdge_toAlgebra A hV) h).1
  have : Quasicategory (pairingPairs q s r A) :=
    @quasicategory_of_innerFibration _ _ _ hdn inferInstance
  have hadjs : adj.IsOver s (leftModuleFamily.toBase q s r A) := by
    simpa only [lift_fst] using hadj.comp_base (fst _ _)
  have hadjs₁ : adj₁.IsOver (selfModule.toBase q)
      (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A) := by
    simpa only [lift_fst] using hadj₁.comp_base (fst _ _)
  obtain ⟨HU, hUs, hUr, hU₀, hUc, hHU⟩ := id hU
  obtain ⟨HV, hVs, hVr, hV₀, hVc, hHV⟩ := id hU₁
  obtain ⟨Z, H, hZ, hZ₁, hH₀, hH₁, hHs, hHr, hHc, eZ⟩ := hP.exists_valueFamily h ha
  obtain ⟨Θ, hΘ₀, hΘ₁, hΘ, hΘi⟩ := eZ.exists_invertibleTransformation
  replace hΘ : Θ ≫ h.toAlgebraOver = fst _ _ ≫ Z ≫ act ≫ h.toAlgebraOver := by simpa using hΘ
  obtain ⟨bT, θ, hb₀, hb₁, hθ₀, hθ₁, hbf, hbs, hbb, hθ, hθi, hsq⟩ :=
    hP.exists_action_transformation h ha hUs hUr hU₀ hUc hVs hVr hV₀ hVc (J' := J')
      ((bilinearDomain.mapFst_fstVar s r U₁.hom _ _).trans
        (congrArg (pairingPairs.module q s r A ≫ ·) hHV.symm))
      (bilinearDomain.mapFst_sndVar s r U₁.hom _ _) (bilinearDomain.mapFst_toBase s r U₁.hom _ _)
      hZ hZ₁ hH₀ hH₁ hHs hHr hHc hΘ₀ hΘ₁ hΘ hΘi
  have hθU : ι₁ ≫ θ = P ≫ U.hom := by rw [hθ₁, hHU]
  have hJa : (J' ≫ act) ≫ s = pairingPairs.set q s r A ≫ NMarked.relabel NMarked.keepBoth := by
    rw [Category.assoc, ha.comp_base]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ NMarked.relabel NMarked.keepBoth)
      (bilinearDomain.mapFst_toBase s r U₁.hom _ _))
  have hJr : (J' ≫ act) ≫ r = bilinearDomain.toAlgebra _ _ s r := by
    rw [Category.assoc, ha.comp_algebra]
    exact bilinearDomain.mapFst_toAlgebra s r U₁.hom _ _
  refine ⟨θ, ?_, hθ₀, hθU, hθi, ?_⟩
  · have eᵣ := congrArg (· ≫ pullback.fst q NMarked.collapse) hθ
    have eₛ := congrArg (· ≫ pullback.snd q NMarked.collapse) hθ
    simp only [Category.assoc, IsCommutativeModule.toAlgebraOver, pullback.lift_fst,
      pullback.lift_snd] at eᵣ eₛ
    rw [comp_lift, comp_lift, eᵣ, eₛ, ← Category.assoc J' act, ← Category.assoc J' act, hJa, hJr]
  intro z hz a b₀ e hae hbe habe
  let p : (pairingPairs q s r A : SSet.{u}) _⦋0⦌ := J.app _ z
  let adjJ := bilinearDomain.mapFstAdjunction s r hadj₁
  let un : Edge z (J'.app _ p) := MapEdge.component unit (f := 𝟙 _) (g := J ≫ J') adjJ.ι₀_unit
    adjJ.ι₁_unit z
  let bp : Edge (Z.app _ (atOrdinal _ 0 p)) (J'.app _ p) := MapEdge.component bT hb₀ hb₁ p
  have hJ : J ≫ pairingPairs.set q s r A = selfDomain.toBase q s r :=
    bilinearDomain.mapFst_toBase s r F₁.hom _ _
  have hp : (pairingPairs.set q s r A).app _ p = NMarked.pt 0 := by
    rw [← hz, ← hJ, NatTrans.comp_app_apply]
  obtain ⟨ez, hes, hsnd, hunb, N, x₁, e₁, hN, he₁, hfree₁⟩ := selfDomain.exists_unit_witness h hV
    hU₁ hadj₁ hVs hV₀ hVc hHV hZ₁ hHc hb₀ hb₁ hbf hbs hbb z hz
  refine isUniversalArrow_of_witness h hV hP ha hU hadjs hUs hU₀ hUc hHU hZ hZ₁ hH₀ hH₁ hHs hHc
    hΘ₀ hΘ₁ hΘ hΘi p hp ez hes hsnd hN e₁ he₁ hfree₁ e ?_
  have hsq₀ : HomotopyCategory.homMk (bp.map act).toTruncated ≫
        HomotopyCategory.homMk b₀.toTruncated =
      HomotopyCategory.homMk (MapEdge.component Θ hΘ₀ hΘ₁ (atOrdinal _ 0 p)).toTruncated ≫
        HomotopyCategory.homMk (leftModuleFamily.underlyingEdge HU hU₀ hHU
          (P.app _ p)).toTruncated := by
    refine homMk_comp_eq_of_edge_eq (hsq p) ?_ hbe ?_ ?_
    · change act.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
    · change SSet.yonedaEquiv _ = SSet.yonedaEquiv _
      rw [lift_whiskerRight_assoc, const_comp]
      rfl
    · change SSet.yonedaEquiv _ = SSet.yonedaEquiv _
      rw [lift_whiskerRight_assoc, const_comp]
  have hact : HomotopyCategory.homMk (ez.map act).toTruncated ≫
      HomotopyCategory.homMk (bp.map act).toTruncated = HomotopyCategory.homMk a.toTruncated := by
    refine homMk_map_triangle act (hunb un bp rfl rfl) rfl rfl ?_
    rw [hae, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  exact habe.symm.trans ((congrArg (· ≫ _) hact.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hsq₀).trans (Category.assoc _ _ _).symm)))

/-- **The pairing is free on free modules**: there is a natural equivalence over both bases from
the action on underlying objects to the underlying object of the pairing whose composites with
the unit are universal arrows to the underlying functor. -/
theorem exists_transformation_universal (h : IsCommutativeModule q s r)
    (hP : pairingPairs.IsTensor h P) (ha : IsSelfAction h act)
    (hU : leftModuleFamily.IsUnderlyingFunctor q s r A U.hom)
    (hU₁ : leftModuleFamily.IsUnderlyingFunctor q (selfModule.toBase q) (selfModule.toAlgebra q)
      A U₁.hom)
    (hadj : adj.IsOver (lift s r)
      (lift (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra q s r A)))
    (hFc : ∀ e, IsCoCartesianEdge s e →
      IsCoCartesianEdge (leftModuleFamily.toBase q s r A) (F.hom.app _ e))
    (hadj₁ : adj₁.IsOver (lift (selfModule.toBase q) (selfModule.toAlgebra q))
      (lift (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
        (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A)))
    (hF₁c : ∀ e, IsCoCartesianEdge (selfModule.toBase q) e → IsCoCartesianEdge
      (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
      (F₁.hom.app _ e)) :
    let J := bilinearDomain.mapFst s r F₁.hom (bilinearDomain.components_of_over hadj₁.1).1
      (bilinearDomain.components_of_over hadj₁.1).2
    let J' := bilinearDomain.mapFst s r U₁.hom (bilinearDomain.components_of_over hadj₁.2.1).1
      (bilinearDomain.components_of_over hadj₁.2.1).2
    let unit := bilinearDomain.mapFstFamily s r adj₁.unit
      (bilinearDomain.components_of_comp_lift hadj₁.2.2.1).1
      (bilinearDomain.components_of_comp_lift hadj₁.2.2.1).2
    ∃ θ : pairingPairs q s r A ⊗ Δ[1] ⟶ M,
      θ ≫ lift s r = fst _ _ ≫ lift
          (pairingPairs.set q s r A ≫ NMarked.relabel NMarked.keepBoth)
          (bilinearDomain.toAlgebra _ _ s r) ∧
        ι₀ ≫ θ = J' ≫ act ∧ ι₁ ≫ θ = P ≫ U.hom ∧ IsInvertibleTransformation θ ∧
        ∀ (z : (selfDomain q s r) _⦋0⦌)
            (a : Edge (act.app _ z) (act.app _ (J'.app _ (J.app _ z))))
            (b : Edge (act.app _ (J'.app _ (J.app _ z))) (U.hom.app _ (P.app _ (J.app _ z))))
            (e : Edge (act.app _ z) (U.hom.app _ (P.app _ (J.app _ z)))),
            a.edge = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ unit ≫ act) →
            b.edge = SSet.yonedaEquiv (lift (SSet.const (J.app _ z)) (𝟙 Δ[1]) ≫ θ) →
            HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
                HomotopyCategory.homMk e.toTruncated →
              IsUniversalArrow U.hom e := by
  intro J J' unit
  obtain ⟨θ, hθ, hθ₀, hθ₁, hθi, hzero⟩ :=
    exists_transformation_universal_zero h hP ha hU hU₁ hadj hadj₁
  exact ⟨θ, hθ, hθ₀, hθ₁, hθi, hP.isUniversalArrow_of_zero h
    (leftModuleFamily.isCommutativeModule A (selfModule.isCommutativeModule h.isSymmetricMonoidal))
    (leftModuleFamily.isCommutativeModule A h) hadj hFc hadj₁ hF₁c ha hθ hθ₀ hθ₁ hzero⟩

end pairingPairs.IsTensor

end InfinityCat
