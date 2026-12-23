import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeFunctorValues
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeRankOne
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Linear functors out of the monoidal infinity-category are free

A linear functor `H` out of `A`, tensored over itself, into `C`, tensored over `A` through `g`, is
equivalent to the free one at its value at the unit, so its underlying functor `a ↦ g a ⊗ H 1`
preserves small colimits when `g` and the tensor product of `C` do (Lurie, *Higher algebra*,
Corollary 4.2.4.8).

## Main results

* `InfinityCat.IsMonoidalFunctor.preservesSmallColimits_underlying`.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat.IsMonoidalFunctor

variable {A C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1} {g : A ⟶ C}

open leftModuleOfFunctor in
/-- **Linear functors out of the monoidal infinity-category preserve small colimits.** -/
theorem preservesSmallColimits_underlying (hp : IsDeltaMonoidal 1 p)
    (hqC : IsDeltaMonoidal 1 qC) (hg : IsMonoidalFunctor p qC g)
    [Quasicategory (deltaUnderlying 1 qC : SSet.{u})]
    (hCo : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) →
      HasColimitsOfShape K (deltaUnderlying 1 qC : SSet.{u}))
    (hg₁ : SSet.PreservesSmallColimits.{w} (fibreMap g hg.1 (NDelta.corolla 1)))
    {T₂ : (deltaUnderlying 1 qC : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶
      (deltaUnderlying 1 qC : SSet.{u})} (hT₂ : IsMonoidalProduct qC T₂)
    (hc : PreservesColimitsInEachVariable.{w} T₂)
    {H : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor qC g}
    (hH : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra qC g) H) :
    SSet.PreservesSmallColimits.{w} hH.underlying := by
  have := quasicategory_nDelta_one.{u}
  have hid := IsMonoidalFunctor.id p
  have hN := hg.isLeftTensored_module hp hqC
  have := hN.isIsofibration.2.2.1
  have := hN.isCoCartesianFibration.1
  have := (hid.isLeftTensored_module hp hp).isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := hqC.isCoCartesianFibration.1
  have : Quasicategory (fibre qC (NDelta.pt.{u} fun _ : Fin 1 => ⦋0 + 1⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  obtain ⟨U, y, u₀, hU, hu⟩ := hp.exists_unit_underlying
  obtain ⟨UC, hUC⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
    hqC.isCoCartesianFibration (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1)))
  obtain ⟨T, hT, -, hTc⟩ := exists_freeFunctors hp hqC hg
  let S := fibreSource hg.1 0
  let c := S.app _ (hH.underlying.app _ u₀)
  have hc' := hTc hT₂ c
  -- the two values at the unit agree
  have hval : AreEquivalentMaps
      ((SSet.const (X := (Δ[0] : SSet.{u})) u₀) ≫ (hT c).underlying ≫ S)
      ((SSet.const (X := (Δ[0] : SSet.{u})) u₀) ≫ hH.underlying ≫ S) := by
    refine ((hc'.areEquivalentMaps.precomp _).trans ?_).trans
      (.of_eq (const_comp u₀ (hH.underlying ≫ S)).symm)
    refine AreEquivalentMaps.trans ?_
      (hT₂.areEquivalentMaps_unit_const (c := c) hUC ((fibreMap g hg.1 _).app _ y))
    erw [comp_lift_assoc, comp_const]
    refine AreEquivalentMaps.postcomp
      (SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_) T₂
    · erw [lift_fst, lift_fst]
      refine AreEquivalentMaps.trans ?_ ((hg.areEquivalentMaps_unit hqC hU hUC).precomp
        (SSet.const (X := (Δ[0] : SSet.{u})) y) |>.trans (.of_eq ?_))
      · refine .of_eq ?_
        erw [← Category.assoc, const_comp, ← Category.assoc, const_comp, const_comp, const_comp]
        exact congrArg (fun z => SSet.const ((fibreMap g hg.1 (NDelta.corolla 1)).app _ z))
          (Subtype.ext hu)
      · erw [← Category.assoc, const_comp, const_comp]
    · exact .of_eq (by simp)
  -- so the two linear functors are equivalent
  have hS : IsEquivalence S := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hp hqC hg)
  let Lu := linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra qC g) (fun _ => True)
  let ev := Lu ≫ SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) u₀
  have hev : IsEquivalence ev := hg.isEquivalence_evalAt_unit hp hqC hU hu
  let vertex {G : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor qC g}
      (hG : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra qC g) G) :
      (linearFunctorsOn p (toAlgebra p (𝟙 A)) (toAlgebra qC g) (fun _ => True) :
        SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv _ _ G, (vertex_mem_linearFunctors_iff _).2
      (by rwa [Equiv.symm_apply_apply]), (vertex_mem_fullSubcomplex_iff _).2 trivial⟩
  have hLu : ∀ {G} (hG : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra qC g) G),
      homOfVertex (Lu.app _ (vertex hG)) = hG.underlying := fun {G} hG => by
    rw [← cancel_mono (tensoredUnderlying p (toAlgebra qC g)).ι]
    refine (homOfVertex_restrictToFibre (vertex hG)).trans ?_
    rw [IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
    exact congrArg (_ ≫ ·) ((homVertexEquiv _ _).symm_apply_apply G)
  obtain ⟨i, hi⟩ := (areNaturallyEquivalent_of_areEquivalentMaps hval).exists_edge
    (stdSimplex.obj₀Equiv.symm 0)
  have hev' : ∀ {G} (hG : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra qC g) G),
      ev.app _ (vertex hG) = hG.underlying.app _ u₀ := fun {G} hG => by
    rw [← hLu hG]
    exact (homOfVertex_app_app Lu _ u₀).symm
  obtain ⟨j, hj⟩ :=
    exists_edge_homMk_map_eq S (isFullyFaithful_iff.1 hS.isFullyFaithful_mapSpace _ _)
    (x := (hT c).underlying.app _ u₀) (y := hH.underlying.app _ u₀)
    (i.ofEq (congrArg (fun z => S.app _ ((hT c).underlying.app _ z)) (const_app_vertex u₀ _))
      (congrArg (fun z => S.app _ (hH.underlying.app _ z)) (const_app_vertex u₀ _)))
  have hji : IsInvertibleEdge j := by
    refine hS.isInvertibleEdge_of_map j ((isInvertibleEdge_iff_isIso_class _).2 ?_)
    rw [hj]
    exact (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq (f := i) rfl hi)
  obtain ⟨k, hk⟩ :=
    exists_edge_homMk_map_eq ev (isFullyFaithful_iff.1 hev.isFullyFaithful_mapSpace _ _)
    (x := vertex (hT c)) (y := vertex hH) (j.ofEq (hev' _).symm (hev' _).symm)
  have hki : IsInvertibleEdge k := by
    refine hev.isInvertibleEdge_of_map k ((isInvertibleEdge_iff_isIso_class _).2 ?_)
    rw [hk]
    exact (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq (f := j) rfl hji)
  have hfun : ∀ {G} (hG : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra qC g) G),
      Lu.app _ (vertex hG) = homVertexEquiv _ _ hG.underlying := fun {G} hG =>
    (Equiv.symm_apply_eq _).1 (hLu hG)
  have := (isInvertibleEdge_iff_isIso_class _).1 (hki.map Lu)
  have h : AreNaturallyEquivalent (hT c).underlying hH.underlying :=
    areNaturallyEquivalent_iff_vertexIso.2 (hfun (hT c) ▸ hfun hH ▸
      ⟨@asIso _ _ _ _ (HomotopyCategory.homMk (k.map Lu).toTruncated) this⟩)
  exact preservesSmallColimits_of_comp_isEquivalence hS
    (preservesSmallColimits_of_areNaturallyEquivalent hCo
      (PresentableObj.preservesSmallColimits_comp
        (IsLinearFunctor.preservesSmallColimits_free hp hqC hg (hT c) hCo hg₁ hc hc')
        hS.preservesSmallColimits) (h.comp_right S))

end InfinityCat.IsMonoidalFunctor
