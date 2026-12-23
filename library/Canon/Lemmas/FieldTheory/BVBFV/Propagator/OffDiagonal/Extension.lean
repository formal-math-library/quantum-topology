/-
Exact forms on pairs of boundary points extend to pairs of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundaryKernel
import Canon.Lemmas.Manifold.BoundaryFormExtension
import Canon.Lemmas.FieldTheoryResults.BV.CrossPrimitive
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.BoundaryMatching

/-!
# Extension of exact forms from pairs of boundary points

## Main results

* `BVBFV.exists_boundaryPart_extDeriv_eq`: pulled back by the projection of a collar and cut off.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- **An exact form on `∂₂M × ∂₁M` extends** to an exact form on the pairs of points with the
conditions on the boundary. -/
theorem exists_boundaryPart_extDeriv_eq {q : ℕ}
    {μ : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin q]→L[ℝ] ℝ}
    (hμ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) μ)
    (h0 : ∀ z : P.N × P.N, ¬(z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart) → μ z = 0) :
    ∃ lam : P.PairForm q, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) lam ∧
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) lam ∈ pairForms P (q + 1) ∧
      boundaryPart (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) lam) =
        Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) μ := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hz0 : Manifold.extDeriv II (0 : P.PairForm q) = 0 := funext extDeriv_zero_apply
  rcases isEmpty_or_nonempty P.N with hN | hN
  · exact ⟨0, isSmoothForm_zero, hz0 ▸ Submodule.zero_mem _, funext fun z => isEmptyElim z.1⟩
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_embedding P.smooth_incl P.incl_spec.1.injective
    (fun x => show P.incl x ∈ (𝓡∂ (n + 1)).boundary P.M from
      P.incl_spec.2.1 ▸ Set.mem_range_self x) P.incl_spec.2.2
  have : Nonempty (EuclideanHalfSpace 1 × P.N) := ⟨(halfLineMk 0, Classical.arbitrary P.N)⟩
  set ρ : P.M → P.N := fun x => (invFun c x).2 with hρ
  have hρc : ∀ x ∈ range c, ContMDiffAt (𝓡∂ (n + 1)) (𝓡 n) ∞ ρ x := by
    rintro _ ⟨z, rfl⟩
    refine ((contMDiffAt_snd (I := 𝓡∂ 1) (J := 𝓡 n)).comp (c z)
      (hc z).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(hc z).localInverse.open_source.mem_nhds (hc z).localInverse_mem_source]
      with w hw
    show (invFun c w).2 = ((hc z).localInverse w).2
    conv_lhs => rw [← (hc z).localInverse_right_inv hw, leftInverse_invFun hci]
  have hρj : ∀ y, ρ (P.incl y) = y := fun y => by
    show (invFun c (P.incl y)).2 = y
    rw [← hc0 y, leftInverse_invFun hci]
  have hcol : ∀ (s : Set P.N) (y : P.N), P.incl y ∈ c '' (univ ×ˢ s) ↔ y ∈ s := fun s y => by
    rw [← hc0 y, hci.mem_set_image]
    simp
  set O : Set (P.M × P.M) := (c '' (univ ×ˢ P.bPart)) ×ˢ (c '' (univ ×ˢ P.aPart))
  have hO : IsOpen O :=
    (hc.isOpenMap _ (isOpen_univ.prod P.isClopen_aPart.compl.isOpen)).prod
      (hc.isOpenMap _ (isOpen_univ.prod P.isClopen_aPart.isOpen))
  have hK : IsCompact ((P.incl '' P.bPart) ×ˢ (P.incl '' P.aPart)) :=
    (P.isClopen_aPart.compl.isClosed.isCompact.image P.smooth_incl.continuous).prod
      (P.isClopen_aPart.isClosed.isCompact.image P.smooth_incl.continuous)
  have hKO : (P.incl '' P.bPart) ×ˢ (P.incl '' P.aPart) ⊆ O := by
    rintro ⟨x, y⟩ ⟨⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩⟩
    exact ⟨(hcol _ z).2 hz, (hcol _ w).2 hw⟩
  obtain ⟨f, hf, -, hfO, hf1, -⟩ := exists_contMDiff_eq_one_nhdsSet II hK hO hKO
  have hρρ : ∀ z ∈ O, ContMDiffAt II ((𝓡 n).prod (𝓡 n)) ∞ (Prod.map ρ ρ) z := fun z hz =>
    (hρc _ (image_subset_range _ _ hz.1)).prodMap' (hρc _ (image_subset_range _ _ hz.2))
  set lam : P.PairForm q := fun z => f z • pullback II ((𝓡 n).prod (𝓡 n)) (Prod.map ρ ρ) μ z
  have hs : IsSmoothForm II lam :=
    IsSmoothFormOn.isSmoothForm (IsSmoothFormOn.fun_smul (U := O) (fun z hz =>
      contDiffWithinAt_formInChart_pullback (eventually_of_mem (hO.mem_nhds hz.2) hρρ)
        (hμ.contDiffWithinAt _)) hf hfO)
  have hoff : ∀ z : P.M × P.M, (z.1 ∈ P.incl '' P.aPart ∨ z.2 ∈ P.incl '' P.bPart) →
      Manifold.extDeriv II lam z = 0 := fun z hz => by
    have hzO : z ∉ O := fun h => by
      rcases hz with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
      · exact (hcol P.bPart a).1 (he ▸ h.1) ha
      · exact hb ((hcol _ b).1 (he ▸ h.2))
    have hfz := notMem_tsupport_iff_eventuallyEq.1 fun h => hzO (hfO h)
    refine (extDeriv_congr_of_eventuallyEq (η' := 0) (hfz.mono fun y hy => ?_)).trans
      (extDeriv_zero_apply z)
    show f y • _ = _
    rw [hy]
    exact zero_smul ℝ _
  refine ⟨lam, hs, fun z _ => ⟨hs.extDeriv.contDiffWithinAt z, fun hq v _ => ?_, fun hq v _ => ?_⟩,
    funext fun z => ?_⟩
  · exact DFunLike.congr_fun (hoff z (Or.inl hq)) v
  · exact DFunLike.congr_fun (hoff z (Or.inr hq)) v
  by_cases hz : z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart
  · have hii : ContMDiff ((𝓡 n).prod (𝓡 n)) II ∞ (Prod.map P.incl P.incl) :=
      P.smooth_incl.prodMap P.smooth_incl
    rw [boundaryPart_of_mem _ hz.1 hz.2, ← extDeriv_pullback hs hii]
    have h1 : ∀ᶠ y in 𝓝 z, f (Prod.map P.incl P.incl y) = 1 :=
      hii.continuous.continuousAt.eventually (eventually_nhdsSet_iff_forall.1 hf1 _
        ⟨mem_image_of_mem _ hz.1, mem_image_of_mem _ hz.2⟩)
    refine extDeriv_congr_of_eventuallyEq ?_
    filter_upwards [h1, isClopen_boundaryPairs.isOpen.mem_nhds hz] with y hy hyP
    have hyO : Prod.map P.incl P.incl y ∈ O :=
      hKO ⟨mem_image_of_mem _ hyP.1, mem_image_of_mem _ hyP.2⟩
    have e : pullback ((𝓡 n).prod (𝓡 n)) II (Prod.map P.incl P.incl) lam y =
        pullback ((𝓡 n).prod (𝓡 n)) II (Prod.map P.incl P.incl)
          (pullback II ((𝓡 n).prod (𝓡 n)) (Prod.map ρ ρ) μ) y := by
      ext v
      rw [pullback_apply, pullback_apply]
      show (f _ • _ : _ [⋀^Fin q]→L[ℝ] ℝ) _ = _
      rw [hy, one_smul]
    rw [e, ← BoundaryKernel.pullback_comp_apply ((hρρ _ hyO).mdifferentiableAt (by simp))
      (hii.mdifferentiableAt (by simp)),
      show Prod.map ρ ρ ∘ Prod.map P.incl P.incl = id from
        funext fun y => Prod.ext (hρj y.1) (hρj y.2), pullback_id]
  · rw [boundaryPart_of_not_mem _ hz]
    exact ((extDeriv_congr_of_eqOn isClopen_boundaryPairs.isClosed.isOpen_compl (η' := 0)
      (fun y hy => h0 y hy) hz).trans (extDeriv_zero_apply z)).symm

end BVBFV
