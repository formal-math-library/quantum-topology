/-
Every polarised manifold has a gauge fixing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossPeriods
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.ParametrixPeriods
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Representatives
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm

/-!
# Existence of propagators

For representatives of the residual fields which vanish near their parts of the boundary, the
derivative of a parametrix and the kernel of dual bases differ by a closed form with the boundary
conditions and without periods, hence by the derivative of a smooth form with these conditions;
the parametrix minus this form is a propagator.

## Main results

* `BVBFV.nonempty_gaugeFixing`: every polarised manifold has a gauge fixing.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology Manifold.BoundaryKernel

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

/-- The kernel vanishes where all first or all second factors do. -/
theorem crossForm_eq_zero {r : Fin (n + 2) → ℕ}
    (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) {q : P.M × P.M}
    (h : (∀ p i, (α p i).1.1 q.1 = 0) ∨ ∀ p i, (β p i).1.1 q.2 = 0) :
    crossForm α β q = 0 := by
  simp only [crossForm, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.sum_eq_zero, smul_zero]
  intro i _
  ext v
  rw [castForm_apply]
  have e : externalWedge (α p i).1.1 (β p i).1.1 q = 0 := h.elim
    (fun h => wedgeForms_eq_zero_left (pullback_eq_zero_apply (h p i)))
    fun h => wedgeForms_eq_zero_right (pullback_eq_zero_apply (h p i))
  rw [e]
  rfl

/-- A difference vanishes on vectors on which the second form does where the first is zero. -/
theorem sub_apply_eq_zero {η γ : P.PairForm n} {q : P.M × P.M}
    {v : Fin n → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) q} (h : η q = 0) (h' : γ q v = 0) :
        (η - γ) q v = 0 := by
  rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, h, h']
  exact sub_zero 0

/-- Every polarised manifold has a gauge fixing. -/
theorem nonempty_gaugeFixing : Nonempty (GaugeFixing P) := by
  choose repA hA hA0 using fun p => PolarisedManifold.exists_representatives P P.isClopen_aPart p
  choose repB hB hB0 using
    fun p => PolarisedManifold.exists_representatives P P.isClopen_aPart.compl p
  obtain ⟨r, eA, eB, hdual⟩ := P.exists_dualBases hA hB
  obtain ⟨η, D, hη, h0, hlim, hD, hDd, hdη, hD0⟩ := exists_parametrix P
  let a : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p := fun p i => repA _ (eA p i)
  let b : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p) := fun p i => repB _ (eB p i)
  obtain ⟨hC, hCd⟩ := crossForm_smooth_closed a b
  have hmem := fun {k : ℕ} {A : P.PairForm k} (hA : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) A)
      =>
    IsSmoothForm.mem_smoothFormsOn_unrestricted hA (univ : Set (P.M × P.M))
  have hcond : ∀ q, (D - crossForm a b) q ∈
      productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart) (n + 1) q := fun q => by
    refine ⟨fun hq v _ => DFunLike.congr_fun (sub_eq_zero_of_eq ?_) v,
      fun hq v _ => DFunLike.congr_fun (sub_eq_zero_of_eq ?_) v⟩
    · exact (hD0 q (Or.inl hq)).self_of_nhds.trans
        (crossForm_eq_zero P a b (Or.inl fun p i => (hA0 _ _ _ hq).self_of_nhds)).symm
    · exact (hD0 q (Or.inr hq)).self_of_nhds.trans
        (crossForm_eq_zero P a b (Or.inr fun p i => (hB0 _ _ _ hq).self_of_nhds)).symm
  obtain ⟨γ, hγ, hγd, hγa, hγb⟩ := P.exists_extDeriv_eq_of_pairing_eq_zero
    ((smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) (n + 1)).sub_mem hD hC)
    (funext fun z => by
      rw [extDeriv_sub_apply (P := unrestricted) (hmem hD) (hmem hC) (mem_univ z), hDd, hCd,
        Pi.zero_apply, sub_zero])
    hcond fun i j hij θ hθ hθd hθ0 φ hφ hφd hφ0 => by
      refine (pairing_sub_left (P₁ := unrestricted) (P₂ := unrestricted) _
        (show n + 1 + (i + j) =
            finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) by
          rw [finrank_prod, finrank_euclideanSpace_fin]; omega)
        isOpen_univ (hmem hD) (hmem hC)
        ⟨hmem (isSmoothForm_externalWedge hθ hφ), univ, isCompact_univ, subset_rfl,
          fun z hz => absurd (mem_univ z) hz⟩).trans (sub_eq_zero_of_eq ?_)
      exact (pairing_parametrix_externalWedge hη h0 hlim hD hDd hdη (by omega) hθ hθd hθ0 hφ hφd
        hφ0).trans (P.pairing_crossForm_externalWedge hA hB hdual hij hθ hθd hθ0 hφ hφd hφ0).symm
  refine ⟨⟨repA, hA, repB, hB, η - γ, hη.sub (isSmoothOnTwoPoints_of_isSmoothForm hγ),
    fun z hz y hne u w => ?_, fun z hz x hne u w => ?_,
    ⟨r, eA, eB, hdual, fun x hx w => ?_⟩,
    fun y hy => tendsto_integral_spherePair_sub hη hγ hy (hlim y hy)⟩⟩
  · exact sub_apply_eq_zero P (h0 (P.incl z, y) hne (Or.inl (mem_image_of_mem _ hz)))
      (hγa z hz y u w)
  · exact sub_apply_eq_zero P (h0 (x, P.incl z) hne (Or.inr (mem_image_of_mem _ hz)))
      (hγb z hz x u w)
  · have hoff : η ∈ smoothFormsOn (I := ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) unrestricted
      {q : P.M × P.M | q.1 ≠ q.2} n :=
      fun q hq => ⟨hη.contDiffWithinAt q hq, trivial⟩
    rw [extDeriv_sub_apply (P := unrestricted) hoff
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hγ _) hx, hdη x hx, hγd,
      show D x - (D - crossForm a b) x = crossForm a b x from sub_sub_cancel _ _]
    exact crossForm_apply a b x w

end BVBFV
