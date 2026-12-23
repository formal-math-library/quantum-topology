import Canon.CobordismGeneral.FramedFunctions.Proofs.Lifting
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Coordinates
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCompact
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.UrysohnsLemma

/-!
# Small changes of the frame

An open condition on critical data which holds over a closed set of parameters holds there for all
frames near the given ones, with one tolerance.  Where a smooth map takes the frame near the
critical points nearly to the coordinate vectors, a deformation by such small changes, of the frame
alone, makes it straight there.

## Main definitions

* `CobordismGeneral.FramedFunctions.mixFrame`: a frame with coefficients in another.
* `CobordismGeneral.FramedFunctions.HasFrameTolerance`: a condition holding for nearby frames.

## Main results

* `CobordismGeneral.FramedFunctions.exists_frameTolerance`: one tolerance over a closed set.
* `CobordismGeneral.FramedFunctions.exists_deformation_straight`: the deformation.
-/

open CategoryTheory Simplicial Set Filter Metric Canon Canon.Bordism
open CobordismLow
open CobordismLow.DimensionOne (pullFamily pullPoint fibre_total_pullFamily)
open CobordismLow.DimensionTwo (criticalPoints isCompact_criticalPoints)
open CobordismLow.Generic (atParam IsChartBound)
open CobordismLow.Opens (value)
open scoped ContDiff Topology unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.FramedFunctions

variable {n : ℕ}

/-- The endomorphisms of coordinate space. -/
abbrev CoordEnd (n : ℕ) : Type := (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ

section Mix

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The frame whose vectors have given coefficients in a frame. -/
def mixFrame (v : Fin (n + 1) → V) (M : CoordEnd n) : Fin (n + 1) → V :=
  fun i ↦ ∑ j, M (Pi.single i 1) j • v j

/-- The changed frame is the linear map of the frame at the changed coordinate vectors. -/
theorem mixFrame_eq_frameMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : Fin (n + 1) → V) (M : CoordEnd n) (i : Fin (n + 1)) :
    mixFrame v M i = frameMap v (M (Pi.single i 1)) := by
  simp [mixFrame, frameMap]

/-- The identity keeps the frame. -/
theorem mixFrame_one (v : Fin (n + 1) → V) : mixFrame v 1 = v := by
  funext i
  simp [mixFrame, Pi.single_apply]

/-- The coefficients of a combination of changed vectors. -/
theorem sum_smul_mixFrame (v : Fin (n + 1) → V) (M : CoordEnd n) (w : Fin (n + 1) → ℝ) :
    ∑ i, w i • mixFrame v M i = ∑ j, M w j • v j := by
  simp only [mixFrame, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  conv_rhs => rw [show w = ∑ i, w i • (Pi.single i 1 : Fin (n + 1) → ℝ) from funext fun l ↦ by
    simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, Finset.sum_apply]

/-- Changing twice. -/
theorem mixFrame_mixFrame (v : Fin (n + 1) → V) (M M' : CoordEnd n) :
    mixFrame (mixFrame v M) M' = mixFrame v (M * M') :=
  funext fun _ ↦ sum_smul_mixFrame v M _

/-- An injective change keeps a frame independent. -/
theorem linearIndependent_mixFrame {v : Fin (n + 1) → V} (hv : LinearIndependent ℝ v)
    {M : CoordEnd n} (hM : Function.Injective M) : LinearIndependent ℝ (mixFrame v M) :=
  Fintype.linearIndependent_iff.2 fun w hw ↦ congrFun (hM ((funext
    (Fintype.linearIndependent_iff.1 hv _ ((sum_smul_mixFrame v M w).symm.trans hw))).trans
      (map_zero M).symm))

end Mix

/-- An endomorphism at distance at most one half from the identity is invertible, with inverse
near it as well. -/
theorem inverse_of_norm_sub_one_le {M : CoordEnd n} {δ : ℝ} (hδ : δ ≤ 1 / 2) (h : ‖M - 1‖ ≤ δ) :
    M * Ring.inverse M = 1 ∧ Ring.inverse M * M = 1 ∧ ‖Ring.inverse M - 1‖ ≤ 2 * δ := by
  have hu : IsUnit M := ⟨Units.ofNearby 1 M (by
    rw [inv_one, Units.val_one]
    have h₁ : ‖(1 : CoordEnd n)‖ = 1 := norm_one
    rw [h₁, inv_one]
    linarith), rfl⟩
  refine ⟨Ring.mul_inverse_cancel M hu, Ring.inverse_mul_cancel M hu, ?_⟩
  have e : Ring.inverse M - 1 = Ring.inverse M * (1 - M) := by
    rw [mul_sub, mul_one, Ring.inverse_mul_cancel M hu]
  have h₁ : ‖Ring.inverse M - 1‖ ≤ ‖Ring.inverse M‖ * δ := by
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_sub_rev M 1 ▸ h) (norm_nonneg _))
  have h₂ : ‖Ring.inverse M‖ ≤ 1 + ‖Ring.inverse M - 1‖ := by
    simpa using norm_add_le (1 : CoordEnd n) (Ring.inverse M - 1)
  nlinarith [norm_nonneg (Ring.inverse M), norm_nonneg (Ring.inverse M - 1), norm_nonneg (M - 1)]

variable {L : Type}

/-- An endomorphism at distance at most one half from the identity is injective. -/
theorem injective_of_norm_sub_one_le {M : CoordEnd n} {δ : ℝ} (hδ : δ ≤ 1 / 2) (h : ‖M - 1‖ ≤ δ) :
    Function.Injective M := fun u w huw ↦ by
  have e : (Ring.inverse M : CoordEnd n) (M u) = Ring.inverse M (M w) := by rw [huw]
  rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, (inverse_of_norm_sub_one_le hδ h).2.1,
    one_apply_eq_self, one_apply_eq_self] at e

/-- The data in coordinates composed with a linear map. -/
def _root_.CobordismGeneral.CriticalData.comap (J : CriticalData (n + 1) L) (M : CoordEnd n) :
    CriticalData (n + 1) L where
  hessian v w := J.hessian (M v) (M w)
  cubic v := J.cubic (M v)
  slope v := J.slope (M v)
  label := J.label

/-- A bilinear form in coordinates composed with a linear map, linearly in the form. -/
def bilinearComap (M : CoordEnd n) :
    ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ]
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) _ _)
      ((ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) ℝ).flip M)).comp
    ((ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) _).flip M)

/-- Pulling a form back is Mathlib's `bilinearComp` with both maps the change. -/
theorem bilinearComap_eq_bilinearComp (M : CoordEnd n)
    (H : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) :
    bilinearComap M H = H.bilinearComp M M := by
  ext u v
  rfl

/-- A jet in coordinates composed with a linear map. -/
def jetComap (z : CriticalJet (n + 1) L) (M : CoordEnd n) : CriticalJet (n + 1) L :=
  (bilinearComap M z.1, ((bilinearComap M).comp z.2.1).comp M, z.2.2.1.comp M, z.2.2.2)

/-- The data of a composed jet are the composed data. -/
theorem ofJet_jetComap (z : CriticalJet (n + 1) L) (M : CoordEnd n) :
    ofJet (jetComap z M) = (ofJet z).comap M := rfl

/-- The composed jet depends continuously on the jet and the map. -/
theorem continuous_jetComap [TopologicalSpace L] :
    Continuous fun z : CriticalJet (n + 1) L × CoordEnd n ↦ jetComap z.1 z.2 := by
  have h₁ : Continuous fun M : CoordEnd n ↦
      (ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) ℝ).flip M :=
    ContinuousLinearMap.continuous _
  have h₂ : Continuous fun M : CoordEnd n ↦
      (ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) ((Fin (n + 1) → ℝ) →L[ℝ] ℝ)
        ((Fin (n + 1) → ℝ) →L[ℝ] ℝ))
          ((ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) ℝ).flip M) :=
    (ContinuousLinearMap.continuous _).comp h₁
  have h₃ : Continuous fun M : CoordEnd n ↦ (ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ)
      (Fin (n + 1) → ℝ) ((Fin (n + 1) → ℝ) →L[ℝ] ℝ)).flip M :=
    ContinuousLinearMap.continuous _
  have hB : Continuous fun z : CriticalJet (n + 1) L × CoordEnd n ↦ bilinearComap z.2 :=
    (h₂.clm_comp h₃).comp continuous_snd
  have h₄ : Continuous fun z : CriticalJet (n + 1) L × CoordEnd n ↦ bilinearComap z.2 z.1.1 :=
    hB.clm_apply continuous_fst.fst
  have h₅ : Continuous fun z : CriticalJet (n + 1) L × CoordEnd n ↦
      ((bilinearComap z.2).comp z.1.2.1).comp z.2 :=
    (hB.clm_comp continuous_fst.snd.fst).clm_comp continuous_snd
  have h₆ : Continuous fun z : CriticalJet (n + 1) L × CoordEnd n ↦ z.1.2.2.1.comp z.2 :=
    continuous_fst.snd.snd.fst.clm_comp continuous_snd
  exact h₄.prodMk (h₅.prodMk (h₆.prodMk continuous_fst.snd.snd.snd))

/-- Composing with the identity changes nothing. -/
theorem jetComap_one (z : CriticalJet (n + 1) L) : jetComap z 1 = z := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · ext v w; rfl
  · ext u v w; rfl
  · ext v; rfl

/-- A condition read only on the kernel is so in other coordinates. -/
theorem isKernelDetermined_comap {Q : CriticalData (n + 1) L → Prop} (hQ : IsKernelDetermined Q)
    {M : CoordEnd n} (hM : Function.Surjective M) :
    IsKernelDetermined fun J ↦ Q (J.comap M) := by
  intro z z' hs h₁ h₂ hc h
  rw [← ofJet_jetComap] at h ⊢
  refine hQ (jetComap z M) (jetComap z' M) (fun v w ↦ hs (M v) (M w)) ?_ ?_
    (fun v hv ↦ hc (M v) ?_) h
  · simp [jetComap, h₁]
  · simp [jetComap, h₂]
  · ext u
    obtain ⟨w, rfl⟩ := hM u
    exact DFunLike.congr_fun hv w

section Charts

variable {S : Set (Ambient (n + 1))} {e : Ambient (n + 1)} {v : Fin (n + 1) → Ambient (n + 1)}
  {c : (Fin (n + 1) → ℝ) → Ambient (n + 1)}

/-- A frame chart composed with a linear map is one of the changed frame. -/
theorem _root_.CobordismGeneral.IsFrameChart.comp_linear (hc : IsFrameChart S e v c)
    (M : CoordEnd n) :
    IsFrameChart S e (mixFrame v M) fun ξ ↦ c (M ξ) := by
  have h0 : M 0 = 0 := map_zero M
  refine
    { apply_zero := by rw [h0]; exact hc.apply_zero
      eventually_mem := (h0 ▸ M.continuous.tendsto 0).eventually hc.eventually_mem
      contDiffAt_fst := fun j ↦ ContDiffAt.comp (g := fun ξ ↦ (c ξ).1 j) 0
        (h0.symm ▸ hc.contDiffAt_fst j) M.contDiff.contDiffAt
      contDiffAt_snd := ContDiffAt.comp (g := fun ξ ↦ (c ξ).2) 0 (h0.symm ▸ hc.contDiffAt_snd)
        M.contDiff.contDiffAt
      fderiv_fst := fun j w ↦ ?_
      fderiv_snd := fun w ↦ ?_ }
  · have h := HasFDerivAt.comp (g := fun ξ ↦ (c ξ).1 j) (0 : Fin (n + 1) → ℝ)
      (h0.symm ▸ ((hc.contDiffAt_fst j).differentiableAt (by simp)).hasFDerivAt) M.hasFDerivAt
    rw [show fderiv ℝ (fun ξ ↦ (c (M ξ)).1 j) 0 = _ from h.fderiv, h0,
      ContinuousLinearMap.comp_apply]
    refine (hc.fderiv_fst j (M w)).trans ?_
    have := congrArg (fun u : Ambient (n + 1) ↦ u.1 j) (sum_smul_mixFrame v M w)
    simpa [Prod.fst_sum, Finset.sum_apply] using this.symm
  · have h := HasFDerivAt.comp (g := fun ξ ↦ (c ξ).2) (0 : Fin (n + 1) → ℝ)
      (h0.symm ▸ (hc.contDiffAt_snd.differentiableAt (by simp)).hasFDerivAt) M.hasFDerivAt
    rw [show fderiv ℝ (fun ξ ↦ (c (M ξ)).2) 0 = _ from h.fderiv, h0,
      ContinuousLinearMap.comp_apply]
    refine (hc.fderiv_snd (M w)).trans ?_
    have := congrArg Prod.snd (sum_smul_mixFrame v M w)
    simpa [Prod.snd_sum] using this.symm

/-- Critical points and data of a chart composed with a linear map. -/
theorem criticalData_comp_linear (hc : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0) (M : CoordEnd n)
    (a : L) :
    fderiv ℝ (fun ξ ↦ (c (M ξ)).2 (Fin.last n)) 0 =
        (fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0).comp M ∧
      criticalData (fun ξ ↦ c (M ξ)) a = (criticalData c a).comap M := by
  have h0 : M 0 = 0 := map_zero M
  have hf := contDiffAt_lastTime hc
  have hd : ∀ᶠ ξ in 𝓝 (0 : Fin (n + 1) → ℝ),
      fderiv ℝ (fun ξ ↦ (c (M ξ)).2 (Fin.last n)) ξ =
        (fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) (M ξ)).comp M := by
    filter_upwards [(h0 ▸ M.continuous.tendsto 0).eventually (hf.eventually (by simp))] with ξ hξ
    exact (HasFDerivAt.comp (g := fun ξ ↦ (c ξ).2 (Fin.last n)) ξ
      (hξ.differentiableAt (by simp)).hasFDerivAt M.hasFDerivAt).fderiv
  refine ⟨by have h := hd.self_of_nhds; rwa [h0] at h, ?_⟩
  have hs : ∀ v, fderiv ℝ (fun ξ ↦ (c (M ξ)).2) 0 v = fderiv ℝ (fun ξ ↦ (c ξ).2) 0 (M v) := by
    intro v
    have h := HasFDerivAt.comp (g := fun ξ ↦ (c ξ).2) (0 : Fin (n + 1) → ℝ)
      (h0.symm ▸ (hc.differentiableAt (by simp)).hasFDerivAt) M.hasFDerivAt
    rw [show fderiv ℝ (fun ξ ↦ (c (M ξ)).2) 0 = _ from h.fderiv, h0,
      ContinuousLinearMap.comp_apply]
  have hh : ∀ v w, fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c (M η)).2 (Fin.last n)) ξ w) 0 v =
      fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ (M w)) 0 (M v) := by
    intro v w
    rw [EventuallyEq.fderiv_eq (hd.mono fun ξ hξ ↦ DFunLike.congr_fun hξ w :
      (fun ξ ↦ fderiv ℝ (fun η ↦ (c (M η)).2 (Fin.last n)) ξ w) =ᶠ[𝓝 0]
        fun ξ ↦ ((fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) (M ξ)).comp M) w)]
    have hg : DifferentiableAt ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ (M w)) 0 :=
      ((hf.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const _)
    have h := HasFDerivAt.comp (g := fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ (M w))
      (0 : Fin (n + 1) → ℝ) (h0.symm ▸ hg.hasFDerivAt) M.hasFDerivAt
    rw [show fderiv ℝ (fun ξ ↦ ((fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) (M ξ)).comp M) w) 0 = _
      from h.fderiv, h0, ContinuousLinearMap.comp_apply]
  simp only [criticalData, CriticalData.comap, map_smul, hs, hh]

end Charts

variable [TopologicalSpace L] {m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}

/-- A point with a frame chart, of some frame changed invertibly, at which the last time is
critical is a critical point. -/
theorem mem_criticalPoints_of_chart (p : x.family.total) {M : CoordEnd n}
    (hM : Function.Injective M) {c : (Fin (n + 1) → ℝ) → Ambient (n + 1)}
    (hc : IsFrameChart (fibre x.family.total p.1.2) p.1.1 (mixFrame (value x p).1 M) c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    p.1 ∈ criticalPoints x.family (Fin.last n) := by
  refine ⟨p.2, fun hs ↦ ?_⟩
  let τ : Ambient (n + 1) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
      (LinearMap.snd ℝ (ℕ → ℝ) _)
  have hadm := (x.str : TangentField (labelType (n + 1) L) x.family.total).isAdmissible p
  obtain ⟨hd, hfin⟩ := x.family.finrank_verticalTangent_total p.2
  have hmix : ∀ i, mixFrame (value x p).1 M i ∈ verticalTangent x.family.total p.1 := fun i ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hadm.2 j)
  have hspan := Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hmix))
    ((finrank_span_eq_card (linearIndependent_mixFrame hadm.1 hM)).trans
      ((Fintype.card_fin (n + 1)).trans hd.symm))
  have h0 : ∀ i, τ (mixFrame (value x p).1 M i) = 0 := fun i ↦ by
    have h := DFunLike.congr_fun hcrit (Pi.single i 1)
    rw [show fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = _ from
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
      (Fin.last n)).hasFDerivAt.comp 0
        (hc.contDiffAt_snd.differentiableAt (by simp)).hasFDerivAt).fderiv] at h
    simpa [hc.fderiv_snd, Pi.single_apply, τ] using h
  obtain ⟨e, he, hew⟩ := hs fun _ ↦ 1
  rw [← hspan] at he
  exact one_ne_zero ((hew (Fin.last n) le_rfl).symm.trans
    ((Submodule.span_le (p := LinearMap.ker τ)).2 (range_subset_iff.2 h0) he))

/-- A condition on data at the critical points holds with all frames within a tolerance of those of
a family. -/
def HasFrameTolerance (η : ℝ) (Q : CriticalData (n + 1) L → Prop)
    (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b) : Prop :=
  ∀ (p : y.family.total) (M : CoordEnd n), ‖M - 1‖ ≤ η → ∀ c,
    IsFrameChart (fibre y.family.total p.1.2) p.1.1 (mixFrame (value y p).1 M) c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 → Q (criticalData c (value y p).2)

variable {Q : CriticalData (n + 1) L → Prop}

/-- An open condition at a jet holds at the nearby jets of a continuous family composed with the
maps near the identity. -/
theorem eventually_ofJet_jetComap (hQ : IsOpenCondition Q) {Y : Type*} [TopologicalSpace Y]
    {j : Y → CriticalJet (n + 1) L} (hj : Continuous j) (hsym : ∀ y v w, (j y).1 v w = (j y).1 w v)
    {y : Y} (h : Q (ofJet (j y))) :
    ∀ᶠ z : Y × CoordEnd n in 𝓝 (y, 1), Q (ofJet (jetComap (j z.1) z.2)) := by
  have hg : Continuous fun z : Y × CoordEnd n ↦ (⟨jetComap (j z.1) z.2,
      fun v w ↦ hsym z.1 (z.2 v) (z.2 w)⟩ : SymmetricJet (n + 1) L) :=
    (continuous_jetComap.comp ((hj.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  have h1 : Q (ofJet (jetComap (j y) 1)) := by rw [jetComap_one]; exact h
  exact (hQ.isOpen.preimage hg).mem_nhds (x := (y, 1)) h1

/-- Near a point at which a condition holds it holds for the frames changed by little. -/
theorem eventually_isCriticalIn_mixFrame (hQ : IsOpenCondition Q) (p : x.family.total)
    (hp : IsCriticalIn Q x p) :
    ∀ᶠ z : x.family.total × CoordEnd n in 𝓝 (p, 1), ∀ c,
      IsFrameChart (fibre x.family.total z.1.1.2) z.1.1.1 (mixFrame (value x z.1).1 z.2) c →
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 → Q (criticalData c (value x z.1).2) := by
  obtain ⟨X, c, hX, hpX, hchart, hjet, hd, hind⟩ := exists_frameCharts x p
  have hnear : ∀ᶠ z : ↥X × CoordEnd n in 𝓝 (⟨p, hpX⟩, 1),
      fderiv ℝ (fun ξ ↦ (c z.1 ξ).2 (Fin.last n)) 0 = 0 →
        Q (ofJet (jetComap (chartJet (c z.1) (value x z.1.1).2) z.2)) := by
    by_cases h₀ : fderiv ℝ (fun ξ ↦ (c ⟨p, hpX⟩ ξ).2 (Fin.last n)) 0 = 0
    · have hPp : Q (ofJet (chartJet (c ⟨p, hpX⟩) (value x p).2)) := by
        rw [← criticalData_eq_ofJet (hchart ⟨p, hpX⟩).contDiffAt_snd]
        exact hp _ (hchart ⟨p, hpX⟩) h₀
      exact (eventually_ofJet_jetComap (j := fun q : ↥X ↦ chartJet (c q) (value x q.1).2)
        (y := ⟨p, hpX⟩) hQ hjet (fun q ↦ chartJet_symm (hchart q).contDiffAt_snd _) hPp).mono
          fun _ h _ ↦ h
    · have hc₀ := (hd.comp (continuous_fst (X := ↥X) (Y := CoordEnd n))).continuousAt
        (x := (⟨p, hpX⟩, 1))
      exact (hc₀.eventually_ne h₀).mono fun _ h h' ↦ absurd h' h
  have hinv : ∀ᶠ M in 𝓝 (1 : CoordEnd n), ‖M - 1‖ ≤ 1 / 2 :=
    Filter.mem_of_superset (Metric.closedBall_mem_nhds (1 : CoordEnd n) one_half_pos) fun M hM ↦ by
      simpa [dist_eq_norm] using hM
  have key : ∀ᶠ z : ↥X × CoordEnd n in 𝓝 (⟨p, hpX⟩, 1), ∀ c',
      IsFrameChart (fibre x.family.total z.1.1.1.2) z.1.1.1.1 (mixFrame (value x z.1.1).1 z.2) c' →
        fderiv ℝ (fun ξ ↦ (c' ξ).2 (Fin.last n)) 0 = 0 → Q (criticalData c' (value x z.1.1).2) := by
    filter_upwards [hnear, (continuous_snd.tendsto _).eventually hinv] with z hz hzM c' hc' hcrit
    obtain ⟨h₁, h₂, -⟩ := inverse_of_norm_sub_one_le le_rfl hzM
    have hc := hc'.comp_linear (Ring.inverse z.2)
    rw [mixFrame_mixFrame, h₁, mixFrame_one] at hc
    obtain ⟨hd', he⟩ := criticalData_comp_linear (a := (value x z.1.1).2) hc.contDiffAt_snd z.2
    have hcc : (fun ξ ↦ c' (Ring.inverse z.2 (z.2 ξ))) = c' := funext fun ξ ↦ congrArg c'
      (DFunLike.congr_fun h₂ ξ)
    rw [hcc] at he
    have hsurj : Function.Surjective z.2 := fun w ↦ ⟨_, DFunLike.congr_fun h₁ w⟩
    obtain ⟨h₀, himp⟩ := hind z.1 _ hc ((criticalData_comp_linear (a := (value x z.1.1).2)
      hc'.contDiffAt_snd _).1.trans (by rw [hcrit, ContinuousLinearMap.zero_comp]))
      (isKernelDetermined_comap hQ.isKernelDetermined hsurj)
    rw [he]
    refine himp ?_
    rw [criticalData_eq_ofJet (hchart z.1).contDiffAt_snd, ← ofJet_jetComap]
    exact hz h₀
  have hmap : 𝓝 (p, (1 : CoordEnd n)) =
      map (fun z : ↥X × CoordEnd n ↦ (z.1.1, z.2)) (𝓝 (⟨p, hpX⟩, 1)) := by
    have h := (hX.isOpenEmbedding_subtypeVal.prodMap
      (Topology.IsOpenEmbedding.id (X := CoordEnd n))).map_nhds_eq (⟨p, hpX⟩, 1)
    exact h.symm
  rw [hmap, eventually_map]
  exact key

/-- **One tolerance.** An open condition on critical data which holds over a closed set of
parameters holds there for all frames within some tolerance. -/
theorem exists_frameTolerance (hQ : IsOpenCondition Q) {S : Set (TopologicalSimplex b.len)}
    (hS : IsClosed S) (hx : ∀ s ∈ S, HasCriticalPointsIn Q (atParam x s)) :
    ∃ η > 0, ∀ s ∈ S, HasFrameTolerance η Q (atParam x s) := by
  let K : Set x.family.total :=
    Subtype.val ⁻¹' (criticalPoints x.family (Fin.last n) ∩ Prod.snd ⁻¹' S)
  have hK : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_preimage'
    ((isCompact_criticalPoints x.family Fin.le_last).inter_right (hS.preimage continuous_snd))
    fun q hq ↦ ⟨⟨q, hq.1.1⟩, rfl⟩
  have h := hK.eventually_forall_of_forall_eventually (x₀ := (1 : CoordEnd n))
    (P := fun M p ↦ ∀ c, IsFrameChart (fibre x.family.total p.1.2) p.1.1
        (mixFrame (value x p).1 M) c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 → Q (criticalData c (value x p).2))
    fun p hp ↦ (continuous_swap.tendsto (1, p)).eventually
      (eventually_isCriticalIn_mixFrame hQ p fun c hc hcrit ↦
        criticalData_of_atParam (hx _ hp.2) hc hcrit)
  obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  refine ⟨min η (1 / 2), lt_min hη one_half_pos, fun s hs p M hM c hc hcrit ↦ ?_⟩
  have hp : ((p.1.1, s) : Point (n + 1) b.len) ∈ x.family.total := by
    have := p.2
    change p.1.1 ∈ fibre (pullFamily _ x.family).total p.1.2 at this
    rwa [fibre_total_pullFamily] at this
  change IsFrameChart (fibre (pullFamily _ x.family).total p.1.2) p.1.1
    (mixFrame (value x ⟨(p.1.1, s), hp⟩).1 M) c at hc
  rw [fibre_total_pullFamily] at hc
  have hinj := injective_of_norm_sub_one_le le_rfl (hM.trans (min_le_right _ _))
  exact hball (mem_closedBall.2 (by rw [dist_eq_norm]; exact hM.trans (min_le_left _ _)))
    ⟨(p.1.1, s), hp⟩ ⟨mem_criticalPoints_of_chart ⟨_, hp⟩ hinj hc hcrit, hs⟩ c hc hcrit

variable {N : ℕ}

/-- The coefficients of the images of a frame in coordinates. -/
def readingEnd (D : Coords (n + 1) N →L[ℝ] Fin (n + 1) → ℝ)
    (v : Fin (n + 1) → Coords (n + 1) N) : CoordEnd n :=
  D.comp (frameMap v)

/-- Near the identity on the coordinate vectors is near it in norm. -/
theorem norm_readingEnd_sub_one_le {D : Coords (n + 1) N →L[ℝ] Fin (n + 1) → ℝ}
    {v : Fin (n + 1) → Coords (n + 1) N} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, dist (D (v i)) (Pi.single i 1) ≤ ε) : ‖readingEnd D v - 1‖ ≤ (n + 1) * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have e : (readingEnd D v - 1) w = ∑ i, w i • (D (v i) - Pi.single i 1) := by
    funext l
    simp [readingEnd, frameMap_apply, Finset.sum_apply, Pi.single_apply, mul_sub,
      Finset.sum_sub_distrib]
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (ε * ‖w‖)
    fun i _ ↦ ?_).trans (le_of_eq (by simp; ring)))
  rw [norm_smul, mul_comm, ← dist_eq_norm]
  exact mul_le_mul (h i) (norm_le_pi_norm w i) (norm_nonneg _) hε

/-- The reading of the frame on the differential of a map is continuous over its domain. -/
theorem continuousOn_readingEnd {U : Set (Coords (n + 1) N × TopologicalSimplex b.len)}
    (hU : IsOpen U) {ξ : Coords (n + 1) N × TopologicalSimplex b.len → Fin (n + 1) → ℝ}
    (hξ : IsSmoothAlongFibres ξ U)
    {pr : x.family.total → Coords (n + 1) N × TopologicalSimplex b.len} (hpr : Continuous pr) :
    ContinuousOn (fun p ↦ readingEnd (fibreDeriv ξ (pr p))
      (frameVector (labelReading L) x N p)) (pr ⁻¹' U) := by
  have h₁ : ContinuousOn (fun p ↦ fibreDeriv ξ (pr p)) (pr ⁻¹' U) :=
    (hξ.fibreDeriv hU).continuousOn.comp hpr.continuousOn fun _ hp ↦ hp
  have h₂ : Continuous fun p ↦ frameMap (frameVector (labelReading L) x N p) :=
    continuous_finsetSum _ fun i _ ↦ ((ContinuousLinearMap.smulRightL ℝ (Fin (n + 1) → ℝ)
      (Coords (n + 1) N)) (ContinuousLinearMap.proj i)).continuous.comp
        (continuous_frameVector i)
  exact h₁.clm_comp h₂.continuousOn

/-- The inverse of endomorphisms near one, cut off outside a closed set and turned on with the
time, is a continuous change near one. -/
theorem continuous_cutoffInverse {Y : Type*} [TopologicalSpace Y] {D : Y → CoordEnd n} {θ : Y → ℝ}
    (hθ : Continuous θ) (hθI : ∀ y, θ y ∈ Icc (0 : ℝ) 1) {K : Set Y} (hK : IsClosed K)
    (hθ0 : ∀ y ∉ K, θ y = 0) (hD : ∀ y ∈ K, ContinuousAt D y) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) (hD1 : ∀ y ∈ K, ‖D y - 1‖ ≤ δ) :
    Continuous (fun z : Y × I ↦ 1 + ((z.2 : ℝ) * θ z.1) • (Ring.inverse (D z.1) - 1)) ∧
      ∀ z : Y × I, ‖((z.2 : ℝ) * θ z.1) • (Ring.inverse (D z.1) - 1)‖ ≤ 2 * δ := by
  refine ⟨continuous_iff_continuousAt.2 fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases h : z.1 ∈ K
    · obtain ⟨h₁, h₂, -⟩ := inverse_of_norm_sub_one_le hδ (hD1 _ h)
      have hinv : ContinuousAt Ring.inverse (D z.1) :=
        NormedRing.inverse_continuousAt ⟨D z.1, _, h₁, h₂⟩
      exact continuousAt_const.add ((((continuous_subtype_val.comp continuous_snd).mul
        (hθ.comp continuous_fst)).continuousAt).smul
          (((hinv.comp (hD _ h)).comp continuousAt_fst).sub continuousAt_const))
    · refine (continuousAt_const (y := (1 : CoordEnd n))).congr ?_
      filter_upwards [(hK.isOpen_compl.preimage continuous_fst).mem_nhds h] with w hw
      simp [hθ0 _ hw]
  · rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases h : z.1 ∈ K
    · refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ ?_ (abs_nonneg _) ?_)).trans
        (inverse_of_norm_sub_one_le hδ (hD1 _ h)).2.2
      · rw [abs_of_nonneg z.2.2.1]; exact z.2.2.2
      · rw [abs_of_nonneg (hθI _).1]; exact (hθI _).2
    · rw [hθ0 _ h]
      simp [hδ0]

/-- The changes of the frame: on an open set of the family where the differential of a map takes
the frame nearly to the coordinate vectors, a continuous change undoing it. -/
theorem exists_frameCorrection (hN : IsChartBound x.family N)
    {U : Set (Coords (n + 1) N × TopologicalSimplex b.len)} (hU : IsOpen U)
    {ξ : Coords (n + 1) N × TopologicalSimplex b.len → Fin (n + 1) → ℝ}
    (hξ : IsSmoothAlongFibres ξ U)
    (hcrit : criticalSet x N ⊆ U)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : (n + 1) * ε ≤ 1 / 8)
    (hnear : ∀ q ∈ criticalSet x N, ∀ (h : inclPoint N q ∈ x.family.total) (i : Fin (n + 1)),
      dist (fibreDeriv ξ q (frameVector (labelReading L) x N ⟨_, h⟩ i)) (Pi.single i 1) ≤ ε) :
    ∃ (A : C(x.family.total × I, CoordEnd n))
      (U' : Set (Coords (n + 1) N × TopologicalSimplex b.len)),
      IsOpen U' ∧ U' ⊆ U ∧ (∀ p : x.family.total, p.1 ∈ criticalPoints x.family (Fin.last n) →
        (projLinear (n + 1) N p.1.1, p.1.2) ∈ U') ∧
      (∀ z, ‖A z - 1‖ ≤ 4 * (n + 1) * ε ∧ Function.Injective (A z)) ∧
      (∀ p, A (p, 0) = 1) ∧
      ∀ p : x.family.total, (projLinear (n + 1) N p.1.1, p.1.2) ∈ U' →
        readingEnd (fibreDeriv ξ (projLinear (n + 1) N p.1.1, p.1.2))
          (frameVector (labelReading L) x N p) * A (p, 1) = 1 := by
  let pr : x.family.total → Coords (n + 1) N × TopologicalSimplex b.len :=
    fun p ↦ (projLinear (n + 1) N p.1.1, p.1.2)
  have hpr : Continuous pr := ((projLinear (n + 1) N).continuous.comp
    continuous_subtype_val.fst).prodMk continuous_subtype_val.snd
  have hind : Topology.IsInducing pr := Topology.IsInducing.of_comp hpr
    (continuous_inclPoint (n := n + 1) (N := N)) (by
      rw [show inclPoint N ∘ pr = Subtype.val from funext fun p ↦
        inclPoint_projLinear (hN.zero p.1 p.2)]
      exact Topology.IsInducing.subtypeVal)
  have hincl : ∀ p : x.family.total, inclPoint N (pr p) = p.1 := fun p ↦
    inclPoint_projLinear (hN.zero p.1 p.2)
  have hmem : ∀ p : x.family.total, p.1 ∈ criticalPoints x.family (Fin.last n) →
      pr p ∈ criticalSet x N := fun p hp ↦ by rwa [criticalSet, mem_preimage, hincl]
  let D : x.family.total → CoordEnd n := fun p ↦
    readingEnd (fibreDeriv ξ (pr p)) (frameVector (labelReading L) x N p)
  have hD : ContinuousOn D (pr ⁻¹' U) := continuousOn_readingEnd hU hξ hpr
  -- the open set where the frame is read nearly right
  obtain ⟨V, hV, hVeq⟩ := hind.isOpen_iff.1 ((hD.sub continuousOn_const).norm.isOpen_inter_preimage
    (hU.preimage hpr) (isOpen_Iio (a := 2 * (n + 1) * ε)))
  have hVmem : ∀ p, pr p ∈ V → pr p ∈ U ∧ ‖D p - 1‖ < 2 * (n + 1) * ε := fun p hp ↦
    (Set.ext_iff.1 hVeq p).1 hp
  let C := pr '' (Subtype.val ⁻¹' criticalPoints x.family (Fin.last n))
  have hC : IsCompact C :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_criticalPoints x.family
      Fin.le_last) fun q hq ↦ ⟨⟨q, hq.1⟩, rfl⟩).image hpr
  have hCV : C ⊆ V ∩ U := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(Set.ext_iff.1 hVeq p).2 ⟨hcrit (hmem p hp), ?_⟩, hcrit (hmem p hp)⟩
    refine (norm_readingEnd_sub_one_le hε.le fun i ↦ ?_).trans_lt (by nlinarith)
    simpa only [Subtype.coe_eta, hincl] using hnear (pr p) (hmem p hp) ((hincl p).symm ▸ p.2) i
  obtain ⟨C₂, hC₂, hCC₂, hC₂V⟩ := exists_compact_between hC (hV.inter hU) hCV
  obtain ⟨C₁, hC₁, hCC₁, hC₁C₂⟩ := exists_compact_between hC isOpen_interior hCC₂
  obtain ⟨θ, hθ1, hθ0, -, hθI⟩ := exists_continuous_one_zero_of_isCompact hC₁
    (isOpen_interior (s := C₂)).isClosed_compl (disjoint_compl_right_iff_subset.2 hC₁C₂)
  let A : x.family.total × I → CoordEnd n := fun z ↦
    1 + ((z.2 : ℝ) * θ (pr z.1)) • (Ring.inverse (D z.1) - 1)
  obtain ⟨hA, hA'⟩ := continuous_cutoffInverse (D := D) (θ := θ ∘ pr) (θ.continuous.comp hpr)
    (fun p ↦ hθI (pr p)) (hC₂.isClosed.preimage hpr)
    (fun p hp ↦ hθ0 fun h' ↦ hp (interior_subset (s := C₂) h'))
    (fun p hp ↦ hD.continuousAt ((hU.preimage hpr).mem_nhds (hC₂V hp).2))
    (δ := 2 * (n + 1) * ε) (by positivity) (by linarith) fun p hp ↦ (hVmem _ (hC₂V hp).1).2.le
  have hbound : ∀ z, ‖A z - 1‖ ≤ 4 * (n + 1) * ε := fun z ↦ by
    simp only [A, add_sub_cancel_left]
    exact (hA' z).trans_eq (by ring)
  refine ⟨⟨A, hA⟩, interior C₁ ∩ U, isOpen_interior.inter hU, inter_subset_right,
    fun p hp ↦ ⟨hCC₁ ⟨p, hp, rfl⟩, hcrit (hmem p hp)⟩, fun z ↦ ⟨hbound z, ?_⟩,
    fun p ↦ by simp [A], fun p hp ↦ ?_⟩
  · exact injective_of_norm_sub_one_le (δ := 4 * (n + 1) * ε) (by linarith) (hbound z)
  · change D p * A (p, 1) = 1
    have hp₁ : pr p ∈ C₁ := interior_subset hp.1
    obtain ⟨h₁, -, -⟩ := inverse_of_norm_sub_one_le (δ := 2 * (n + 1) * ε) (by linarith)
      (hVmem _ (hC₂V (interior_subset (hC₁C₂ hp₁))).1).2.le
    simp [A, hθ1 hp₁, h₁]

/-- **The frame becomes straight.** Where a map smooth along fibres takes the frame at the critical
points nearly to the coordinate vectors, the family deforms, by changes of the frame of the size of
the error with the same underlying members, to one for which the map gives coordinates near the
critical points; conditions held with that tolerance are kept. -/
theorem exists_deformation_straight (hN : IsChartBound x.family N)
    {U : Set (Coords (n + 1) N × TopologicalSimplex b.len)} (hU : IsOpen U)
    {ξ : Coords (n + 1) N × TopologicalSimplex b.len → Fin (n + 1) → ℝ}
    (hξ : IsSmoothAlongFibres ξ U)
    (hcrit : criticalSet x N ⊆ U)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : (n + 1) * ε ≤ 1 / 8)
    (hnear : ∀ q ∈ criticalSet x N, ∀ (h : inclPoint N q ∈ x.family.total) (i : Fin (n + 1)),
      dist (fibreDeriv ξ q (frameVector (labelReading L) x N ⟨_, h⟩ i)) (Pi.single i 1) ≤ ε) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
      (G : Tower.Deformation x y) (hy : y.family = x.family)
      (U' : Set (Coords (n + 1) N × TopologicalSimplex b.len)),
      (∀ s r, (G.member s r).family = (atParam x s).family) ∧ U' ⊆ U ∧ IsCoordinates y U' ξ ∧
      (∀ p (hp : p ∈ y.family.total), ∃ M : CoordEnd n, ‖M - 1‖ ≤ 4 * (n + 1) * ε ∧
        value y ⟨p, hp⟩ = (mixFrame (value x ⟨p, hy ▸ hp⟩).1 M, (value x ⟨p, hy ▸ hp⟩).2)) ∧
      ∀ (Q : CriticalData (n + 1) L → Prop) (S : Set (TopologicalSimplex b.len)),
        (∀ s ∈ S, HasFrameTolerance (4 * (n + 1) * ε) Q (atParam x s)) →
          G.KeepsOver (HasCriticalPointsIn Q) S := by
  obtain ⟨A, U', hU', hU'U, hcrit', hA, hA0, hA1⟩ :=
    exists_frameCorrection hN hU hξ hcrit hε hε₁ hnear
  let w : C(x.family.total × I, (labelType (n + 1) L).Value) :=
    ⟨fun z ↦ ((mixFrame (value x z.1).1 (A z), (value x z.1).2) :
      (Fin (n + 1) → Ambient (n + 1)) × L), by
      have h : Continuous fun p ↦ ((value x p) : (Fin (n + 1) → Ambient (n + 1)) × L) :=
        (x.str : TangentField (labelType (n + 1) L) x.family.total).continuous_value
      refine Continuous.prodMk (continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦ ?_)
        (h.snd.comp continuous_fst)
      exact ((continuous_apply j).comp (A.continuous.clm_apply continuous_const)).smul
        (((continuous_apply j).comp h.fst).comp continuous_fst)⟩
  have hw : ∀ p r, (labelType (n + 1) L).IsAdmissible (verticalTangent x.family.total p.1)
      (w (p, r)) := fun p r ↦ by
    obtain ⟨h₁, h₂⟩ := (x.str : TangentField (labelType (n + 1) L) x.family.total).isAdmissible p
    refine ⟨linearIndependent_mixFrame h₁ (hA _).2, fun i ↦ ?_⟩
    change mixFrame (value x p).1 (A (p, r)) i ∈ verticalTangent x.family.total p.1
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (h₂ j)
  obtain ⟨y, G, hy, hval, hfam⟩ := Tower.exists_valueDeformation w hw fun p ↦ by
    change (mixFrame (value x p).1 (A (p, 0)), (value x p).2) = value x p
    rw [hA0, mixFrame_one]
    rfl
  have hN' : IsChartBound y.family N := hy ▸ hN
  refine ⟨y, G, hy, U', fun s r ↦ (hfam _ _).1, hU'U,
    ⟨hN', ⟨hU', hξ.mono hU'U, fun q hq h i ↦ ?_⟩, fun q hq ↦ ?_⟩,
    fun p hp ↦ ⟨A (⟨p, hy ▸ hp⟩, 1), (hA _).1, hval p hp⟩, fun Q S hQS s hs r ↦ ?_⟩
  · have hq' : inclPoint N q ∈ x.family.total := hy ▸ h
    have hc : ((projLinear (n + 1) N (inclPoint N q).1, (inclPoint N q).2) :
        Coords (n + 1) N × TopologicalSimplex b.len) = q := by
      simp [inclPoint_eq, projLinear_inclLinear]
    have h₁ := hA1 ⟨_, hq'⟩ (by rw [hc]; exact hq)
    rw [hc] at h₁
    rw [frameVector, show value y ⟨inclPoint N q, h⟩ = w (⟨_, hq'⟩, 1) from hval _ h]
    change fibreDeriv ξ q (projLinear (n + 1) N (mixFrame (value x ⟨_, hq'⟩).1 (A _) i)) = _
    simp only [mixFrame, map_sum, map_smul]
    have h₂ := DFunLike.congr_fun h₁ (Pi.single i 1)
    simp only [readingEnd, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      frameMap_apply, map_sum, map_smul, one_apply_eq_self] at h₂
    exact h₂
  · have hq' : inclPoint N q ∈ criticalPoints x.family (Fin.last n) := by rw [← hy]; exact hq
    simpa [inclPoint_eq, projLinear_inclLinear] using hcrit' ⟨_, hq'.1⟩ hq'
  · obtain ⟨hf, hv⟩ := hfam (ContinuousMap.const (TopologicalSimplex 0) s) (ContinuousMap.const _ r)
    intro p c hc hcr
    have hp : p.1 ∈ (atParam x s).family.total :=
      Set.ext_iff.1 (congrArg (fun f ↦ f.total) hf) p.1 |>.1 p.2
    have e : value (G.member s r) p = (mixFrame (value (atParam x s) ⟨p.1, hp⟩).1
        (A (pullPoint (ContinuousMap.const _ s) x.family ⟨p.1, hp⟩, r)),
        (value (atParam x s) ⟨p.1, hp⟩).2) := hv p.1 p.2
    rw [e] at hc ⊢
    exact hQS s hs ⟨p.1, hp⟩ _ (hA _).1 c
      (by change IsFrameChart (fibre (atParam x s).family.total p.1.2) p.1.1 _ c
          rw [show fibre (G.member s r).family.total p.1.2 = fibre (atParam x s).family.total p.1.2
            from congrArg (fun f ↦ fibre f.total p.1.2) hf] at hc
          exact hc) hcr

end CobordismGeneral.FramedFunctions
