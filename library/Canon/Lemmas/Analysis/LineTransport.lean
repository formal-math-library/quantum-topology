/-
Transport along straight lines of a parameter space by a smooth connection on an open set.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.Compact

/-!
# Transport by a smooth connection

Let `O` be an open set of a finite-dimensional real normed space `E` and let `L` attach to every
point of `O` a linear map from a parameter space `S` to `E`, smoothly.  A *transport curve* of
`v : S` is a curve in `O`, on the time interval `[0, 1]`, that solves `γ' = L γ v`.

Such a curve is determined by its starting point, and running it backwards gives the transport
curve of `-v` from its end.  The set of pairs `(x, v)` that have a transport curve is open and
the end of the curve depends smoothly on the pair.

## Main definitions

* `LineTransport.IsCurve O L v γ`: `γ` is a transport curve of `v`.
* `LineTransport.endPoint O L x v`: the end of the transport curve of `v` from `x`.

## Main results

* `LineTransport.endPoint_endPoint_neg`: transport of `-v` undoes transport of `v`.
* `LineTransport.contDiffAt_endPoint`: the end point is smooth in `(x, v)`.
-/

open Set Metric Filter Topology
open scoped NNReal ContDiff Manifold

noncomputable section

namespace LineTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  {O : Set E} {L : E → S →L[ℝ] E} {v : S} {γ γ' : ℝ → E}

/-- The curve `γ` stays in `O` on `[0, 1]` and solves `γ' = L γ v` there. -/
def IsCurve (O : Set E) (L : E → S →L[ℝ] E) (v : S) (γ : ℝ → E) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ O ∧ HasDerivAt γ (L (γ t) v) t

open Classical in
/-- The end of the transport curve of `v` from `x`; the point `x` if there is none. -/
def endPoint (O : Set E) (L : E → S →L[ℝ] E) (x : E) (v : S) : E :=
  if h : ∃ γ, γ 0 = x ∧ IsCurve O L v γ then h.choose 1 else x

/-- A transport curve is continuous on `[0, 1]`. -/
theorem IsCurve.continuousOn (hγ : IsCurve O L v γ) : ContinuousOn γ (Icc (0 : ℝ) 1) :=
  fun t ht ↦ (hγ t ht).2.continuousAt.continuousWithinAt

/-- A transport curve run backwards is a transport curve of the opposite vector. -/
theorem IsCurve.reverse (hγ : IsCurve O L v γ) : IsCurve O L (-v) fun t ↦ γ (1 - t) := by
  intro t ht
  obtain ⟨hO, hd⟩ := hγ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨hO, ?_⟩
  simpa [Function.comp_def] using hd.scomp t ((hasDerivAt_id t).const_sub 1)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ S]

/-- A smooth connection on an open set, cut off outside a compact set of pairs, is the first
component of a compactly supported smooth field on pairs of a point and a parameter. -/
theorem exists_field (hO : IsOpen O) (hL : ContDiffOn ℝ ∞ L O) {K : Set E} (hK : IsCompact K)
    (hKO : K ⊆ O) (v : S) :
    ∃ X : E × S → E × S, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧ (∀ p, (X p).2 = 0) ∧
      ∃ N : Set (E × S), IsOpen N ∧ K ×ˢ {v} ⊆ N ∧ N ⊆ O ×ˢ univ ∧
        ∀ p ∈ N, X p = (L p.1 p.2, 0) := by
  obtain ⟨K₁, hK₁, hKK₁, hK₁O⟩ := exists_compact_between hK hO hKO
  obtain ⟨K₂, hK₂, hK₁K₂, hK₂O⟩ := exists_compact_between hK₁ hO hK₁O
  obtain ⟨χ, hχs, -, hχsupp, hχone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E × S) (n := ⊤)
      (s := interior K₂ ×ˢ ball v 2) (t := K₁ ×ˢ closedBall v 1) (isOpen_interior.prod isOpen_ball)
      (hK₁.isClosed.prod isClosed_closedBall)
      (prod_mono hK₁K₂ (closedBall_subset_ball one_lt_two))
  have hχ : ContDiff ℝ ∞ χ := hχs.contDiff
  have hts : tsupport χ ⊆ K₂ ×ˢ closedBall v 2 :=
    closure_minimal (hχsupp ▸ prod_mono interior_subset ball_subset_closedBall)
      (hK₂.isClosed.prod isClosed_closedBall)
  refine ⟨fun p ↦ χ p • (L p.1 p.2, 0), ?_, ?_, fun p ↦ smul_zero _, interior K₁ ×ˢ ball v 1,
    isOpen_interior.prod isOpen_ball, prod_mono hKK₁ (singleton_subset_iff.2
      (mem_ball_self one_pos)), prod_mono (interior_subset.trans hK₁O) (subset_univ _),
    fun p hp ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun p ↦ ?_
    by_cases hp : p.1 ∈ O
    · have hLp : ContDiffAt ℝ ∞ L p.1 := hL.contDiffAt (hO.mem_nhds hp)
      exact hχ.contDiffAt.smul
        (((hLp.comp p contDiffAt_fst).clm_apply contDiffAt_snd).prodMk contDiffAt_const)
    · have hp' : p ∉ tsupport χ := fun h ↦ hp (hK₂O (hts h).1)
      refine (contDiffAt_const (c := (0 : E × S))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp'] with q hq
      simp [image_eq_zero_of_notMem_tsupport hq]
  · refine HasCompactSupport.of_support_subset_isCompact
      (hK₂.prod (isCompact_closedBall v 2)) fun p hp ↦ hts (subset_tsupport χ ?_)
    intro h
    simp [h] at hp
  · have h : p ∈ K₁ ×ˢ closedBall v 1 := prod_mono interior_subset ball_subset_closedBall hp
    simp [(hχone p).1 h]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S] in
/-- A transport curve is the first component of a solution of the cut-off field. -/
theorem IsCurve.eq_flow {X : E × S → E × S} {Θ : ℝ → E × S → E × S} {N : Set (E × S)}
    {K' : ℝ≥0} (hK : LipschitzWith K' X) (h0 : ∀ p, Θ 0 p = p)
    (hΘ : ∀ t p, HasDerivAt (fun s ↦ Θ s p) (X (Θ t p)) t)
    (hX : ∀ p ∈ N, X p = (L p.1 p.2, 0)) (hγ : IsCurve O L v γ)
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, (γ t, v) ∈ N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Θ t (γ 0, v) = (γ t, v) := by
  have hc : Continuous fun s ↦ Θ s (γ 0, v) :=
    continuous_iff_continuousAt.2 fun s ↦ (hΘ s _).continuousAt
  refine ODE_solution_unique (v := fun _ ↦ X) (fun _ ↦ hK) hc.continuousOn
    (fun s _ ↦ (hΘ s _).hasDerivWithinAt) (hγ.continuousOn.prodMk continuousOn_const)
    (fun s hs ↦ ?_) (h0 _) ht
  rw [hX _ (hN s (Ico_subset_Icc_self hs))]
  exact ((hγ s (Ico_subset_Icc_self hs)).2.prodMk (hasDerivAt_const s v)).hasDerivWithinAt

/-- A transport curve is determined by its starting point. -/
theorem IsCurve.eqOn (hO : IsOpen O) (hL : ContDiffOn ℝ ∞ L O) (hγ : IsCurve O L v γ)
    (hγ' : IsCurve O L v γ') (h : γ 0 = γ' 0) : EqOn γ γ' (Icc (0 : ℝ) 1) := by
  have hK : IsCompact (γ '' Icc 0 1 ∪ γ' '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hγ'.continuousOn)
  obtain ⟨X, hXs, hXc, -, N, -, hKN, -, hX⟩ := exists_field hO hL hK
    (union_subset (image_subset_iff.2 fun t ht ↦ (hγ t ht).1)
      (image_subset_iff.2 fun t ht ↦ (hγ' t ht).1)) v
  obtain ⟨K', C, hK', -⟩ := SmoothFlow.exists_lipschitzWith_bound (hXs.of_le (by simp)) hXc
  obtain ⟨Θ, -, h0, hΘ, -⟩ := SmoothFlow.exists_contDiff_flow hXs hXc
  intro t ht
  have e := hγ.eq_flow hK' h0 hΘ hX (fun s hs ↦ hKN ⟨.inl ⟨s, hs, rfl⟩, rfl⟩) ht
  have e' := hγ'.eq_flow hK' h0 hΘ hX (fun s hs ↦ hKN ⟨.inr ⟨s, hs, rfl⟩, rfl⟩) ht
  rw [h, e'] at e
  exact (congrArg Prod.fst e).symm

/-- The end point is the end of every transport curve from the starting point. -/
theorem endPoint_eq (hO : IsOpen O) (hL : ContDiffOn ℝ ∞ L O) (hγ : IsCurve O L v γ) {x : E}
    (hx : γ 0 = x) : endPoint O L x v = γ 1 := by
  have h : ∃ γ, γ 0 = x ∧ IsCurve O L v γ := ⟨γ, hx, hγ⟩
  rw [endPoint, dif_pos h]
  exact h.choose_spec.2.eqOn hO hL hγ (h.choose_spec.1.trans hx.symm) (right_mem_Icc.2 zero_le_one)

/-- Transport of `-v` undoes transport of `v`. -/
theorem endPoint_endPoint_neg (hO : IsOpen O) (hL : ContDiffOn ℝ ∞ L O) (hγ : IsCurve O L v γ) :
    endPoint O L (endPoint O L (γ 0) v) (-v) = γ 0 := by
  rw [endPoint_eq hO hL hγ rfl, endPoint_eq hO hL hγ.reverse (by simp)]
  simp

/-- **Smooth dependence.**  Where there is a transport curve, its end depends smoothly on the
starting point and the parameter. -/
theorem contDiffAt_endPoint (hO : IsOpen O) (hL : ContDiffOn ℝ ∞ L O) (hγ : IsCurve O L v γ) :
    ContDiffAt ℝ ∞ (fun p : E × S ↦ endPoint O L p.1 p.2) (γ 0, v) := by
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  obtain ⟨X, hXs, hXc, hX0, N, hN, hKN, hNO, hX⟩ :=
    exists_field hO hL hK (image_subset_iff.2 fun t ht ↦ (hγ t ht).1) v
  obtain ⟨K', C, hK', -⟩ := SmoothFlow.exists_lipschitzWith_bound (hXs.of_le (by simp)) hXc
  obtain ⟨Θ, hΘs, h0, hΘ, -⟩ := SmoothFlow.exists_contDiff_flow hXs hXc
  have hcurve : ∀ t ∈ Icc (0 : ℝ) 1, Θ t (γ 0, v) ∈ N := fun t ht ↦ by
    rw [hγ.eq_flow hK' h0 hΘ hX (fun s hs ↦ hKN ⟨⟨s, hs, rfl⟩, rfl⟩) ht]
    exact hKN ⟨⟨t, ht, rfl⟩, rfl⟩
  have hev : ∀ᶠ p in 𝓝 ((γ 0, v) : E × S), ∀ t ∈ Icc (0 : ℝ) 1, Θ t p ∈ N := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ ?_
    have h : Continuous fun q : (E × S) × ℝ ↦ Θ q.2 q.1 :=
      hΘs.continuous.comp (continuous_snd.prodMk continuous_fst)
    exact h.continuousAt.preimage_mem_nhds (hN.mem_nhds (hcurve t ht))
  refine ((hΘs.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)).fst).contDiffAt
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hev] with p hp
  have hd : ∀ t, HasDerivAt (fun s ↦ (Θ s p).2) 0 t := fun t ↦ by
    simpa [hX0, Function.comp_def] using
      (ContinuousLinearMap.snd ℝ E S).hasFDerivAt.comp_hasDerivAt t (hΘ t p)
  have hsnd : ∀ t, (Θ t p).2 = p.2 := fun t ↦ by
    simpa [h0] using is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) t 0
  have hc : IsCurve O L p.2 fun t ↦ (Θ t p).1 := fun t ht ↦ by
    refine ⟨(hNO (hp t ht)).1, ?_⟩
    have h := (ContinuousLinearMap.fst ℝ E S).hasFDerivAt.comp_hasDerivAt t (hΘ t p)
    rw [hX _ (hp t ht), hsnd t] at h
    exact h
  exact endPoint_eq hO hL hc (by simp [h0])

end LineTransport
