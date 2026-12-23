/-
Essential simple closed curves under homotopically aperiodic homeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.Curves
import Canon.Lemmas.Covering.LoopLines
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.HomotopicallyAperiodic.Basic
import Canon.Lemmas.Surface.KernelCovering
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.CurveHomotopic

/-!
# Essential simple closed curves are not peripheral up to free homotopy

A simple closed curve freely homotopic into a punctured disc has equivariant lines outside every
compact set, so it bounds a disc or a punctured disc.  Hence no power of a homotopically
aperiodic homeomorphism carries an essential simple closed curve onto itself, nor onto a freely
homotopic one.

## Main results

* `Surface.IsPuncturedSurface.not_homotopic_into_puncturedDisc`
* `Surface.IsPuncturedSurface.not_curveHomotopic_pow_image`
-/

open Set Function Topology Metric

namespace Surface

/-- A closed curve in a punctured disc is pushed off any compact set within the disc. -/
theorem exists_homotopic_forall_notMem {S : Type*} [TopologicalSpace S] [T2Space S]
    {f : ↥(closedBall (0 : ℂ) 1 \ {0}) → S} (hf : IsClosedEmbedding f) {c : C(Circle, S)}
    (hc : ∀ z, c z ∈ range f) {K : Set S} (hK : IsCompact K) :
    ∃ c' : C(Circle, S), c.Homotopic c' ∧ ∀ z, c' z ∉ K := by
  choose u hu using hc
  have huc : Continuous u :=
    hf.isEmbedding.continuous_iff.2 (by rw [show f ∘ u = c from funext hu]; exact c.continuous)
  have hP : IsCompact (Subtype.val '' (f ⁻¹' K) : Set ℂ) :=
    (hf.isCompact_preimage hK).image continuous_subtype_val
  have h0 : (0 : ℂ) ∉ Subtype.val '' (f ⁻¹' K) := fun ⟨z, _, hz⟩ => z.2.2 hz
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hP.isClosed.isOpen_compl.mem_nhds h0)
  obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε < δ :=
    ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hδ)⟩
  let r : unitInterval → ℝ := fun s => (1 - s) + s * ε
  have hr : ∀ s : unitInterval, 0 < r s ∧ r s ≤ 1 := fun s => by
    obtain ⟨s, hs0, hs1⟩ := s
    simp only [r]
    constructor
    · rcases hs0.eq_or_lt with rfl | h
      · norm_num
      · nlinarith [mul_pos h hε]
    · nlinarith
  have hmem : ∀ (s : unitInterval) (z : Circle),
      (r s : ℂ) * (u z : ℂ) ∈ closedBall (0 : ℂ) 1 \ {0} := fun s z => by
    refine ⟨?_, mul_ne_zero (by simpa using (hr s).1.ne') (u z).2.2⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr s).1.le]
    exact mul_le_one₀ (hr s).2 (norm_nonneg _) (mem_closedBall_zero_iff.1 (u z).2.1)
  let H : C(unitInterval × Circle, S) :=
    ⟨fun q => f ⟨(r q.1 : ℂ) * (u q.2 : ℂ), hmem q.1 q.2⟩, hf.continuous.comp
      ((by fun_prop : Continuous fun q : unitInterval × Circle =>
        (r q.1 : ℂ) * (u q.2 : ℂ)).subtype_mk _)⟩
  refine ⟨H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)),
    ⟨{ toContinuousMap := H, map_zero_left := fun z => ?_, map_one_left := fun z => rfl }⟩,
    fun z hz => hball ?_ ⟨_, hz, rfl⟩⟩
  · show f ⟨_, _⟩ = c z
    rw [← hu z]
    congr
    simp [r]
  · rw [mem_ball_zero_iff]
    show ‖(r 1 : ℂ) * (u z : ℂ)‖ < δ
    have h1 : r 1 = ε := by simp [r]
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    nlinarith [mem_closedBall_zero_iff.1 (u z).2.1, norm_nonneg (u z : ℂ)]

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **Simple curves into punctured discs.** A simple closed curve of a punctured surface which is
neither contractible nor peripheral is not freely homotopic into a punctured disc. -/
theorem IsPuncturedSurface.not_homotopic_into_puncturedDisc (hS : IsPuncturedSurface ι g n)
    (hn : 0 < n) (hgn : 2 < 2 * g + n) {γ : C(Circle, S)} (hγ : IsEmbedding γ)
    (hnc : ¬ IsContractibleCurve (range γ)) (hnp : ¬ IsPeripheralLoop (range γ)) :
    ¬ ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → S, IsClosedEmbedding f ∧
      ∃ c : C(Circle, S), (∀ z, c z ∈ range f) ∧ γ.Homotopic c := by
  rintro ⟨f, hf, c, hc, hγc⟩
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have hty := hS.isOfType
  have := hty.pathConnectedSpace
  have := hty.locallyPathConnectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨X, tX, act, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
      (G := (FundamentalGroup S x₀)ᵐᵒᵖ) (MulEquiv.opOp (FundamentalGroup S x₀)).toMonoidHom
      hty.semilocallySimplyConnected
  have : SimplyConnectedSpace X := hp.simplyConnectedSpace_of_bijective e
    (by rw [he]; exact (MulEquiv.opOp _).bijective)
  have : LocallyPathConnectedSpace X := hp.isCoveringMap.locallyPathConnectedSpace
  obtain ⟨L, a, hL, ha, hLp⟩ := hp.exists_loopLine γ
  have hdeck : IsDeckLift (FundamentalGroup S x₀)ᵐᵒᵖ p (range γ) L a := by
    refine ⟨hL, ha, Subset.antisymm (range_subset_iff.2 fun t => ⟨_, (hLp t).symm⟩)
      (range_subset_iff.2 fun w => ?_), fun t t' h => ?_⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective w
      exact ⟨s / (2 * Real.pi), by
        rw [Function.comp_apply, hLp, mul_div_cancel₀ _ (by positivity)]⟩
    · rw [hLp, hLp] at h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ.injective h.symm)
      exact ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by rw [hm]; ring)⟩
  refine (hdeck.isPeripheralLoop_or_boundsDisk hp hS hn (by omega) fun K hK => ?_).elim hnp
    fun h => hnc h.isContractibleCurve
  obtain ⟨c', hcc', hout⟩ := exists_homotopic_forall_notMem hf hc hK
  obtain ⟨M, hM, hMa, hMp⟩ := hp.exists_loopLine_of_homotopic (hγc.trans hcc') hL ha hLp
  exact ⟨M, hM, hMa, fun t => hMp t ▸ hout _⟩

/-- **Aperiodic homeomorphisms keep no essential curve.** No positive power of a homotopically
aperiodic homeomorphism carries a simple closed curve which is neither contractible nor peripheral
onto a freely homotopic one. -/
theorem IsPuncturedSurface.not_curveHomotopic_pow_image (hS : IsPuncturedSurface ι g n)
    (hn : 0 < n) (hgn : 2 < 2 * g + n) {φ : S ≃ₜ S} (hφ : φ.IsHomotopicallyAperiodic) {C : Set S}
    (hC : IsSimpleClosedCurve C) (hnc : ¬ IsContractibleCurve C) (hnp : ¬ IsPeripheralLoop C)
    {m : ℕ} (hm : 0 < m) : ¬ CurveHomotopic C ((φ ^ m : S ≃ₜ S) '' C) := by
  intro h
  obtain ⟨γ₀, hγ₀, rfl⟩ := hC
  let γ : C(Circle, S) := ⟨γ₀, hγ₀.continuous⟩
  obtain ⟨δ, hδ, hδr, hγδ⟩ := h.exists_param (γ := γ) hγ₀ rfl
  let F : C(S, S) := ((φ ^ m : S ≃ₜ S) : C(S, S))
  have hFγ : IsEmbedding (F.comp γ) := (φ ^ m).isEmbedding.comp hγ₀
  obtain ⟨r, hr⟩ := exists_reparam_of_range_eq hδ hFγ (hδr.trans (range_comp _ _).symm)
  -- the curve forwards or backwards
  let inv' : C(Circle, Circle) := Circle.invMap
  have hstep : (F.comp γ).Homotopic γ ∨ (F.comp γ).Homotopic (γ.comp inv') := by
    rcases Circle.homotopic_id_or_inv_of_injective (r : C(Circle, Circle)) r.injective with h1 | h1
    · refine Or.inl (hr ▸ ((ContinuousMap.Homotopic.refl δ).comp h1).trans ?_)
      rw [ContinuousMap.comp_id]
      exact hγδ.symm
    · exact Or.inr (hr ▸ ((ContinuousMap.Homotopic.refl δ).comp h1).trans
        (hγδ.symm.comp (.refl _)))
  have htwo : ((((φ ^ (m + m)) : S ≃ₜ S) : C(S, S)).comp γ).Homotopic γ := by
    have e : (((φ ^ (m + m)) : S ≃ₜ S) : C(S, S)).comp γ = F.comp (F.comp γ) := by
      rw [pow_add]
      rfl
    rw [e]
    rcases hstep with h1 | h1
    · exact ((ContinuousMap.Homotopic.refl F).comp h1).trans h1
    · refine ((ContinuousMap.Homotopic.refl F).comp h1).trans ?_
      have h2 := h1.comp (ContinuousMap.Homotopic.refl inv')
      have e' : (γ.comp inv').comp inv' = γ := by
        ext z
        simp [inv', Circle.invMap]
      rwa [e', ContinuousMap.comp_assoc] at h2
  refine (Homeomorph.isHomotopicallyAperiodic_iff_forall_circle φ).1 hφ _ (by omega) γ
    (fun hnull => hnc ⟨γ, hγ₀, rfl, hnull⟩) (fun hdisc => ?_) htwo
  exact hS.not_homotopic_into_puncturedDisc hn hgn (γ := γ) hγ₀ hnc hnp hdisc

end Surface
