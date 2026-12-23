/-
Isotopies that carry a family of submanifolds along.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.Bordism.Higher.TangentField

/-!
# Isotopies that carry a family of submanifolds along

A set `T` of pairs of a point and a time is a family of submanifolds, one at each time.  A field of
vectors `(W y, 1)` that are tangent to `T` has a flow that carries the submanifold at one time to
those at the others.

## Main results

* `HigherBord.exists_isotopy_of_tangent`: the flow, as an isotopy of the space.
* `HigherBord.isTangent_of_add`: tangent vectors where a family repeats itself.
-/

open Set Filter Topology
open scoped ContDiff NNReal

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve whose velocity vanishes in an open set does not move if it starts there. -/
theorem eq_of_hasDerivAt_zero {η : ℝ → E} {U : Set E} (hU : IsOpen U) (h0 : η 0 ∈ U)
    (hη : Continuous η) (hd : ∀ t, η t ∈ U → HasDerivAt η 0 t) (t : ℝ) : η t = η 0 := by
  have h : {t | η t = η 0} = univ := by
    refine IsClopen.eq_univ ⟨isClosed_eq hη continuous_const, ?_⟩ ⟨0, rfl⟩
    rw [isOpen_iff_mem_nhds]
    intro s (hs : η s = η 0)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
      ((hU.preimage hη).mem_nhds (show η s ∈ U from hs ▸ h0))
    filter_upwards [Metric.ball_mem_nhds s hε] with r hr
    refine Eq.trans ?_ hs
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s ε).isPreconnected
      (fun q hq => (hd q (hb hq)).differentiableAt.differentiableWithinAt)
      (fun q hq => (hd q (hb hq)).deriv) hr (Metric.mem_ball_self hε)
  exact h.symm.subset (mem_univ t)

variable [FiniteDimensional ℝ E] {T : Set (E × ℝ)}

/-- The flow of a field of vectors `(W y, 1)` that are tangent to a family at the times in `[0, 1]`
carries the family along. -/
theorem exists_isotopy_of_tangent (hT : IsClosed T)
    (hl : ∀ y ∈ T, ∃ (c : ℕ) (F : E × ℝ → Fin c → ℝ), IsLocalEquation T y F) {W : E × ℝ → E}
    (hW : ContDiff ℝ ∞ W) {K C : ℝ≥0} (hK : LipschitzWith K W) (hC : ∀ y, ‖W y‖ ≤ C)
    (htan : ∀ y ∈ T, y.2 ∈ Ioo (-1 : ℝ) 2 → IsTangent T y (W y, 1)) :
    ∃ Θ Ξ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => Ξ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧ (∀ u x, Ξ u (Θ u x) = x) ∧
      (∀ u x, Θ u (Ξ u x) = x) ∧ (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, (Θ u x, u) ∈ T ↔ (x, 0) ∈ T) ∧
      ∀ u x, HasDerivAt (fun s => Θ s x) (W (Θ u x, u)) u := by
  let V : E × ℝ → E × ℝ := fun y => (W y, 1)
  have hV : ContDiff ℝ ∞ V := hW.prodMk contDiff_const
  have hKV : LipschitzWith (max K 0) V := hK.prodMk (LipschitzWith.const 1)
  obtain ⟨Φ, hΦ, h0, hd, hadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hV hKV (C := max C 1)
    fun y => by
      simp only [V, Prod.norm_mk, NNReal.coe_max]
      exact max_le_max (hC y) (by simp)
  -- the time passes uniformly
  have htime : ∀ t y, (Φ t y).2 = y.2 + t := fun t y => by
    have h1 : ∀ s, HasDerivAt (fun s => (Φ s y).2 - s) 0 s := fun s => by
      simpa [V, Function.comp_def] using
        (hasFDerivAt_snd.comp_hasDerivAt s (hd s y)).fun_sub (hasDerivAt_id' s)
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) t 0
    simp only [h0, sub_zero] at h2
    linarith
  have hpair : ∀ u x, Φ u (x, 0) = ((Φ u (x, 0)).1, u) := fun u x =>
    Prod.ext rfl ((htime _ _).trans (zero_add u))
  have hpair' : ∀ u x, Φ (-u) (x, u) = ((Φ (-u) (x, u)).1, 0) := fun u x =>
    Prod.ext rfl ((htime _ _).trans (add_neg_cancel u))
  -- orbits stay in the family
  have hkeep : ∀ y ∈ T, ∀ c, y.2 ∈ Icc (0 : ℝ) 1 → y.2 + c ∈ Icc (0 : ℝ) 1 → Φ c y ∈ T := by
    intro y hy c hy2 hyc
    let γ : ℝ → E × ℝ := fun t => Φ (t * c) y
    have hγ : ∀ t, HasDerivAt γ (c • V (γ t)) t := fun t => by
      simpa [γ, Function.comp_def] using
        HasDerivAt.scomp t (hd (t * c) y) ((hasDerivAt_id t).mul_const c)
    have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
    have key : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' T := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ((hT.preimage hγc).inter isClosed_Icc)
        (by simpa [γ, h0] using hy) fun t ht => ?_
      obtain ⟨n, F, hF⟩ := hl _ ht.1
      have ht2 : (γ t).2 ∈ Ioo (-1 : ℝ) 2 := by
        simp only [γ, htime]
        have h1 := ht.2.1
        have h2 := ht.2.2
        constructor <;> nlinarith [hy2.1, hy2.2, hyc.1, hyc.2]
      have h1 := hF.eventually_mem_of_hasDerivAt ht.1 (X := fun y => c • V y)
        ((hV.const_smul c).of_le (by simp)).contDiffAt
        ((continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ht2)).mono fun z hz hzT =>
          fun n' G hG => by rw [map_smul, htan z hzT hz n' G hG, smul_zero])
        (.of_forall hγ)
      exact nhdsWithin_mono _ Ioi_subset_Ici_self h1
    simpa [γ] using key (right_mem_Icc.2 zero_le_one)
  refine ⟨fun u x => (Φ u (x, 0)).1, fun u x => (Φ (-u) (x, u)).1,
    (hΦ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).fst,
    (hΦ.comp (contDiff_fst.neg.prodMk (contDiff_snd.prodMk contDiff_fst))).fst,
    fun x => by simp [h0], fun u x => ?_, fun u x => ?_, fun u hu x => ⟨fun h => ?_, fun h => ?_⟩,
    fun u x => ?_⟩
  · simp only
    rw [← hpair, ← hadd, neg_add_cancel, h0]
  · simp only
    rw [← hpair', ← hadd, add_neg_cancel, h0]
  · have h1 := hkeep _ h (-u) hu (by simp)
    rw [← hpair, ← hadd, neg_add_cancel, h0] at h1
    exact h1
  · have h1 := hkeep _ h u (by simp) (by simpa using hu)
    rwa [hpair] at h1
  · have h1 := hasFDerivAt_fst.comp_hasDerivAt u (hd u (x, 0))
    rw [hpair] at h1
    exact h1

/-- Vectors tangent to a family at one point are tangent at a second one if the family looks the
same there. -/
theorem isTangent_of_add {y v d : E × ℝ} (h : ∀ᶠ z in 𝓝 y, z + d ∈ T ↔ z ∈ T)
    (hv : IsTangent T (y + d) v) {c : ℕ} {F : E × ℝ → Fin c → ℝ} (hF : IsLocalEquation T (y + d) F)
    (hy : y ∈ T) : IsTangent T y v := by
  have hd : fderiv ℝ (fun z => F (z + d)) y = fderiv ℝ F (y + d) := fderiv_comp_add_right d
  refine IsLocalEquation.isTangent (F := fun z => F (z + d)) ?_ hy (by rw [hd]; exact hv c F hF)
  obtain ⟨hFs, hsurj, U, hU, hyU, hTU⟩ := hF
  obtain ⟨A, hA, hAo, hyA⟩ := _root_.eventually_nhds_iff.1 h
  refine ⟨hFs.comp (contDiff_id.add contDiff_const), by rw [hd]; exact hsurj,
    A ∩ (· + d) ⁻¹' U, hAo.inter (hU.preimage (by fun_prop)), ⟨hyA, hyU⟩, ?_⟩
  ext z
  have h1 := Set.ext_iff.1 hTU (z + d)
  constructor
  · rintro ⟨hz, hzA, hzU⟩
    exact ⟨(h1.1 ⟨(hA z hzA).2 hz, hzU⟩).1, hzA, hzU⟩
  · rintro ⟨hz, hzA, hzU⟩
    exact ⟨(hA z hzA).1 (h1.2 ⟨hz, hzU⟩).1, hzA, hzU⟩

end HigherBord
