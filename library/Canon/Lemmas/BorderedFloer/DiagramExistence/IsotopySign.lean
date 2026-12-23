/-
The local sign of a parametrisation of a surface is kept by isotopies.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.Topology.PlanarSignFamily
import Mathlib.Topology.UnitInterval

/-!
# The sign of a parametrisation along an isotopy

An injective continuous map of an open set of the plane into an oriented surface without boundary
preserves orientation at a point exactly when its composite with the end of an isotopy of the
surface does.

## Main results

* `Surface.isOpen_image_of_injOn`: such a map is open.
* `Surface.preservesOrientationAt_comp_isotopy_iff`: the sign is kept.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Function Module

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {φ : ℂ → S} {U : Set ℂ} {z : ℂ}

omit [IsManifold I ∞ S] in
/-- An injective continuous map of an open set of the plane into a surface is open. -/
theorem isOpen_image_of_injOn {I : ModelWithCorners ℝ E H} [I.Boundaryless] (hE : finrank ℝ E = 2) (hU : IsOpen U) (hc : ContinuousOn φ U)
    (hi : InjOn φ U) : IsOpen (φ '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  set χ := extChartAt I (φ w) with hχdef
  set W := U ∩ φ ⁻¹' χ.source
  have hW : IsOpen W := hc.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  have hmaps : MapsTo φ W χ.source := fun _ h => h.2
  have hχ : IsOpen ((χ ∘ φ) '' W) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by rw [Complex.finrank_real_complex, hE]) hW
      ((continuousOn_extChartAt (φ w)).comp (hc.mono inter_subset_left) hmaps)
      fun a ha b hb e => hi ha.1 hb.1 (χ.injOn ha.2 hb.2 e)
  refine mem_of_superset (((continuousOn_extChartAt (φ w)).isOpen_inter_preimage
    (isOpen_extChartAt_source _) hχ).mem_nhds
      ⟨mem_extChartAt_source _, ⟨w, ⟨hw, mem_extChartAt_source _⟩, rfl⟩⟩) ?_
  rintro q ⟨hq, v, hv, he⟩
  exact ⟨v, hv.1, χ.injOn hv.2 hq he⟩

variable [T2Space S]

/-- Near a parameter at which a map preserves orientation it keeps doing so. -/
theorem eventually_preservesOrientationAt_comp (hE : finrank ℝ E = 2) (hU : IsOpen U)
    (hc : ContinuousOn φ U) (hi : InjOn φ U) (hz : z ∈ U) {T : unitInterval → S ≃ₜ S}
    (hT : Continuous fun p : unitInterval × S => T p.1 p.2) {t₀ : unitInterval}
    (h : PreservesOrientationAt o (T t₀ ∘ φ) z) :
    ∀ᶠ t in 𝓝 t₀, PreservesOrientationAt o (T t ∘ φ) z := by
  have hc₀ : ContinuousOn (T t₀ ∘ φ) U := (T t₀).continuous.comp_continuousOn hc
  have hi₀ : InjOn (T t₀ ∘ φ) U := (T t₀).injective.comp_injOn hi
  obtain ⟨ρ₀, hρ₀, hρU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (hU.mem_nhds hz)
      (BordismPresentation.eventually_preservesOrientationAt hE hU hc₀ hi₀ hz h))
  set B := closedBall z ρ₀
  have hBU : B ⊆ U := fun w hw => (hρU hw).1
  have hk : ContinuousOn (invFunOn φ B) (φ '' B) :=
    Jordan.continuousOn_invFunOn (isCompact_closedBall z ρ₀) (hc.mono hBU) (hi.mono hBU)
  have hV : IsOpen (φ '' ball z ρ₀) :=
    isOpen_image_of_injOn (I := I) hE isOpen_ball (hc.mono (ball_subset_closedBall.trans hBU))
      (hi.mono (ball_subset_closedBall.trans hBU))
  have hpull : Continuous fun p : unitInterval × S => (T t₀).symm (T p.1 p.2) :=
    (T t₀).symm.continuous.comp hT
  have hmem : ∀ᶠ q in 𝓝 (t₀, z), (T t₀).symm (T q.1 (φ q.2)) ∈ φ '' ball z ρ₀ := by
    refine ContinuousAt.eventually_mem ?_ (hV.mem_nhds ⟨z, mem_ball_self hρ₀, by simp⟩)
    exact hpull.continuousAt.comp (f := fun q : unitInterval × ℂ => (q.1, φ q.2))
      (continuousAt_fst.prodMk ((hc.continuousAt (hU.mem_nhds hz)).comp continuousAt_snd))
  obtain ⟨d, hd, hdm⟩ := Metric.eventually_nhds_iff_ball.1 hmem
  filter_upwards [ball_mem_nhds t₀ hd] with t₁ ht₁
  set s : ℝ → unitInterval := fun u =>
    projIcc 0 1 zero_le_one ((1 - u) * (t₀ : ℝ) + u * (t₁ : ℝ))
  have hs : Continuous s := continuous_projIcc.comp (by fun_prop)
  have hseq : ∀ u ∈ Icc (0 : ℝ) 1, s u ∈ ball t₀ d := fun u hu => by
    have hm : (1 - u) * (t₀ : ℝ) + u * (t₁ : ℝ) ∈ Icc (0 : ℝ) 1 :=
      convex_Icc (0 : ℝ) 1 t₀.2 t₁.2 (by linarith [hu.2]) hu.1 (by ring)
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq] at ht₁ ⊢
    simp only [s, projIcc_of_mem _ hm]
    calc |(1 - u) * (t₀ : ℝ) + u * t₁ - t₀| = |u| * |(t₁ : ℝ) - t₀| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ 1 * |(t₁ : ℝ) - t₀| :=
          mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hu.1], hu.2⟩) (abs_nonneg _)
      _ < d := by rwa [one_mul]
  set R := min d ρ₀
  have hR : 0 < R := lt_min hd hρ₀
  have hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball z R,
      (T t₀).symm (T (s u) (φ w)) ∈ φ '' ball z ρ₀ := fun u hu w hw => hdm (s u, w) <| by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.1 (hseq u hu)) ((mem_ball.1 hw).trans_le (min_le_left _ _))
  have hwU : ball z R ⊆ U := fun w hw =>
    hBU (mem_closedBall.2 ((mem_ball.1 hw).le.trans (min_le_right _ _)))
  set K : ℝ × ℂ → ℂ := fun p => invFunOn φ B ((T t₀).symm (T (s p.1) (φ p.2)))
  have hinv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball z R,
      K (u, w) ∈ B ∧ φ (K (u, w)) = (T t₀).symm (T (s u) (φ w)) := fun u hu w hw => by
    obtain ⟨v, hv, he⟩ := hin u hu w hw
    exact invFunOn_pos ⟨v, ball_subset_closedBall hv, he⟩
  have hKc : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ ball z R) := by
    refine hk.comp (hpull.comp_continuousOn ((hs.comp continuous_fst).continuousOn.prodMk
      (hc.comp continuousOn_snd fun p hp => hwU hp.2))) fun p hp => ?_
    exact image_mono ball_subset_closedBall (hin p.1 hp.1 p.2 hp.2)
  have hKi : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun w => K (u, w)) (ball z R) :=
    fun u hu a ha b hb e => by
      refine hi (hwU ha) (hwU hb) ((T (s u)).injective ((T t₀).symm.injective ?_))
      rw [← (hinv u hu a ha).2, ← (hinv u hu b hb).2, show K (u, a) = K (u, b) from e]
  have hs0 : s 0 = t₀ := by simp [s, projIcc_val]
  have hs1 : s 1 = t₁ := by simp [s, projIcc_val]
  have hK0 : IsOrientationPreservingAt (fun w => K (0, w)) z := by
    refine IsOrientationPreservingAt.congr
      (Complex.isOrientationPreservingAt_of_hasDerivAt (g := id) (hasDerivAt_id z) one_ne_zero
        (Eventually.of_forall fun _ => continuousAt_id)) ?_
    filter_upwards [ball_mem_nhds z hR] with w hw
    simp only [K, hs0, Homeomorph.symm_apply_apply, id]
    exact ((hi.mono hBU).leftInvOn_invFunOn
      (mem_closedBall.2 ((mem_ball.1 hw).le.trans (min_le_right _ _)))).symm
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hp : PreservesOrientationAt o (T t₀ ∘ φ) (K (1, z)) :=
    (hρU (hinv 1 h1 z (mem_ball_self hR)).1).2
  refine (hp.comp_right
    (Complex.isOrientationPreservingAt_of_family hR hKc hKi hK0)).congr ?_
  filter_upwards [ball_mem_nhds z hR] with w hw
  simp only [comp_apply, (hinv 1 h1 w hw).2, hs1, Homeomorph.apply_symm_apply]

/-- **The sign is kept by isotopies.** -/
theorem preservesOrientationAt_comp_isotopy_iff (hE : finrank ℝ E = 2) (hU : IsOpen U)
    (hc : ContinuousOn φ U) (hi : InjOn φ U) (hz : z ∈ U) {T : unitInterval → S ≃ₜ S}
    (hT : Continuous fun p : unitInterval × S => T p.1 p.2) (s t : unitInterval) :
    PreservesOrientationAt o (T s ∘ φ) z ↔ PreservesOrientationAt o (T t ∘ φ) z := by
  have hUc : IsOpen (conj ⁻¹' U) := hU.preimage Complex.continuous_conj
  have hcc : ContinuousOn (φ ∘ conj) (conj ⁻¹' U) :=
    hc.comp Complex.continuous_conj.continuousOn fun _ h => h
  have hic : InjOn (φ ∘ conj) (conj ⁻¹' U) := fun a ha b hb e =>
    (starRingEnd ℂ).injective (hi ha hb e)
  have hzc : conj z ∈ conj ⁻¹' U := by simpa using hz
  refine iff_of_eq (IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun t => PreservesOrientationAt o (T t ∘ φ) z)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_) s t)
  by_cases h : PreservesOrientationAt o (T t₀ ∘ φ) z
  · filter_upwards [eventually_preservesOrientationAt_comp hE hU hc hi hz hT h] with t ht
    exact propext ⟨fun _ => h, fun _ => ht⟩
  · have h' := (BordismPresentation.preservesOrientationAt_or_conj hE o hU
      ((T t₀).continuous.comp_continuousOn hc) ((T t₀).injective.comp_injOn hi) hz).resolve_left h
    filter_upwards [eventually_preservesOrientationAt_comp (φ := φ ∘ conj) hE hUc hcc hic hzc hT h']
      with t ht
    exact propext ⟨fun g => absurd ht (BordismPresentation.not_preservesOrientationAt_conj g),
      fun g => absurd g h⟩

end Surface
