import Canon.CobordismLow.DimensionTwo.Proofs.Generic.CutOff
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.LipsStep
import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Jets
import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition

/-!
# A shift of times at the lips in a box

In a box the second vector of the frame is `∂_v` and the last time is a family of functions on a
square over an open set of parameters away from the boundary of the simplex, valid along the
lines: at a critical point with `∂_v ∂_v t = 0` the label has the sign of `∂_v ∂_v ∂_v t`.  A
small change of times with compact support in the box keeps this, keeps positive births on a
compact set where they are, and makes all births positive in a smaller square over a smaller set
of parameters.

## Main definitions

* `CobordismLow.DimensionTwo.IsOrbitGood`: validity along the lines at a point.

## Main results

* `CobordismLow.DimensionTwo.exists_lipsBoxShift`: the shift.
-/

open Set Filter Metric Function Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

/-- If the point is critical, the jet along the second coordinate with the label is good. -/
def IsOrbitGood (T : ℝ × ℝ → ℝ) (g : ℝ) (z : ℝ × ℝ) : Prop :=
  fderiv ℝ T z = 0 → IsGoodJet 0 (mixedPartial 0 2 T z) (mixedPartial 0 3 T z) g

/-- Validity along the lines as a condition on five numbers. -/
theorem isOrbitGood_iff {T : ℝ × ℝ → ℝ} {g : ℝ} {z : ℝ × ℝ} :
    IsOrbitGood T g z ↔ mixedPartial 1 0 T z ≠ 0 ∨ mixedPartial 0 1 T z ≠ 0 ∨
      IsGoodJet 0 (mixedPartial 0 2 T z) (mixedPartial 0 3 T z) g := by
  have h : fderiv ℝ T z = 0 ↔ mixedPartial 1 0 T z = 0 ∧ mixedPartial 0 1 T z = 0 :=
    ((fderiv_eq_zero_iff_planePartial T z).trans Bool.forall_bool).trans Iff.rfl
  rw [IsOrbitGood, h, imp_iff_not_or, not_and_or, or_assoc]

/-- Validity along the lines depends only on the function near the point. -/
theorem IsOrbitGood.congr {T T' : ℝ × ℝ → ℝ} {g : ℝ} {z : ℝ × ℝ} (h : IsOrbitGood T g z)
    (hT : T' =ᶠ[𝓝 z] T) : IsOrbitGood T' g z := by
  have e : ∀ i j, mixedPartial i j T' z = mixedPartial i j T z := fun i j ↦
    (mixedPartial_eventuallyEq hT i j).eq_of_nhds
  simpa only [isOrbitGood_iff, e] using h

/-- On a compact set validity along the lines survives small changes. -/
theorem exists_isOrbitGood_add {P : Type*} [TopologicalSpace P] {G g : (ℝ × ℝ) × P → ℝ}
    (hG : IsSmoothAlongFibres G univ) {M : Set ((ℝ × ℝ) × P)} (hM : IsCompact M)
    (hg : ContinuousOn g M)
    (hgood : ∀ q ∈ M, IsOrbitGood (fun e ↦ G (e, q.2)) (g q) q.1) :
    ∃ δ > 0, ∀ h : ℝ × ℝ → ℝ, ContDiff ℝ ∞ h → ∀ q ∈ M,
      (∀ i j, i ≤ 1 → j ≤ 3 → |mixedPartial i j h q.1| ≤ δ) →
        IsOrbitGood (fun e ↦ G (e, q.2) + h e) (g q) q.1 := by
  let Ω : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    {a | a.1 ≠ 0 ∨ a.2.1 ≠ 0 ∨ IsGoodJet 0 a.2.2.1 a.2.2.2.1 a.2.2.2.2}
  have hΩ : IsOpen Ω := (isOpen_ne_fun continuous_fst continuous_const).union
    ((isOpen_ne_fun continuous_snd.fst continuous_const).union
      (isOpen_setOf_isGoodJet.preimage (continuous_const.prodMk (continuous_snd.snd.fst.prodMk
        (continuous_snd.snd.snd.fst.prodMk continuous_snd.snd.snd.snd)))))
  let Φ : (ℝ × ℝ) × P → ℝ × ℝ × ℝ × ℝ × ℝ := fun q ↦
    (mixedPartial 1 0 (fun e ↦ G (e, q.2)) q.1, mixedPartial 0 1 (fun e ↦ G (e, q.2)) q.1,
      mixedPartial 0 2 (fun e ↦ G (e, q.2)) q.1, mixedPartial 0 3 (fun e ↦ G (e, q.2)) q.1, g q)
  have hc : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × P ↦
      mixedPartial i j (fun e ↦ G (e, q.2)) q.1) M := fun i j ↦
    ((continuous_mixedPartial_of_isSmoothAlongFibres hG i j).comp continuous_swap).continuousOn
  have hΦ : ContinuousOn Φ M :=
    (hc 1 0).prodMk ((hc 0 1).prodMk ((hc 0 2).prodMk ((hc 0 3).prodMk hg)))
  obtain ⟨δ, hδ, hδΩ⟩ := (hM.image_of_continuousOn hΦ).exists_cthickening_subset_open hΩ
    (by rintro _ ⟨q, hq, rfl⟩; exact isOrbitGood_iff.1 (hgood q hq))
  refine ⟨δ, hδ, fun h hh q hq hle ↦ isOrbitGood_iff.2 ?_⟩
  simp only [mixedPartial_add (hG.contDiff_fibre q.2) hh]
  refine hδΩ (a := (_, _, _, _, g q)) (mem_cthickening_of_dist_le _ (Φ q) _ _ ⟨q, hq, rfl⟩ ?_)
  simp only [Φ, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero, max_le_iff]
  exact ⟨hle 1 0 le_rfl (by omega), hle 0 1 (by omega) (by omega), hle 0 2 (by omega) (by omega),
    hle 0 3 (by omega) le_rfl, hδ.le⟩

/-- The square of the first coordinate has positive second derivative along it. -/
theorem isLipsValid_sq (z : ℝ × ℝ) : IsLipsValid (fun e ↦ e.1 ^ 2) z := by
  intro _ _
  have h : mixedPartial 2 0 (fun e : ℝ × ℝ ↦ e.1 ^ 2) z = 2 := by
    have h₁ : planePartial false (fun e : ℝ × ℝ ↦ e.1 ^ 2) = fun e ↦ 2 * e.1 := funext fun e ↦ by
      simp [planePartial, planeVector, (hasFDerivAt_fst (𝕜 := ℝ) (p := e)).pow 2 |>.fderiv]
    simp only [mixedPartial, Function.iterate_succ, comp_apply, Function.iterate_zero, id_eq, h₁]
    simp [planePartial, planeVector,
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul (2 : ℝ)).fderiv]
  rw [h]
  exact two_pos

/-- A family of times given in a box extends to all parameters and points: it is kept near a
smaller box and is the square of the first coordinate outside the parameters of the box. -/
theorem exists_timeCutOff {l : ℕ} {ρ : ℝ} {U : Set (stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U)
    {T : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hT : IsSmoothAlongFibres T (ball 0 ρ ×ˢ U)) {R : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    {P₁ : Set (stdSimplex ℝ (Fin (l + 1)))} (hP₁ : IsCompact P₁) (hPU : P₁ ⊆ U) :
    ∃ G : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ, IsSmoothAlongFibres G univ ∧
      (∀ q ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁,
        (fun e ↦ G (e, q.2)) =ᶠ[𝓝 q.1] fun e ↦ T (e, q.2)) ∧
      ∀ p ∉ U, ∀ e, G (e, p) = e.1 ^ 2 := by
  obtain ⟨O, hO, hPO, hOU⟩ := normal_exists_closure_subset hP₁.isClosed hU hPU
  obtain ⟨η, hη1, hη0, -⟩ := exists_continuous_one_zero_of_isCompact hP₁ hO.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hPO)
  let β : ContDiffBump (0 : ℝ × ℝ) :=
    ⟨(2 * R + ρ) / 3, (R + 2 * ρ) / 3, by linarith, by linarith⟩
  refine ⟨fun q ↦ q.1.1 ^ 2 + η q.2 * β q.1 * (T q - q.1.1 ^ 2), ?_, fun q hq ↦ ?_,
    fun p hp e ↦ by simp [show η p = 0 from hη0 fun h ↦ hp (hOU (subset_closure h))]⟩
  · refine isSmoothAlongFibres_cutoff (O := ball 0 ρ ×ˢ U)
      (D := closedBall (0 : ℝ × ℝ) β.rOut ×ˢ closure O) (isOpen_ball.prod hU)
      (isClosed_closedBall.prod isClosed_closure)
      (prod_mono (closedBall_subset_ball (by show (R + 2 * ρ) / 3 < ρ; linarith)) hOU)
      (IsSmoothAlongFibres.of_contDiff_param (g := fun v : (ℝ × ℝ) × ℝ ↦ v.2 * β v.1)
        (contDiff_snd.mul (β.contDiff.comp contDiff_fst)) η.continuous univ) (fun q hq ↦ ?_)
      (IsSmoothAlongFibres.of_contDiff (g := fun e : ℝ × ℝ ↦ e.1 ^ 2) (contDiff_fst.pow 2)) hT
    rcases not_and_or.1 hq with h | h
    · rw [β.zero_of_le_dist (not_le.1 h).le, mul_zero]
    · rw [show η q.2 = 0 from hη0 fun h' ↦ h (subset_closure h'), zero_mul]
  · filter_upwards [isOpen_ball.mem_nhds (show q.1 ∈ ball (0 : ℝ × ℝ) β.rIn from
      mem_ball.2 ((mem_closedBall.1 hq.1).trans_lt (by show R < (2 * R + ρ) / 3; linarith)))]
      with e he
    simp [show η q.2 = 1 from hη1 hq.2, β.one_of_mem_closedBall (ball_subset_closedBall he)]

/-- **A shift of times at the lips in a box.** -/
theorem exists_lipsBoxShift {l : ℕ} {ρ : ℝ} {U : Set (stdSimplex ℝ (Fin (l + 1)))}
    (hU : IsOpen U) (hUbd : ∀ p ∈ U, ∀ j, p j ≠ 0)
    {T g : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hT : IsSmoothAlongFibres T (ball 0 ρ ×ˢ U)) (hg : ContinuousOn g (ball 0 ρ ×ˢ U))
    {r R : ℝ} (hrR : r < R) (hRρ : R < ρ) {K₀ P₁ : Set (stdSimplex ℝ (Fin (l + 1)))}
    (hK₀ : IsCompact K₀) (hP₁ : IsCompact P₁) (hKP : K₀ ⊆ interior P₁) (hPU : P₁ ⊆ U)
    {V : Set ((ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)))} (hV : IsCompact V)
    (hVsub : V ⊆ closedBall 0 R ×ˢ P₁)
    (hvalid : ∀ q ∈ V, IsLipsValid (fun e ↦ T (e, q.2)) q.1)
    (hgood : ∀ q ∈ closedBall 0 R ×ˢ P₁, IsOrbitGood (fun e ↦ T (e, q.2)) (g q) q.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ) (Z : Set _),
      IsSmoothAlongFibres h univ ∧ IsCompact Z ∧ Z ⊆ ball 0 R ×ˢ interior P₁ ∧
      (∀ q ∉ Z, h q = 0) ∧
      (∀ (q : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1))) i j, i ≤ 1 → j ≤ 3 →
        |mixedPartial i j (fun e ↦ h (e, q.2)) q.1| ≤ ε) ∧
      (∀ q ∈ closedBall 0 R ×ˢ P₁,
        IsOrbitGood (fun e ↦ T (e, q.2) + h (e, q.2)) (g q) q.1) ∧
      ∀ q ∈ V ∪ closedBall 0 r ×ˢ K₀, IsLipsValid (fun e ↦ T (e, q.2) + h (e, q.2)) q.1 := by
  classical
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, ∅, HigherBord.isSmoothAlongFibres_const 0, isCompact_empty, empty_subset _,
      fun q _ ↦ rfl, fun q i j _ _ ↦ ?_, ?_, ?_⟩
    · have := mixedPartial_const_mul 0 (contDiff_const (c := (0 : ℝ))) i j
      simp only [mul_zero, zero_mul] at this
      simp [this, hε.le]
    · simpa using hgood
    · rintro q (hq | hq)
      · simpa using hvalid q hq
      · exact absurd (mem_closedBall_zero_iff.1 hq.1) (by linarith [norm_nonneg q.1])
  obtain ⟨O', hO', hKO', hO'P⟩ := normal_exists_closure_subset hK₀.isClosed isOpen_interior hKP
  obtain ⟨O'', hO'', hKO'', hO''O'⟩ := normal_exists_closure_subset hK₀.isClosed hO' hKO'
  obtain ⟨χ, hχ1, hχ0, -, hχ⟩ := exists_continuous_one_zero_of_isCompact hK₀ hO''.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKO'')
  have hχsupp : tsupport χ ⊆ O' :=
    (closure_mono fun p hp ↦ by by_contra hp'; exact hp (hχ0 hp')).trans hO''O'
  -- the time cut off
  obtain ⟨G, hG, hnear, hGsq⟩ := exists_timeCutOff hU hT hR hRρ hP₁ hPU
  obtain ⟨δ, hδ, hstab⟩ := exists_isOrbitGood_add hG ((isCompact_closedBall _ _).prod hP₁)
    (hg.mono (prod_mono (closedBall_subset_ball hRρ) hPU))
    fun q hq ↦ (hgood q hq).congr (hnear q hq)
  obtain ⟨h, hh, hzero, ⟨S, hS, hSR, hS0⟩, hsmall, hlips⟩ := exists_lipsStep hG
    (W := closedBall 0 ((r + R) / 2)) (W₀ := closedBall 0 r) (U := ball 0 R)
    (isCompact_closedBall _ _) isClosed_closedBall
    ((closedBall_subset_ball (by linarith)).trans ball_subset_interior_closedBall) isOpen_ball
    (closedBall_subset_ball (by linarith)) (hV.image continuous_swap) χ hχ hO' hχsupp
    (fun p z hpz ↦ by
      rcases hpz with ⟨q, hq, he⟩ | ⟨⟨j, hj⟩, -⟩
      · obtain ⟨rfl, rfl⟩ : q.2 = p ∧ q.1 = z := by simpa [Prod.ext_iff] using he
        exact (hvalid q hq).congr (hnear q (hVsub hq))
      · exact (isLipsValid_sq z).congr
          (Eventually.of_forall fun e ↦ hGsq p (fun hp ↦ hUbd p hp j hj) e))
    (lt_min hε hδ)
  refine ⟨h, S ×ˢ closure O', hh, hS.prod isClosed_closure.isCompact,
    prod_mono hSR hO'P, fun q hq ↦ ?_, fun q i j hi hj ↦
      (hsmall q.2 q.1 i j hi hj).trans (min_le_left _ _), fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases not_and_or.1 hq with hq | hq
    · exact hS0 _ hq _
    · exact hzero q.2 (Or.inr fun h' ↦ hq (subset_closure h')) _
  · exact (hstab _ (hh.contDiff_fibre q.2) q hq fun i j hi hj ↦
      (hsmall q.2 q.1 i j hi hj).trans (min_le_right _ _)).congr
        ((hnear q hq).symm.add (EventuallyEq.refl _ fun e ↦ h (e, q.2)))
  · have hq' : q ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁ := hq.elim (hVsub ·) fun hq ↦
      ⟨closedBall_subset_closedBall hrR.le hq.1, interior_subset (hKP hq.2)⟩
    have hqG : IsLipsValid (fun e ↦ G (e, q.2) + h (e, q.2)) q.1 :=
      hlips q.2 q.1 (hq.imp (fun hq ↦ ⟨q, hq, rfl⟩) fun hq ↦ ⟨hq.1, hχ1 hq.2⟩)
    exact hqG.congr ((hnear q hq').symm.add (EventuallyEq.refl _ fun e ↦ h (e, q.2)))

end CobordismLow.DimensionTwo
