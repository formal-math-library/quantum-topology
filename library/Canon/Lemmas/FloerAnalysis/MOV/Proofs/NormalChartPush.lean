/-
The side of a collared surface pushed off an arc with a normal chart.
-/
import Canon.Lemmas.FloerAnalysis.MOV.NormalChart

/-!
# Pushing a side off an arc

In a normal chart the arc lies over the shadow and above depth five.  Moving down the points over
the disc of radius three gives a continuous map of the manifold which is the identity off a
compact subset of the chart and carries the side into the side off the arc.  A disc of the side
whose rim misses the chart so becomes a disc of the side off the arc with the same rim.

## Main results

* `FloerAnalysis.MOV.IsNormalChart.exists_push`: the map.
* `FloerAnalysis.MOV.IsNormalChart.exists_disc_push`: discs pushed off the arc.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

/-- The depth to which the points over `q` are moved: seven over the disc of radius two, none off
the disc of radius three. -/
private def pushDepth (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  7 * max 0 (min 1 (3 - √(q 0 ^ 2 + q 1 ^ 2)))

/-- The point moved down: to depth `pushDepth` from the heights between that depth and zero, and
affinely from the heights between zero and `pushDepth`. -/
private def pushPoint (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1, min (q 2) (max (-pushDepth q) (2 * q 2 - pushDepth q))]

private theorem continuous_pushPoint : Continuous pushPoint := by
  have h : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    PiLp.continuous_apply 2 _ i
  have hd : Continuous pushDepth := by unfold pushDepth; fun_prop
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact h 0
    · exact h 1
    · exact (h 2).min (hd.neg.max ((continuous_const.mul (h 2)).sub hd)))

private theorem pushPoint_eq {q : EuclideanSpace ℝ (Fin 3)} (hq : 9 < ‖q‖) : pushPoint q = q := by
  have hsq : 81 < q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    have h : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
      simp
    nlinarith
  have hd : 0 ≤ pushDepth q ∧ pushDepth q ≤ 7 :=
    ⟨mul_nonneg (by norm_num) (le_max_left _ _),
      mul_le_of_le_one_right (by norm_num) (max_le zero_le_one (min_le_left _ _))⟩
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simp [pushPoint]
  · simp [pushPoint]
  · suffices h : q 2 ≤ max (-pushDepth q) (2 * q 2 - pushDepth q) by simpa [pushPoint] using h
    rcases le_or_gt 3 √(q 0 ^ 2 + q 1 ^ 2) with h3 | h3
    · have h0 : pushDepth q = 0 := by
        rw [pushDepth, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
      rw [h0]
      rcases le_total (q 2) 0 with h | h
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
    · have h2 : q 0 ^ 2 + q 1 ^ 2 < 3 ^ 2 := (Real.sqrt_lt' (by norm_num)).1 h3
      rcases le_total (q 2) 0 with h | h
      · exact le_max_of_le_left (by nlinarith)
      · exact le_max_of_le_right (by nlinarith)

private theorem pushPoint_lower {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 ≤ 0) :
    pushPoint q 2 ≤ 0 ∧ pushPoint q ∉ arcProfile := by
  refine ⟨le_trans (by simp [pushPoint]) hq, fun h => ?_⟩
  obtain ⟨hx, hy, hz, -⟩ := bounds_of_mem_arcProfile h
  have h0 : |q 0| ≤ 1 := by simpa [pushPoint] using hx
  have h1 : q 1 = 0 := by simpa [pushPoint] using hy
  have hd : pushDepth q = 7 := by
    rw [pushDepth, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
      min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  have : pushPoint q 2 ≤ -7 := by
    simp only [pushPoint, hd]
    exact (min_le_right _ _).trans (max_le le_rfl (by linarith))
  linarith

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : Type*} {u : S × ℝ → M} {A : Set M} {σ : EuclideanSpace ℝ (Fin 2) → S} {η : ℝ} {a : Set M}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- A side with a normal chart of an arc is pushed off the arc by a continuous map which keeps
the chart and moves only a compact part of it. -/
theorem IsNormalChart.exists_push (h : IsNormalChart u A σ η a ψ) :
    ∃ (f : C(M, M)) (L : Set M), IsCompact L ∧ L ⊆ range ψ ∧ (∀ x ∉ L, f x = x) ∧
      MapsTo f (range ψ) (range ψ) ∧ ∀ x ∈ A, f x ∈ A \ a := by
  obtain ⟨g, hg, hgs⟩ := h.exists_leftInverse
  classical
  set L : Set M := ψ '' closedBall 0 9
  have hL : IsCompact L := (isCompact_closedBall _ _).image h.contMDiff.continuous
  set f : M → M := fun x => if x ∈ range ψ then ψ (pushPoint (g x)) else x with hf
  have hin : ∀ q, f (ψ q) = ψ (pushPoint q) := fun q => by
    simp [hf, hg]
  have hout : ∀ x ∉ L, f x = x := fun x hx => by
    by_cases hr : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hr
      rw [hin, pushPoint_eq (lt_of_not_ge fun hle => hx ⟨q, mem_closedBall_zero_iff.2 hle, rfl⟩)]
    · exact if_neg hr
  have hcont : Continuous f := by
    have hgc : ContinuousOn g (range ψ) := fun x hx =>
      (hgs x hx).continuousAt.continuousWithinAt
    have h1 : ContinuousOn f (range ψ) :=
      ((h.contMDiff.continuous.comp continuous_pushPoint).comp_continuousOn hgc).congr
        fun x hx => if_pos hx
    have h2 : ContinuousOn f Lᶜ := continuousOn_id.congr fun x hx => hout x hx
    have hu : range ψ ∪ Lᶜ = univ := eq_univ_of_forall fun x =>
      if hx : x ∈ L then Or.inl (image_subset_range _ _ hx) else Or.inr hx
    rw [← continuousOn_univ, ← hu]
    exact h1.union_of_isOpen h2 h.isOpen_range hL.isClosed.isOpen_compl
  refine ⟨⟨f, hcont⟩, L, hL, image_subset_range _ _, hout,
    fun _ ⟨q, hq⟩ => ⟨pushPoint q, hq ▸ (hin q).symm⟩, fun x hx => ?_⟩
  show f x ∈ A \ a
  by_cases hr : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hr
    obtain ⟨h1, h2⟩ := pushPoint_lower ((h.mem_iff q).1 hx)
    rw [hin]
    refine ⟨(h.mem_iff _).2 h1, fun ha => ?_⟩
    rw [← h.image_eq] at ha
    obtain ⟨p, hp, hpq⟩ := ha
    exact h2 (by rwa [← hg (pushPoint q), ← hpq, hg])
  · rw [hout x fun hL' => hr (image_subset_range _ _ hL')]
    exact ⟨hx, fun ha => hr (by rw [← h.image_eq] at ha; exact image_subset_range _ _ ha)⟩

/-- A disc of the side whose rim misses the normal chart of an arc gives a disc of the side off
the arc with the same rim. -/
theorem IsNormalChart.exists_disc_push (h : IsNormalChart u A σ η a ψ)
    (F : C(closedBall (0 : ℂ) 1, M)) (hF : range F ⊆ A)
    (hrim : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → F ζ ∉ range ψ) :
    ∃ F' : C(closedBall (0 : ℂ) 1, M), range F' ⊆ A \ a ∧
      ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → F' ζ = F ζ := by
  obtain ⟨f, L, -, hL, hfix, -, hpush⟩ := h.exists_push
  refine ⟨f.comp F, ?_, fun ζ hζ => hfix _ fun hl => hrim ζ hζ (hL hl)⟩
  rintro - ⟨ζ, rfl⟩
  exact hpush _ (hF (mem_range_self ζ))

end FloerAnalysis.MOV

end
