/-
Every map to the circle is dual to a domain of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.DualSlab
import Canon.Lemmas.FloerAnalysis.SpinPairing.DualSlab.SaddleDisc
import Canon.Lemmas.FloerAnalysis.SpinPairing.TuplePairing
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.FlowLift

/-!
# Maps to the circle and domains

A field that is compatible with a Heegaard diagram has one source below the surface.  Off the discs
of the saddles every point of the lower handlebody flows back to it, so a map to the circle has a
real lift there; likewise above the surface.  The two lifts differ on the surface by integers, the
domain that the map is dual to.  So the classes of periodic domains are all of `H₂(M; ℤ)`.

## Main results

* `HeegaardFloer.ChernNumbers.exists_isDual`: every map to the circle is dual to a domain.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function Topology FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow
  FloerAnalysis.SpinPairing HeegaardFloer HeegaardFloer.HasChernPairing
  HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace HeegaardFloer.ChernNumbers

section Basin

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
  {i : Fin g} {R : ℝ}

omit [CompactSpace M] in
/-- A point which flows back to a saddle reaches the level, on the circle of the saddle. -/
theorem exit_mem_circle_of_tendsto (hR : F.IsRadius i R) (hC : IsCompact (F.circle i))
    (hne : (F.circle i).Nonempty) {q : M} (hq : w q ≠ 0)
    (hlim : Tendsto (fun t => F.Θ t q) atBot (𝓝 (F.a i))) :
    q ∈ F.crossing ∧ F.exit q ∈ F.circle i := by
  obtain ⟨T, hT0, hT⟩ := exists_ray_atBot (F.linear i) (fun k => by fin_cases k <;> simp)
    (F.mem_e i) (F.e_a i) (F.integral q) hlim
  set u := F.e i (F.Θ T q) with hu
  have hu0 : u 0 = 0 := hT0 0 rfl
  have hune : u ≠ 0 := fun h => hq (by
    have h1 : F.Θ T q = F.a i := (F.e i).injOn (hT T le_rfl).1 (F.mem_e i) (by
      rw [F.e_a, ← hu, h])
    have h2 := congrArg (F.Θ (-T)) h1
    rw [F.flow_neg, F.flow_of_zero (F.field_a i)] at h2
    rw [h2]
    exact F.field_a i)
  obtain ⟨r, θ, hr, hθ⟩ := exists_angle u
  rw [hu0] at hθ
  have hrpos : 0 < r := hr.lt_of_ne fun h => hune (by
    rw [hθ, ← h]
    ext k
    fin_cases k <;> simp [cylPoint])
  obtain ⟨t, htT, htR⟩ : ∃ t ≤ T, Real.exp (t - T) * r ≤ R := by
    refine ⟨T + min 0 (Real.log (R / r)), by simp, ?_⟩
    rw [add_sub_cancel_left, ← le_div_iff₀ hrpos]
    exact (Real.exp_le_exp.2 (min_le_right _ _)).trans_eq (Real.exp_log (div_pos hR.1 hrpos))
  set k := Real.exp (t - T) * r with hk
  have hk0 : 0 < k := mul_pos (Real.exp_pos _) hrpos
  have hpoint : F.Θ t q = (F.e i).symm (cylPoint k 0 θ) := by
    have h := hT t htT
    rw [← (F.e i).left_inv h.1, h.2, hθ]
    congr 1
    ext j
    fin_cases j <;> simp [cylPoint, hk, mul_assoc]
  have hflow : F.Θ (Real.log (k / R)) (F.cyl i R (0, θ)) = F.Θ t q := by
    rw [hpoint, cyl, flow_plane hR (mem_ball_zero_iff.2 (norm_cylPoint_lt hR (by simp [hR.1.le]) θ))
      (by simp [cylPoint]) (Real.log_nonpos (div_nonneg hk0.le hR.1.le) ((div_le_one hR.1).2 htR)),
      Real.exp_log (div_pos hk0 hR.1)]
    congr 1
    ext j
    fin_cases j <;> simp [cylPoint] <;> field_simp [hR.1.ne']
  have hcross := equator_mem_crossing hR hC hne θ
  have hq' : q = F.Θ (-t + Real.log (k / R)) (F.cyl i R (0, θ)) := by
    rw [F.flow_add, hflow, F.flow_neg]
  refine ⟨hq' ▸ F.flow_mem_crossing hcross _, ?_⟩
  rw [hq', F.exit_flow hcross]
  exact equator_exit_mem_circle hR hcross

/-- Off the discs of the saddles every point below the level flows back to the source. -/
theorem exists_flow_mem (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty)
    {O : Set M} (hO : O ∈ 𝓝 F.a₀) {q : M} (hq : q ∈ F.below)
    (hq' : q ∉ range F.a ∪ {q | q ∈ F.below ∧ q ∈ F.crossing ∧ ∃ i, F.exit q ∈ F.circle i}) :
    ∃ t, F.Θ t q ∈ O := by
  by_cases h0 : w q = 0
  · rcases (F.zero_iff q hq).1 h0 with rfl | ⟨i, rfl⟩
    · exact ⟨0, by rw [F.flow_zero]; exact mem_of_mem_nhds hO⟩
    · exact absurd (Or.inl (mem_range_self i)) hq'
  obtain ⟨p, hp, hlim, hlt⟩ := exists_tendsto_atBot F.field_smooth F.mdifferentiable_f F.finite
    (fun _ => Iff.rfl) F.increasing (F.integral q) (by rw [F.flow_zero]; exact h0)
  have hle : F.f p ≤ F.c := by
    have := hlt 0
    rw [F.flow_zero] at this
    exact this.le.trans hq
  rcases (F.zero_iff p hle).1 hp with rfl | ⟨i, rfl⟩
  · exact (hlim.eventually hO).exists
  · obtain ⟨R, hR⟩ := F.exists_isRadius i
    obtain ⟨h1, h2⟩ := exit_mem_circle_of_tendsto hR (hC i) (hne i) h0 hlim
    exact absurd (Or.inr ⟨hq, h1, i, h2⟩) hq'

/-- **A map to the circle has a real lift below the level**, off the discs of the saddles. -/
theorem exists_lift_below (F : LowerFlow w g) (hC : ∀ i, IsCompact (F.circle i))
    (hne : ∀ i, (F.circle i).Nonempty) (θ : C(M, Circle)) :
    ∃ f : M → ℝ, ContinuousOn f (F.below \ (range F.a ∪
        {q | q ∈ F.below ∧ q ∈ F.crossing ∧ ∃ i, F.exit q ∈ F.circle i})) ∧
      ∀ q ∈ F.below \ (range F.a ∪
        {q | q ∈ F.below ∧ q ∈ F.crossing ∧ ∃ i, F.exit q ∈ F.circle i}),
        θ q = Circle.exp (2 * π * f q) := by
  have ht : (0 : R3) ∈ F.e₀.target := F.e₀_a₀ ▸ F.e₀.map_source F.mem_e₀
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.mem_nhds_iff.1 (F.e₀.open_target.mem_nhds ht)
  set O : Set M := F.e₀.symm '' ball 0 ρ
  have hOo : IsOpen O := F.e₀.isOpen_image_symm_of_subset_target isOpen_ball hρ
  have hO : F.a₀ ∈ O := ⟨0, mem_ball_self hρ0, by rw [← F.e₀_a₀, F.e₀.left_inv F.mem_e₀]⟩
  have hinv : ∀ p ∈ O, ∀ t ≤ (0 : ℝ), F.Θ t p ∈ O := by
    rintro _ ⟨y, hy, rfl⟩ t ht
    refine ⟨Real.exp t • y, ?_, (F.flow_mem_ball₀ hρ hy ht).symm⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ht))
      (mem_ball_zero_iff.1 hy)
  obtain ⟨l, hl, hlθ⟩ := FurtherNotions.SuturedTransfer.exists_lift_ball (r := ρ)
    (u := fun y => θ (F.e₀.symm y)) (θ.continuous.comp_continuousOn
      (F.e₀.continuousOn_symm.mono hρ))
  have hsrc : ∀ p ∈ O, p ∈ F.e₀.source ∧ F.e₀ p ∈ ball (0 : R3) ρ := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨F.e₀.map_target (hρ hy), by rwa [F.e₀.right_inv (hρ hy)]⟩
  obtain ⟨G, hG, hGθ, -⟩ := FurtherNotions.SuturedTransfer.exists_lift_flow F.continuous_flow
    F.flow_zero F.flow_add hOo hinv θ.continuous
    (l := fun p => l (F.e₀ p)) (hl.comp (F.e₀.continuousOn.mono fun p hp => (hsrc p hp).1)
      fun p hp => (hsrc p hp).2)
    fun p hp => by rw [hlθ _ (hsrc p hp).2, F.e₀.left_inv (hsrc p hp).1]
  have key := fun q (hq : q ∈ F.below \ (range F.a ∪
    {q | q ∈ F.below ∧ q ∈ F.crossing ∧ ∃ i, F.exit q ∈ F.circle i})) =>
      exists_flow_mem hC hne (hOo.mem_nhds hO) hq.1 hq.2
  refine ⟨fun q => G q / (2 * π), (hG.mono key).div_const _, fun q hq => ?_⟩
  obtain ⟨t, ht⟩ := key q hq
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hGθ q t ht]

end Basin

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H H' : Set M} {α β : Fin g → Circle → M}
  {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- The lift of a map to the circle on one handlebody, off a system of discs. -/
theorem exists_discs_lift (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) (hw : IsCompatibleField H H' α β w) (hH : H ∪ H' = univ)
    (hα : ∀ i, IsEmbedding (α i)) (θ : C(M, Circle)) :
    ∃ (D : Fin g → closedBall (0 : ℂ) 1 → M) (f : M → ℝ), IsDiscSystem H H' α D ∧
      ContinuousOn f (H \ ⋃ i, range (D i)) ∧
      ∀ q ∈ H \ ⋃ i, range (D i), θ q = Circle.exp (2 * π * f q) := by
  obtain ⟨F, hb, hl, hc⟩ := exists_lowerFlow hw hH
  have hC : ∀ i, IsCompact (F.circle i) := fun i => by
    rw [hc]
    exact isCompact_range (hα i).continuous
  have hne : ∀ i, (F.circle i).Nonempty := fun i => by
    rw [hc]
    exact range_nonempty _
  obtain ⟨V, hV, hCV, -, hVd⟩ := exists_pairwise_separated hC isCompact_empty
    (fun i j hij => disjoint_left.2 fun q hqi hqj =>
      hij (F.injective (tendsto_nhds_unique hqi.2 hqj.2))) fun i => disjoint_empty _
  obtain ⟨B, -⟩ := F.exists_bands hLc hLi hC hne hV hCV hVd
  obtain ⟨D, hD, hDU⟩ := exists_saddle_discs B hb hl hα hc
  obtain ⟨f, hf, hfθ⟩ := exists_lift_below F hC hne θ
  rw [← hDU, hb] at hf hfθ
  exact ⟨D, f, hD, hf, hfθ⟩

/-- **Every map to the circle is dual to a domain** of a diagram with a compatible field. -/
theorem exists_isDual (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) (hw : IsCompatibleField H H' α β w) (hH : H ∪ H' = univ)
    (hα : ∀ i, IsEmbedding (α i)) (hβ : ∀ i, IsEmbedding (β i)) (θ : C(M, Circle)) :
    ∃ φ : M → ℤ, IsDual H H' α β φ fun y => θ y := by
  obtain ⟨D₁, f₁, hD₁, hc₁, e₁⟩ := exists_discs_lift hLc hLi hw hH hα θ
  obtain ⟨D₂, f₂, hD₂, hc₂, e₂⟩ := exists_discs_lift hLc hLi (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH) hβ θ
  refine ⟨fun y => round (f₁ y - f₂ y), D₁, D₂, f₁, f₂, hD₁, hD₂, hc₁, hc₂,
    fun y hy => congrArg ((↑) : Circle → ℂ) (e₁ y hy),
    fun y hy => congrArg ((↑) : Circle → ℂ) (e₂ y hy), fun y hy => ?_⟩
  have h₁ : y ∈ H \ ⋃ i, range (D₁ i) := ⟨hy.1.1,
    FloerAnalysis.SpinAdmissible.notMem_range_of_isDiscSystem hD₁ hy.1.2 fun h => hy.2 (.inl h)⟩
  have h₂ : y ∈ H' \ ⋃ i, range (D₂ i) := ⟨hy.1.2,
    FloerAnalysis.SpinAdmissible.notMem_range_of_isDiscSystem hD₂ hy.1.1 fun h => hy.2 (.inr h)⟩
  obtain ⟨m, hm⟩ := FloerAnalysis.SpinAdmissible.exists_int_of_exp_eq
    (congrArg ((↑) : Circle → ℂ) ((e₁ y h₁).symm.trans (e₂ y h₂)))
  beta_reduce
  rw [hm, round_intCast]

end HeegaardFloer.ChernNumbers
