/-
Green's functions of neighbouring surfaces.
-/
import Canon.Lemmas.BareCurves.Sheets.GreenBound

/-!
# Green's functions of neighbouring surfaces

A compact Riemann surface may change near finitely many points; then Green's functions change little
off these points.

## Main result

* `BareCurves.Sheets.IsWindow.exists_forall_abs_inv_sub_le`: Green's functions are stable.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

theorem IsGreenAt.comp {T : Type*} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
    [BorderedRiemannSurface S] {W : Set S} {ψ : S → T} (hψ : IsPieceOff W ψ) {A V : T → ℝ} {p : S}
    (hp : p ∉ W) (h : IsGreenAt A V (ψ p)) : IsGreenAt (fun q => A (ψ q)) (fun q => V (ψ q)) p :=
  ⟨h.one_le, h.mul_le, h.continuousAt.comp (hψ.map_nhds hp).le, fun h' =>
    hψ.isSubAt_comp hp (h.isSubAt h'), fun h' => hψ.isSubAt_comp hp (h.isSubAt_neg h')⟩

variable [BorderedRiemannSurface S] [CompactSpace S] {A A₁ A₂ V₁ V₂ η : S → ℝ} {W W₁ C : Set S}
  {M δ ε : ℝ}

/-- **Comparison of Green's functions** off a small set `W` and a closed set `C`. -/
theorem IsWindow.le_add (hA : IsWindow A) (hW₁ : IsOpen W₁) (hW : closure W ⊆ W₁) (hC : IsClosed C)
    (h1 : ∀ p ∈ W₁ \ W, V₁ p ≤ V₂ p + η p + ε) (h2 : ∀ p ∈ frontier C, V₁ p ≤ V₂ p + η p + ε)
    (hV₁ : ∀ p ∉ W, p ∉ interior C → IsGreenAt A₁ V₁ p)
    (hV₂ : ∀ p ∉ W, p ∉ interior C → IsGreenAt A₂ V₂ p) (hη0 : ∀ p, 0 ≤ η p)
    (hη : ∀ p ∉ W, p ∉ interior C → ContinuousAt η p)
    (hηs : ∀ p ∉ W₁, p ∉ C → A p ≤ 3 → IsSubAt (fun q => -η q) p)
    (hA₁ : ∀ p ∉ W, A p ≤ A₁ p + 1) (hA₂ : ∀ p ∉ W, A₂ p ≤ A₁ p + δ)
    (hM : ∀ p ∉ W, p ∉ C → V₁ p ≤ M ∨ A₂ p ≤ 0) (hε : 0 < ε) (hδ : δ * M ^ 2 < ε) {p : S}
    (hp : p ∉ W) (hp' : p ∉ interior C) : V₁ p ≤ V₂ p + η p + ε := by
  have hW' {p : S} (h : p ∉ W₁) : p ∉ W := fun h' => h (hW (subset_closure h'))
  have h3 := le_zero_off (D := fun p => V₁ p - V₂ p - η p - ε) hW₁ hW hC
    (fun p hp => by linarith [h1 p hp]) (fun p hp => by linarith [h2 p hp]) (fun p hp hpC => ?_)
    (fun p hp hpC hpD => ?_) (fun p => ?_) hp hp'
  · linarith
  · have h4 : p ∉ W := fun h => hp (subset_closure h)
    exact (((hV₁ p h4 hpC).continuousAt.sub (hV₂ p h4 hpC).continuousAt).sub
      (hη p h4 hpC)).sub continuousAt_const
  · have h4 := hV₁ p (hW' hp) fun h => hpC (interior_subset h)
    have h5 := hV₂ p (hW' hp) fun h => hpC (interior_subset h)
    have h6 := hη0 p
    have h7 : V₂ p < V₁ p - ε := by linarith
    have h8 : 1 < V₁ p := by linarith [h5.one_le]
    have h9 := h4.lt_one h8
    have h10 : A p ≤ 3 := by linarith [hA₁ p (hW' hp)]
    have h11 : A₂ p * V₂ p < 1 := by
      have h12 := h5.one_le
      rcases hM p (hW' hp) hpC with h13 | h13
      · have h14 := h4.mul_le
        rw [min_eq_left h9.le] at h14
        have h15 := mul_le_mul_of_nonneg_right (hA₂ p (hW' hp)) (by linarith : 0 ≤ V₁ p)
        by_contra! h16
        have h17 : 0 < A₂ p := pos_of_mul_pos_left (by linarith) (by linarith : 0 ≤ V₂ p)
        have h18 := mul_lt_mul_of_pos_left h7 h17
        have h19 : A₂ p * ε < δ * V₁ p := by linarith
        have h20 : 0 < δ := pos_of_mul_pos_left ((mul_pos h17 hε).trans h19) (by linarith)
        have h21 : ε ≤ A₂ p * V₁ p * ε := le_mul_of_one_le_left hε.le (by nlinarith)
        have h22 : V₁ p ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by linarith) h13 2
        nlinarith
      · nlinarith
    refine ⟨hA.mem_interior (by linarith), ?_⟩
    refine (((h4.isSubAt h8).add (h5.isSubAt_neg h11)).add ((hηs p hp hpC h10).add
      (isSubAt_const (-ε)))).congr (Eventually.of_forall fun q => ?_)
    ring
  · obtain ⟨q, hq, hq'⟩ := hA.component p
    refine ⟨q, hq, fun h4 h5 => ?_⟩
    have h6 := (hV₁ q h4 fun h => h5 (interior_subset h)).le_one (by linarith [hA₁ q h4])
    have h7 := (hV₂ q h4 fun h => h5 (interior_subset h)).one_le
    linarith [hη0 q]

theorem abs_inv_sub_inv_le {a b ε : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : |a - b| ≤ ε) :
    |a⁻¹ - b⁻¹| ≤ ε := by
  rw [inv_sub_inv (by positivity) (by positivity), abs_div, abs_sub_comm]
  refine (div_le_self (abs_nonneg _) ?_).trans h
  rw [abs_of_pos (by positivity)]
  nlinarith

/-- **Green's functions are stable** under changes of the surface near finitely many points. -/
theorem IsWindow.exists_forall_abs_inv_sub_le (hA : IsWindow A) {P : Finset S} {q₀ : S}
    (hq₀ : q₀ ∉ P) (hq₀A : A q₀ < 0) {V : S → ℝ} (hV : IsGreen A q₀ V) {O : Set S} (hO : IsOpen O)
    (hPO : ↑P ⊆ O) (hε : 0 < ε) :
    ∃ W, IsOpen W ∧ ↑P ⊆ W ∧ ∃ δ > 0, ∃ U ∈ 𝓝 q₀, ∀ {T : Type} [TopologicalSpace T]
      [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] [CompactSpace T]
      {ψ : S → T} {A' V' : T → ℝ} {q : S}, IsPieceOff W ψ → IsWindow A' →
        (∀ p ∉ W, |A' (ψ p) - A p| ≤ δ) → q ∈ U → IsGreen A' (ψ q) V' →
          ∀ p ∉ O, |(V' (ψ p))⁻¹ - (V p)⁻¹| ≤ ε := by
  classical
  obtain ⟨γ, hγ0, rfl⟩ := exists_isDisc (hA.mem_interior (hq₀A.trans (by norm_num)))
  set a := -A (γ 0) / 2 with ha
  have ha0 : 0 < a := by linarith
  obtain ⟨r, hr0, hγ, hγN⟩ : ∃ r > 0, IsDiscOn γ (4 * r) ∧
      ∀ z ∈ closedBall (0 : ℂ) (4 * r), A (γ z) < -a ∧ γ z ∉ P := by
    refine hγ0.exists_isDiscOn (N := {p | A p < -a ∧ p ∉ P}) (inter_mem ?_ ?_)
    · exact hA.continuous.continuousAt.eventually_mem (gt_mem_nhds (by linarith))
    · exact P.finite_toSet.isClosed.isOpen_compl.mem_nhds hq₀
  obtain ⟨M, hM1, W₁, hW₁, hPW₁, hγW₁, hM⟩ := hA.exists_forall_le hr0 hγ
    (fun z hz => by linarith [(hγN z hz).1]) fun z hz => (hγN z hz).2
  have hsub {t : ℝ} (ht : t ≤ 4 * r) : closedBall (0 : ℂ) t ⊆ closedBall 0 (4 * r) :=
    closedBall_subset_closedBall ht
  have hVM := hM (ψ := id) (z₀ := 0) isPieceOff_id hA (fun p _ => by simp)
    (by rw [norm_zero]; positivity) hV
  obtain ⟨η, hη0, hη, hηs, hηP⟩ := hA.exists_poles (insert (γ 0) P)
  -- a small disc round the pole
  obtain ⟨ρ, hρ0, hρr, hρ⟩ : ∃ ρ > 0, ρ ≤ r / 4 ∧ ε⁻¹ ≤ Real.log r - Real.log (4 * ρ) := by
    refine ⟨r / 4 * Real.exp (-ε⁻¹), by positivity, ?_, ?_⟩
    · exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by simpa using hε.le))
    · rw [show 4 * (r / 4 * Real.exp (-ε⁻¹)) = r * Real.exp (-ε⁻¹) by ring,
        Real.log_mul hr0.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
  obtain ⟨B, hB⟩ : ∃ B, ∀ p ∉ O, p ∉ γ '' ball 0 ρ → η p ≤ B := by
    have h1 : IsCompact (O ∪ γ '' ball 0 ρ)ᶜ :=
      (hO.union (hγ.isOpen_image (by linarith))).isClosed_compl.isCompact
    have h2 : ContinuousOn η (O ∪ γ '' ball 0 ρ)ᶜ := fun p hp => (hη p fun h => hp (by
      rcases Finset.mem_insert.1 h with rfl | h
      · exact Or.inr ⟨0, mem_ball_self hρ0, rfl⟩
      · exact Or.inl (hPO h))).continuousWithinAt
    obtain ⟨B, hB⟩ := (h1.image_of_continuousOn h2).bddAbove
    exact ⟨B, fun p hp hp' => hB (mem_image_of_mem _ (by simp [hp, hp']))⟩
  set ε₁ := ε / (2 * (|B| + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hηB {p : S} (hp : p ∉ O) (hp' : p ∉ γ '' ball 0 ρ) : ε₁ * η p + ε / 2 ≤ ε := by
    have h1 : ε₁ * η p ≤ ε₁ * (|B| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hB p hp hp', le_abs_self B]) hε₁0.le
    have h2 : ε₁ * (|B| + 1) = ε / 2 := by
      rw [hε₁]
      field_simp
    linarith
  -- a smaller disc
  obtain ⟨ρ₁, hρ₁0, hρ₁ρ, hρ₁⟩ : ∃ ρ₁ > 0, ρ₁ < ρ ∧
      ∀ z ∈ sphere (0 : ℂ) ρ₁, M + Real.log 8 ≤ ε₁ * η (γ z) := by
    have h1 := (hηP (γ 0) (Finset.mem_insert_self _ _)
      (by linarith)).eventually_ge_atTop ((M + Real.log 8) / ε₁)
    obtain ⟨t, ht, ht'⟩ := Metric.eventually_nhds_iff_ball.1
      (hγ0.continuousAt.self_of_nhds.eventually (eventually_nhdsWithin_iff.1 h1))
    refine ⟨min ρ t / 2, by positivity, by linarith [min_le_left ρ t], fun z hz => ?_⟩
    have hz' := mem_sphere_zero_iff_norm.1 hz
    have h2 : 0 < min ρ t := lt_min hρ0 ht
    rw [mul_comm, ← div_le_iff₀ hε₁0]
    refine ht' z (by rw [mem_ball_zero_iff]; linarith [min_le_right ρ t]) fun h => ?_
    have h3 := hγ.1 (by rw [mem_closedBall_zero_iff]; linarith [min_le_left ρ t])
      (mem_closedBall_self (by positivity)) h
    rw [h3, norm_zero] at hz'
    linarith
  -- near `P` there is nothing to prove
  obtain ⟨W₀, hW₀, hPW₀, hW₀P⟩ : ∃ W₀, IsOpen W₀ ∧ ↑P ⊆ W₀ ∧
      ∀ p ∈ W₀, p ∈ O ∧ p ∉ γ '' closedBall 0 (4 * r) ∧ (p ∉ P → 2 < A p ∨ M ≤ ε₁ * η p) := by
    let N : Set S := {p | p ∈ O ∧ p ∉ γ '' closedBall 0 (4 * r) ∧ (p ∉ P → 2 < A p ∨ M ≤ ε₁ * η p)}
    refine ⟨interior N, isOpen_interior, fun p hp => mem_interior_iff_mem_nhds.2 ?_,
      fun p hp => interior_subset (s := N) hp⟩
    have h1 : p ∉ γ '' closedBall 0 (4 * r) := fun ⟨z, hz, hzp⟩ => (hγN z hz).2 (hzp ▸ hp)
    refine inter_mem (hO.mem_nhds (hPO hp)) (inter_mem
      ((hγ.isClosed_image le_rfl).isOpen_compl.mem_nhds h1) ?_)
    rcases lt_or_ge (A p) 3 with h | h
    · have h2 := (hηP p (Finset.mem_insert_of_mem hp) h).eventually_ge_atTop (M / ε₁)
      filter_upwards [eventually_nhdsWithin_iff.1 h2] with y h3 h4
      refine Or.inr ?_
      rw [mul_comm, ← div_le_iff₀ hε₁0]
      exact h3 fun h5 => h4 (h5 ▸ hp)
    · filter_upwards [hA.continuous.continuousAt.eventually (lt_mem_nhds (by linarith : 2 < A p))]
        with y hy _ using Or.inl hy
  obtain ⟨W, hW, hPW, hWW⟩ := normal_exists_closure_subset P.finite_toSet.isClosed
    (hW₀.inter hW₁) (subset_inter hPW₀ hPW₁)
  have hWO {p : S} (hp : p ∈ W) : p ∈ O := (hW₀P p (hWW (subset_closure hp)).1).1
  have hWW₁ : W ⊆ W₁ := fun p hp => (hWW (subset_closure hp)).2
  have hγW : ∀ z ∈ closedBall (0 : ℂ) (4 * r), γ z ∉ W := fun z hz h => hγW₁ z hz (hWW₁ h)
  have hlog {t t' : ℝ} (ht : 0 < t) (h : t ≤ t') : Real.log t ≤ Real.log t' := Real.log_le_log ht h
  refine ⟨W, hW, hPW, min (min 1 a) (ε / (4 * M ^ 2)), by positivity, γ '' ball 0 (ρ₁ / 2),
    (hγ.isOpen_image (by linarith)).mem_nhds ⟨0, mem_ball_self (by positivity), rfl⟩, ?_⟩
  rintro T _ _ _ _ ψ A' V' _ hψ hA' hAA' ⟨z₀, hz₀, rfl⟩ hV'
  set δ := min (min 1 a) (ε / (4 * M ^ 2)) with hδ
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδa : δ ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have hδM : δ * M ^ 2 < ε / 2 := by
    have h1 : δ * M ^ 2 ≤ ε / (4 * M ^ 2) * M ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have h2 : ε / (4 * M ^ 2) * M ^ 2 = ε / 4 := by field_simp
    linarith
  rw [mem_ball_zero_iff] at hz₀
  have hψγ := hψ.isDiscOn hγ hγW
  have hVM' := hM (hψ.mono hWW₁) hA' (fun p hp => by
    linarith [(abs_le.1 (hAA' p fun h => hp (hWW₁ h))).1]) (by linarith) hV'
  -- the functions near the pole
  have hnot {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) {T : Type} {δ : ℂ → T}
      (hδ : InjOn δ (closedBall 0 (4 * r))) : δ z ∉ δ '' ball 0 r := by
    rintro ⟨y, hy, hyz⟩
    have h1 := hδ (hsub (by linarith) (ball_subset_closedBall hy))
      (hsub (by linarith) (sphere_subset_closedBall hz)) hyz
    rw [h1, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz] at hy
    exact lt_irrefl _ hy
  have hz₀r : z₀ ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    linarith
  have hup {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) (hz' : z ≠ 0) :
      V (γ z) ≤ M + (Real.log (2 * r) - Real.log ‖z‖) := by
    have := hV.le_add_log (hγ.mono (by linarith : r ≤ 4 * r)) (mem_ball_self hr0) rfl hM1
      (fun y hy => hVM _ (hnot hy hγ.1)) hz hz'
    rwa [sub_zero] at this
  have hup' {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) (hz' : z ≠ z₀) :
      V' (ψ (γ z)) ≤ M + (Real.log (2 * r) - Real.log ‖z - z₀‖) :=
    hV'.le_add_log (hψγ.mono (by linarith : r ≤ 4 * r)) hz₀r rfl hM1
      (fun y hy => hVM' _ (hnot hy hψγ.1)) hz hz'
  have hlow {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) (hz' : z ≠ 0) :
      Real.log r - Real.log ‖z‖ ≤ V (γ z) := by
    have := hV.log_le (hγ.mono (by linarith : r ≤ 4 * r)) hr0.le subset_rfl rfl
      (fun y hy => by linarith [(hγN y (hsub (by linarith) hy)).1]) hz hz'
    rwa [sub_zero] at this
  have hlow' {z : ℂ} (hz : z ∈ closedBall z₀ (r / 2)) (hz' : z ≠ z₀) :
      Real.log (r / 2) - Real.log ‖z - z₀‖ ≤ V' (ψ (γ z)) := by
    refine hV'.log_le (hψγ.mono (by linarith : r ≤ 4 * r)) (by positivity) (fun y hy => ?_) rfl
      (fun y hy => ?_) hz hz'
    · rw [mem_closedBall, dist_eq_norm] at hy
      rw [mem_closedBall_zero_iff]
      linarith [norm_sub_norm_le y z₀]
    · have h1 := hsub (by linarith) hy
      linarith [(hγN y h1).1, (abs_le.1 (hAA' _ (hγW y h1))).2]
  -- off the two small sets
  have hC : γ '' ball 0 ρ₁ ⊆ interior (γ '' closedBall 0 ρ₁) :=
    interior_maximal (image_mono ball_subset_closedBall) (hγ.isOpen_image (by linarith))
  have hV1 {p : S} (hp' : p ∉ interior (γ '' closedBall 0 ρ₁)) : IsGreenAt A V p :=
    hV.off p fun h => hp' (hC ⟨0, mem_ball_self hρ₁0, h.symm⟩)
  have hV1' {p : S} (hp : p ∉ W) (hp' : p ∉ interior (γ '' closedBall 0 ρ₁)) :
      IsGreenAt A' V' (ψ p) := hV'.off _ fun h => hp' (hC ⟨z₀, by
        rw [mem_ball_zero_iff]
        linarith, hψ.injOn (hγW z₀ (hsub (by linarith) (ball_subset_closedBall hz₀r))) hp h.symm⟩)
  have hηc {p : S} (hp : p ∉ W) (hp' : p ∉ interior (γ '' closedBall 0 ρ₁)) :
      p ∉ insert (γ 0) P := fun h => by
    rcases Finset.mem_insert.1 h with rfl | h
    · exact hp' (hC ⟨0, mem_ball_self hρ₁0, rfl⟩)
    · exact hp (hPW h)
  have hWW' : closure W ⊆ W₀ := hWW.trans inter_subset_left
  have hM2 {p : S} (hp : p ∉ γ '' ball 0 r) (hpW : p ∉ W) : V p ≤ M ∧ V' (ψ p) ≤ M := by
    refine ⟨hVM p hp, hVM' _ ?_⟩
    rintro ⟨y, hy, hyp⟩
    exact hp ⟨y, hy, hψ.injOn (hγW y (hsub (by linarith) (ball_subset_closedBall hy))) hpW hyp⟩
  have hM3 {p : S} (hp : p ∈ W₀ \ W) : V p ≤ M ∧ V' (ψ p) ≤ M := hM2 (fun h =>
    (hW₀P p hp.1).2.1 (image_mono (ball_subset_closedBall.trans (hsub (by linarith))) h)) hp.2
  have hηs' (p : S) (hp : p ∉ W₀) (hpC : p ∉ γ '' closedBall 0 ρ₁) (hpA : A p ≤ 3) :
      IsSubAt (fun q => -(ε₁ * η q)) p := by
    refine ((hηs p (hηc (fun h => hp (hWW' (subset_closure h))) fun h => hpC
      (interior_subset h)) hpA).const_mul hε₁0.le).congr (Eventually.of_forall fun q => ?_)
    ring
  have hnear (p : S) (hp : p ∈ W₀ \ W) : |V' (ψ p) - V p| ≤ ε₁ * η p := by
    have h1 := hW₀P p hp.1
    have h2 : p ∉ interior (γ '' closedBall 0 ρ₁) := fun h =>
      h1.2.1 (image_mono (hsub (by linarith)) (interior_subset h))
    have h3 := hV1 h2
    have h4 := hV1' hp.2 h2
    have h5 := hη0 p
    rw [abs_le]
    rcases h1.2.2 fun h => hp.2 (hPW h) with h6 | h6
    · have h7 := h3.le_one (by linarith)
      have h8 := h4.le_one (by linarith [(abs_le.1 (hAA' p hp.2)).1])
      have h9 := mul_nonneg hε₁0.le h5
      constructor <;> linarith [h3.one_le, h4.one_le]
    · have h7 := hM3 hp
      constructor <;> linarith [h3.one_le, h4.one_le]
  have hfr (p : S) (hp : p ∈ frontier (γ '' closedBall 0 ρ₁)) : |V' (ψ p) - V p| ≤ ε₁ * η p := by
    obtain ⟨z, hz, rfl⟩ := hγ.frontier_image_subset (by linarith) hp
    have hz' := mem_sphere_zero_iff_norm.1 hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz' ▸ hρ₁0)
    have h1 : ρ₁ / 2 ≤ ‖z - z₀‖ := by linarith [norm_sub_norm_le z z₀]
    have h2 : ‖z - z₀‖ ≤ 2 * ρ₁ := by linarith [norm_sub_le z z₀]
    have hzz₀ : z ≠ z₀ := fun h => by
      rw [h, sub_self, norm_zero] at h1
      linarith
    have hzr : z ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff]
      linarith
    have h3 := hup hzr hz0
    have h4 := hup' hzr hzz₀
    have h5 := hlow hzr hz0
    have h6 := hlow' (z := z) (by rw [mem_closedBall, dist_eq_norm]; linarith) hzz₀
    have h7 := hρ₁ z hz
    have h8 := hlog (by positivity) h1
    have h9 := hlog (by linarith) h2
    have h10 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    rw [hz'] at h3 h5
    rw [Real.log_mul two_ne_zero hr0.ne'] at h3 h4
    rw [Real.log_mul two_ne_zero hρ₁0.ne'] at h9
    rw [Real.log_div hr0.ne' two_ne_zero] at h6
    rw [Real.log_div hρ₁0.ne' two_ne_zero] at h8
    have h11 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [abs_le]
    constructor <;> linarith
  have key1 {p : S} (hp : p ∉ W) (hp' : p ∉ interior (γ '' closedBall 0 ρ₁)) :
      V' (ψ p) ≤ V p + ε₁ * η p + ε / 2 := by
    refine hA.le_add (V₁ := fun p => V' (ψ p)) (A₁ := fun p => A' (ψ p)) (A₂ := A)
      (η := fun p => ε₁ * η p) hW₀ hWW' (hγ.isClosed_image (by linarith)) (fun p hp => ?_)
      (fun p hp => ?_) (fun p hp hpC => (hV1' hp hpC).comp hψ hp) (fun p hp hpC => hV1 hpC)
      (fun p => mul_nonneg hε₁0.le (hη0 p)) (fun p hp hpC => continuousAt_const.mul
        (hη p (hηc hp hpC))) hηs' (fun p hp => ?_) (fun p hp => ?_) (fun p hp hpC => ?_)
      (by positivity) hδM hp hp'
    · linarith [(abs_le.1 (hnear p hp)).2]
    · linarith [(abs_le.1 (hfr p hp)).2]
    · linarith [(abs_le.1 (hAA' p hp)).1]
    · linarith [(abs_le.1 (hAA' p hp)).1]
    · by_cases h : p ∈ γ '' ball 0 r
      · obtain ⟨z, hz, rfl⟩ := h
        exact Or.inr (by linarith [(hγN z (hsub (by linarith) (ball_subset_closedBall hz))).1])
      · exact Or.inl (hM2 h hp).2
  have key2 {p : S} (hp : p ∉ W) (hp' : p ∉ interior (γ '' closedBall 0 ρ₁)) :
      V p ≤ V' (ψ p) + ε₁ * η p + ε / 2 := by
    refine hA.le_add (V₂ := fun p => V' (ψ p)) (A₂ := fun p => A' (ψ p)) (A₁ := A)
      (η := fun p => ε₁ * η p) hW₀ hWW' (hγ.isClosed_image (by linarith)) (fun p hp => ?_)
      (fun p hp => ?_) (fun p hp hpC => hV1 hpC) (fun p hp hpC => (hV1' hp hpC).comp hψ hp)
      (fun p => mul_nonneg hε₁0.le (hη0 p)) (fun p hp hpC => continuousAt_const.mul
        (hη p (hηc hp hpC))) hηs' (fun p hp => by linarith) (fun p hp => ?_) (fun p hp hpC => ?_)
      (by positivity) hδM hp hp'
    · linarith [(abs_le.1 (hnear p hp)).1]
    · linarith [(abs_le.1 (hfr p hp)).1]
    · linarith [(abs_le.1 (hAA' p hp)).2]
    · by_cases h : p ∈ γ '' ball 0 r
      · obtain ⟨z, hz, rfl⟩ := h
        refine Or.inr ?_
        linarith [(hγN z (hsub (by linarith) (ball_subset_closedBall hz))).1,
          (abs_le.1 (hAA' _ hp)).2]
      · exact Or.inl (hM2 h hp).1
  intro p hp
  by_cases hpρ : p ∈ γ '' ball 0 ρ
  · obtain ⟨z, hz, rfl⟩ := hpρ
    rw [mem_ball_zero_iff] at hz
    have h1 : Real.log (4 * ρ) = Real.log 2 + Real.log (2 * ρ) := by
      rw [← Real.log_mul two_ne_zero (by positivity)]
      ring_nf
    have h2 : 0 ≤ (V (γ z))⁻¹ ∧ (V (γ z))⁻¹ ≤ ε := by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [hV.self, hε.le]
      · have h3 := hlow (by rw [mem_closedBall_zero_iff]; linarith) hz0
        have h4 := hlog (norm_pos_iff.2 hz0) (show ‖z‖ ≤ 4 * ρ by linarith)
        have h5 : ε⁻¹ ≤ V (γ z) := by linarith
        exact ⟨inv_nonneg.2 ((inv_nonneg.2 hε.le).trans h5), inv_le_of_inv_le₀ hε h5⟩
    have h6 : 0 ≤ (V' (ψ (γ z)))⁻¹ ∧ (V' (ψ (γ z)))⁻¹ ≤ ε := by
      rcases eq_or_ne z z₀ with rfl | hz0
      · simp [hV'.self, hε.le]
      · have h2 : ‖z - z₀‖ ≤ 2 * ρ := by linarith [norm_sub_le z z₀]
        have h3 := hlow' (by rw [mem_closedBall, dist_eq_norm]; linarith) hz0
        have h4 := hlog (norm_pos_iff.2 (sub_ne_zero.2 hz0)) h2
        rw [Real.log_div hr0.ne' two_ne_zero] at h3
        have h5 : ε⁻¹ ≤ V' (ψ (γ z)) := by linarith
        exact ⟨inv_nonneg.2 ((inv_nonneg.2 hε.le).trans h5), inv_le_of_inv_le₀ hε h5⟩
    exact abs_sub_le_of_nonneg_of_le h6.1 h6.2 h2.1 h2.2
  · have h1 : p ∉ W := fun h => hp (hWO h)
    have h2 : p ∉ interior (γ '' closedBall 0 ρ₁) := fun h =>
      hpρ (image_mono (closedBall_subset_ball hρ₁ρ) (interior_subset h))
    have h3 := hηB hp hpρ
    refine abs_inv_sub_inv_le (hV1' h1 h2).one_le (hV1 h2).one_le (abs_le.2 ⟨?_, ?_⟩)
    · linarith [key2 h1 h2]
    · linarith [key1 h1 h2]

end BareCurves.Sheets
