/-
Sequences of thick curves in coordinates with complex vertical planes.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.FibreNumber
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.EmbeddedContact.ThickCurve.Coordinates
import Canon.Lemmas.EmbeddedContact.ThickCurve.Monotone

/-!
# Thick curves in fibred coordinates

Thick curves whose width tends to zero are read in coordinates in which the planes `{x} × ℂ` are
complex lines and the limit stays in a smaller bidisc. A subsequence of them is a sequence of the
kind that has the graph of a function with several values as its limit.

## Main definitions

* `EmbeddedContact.pullbackStructure Ψ J`: an almost complex structure in the coordinates `Ψ`.

## Main results

* `EmbeddedContact.exists_isThickSequence_comp`: this subsequence.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace EmbeddedContact

variable {J J₀ J₁ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {Ψ : ℂ × ℂ → ℂ × ℂ} {U V C : Set (ℂ × ℂ)} {K M : ℝ}

/-- Bounds for a change of coordinates on a compact convex set. -/
theorem exists_coordinate_bound (hV : IsOpen V) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (h0 : ∀ p ∈ V, (fderiv ℝ Ψ p).IsInvertible) (hC : IsCompact C) (hc : Convex ℝ C)
    (hCV : C ⊆ V) : ∃ M, 1 ≤ M ∧ (∀ p ∈ C, ‖fderiv ℝ Ψ p‖ ≤ M ∧ ‖(fderiv ℝ Ψ p).inverse‖ ≤ M) ∧
      ∀ p ∈ C, ∀ q ∈ C, ‖Ψ p - Ψ q‖ ≤ M * ‖p - q‖ ∧
        ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ M * ‖p - q‖ ∧
          ‖(fderiv ℝ Ψ p).inverse - (fderiv ℝ Ψ q).inverse‖ ≤ M * ‖p - q‖ := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) V := hΨ.fderiv_of_isOpen hV (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun p => (fderiv ℝ Ψ p).inverse) V := fun p hp =>
    (h0 p hp).contDiffAt_map_inverse.comp_contDiffWithinAt p (h1 p hp)
  have h3 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ × ℂ → F}
      (hf : ContDiffOn ℝ ∞ f V) : ∃ L, (∀ p ∈ C, ‖f p‖ ≤ L) ∧ ∀ p ∈ C, ∀ q ∈ C,
        ‖f p - f q‖ ≤ L * ‖p - q‖ := by
    obtain ⟨L₁, hL₁⟩ := hC.exists_bound_of_continuousOn (hf.continuousOn.mono hCV)
    obtain ⟨L₂, hL₂⟩ := (hf.mono hCV).exists_lipschitzOnWith (by simp) hc hC
    refine ⟨max L₁ L₂, fun p hp => (hL₁ p hp).trans (le_max_left _ _), fun p hp q hq => ?_⟩
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hL₂.dist_le_mul p hp q hq).trans (by gcongr; exact le_max_right _ _)
  obtain ⟨L₀, -, hL₀⟩ := h3 hΨ
  obtain ⟨L₁, hL₁, hL₁'⟩ := h3 h1
  obtain ⟨L₂, hL₂, hL₂'⟩ := h3 h2
  refine ⟨max 1 (max L₀ (max L₁ L₂)), le_max_left _ _, fun p hp => ⟨(hL₁ p hp).trans (by simp),
    (hL₂ p hp).trans (by simp)⟩, fun p hp q hq => ⟨(hL₀ p hp q hq).trans ?_,
      (hL₁' p hp q hq).trans ?_, (hL₂' p hp q hq).trans ?_⟩⟩ <;> gcongr <;> simp

/-- An endomorphism at `Ψ p` in the coordinates `Ψ`. -/
noncomputable def pullbackStructure (Ψ : ℂ × ℂ → ℂ × ℂ) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (fderiv ℝ Ψ p).inverse ∘L J (Ψ p) ∘L fderiv ℝ Ψ p

/-- The structure in the coordinates corresponds to the given one. -/
theorem fderiv_pullbackStructure {p : ℂ × ℂ} (h : (fderiv ℝ Ψ p).IsInvertible) (u : ℂ × ℂ) :
    fderiv ℝ Ψ p (pullbackStructure Ψ J p u) = J (Ψ p) (fderiv ℝ Ψ p u) :=
  congrArg (fun A => A (J (Ψ p) (fderiv ℝ Ψ p u))) h.self_comp_inverse

/-- It is the only one that corresponds to it. -/
theorem eq_pullbackStructure {p : ℂ × ℂ} (h : (fderiv ℝ Ψ p).IsInvertible)
    (h1 : ∀ u, fderiv ℝ Ψ p (J₁ p u) = J (Ψ p) (fderiv ℝ Ψ p u)) :
    J₁ p = pullbackStructure Ψ J p := by
  refine ContinuousLinearMap.ext fun u => h.injective ?_
  rw [h1, fderiv_pullbackStructure h]

/-- The distance of two structures in the coordinates. -/
theorem norm_pullbackStructure_sub_le {p : ℂ × ℂ} (h : ‖fderiv ℝ Ψ p‖ ≤ M)
    (h' : ‖(fderiv ℝ Ψ p).inverse‖ ≤ M) :
    ‖pullbackStructure Ψ J p - pullbackStructure Ψ J₀ p‖ ≤ M ^ 2 * ‖J (Ψ p) - J₀ (Ψ p)‖ := by
  have h1 : pullbackStructure Ψ J p - pullbackStructure Ψ J₀ p =
      (fderiv ℝ Ψ p).inverse ∘L (J (Ψ p) - J₀ (Ψ p)) ∘L fderiv ℝ Ψ p :=
    ContinuousLinearMap.ext fun u => by simp [pullbackStructure]
  rw [h1]
  have h0 : 0 ≤ M := (norm_nonneg _).trans h
  calc _ ≤ ‖(fderiv ℝ Ψ p).inverse‖ * (‖J (Ψ p) - J₀ (Ψ p)‖ * ‖fderiv ℝ Ψ p‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ M * (‖J (Ψ p) - J₀ (Ψ p)‖ * M) := by gcongr
    _ = _ := by ring

/-- The distance of two products of linear maps. -/
theorem norm_comp_sub_comp_le {A A' B B' D D' : ℂ × ℂ →L[ℝ] ℂ × ℂ} {M d k : ℝ} (hA' : ‖A'‖ ≤ M)
    (hB : ‖B‖ ≤ 2) (hB' : ‖B'‖ ≤ 2) (hD : ‖D‖ ≤ M) (hAA : ‖A - A'‖ ≤ M * d)
    (hBB : ‖B - B'‖ ≤ k * (M * d)) (hDD : ‖D - D'‖ ≤ M * d) (hd : 0 ≤ d) (hk : 0 ≤ k) :
    ‖A ∘L B ∘L D - A' ∘L B' ∘L D'‖ ≤ (4 * M ^ 2 + k * M ^ 3) * d := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hD
  have h1 : A ∘L B ∘L D - A' ∘L B' ∘L D' =
      (A - A') ∘L B ∘L D + (A' ∘L (B - B') ∘L D + A' ∘L B' ∘L (D - D')) :=
    ContinuousLinearMap.ext fun u => by simp
  have h2 (X Y W : ℂ × ℂ →L[ℝ] ℂ × ℂ) : ‖X ∘L Y ∘L W‖ ≤ ‖X‖ * (‖Y‖ * ‖W‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
  rw [h1]
  calc _ ≤ ‖A - A'‖ * (‖B‖ * ‖D‖) + (‖A'‖ * (‖B - B'‖ * ‖D‖) + ‖A'‖ * (‖B'‖ * ‖D - D'‖)) :=
        (norm_add_le _ _).trans (add_le_add (h2 _ _ _)
          ((norm_add_le _ _).trans (add_le_add (h2 _ _ _) (h2 _ _ _))))
    _ ≤ M * d * (2 * M) + (M * (k * (M * d) * M) + M * (2 * (M * d))) := by gcongr
    _ = _ := by ring

/-- **Nearly standard structures in new coordinates.** -/
theorem exists_eventually_isNearlyStandard_pullbackStructure {J' : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hV : IsOpen V) (hΨ : ContDiffOn ℝ ∞ Ψ V) (h0 : ∀ p ∈ V, (fderiv ℝ Ψ p).IsInvertible)
    (hC : IsCompact C) (hc : Convex ℝ C) (hCV : C ⊆ V) (hU : MapsTo Ψ V U)
    (hJ : TendstoUniformlyOn J' J₀ atTop U) (hK : ∀ n, IsNearlyStandard (J' n) K U)
    (h1 : ∀ p ∈ V, ∀ u, fderiv ℝ Ψ p (J₁ p u) = J₀ (Ψ p) (fderiv ℝ Ψ p u))
    (h9 : ∀ p ∈ V, ∀ u, ‖J₁ p u - I • u‖ ≤ ‖u‖ / 9) :
    TendstoUniformlyOn (fun n => pullbackStructure Ψ (J' n)) J₁ atTop C ∧
      ∃ K', ∀ᶠ n in atTop, IsNearlyStandard (pullbackStructure Ψ (J' n)) K' C := by
  obtain ⟨M, hM1, hM, hM'⟩ := exists_coordinate_bound hV hΨ h0 hC hc hCV
  have h2 : TendstoUniformlyOn (fun n => pullbackStructure Ψ (J' n)) J₁ atTop C := by
    rw [Metric.tendstoUniformlyOn_iff] at hJ ⊢
    intro e he
    filter_upwards [hJ (e / M ^ 2) (by positivity)] with n hn p hp
    have h2 := hn (Ψ p) (hU (hCV hp))
    rw [dist_comm, dist_eq_norm, lt_div_iff₀ (by positivity), mul_comm] at h2
    rw [dist_comm, dist_eq_norm, eq_pullbackStructure (h0 p (hCV hp)) (h1 p (hCV hp))]
    exact (norm_pullbackStructure_sub_le (hM p hp).1 (hM p hp).2).trans_lt h2
  refine ⟨h2, 4 * M ^ 2 + |K| * M ^ 3, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h2 (1 / 72) (by norm_num)] with n hn
  refine ⟨fun p hp u => ?_, fun p hp u => ?_, fun p q hp hq => ?_⟩
  · refine (h0 p (hCV hp)).injective ?_
    rw [fderiv_pullbackStructure (h0 p (hCV hp)), fderiv_pullbackStructure (h0 p (hCV hp)),
      (hK n).apply_apply _ (hU (hCV hp)), map_neg]
  · have h3 := hn p hp
    rw [dist_comm, dist_eq_norm] at h3
    have h4 := (pullbackStructure Ψ (J' n) p - J₁ p).le_of_opNorm_le h3.le u
    have h5 := norm_add_le ((pullbackStructure Ψ (J' n) p - J₁ p) u) (J₁ p u - I • u)
    have h6 : (pullbackStructure Ψ (J' n) p - J₁ p) u + (J₁ p u - I • u) =
        pullbackStructure Ψ (J' n) p u - I • u := by simp
    rw [h6] at h5
    linarith [h9 p (hCV hp) u]
  · have h3 (p) (hp : p ∈ C) : ‖J' n (Ψ p)‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun u => ?_
      have h4 := norm_add_le (J' n (Ψ p) u - I • u) (I • u)
      rw [sub_add_cancel, norm_smul, norm_I, one_mul] at h4
      linarith [(hK n).norm_sub_smul_le (Ψ p) (hU (hCV hp)) u, norm_nonneg u]
    refine norm_comp_sub_comp_le (hM q hq).2 (h3 p hp) (h3 q hq) (hM p hp).1 (hM' p hp q hq).2.2 ?_
      (hM' p hp q hq).2.1 (norm_nonneg _) (abs_nonneg K)
    refine ((hK n).norm_sub_le _ _ (hU (hCV hp)) (hU (hCV hq))).trans ?_
    exact mul_le_mul (le_abs_self K) (hM' p hp q hq).1 (norm_nonneg _) (abs_nonneg K)

/-- Points off the limit set have no points of the sets near them. -/
theorem eventually_forall_notMem_of_isCompact {Y Y' : Type*} [TopologicalSpace Y]
    [TopologicalSpace Y'] {Z : ℕ → Set Y'} {A : Set Y} (hA : IsCompact A) {f : Y → Y'}
    (hf : ∀ p ∈ A, ContinuousAt f p)
    (h : ∀ p ∈ A, ∃ U ∈ 𝓝 (f p), ∀ᶠ n in atTop, ¬(U ∩ Z n).Nonempty) :
    ∀ᶠ n in atTop, ∀ p ∈ A, f p ∉ Z n := by
  refine hA.induction_on (p := fun S => ∀ᶠ n in atTop, ∀ p ∈ S, f p ∉ Z n) (by simp)
    (fun s t hst ht => ht.mono fun n hn p hp => hn p (hst hp))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with n h1 h2 p hp
      exact hp.elim (h1 p) (h2 p)) fun p hp => ?_
  obtain ⟨U, hU, hZ⟩ := h p hp
  exact ⟨f ⁻¹' U, mem_nhdsWithin_of_mem_nhds (hf p hp hU), hZ.mono fun n hn q hq hqZ =>
    hn ⟨f q, hq, hqZ⟩⟩

/-- **Thick sequences in fibred coordinates.** -/
theorem exists_isThickSequence_comp {J' : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {R : ℝ} {ε : ℕ → ℝ}
    {Z : ℕ → Set (ℂ × ℂ)} {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hR : 1 < R) (hΨ : ContDiffOn ℝ ∞ Ψ (ball 0 3 ×ˢ ball 0 R))
    (hi : InjOn Ψ (ball 0 3 ×ˢ ball 0 R)) (hJ₁ : ContDiffOn ℝ ∞ J₁ (ball 0 3 ×ˢ ball 0 R))
    (hJ₁' : IsNearlyStandard J₁ 1 (ball 0 3 ×ˢ ball 0 R))
    (h0 : ∀ p ∈ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) R, ‖Ψ p‖ < 1 ∧ (fderiv ℝ Ψ p).IsInvertible ∧
      (∀ z, J₁ p (0, z) = (0, I * z)) ∧ (∀ u, ‖J₁ p u - I • u‖ ≤ ‖u‖ / 9) ∧
      (∀ u, fderiv ℝ Ψ p (J₁ p u) = J₀ (Ψ p) (fderiv ℝ Ψ p u)) ∧
      (1 ≤ ‖p.2‖ → ∃ U ∈ 𝓝 (Ψ p), ∀ᶠ n in atTop, ¬(U ∩ Z n).Nonempty))
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hJ : TendstoUniformlyOn J' J₀ atTop (ball 0 1))
    (hn : ∀ n, IsNearlyStandard (J' n) K (ball 0 1) ∧
      IsThickCurve (J' n) K (ε n) (ball 0 1) (Z n) (τ n) ∧ ∫ p in ball 0 1, ‖τ n p‖ ≤ K ∧
      ∀ D : ℂ → ℂ × ℂ, ContDiff ℝ ∞ D → MapsTo D (closedBall 0 1) (ball 0 1) →
        (∀ z, ‖z‖ = 1 → D z ∉ Z n) →
          ∃ m : ℤ, ∫ z in ball 0 1, τ n (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = m) :
    ∃ (φ : ℕ → ℕ) (K' R' : ℝ) (N : ℕ), StrictMono φ ∧ 1 < R' ∧ R' < R ∧
      IsThickSequence J₁ K' R' N (ε ∘ φ) (fun n => Ψ ⁻¹' Z (φ n))
        fun n p => (τ (φ n) (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p) := by
  set V := ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) R
  set R' := (1 + R) / 2
  have hR' : R' < R := by simp only [R']; linarith
  have hR1 : 1 < R' := by simp only [R']; linarith
  set W := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R'
  set C := closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) R'
  have hV : IsOpen V := isOpen_ball.prod isOpen_ball
  have hW : IsOpen W := isOpen_ball.prod isOpen_ball
  have hC : IsCompact C := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hWC : W ⊆ C := prod_mono ball_subset_closedBall ball_subset_closedBall
  have hCV : C ⊆ V := prod_mono (closedBall_subset_ball (by norm_num)) (closedBall_subset_ball hR')
  have hWc : closure W ⊆ C := closure_minimal hWC hC.isClosed
  have hU : MapsTo Ψ V (ball 0 1) := fun p hp => mem_ball_zero_iff.2 (h0 p hp).1
  have h2 := exists_eventually_isNearlyStandard_pullbackStructure hV hΨ
    (fun p hp => (h0 p hp).2.1) hC
    ((convex_closedBall _ _).prod (convex_closedBall _ _)) hCV hU hJ (fun n => (hn n).1)
    (fun p hp => (h0 p hp).2.2.2.2.1) fun p hp => (h0 p hp).2.2.2.1
  obtain ⟨hJ2, K₂, hK₂⟩ := h2
  obtain ⟨K₃, δ, hδ, h3⟩ := exists_isThickCurve_comp hV hΨ hi (fun p hp => (h0 p hp).2.1) hU hW
    (hC.of_isClosed_subset isClosed_closure hWc) (hWc.trans hCV) K
  have h4 : ∀ᶠ n in atTop, ∀ p ∈ C ∩ {p | 1 ≤ ‖p.2‖}, Ψ p ∉ Z n :=
    eventually_forall_notMem_of_isCompact (hC.inter_right
      (isClosed_le continuous_const (continuous_norm.comp continuous_snd)))
      (fun p hp => (hΨ.contDiffAt (hV.mem_nhds (hCV hp.1))).continuousAt)
      fun p hp => (h0 p (hCV hp.1)).2.2.2.2.2 hp.2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hK₂.and h4).and (hε0.eventually_lt_const hδ))
  have hn₁ (n : ℕ) := hn₀ (n + n₀) (Nat.le_add_left _ _)
  have h5 (n : ℕ) := h3 (J' (n + n₀)) (pullbackStructure Ψ (J' (n + n₀))) (Z (n + n₀)) (τ (n + n₀))
    (ε (n + n₀)) (hε _) (hn₁ n).2 (hn _).2.1 (hn _).2.2.2
    fun p hp u => fderiv_pullbackStructure (h0 p (hCV (hWC hp))).2.1 u
  set K' := max (max 1 K₂) (max K₃ (|K₃| * K))
  have hK1 : 1 ≤ K' := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : K₂ ≤ K' := (le_max_right _ _).trans (le_max_left _ _)
  have hK3 : K₃ ≤ K' := (le_max_left _ _).trans (le_max_right _ _)
  have hK4 : |K₃| * K ≤ K' := (le_max_right _ _).trans (le_max_right _ _)
  have h6 (n : ℕ) := (h5 n).1.of_le (hε _) hK3
  have h7 (n : ℕ) : ∫ p in W, ‖(τ (n + n₀) (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p)‖ ≤ K' := by
    have h8 : 0 ≤ ∫ p in Ψ '' W, ‖τ (n + n₀) p‖ := integral_nonneg fun _ => norm_nonneg _
    have h9 : ∫ p in Ψ '' W, ‖τ (n + n₀) p‖ ≤ ∫ p in ball 0 1, ‖τ (n + n₀) p‖ :=
      setIntegral_mono_set (IntegrableOn.of_bound measure_ball_lt_top
        ((hn (n + n₀)).2.1.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_ball) _
        (ae_restrict_of_forall_mem measurableSet_ball (hn (n + n₀)).2.1.norm_le)).norm
          (.of_forall fun _ => norm_nonneg _)
            (hU.image_subset.trans' (image_mono (hWC.trans hCV))).eventuallyLE
    refine (h5 n).2.trans (le_trans ?_ hK4)
    exact mul_le_mul (le_abs_self _) (h9.trans (hn _).2.2.1) h8 (abs_nonneg _)
  have hJ3 : TendstoUniformlyOn (fun n => pullbackStructure Ψ (J' (n + n₀))) J₁ atTop W :=
    fun u hu => (tendsto_add_atTop_nat n₀).eventually ((hJ2.mono hWC) u hu)
  have h8 (n : ℕ) (p : ℂ × ℂ) (hp : p ∈ Ψ ⁻¹' Z (n + n₀)) (hp1 : ‖p.1‖ < 2) (hp2 : ‖p.2‖ < R') :
      ‖p.2‖ ≤ 1 := by
    by_contra h9
    exact (hn₁ n).1.2 p ⟨hWC ⟨mem_ball_zero_iff.2 hp1, mem_ball_zero_iff.2 hp2⟩,
      (not_le.1 h9).le⟩ hp
  have hv (p : ℂ × ℂ) (hp : p ∈ W) (z : ℂ) : J₁ p (0, z) = (0, I * z) :=
    (h0 p (hCV (hWC hp))).2.2.1 z
  obtain ⟨N, hN⟩ := exists_frequently_integral_fibre_eq (J := J₁) (K := K') hR1
    (fun p hp => by rw [hv p hp, mul_one]) (fun n => hε (n + n₀))
    (hε0.comp (tendsto_add_atTop_nat n₀)) hJ3 h6 h7 h8
  obtain ⟨φ, hφ, hN⟩ := extraction_of_frequently_atTop hN
  refine ⟨fun n => φ n + n₀, K', R', N, fun a b hab => Nat.add_lt_add_right (hφ hab) _, hR1, hR',
    { one_lt := hR1
      contDiffOn := hJ₁.mono (hWC.trans hCV)
      isNearlyStandard := (hJ₁'.mono (hWC.trans hCV)).of_le hK1
      apply_vertical := hv
      exists_isThickCurve := ⟨fun n => pullbackStructure Ψ (J' (φ n + n₀)),
        fun u hu => hφ.tendsto_atTop.eventually (hJ3 u hu),
          fun n => ⟨((hn₁ (φ n)).1.1.mono hWC).of_le hK2, h6 (φ n)⟩⟩
      pos := fun n => hε _
      tendsto_zero := (hε0.comp (tendsto_add_atTop_nat n₀)).comp hφ.tendsto_atTop
      integral_norm_le := fun n => h7 (φ n)
      norm_snd_le := fun n => h8 (φ n)
      integral_eq := hN }⟩

end EmbeddedContact
