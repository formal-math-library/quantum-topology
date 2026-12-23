/-
Many-valued holomorphic functions are unions of holomorphic discs.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Coverings
import Canon.Lemmas.EmbeddedContact.ManyValued.Isolated
import Canon.Lemmas.EmbeddedContact.ManyValued.Parameter
import Canon.Lemmas.EmbeddedContact.ManyValued.PowerMap

/-!
# Branches are holomorphic discs

The graph of a holomorphic function with several values is, near each point, a union of finitely
many holomorphic discs which meet at most in the point.

## Main results

* `EmbeddedContact.IsManyValued.exists_discs`: this statement.
-/

open Complex MeasureTheory Metric Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

/-- The graph over a covering is nowhere vertical off the centre. -/
theorem fst_fderiv_ne_zero {x₀ : ℂ} {d : ℕ} (hd : 0 < d) {f χ : ℂ → ℂ} {ζ : ℂ} (h0 : χ ζ ≠ 0)
    (hχ : ContinuousAt χ ζ) (hf : DifferentiableAt ℝ f (χ ζ))
    (hF : DifferentiableAt ℝ (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) ζ) {v : ℂ}
    (hv : fderiv ℝ (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) ζ v ≠ 0) :
    (fderiv ℝ (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) ζ v).1 ≠ 0 := by
  intro h1
  obtain ⟨r, F, W, -, hF', hW, hxW, -, -, hFx, -⟩ :=
    exists_smooth_root hd.ne' h0 univ_mem univ_mem
  have h2 : (fun ζ => f (χ ζ)) =ᶠ[𝓝 ζ] (fun x => f (F (x - x₀))) ∘ fun ζ => x₀ + χ ζ ^ d := by
    filter_upwards [hχ (hW.mem_nhds hxW)] with ζ' hζ'
    simp [(hFx _ hζ').2.2]
  have h3 : DifferentiableAt ℝ (fun x => f (F (x - x₀))) (x₀ + χ ζ ^ d) := by
    refine DifferentiableAt.comp (g := f) _ ?_ ?_
    · rwa [add_sub_cancel_left, (hFx _ hxW).2.2]
    · exact (hF'.differentiable (by simp)).differentiableAt.comp _ (differentiableAt_id.sub_const _)
  have h4 : fderiv ℝ (fun ζ => f (χ ζ)) ζ v =
      fderiv ℝ (fun x => f (F (x - x₀))) (x₀ + χ ζ ^ d)
        (fderiv ℝ (fun ζ => x₀ + χ ζ ^ d) ζ v) := by
    rw [h2.fderiv_eq, fderiv_comp ζ h3 hF.fst]
    rfl
  have h5 := hF.fst.fderiv_prodMk hF.snd
  simp only at h5
  rw [h5] at hv h1
  refine hv (Prod.ext h1 (h4.trans ?_))
  exact (congrArg _ h1).trans (map_zero _)

variable {N : ℕ} {K K₀ : ℝ} {g : ℂ → ℝ} {a b : ℂ → ℂ → ℂ →L[ℝ] ℂ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- **Branches are holomorphic discs.** -/
theorem IsManyValued.exists_discs (h : IsManyValued K (ball 0 1) g a b y y')
    (hJ : ContDiffOn ℝ ∞ J (ball 0 1 ×ˢ ball 0 1))
    (hK : IsNearlyStandard J K₀ (ball 0 1 ×ˢ ball 0 1))
    (hv : ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1, ∀ z, J p (0, z) = (0, I * z))
    (hab : ∀ x z v, ‖x‖ < 1 → ‖z‖ < 1 → J (x, z) (v, 0) = (a x z v, b x z v))
    (hy : ∀ x, ‖x‖ < 1 → ∀ i, ‖y x i‖ < 1) {x₀ : ℂ} (hx₀ : ‖x₀‖ < 1) (z₀ : ℂ) :
    ∃ (l : ℕ) (F : Fin l → ℂ → ℂ × ℂ) (k : Fin l → ℕ),
      (∀ j, 0 < k j ∧ F j 0 = (x₀, z₀) ∧ ContDiffOn ℝ ∞ (F j) (ball 0 1) ∧ ∀ ζ ∈ ball (0 : ℂ) 1,
        F j ζ ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ∧
        fderiv ℝ (F j) ζ I = J (F j ζ) (fderiv ℝ (F j) ζ 1) ∧
        (ζ ≠ 0 → (F j ζ).1 ≠ x₀ ∧ (fderiv ℝ (F j) ζ 1).1 ≠ 0 ∧
          Nat.card {i // y (F j ζ).1 i = (F j ζ).2} = k j)) ∧
      InjOn (fun q : Fin l × ℂ => F q.1 q.2) {q | q.2 ∈ ball 0 1 \ {0}} ∧
      ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ p in 𝓝 (x₀, z₀), (∃ i, y p.1 i = p.2) → ∃ j, ∃ ζ ∈ U, F j ζ = p := by
  have hW : IsOpen (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := isOpen_ball.prod isOpen_ball
  have ha' : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => a p.1 p.2) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := by
    refine ((contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℂ ℂ)).clm_comp (hJ.clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inl ℝ ℂ ℂ)))).congr fun p hp => ?_
    exact ContinuousLinearMap.ext fun v => (congrArg Prod.fst (hab p.1 p.2 v
      (mem_ball_zero_iff.1 hp.1) (mem_ball_zero_iff.1 hp.2))).symm
  have hb' : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => b p.1 p.2) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := by
    refine ((contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℂ ℂ)).clm_comp (hJ.clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inl ℝ ℂ ℂ)))).congr fun p hp => ?_
    exact ContinuousLinearMap.ext fun v => (congrArg Prod.snd (hab p.1 p.2 v
      (mem_ball_zero_iff.1 hp.1) (mem_ball_zero_iff.1 hp.2))).symm
  have hyW (x : ℂ) (hx : x ∈ ball (0 : ℂ) 1) (i : Fin N) :
      (x, y x i) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 :=
    ⟨hx, mem_ball_zero_iff.2 (hy x (mem_ball_zero_iff.1 hx) i)⟩
  have hx₀' : x₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hx₀
  obtain ⟨n, hn⟩ := h.exists_forall_ncard_eq isOpen_ball hx₀'
  obtain ⟨ρ, hρ, l, d, k, f, hinj, hcov, hf⟩ :=
    h.exists_branches isOpen_ball hW ha' hb' hyW hx₀' hn
  -- the branches have values of the function
  have hval (j : Fin l) (t : ℂ) (ht : t ∈ ball (0 : ℂ) ρ) : ∃ i, y (x₀ + t ^ d j) i = f j t := by
    obtain ⟨hd, hk, -, -, -, ⟨i, hi⟩, hft⟩ := hf j
    rcases eq_or_ne t 0 with rfl | ht0
    · exact ⟨i, by rw [zero_pow hd.ne', add_zero, hi]⟩
    · have h1 := (hft t ⟨ht, ht0⟩).2.1
      by_contra h2
      push Not at h2
      have : IsEmpty {i // y (x₀ + t ^ d j) i = f j t} := ⟨fun i => h2 i i.2⟩
      rw [Nat.card_of_isEmpty] at h1
      omega
  have hmem (j : Fin l) (t : ℂ) (ht : t ∈ ball (0 : ℂ) ρ) :
      (x₀ + t ^ d j, f j t) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := by
    have hx : x₀ + t ^ d j ∈ ball (0 : ℂ) 1 := by
      rcases eq_or_ne t 0 with rfl | ht0
      · rwa [zero_pow (hf j).1.ne', add_zero]
      · exact ((hf j).2.2.2.2.2.2 t ⟨ht, ht0⟩).1
    obtain ⟨i, hi⟩ := hval j t ht
    exact hi ▸ hyW _ hx i
  have hpar (j : Fin l) := exists_holomorphic_parameter hW hJ hK hv hρ (hf j).1 (hf j).2.2.1
    (hf j).2.2.2.1 (hf j).2.2.2.2.1 (hmem j) fun t ht v => by
      have h1 := hmem j t ht.1
      have hp : (d j : ℂ) * t ^ (d j - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (hf j).1.ne') (pow_ne_zero _ ht.2)
      refine ⟨a (x₀ + t ^ d j) (f j t) (d j * t ^ (d j - 1) * v) / (d j * t ^ (d j - 1)), ?_⟩
      have h2 := ((hf j).2.2.2.2.2.2 t ht).2.2 v
        (a (x₀ + t ^ d j) (f j t) (d j * t ^ (d j - 1) * v) / (d j * t ^ (d j - 1)))
        (mul_div_cancel₀ _ hp).symm
      have h3 : ((d j * t ^ (d j - 1) * v, fderiv ℝ (f j) t v) : ℂ × ℂ) =
          (d j * t ^ (d j - 1) * v, 0) + (0, fderiv ℝ (f j) t v) := by simp
      rw [h3, map_add, hab _ _ _ (mem_ball_zero_iff.1 h1.1) (mem_ball_zero_iff.1 h1.2), hv _ h1, h2,
        mul_div_cancel₀ _ hp]
      exact Prod.ext (add_zero _) (add_comm _ _)
  choose χ hχc hχi hχ0 hχm hχo hχs hχ using hpar
  classical
  let e := Fintype.equivFin {j // f j 0 = z₀}
  refine ⟨Fintype.card {j // f j 0 = z₀}, fun j ζ => (x₀ + χ (e.symm j) ζ ^ d (e.symm j),
    f (e.symm j) (χ (e.symm j) ζ)), fun j => k (e.symm j), fun j => ⟨(hf _).2.1, ?_, hχs _,
      fun ζ hζ => ⟨hmem _ _ (hχm _ hζ), (hχ _ ζ hζ).2, fun hζ0 => ?_⟩⟩, ?_, fun U hU => ?_⟩
  · simp only [hχ0]
    rw [zero_pow (hf _).1.ne', add_zero, (e.symm j).2]
  · have h0 : χ (e.symm j) ζ ≠ 0 := fun h0 => hζ0
      (hχi _ hζ (mem_ball_self one_pos) (h0.trans (hχ0 _).symm))
    have h1 := (hf (e.symm j)).2.2.2.2.2.2 _ ⟨hχm _ hζ, h0⟩
    refine ⟨fun h2 => h0 (pow_eq_zero_iff (hf (e.symm j)).1.ne' |>.1 (by simpa using h2)), ?_,
      h1.2.1⟩
    refine fst_fderiv_ne_zero (hf _).1 h0 ((hχc _).continuousAt (isOpen_ball.mem_nhds hζ)) ?_ ?_
      ((hχ _ ζ hζ).1 hζ0)
    · exact ((hf (e.symm j)).2.2.2.1.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
        ⟨hχm _ hζ, h0⟩)).differentiableAt (by simp)
    · exact ((hχs _).contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by simp)
  · rintro ⟨i, ζ⟩ hζ ⟨j, ξ⟩ hξ hij
    have h0 (i) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1 \ {0}) : χ i ζ ∈ ball (0 : ℂ) ρ \ {0} :=
      ⟨hχm _ hζ.1, fun h0 => hζ.2 (hχi _ hζ.1 (mem_ball_self one_pos) (h0.trans (hχ0 _).symm))⟩
    have h1 := hinj (x₁ := (↑(e.symm i), χ (e.symm i) ζ)) (h0 _ _ hζ)
      (x₂ := (↑(e.symm j), χ (e.symm j) ξ)) (h0 _ _ hξ) hij
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    obtain rfl : i = j := e.symm.injective (Subtype.ext h2)
    exact Prod.ext rfl (hχi _ hζ.1 hξ.1 h3)
  -- points with values near `z₀`
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0, (∀ j, f j 0 ≠ z₀ → 2 * η < ‖f j 0 - z₀‖) ∧
      ∀ i, y x₀ i ≠ z₀ → 2 * η < ‖y x₀ i - z₀‖ := by
    have h1 (w : ℂ) : ∀ᶠ η in 𝓝[>] (0 : ℝ), w ≠ z₀ → 2 * η < ‖w - z₀‖ := by
      by_cases hw : w = z₀
      · exact .of_forall fun η h => (h hw).elim
      · have h2 : Tendsto (fun η : ℝ => 2 * η) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
        exact nhdsWithin_le_nhds ((h2.eventually_lt_const (by simpa [sub_eq_zero] using hw)).mono
          fun η h _ => h)
    obtain ⟨η, h2, h3, h4⟩ := (eventually_mem_nhdsWithin.and
      ((eventually_all.2 fun j => h1 (f j 0)).and (eventually_all.2 fun i => h1 (y x₀ i)))).exists
    exact ⟨η, h2, h3, h4⟩
  have hnear : ∀ᶠ x in 𝓝[≠] x₀, ∀ i, ‖y x i - z₀‖ < η → ∃ j, f j 0 = z₀ ∧
      ∃ ζ ∈ U, x₀ + χ j ζ ^ d j = x ∧ f j (χ j ζ) = y x i := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, t ∈ χ j '' U ∧ ‖f j t - f j 0‖ < η :=
      eventually_all.2 fun j =>
        Filter.inter_mem (hχo j U hU) (((hf j).2.2.1.continuousAt (ball_mem_nhds 0 hρ)).eventually
          (ball_mem_nhds (f j 0) hη) |>.mono fun t ht => mem_ball_iff_norm.1 ht)
    obtain ⟨s, hs, hs1⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h2 : ∀ᶠ x in 𝓝[≠] x₀, ∀ j, ‖x - x₀‖ < s ^ d j := nhdsWithin_le_nhds (eventually_all.2
      fun j => mem_of_superset (ball_mem_nhds x₀ (pow_pos hs (d j)))
        fun x hx => mem_ball_iff_norm.1 hx)
    filter_upwards [hcov, h2] with x h3 h4 i hi
    obtain ⟨j, t, ht, htx, hty⟩ := h3 i
    have h5 : ‖t‖ < s := by
      have := h4 j
      rw [← htx, add_sub_cancel_left, norm_pow] at this
      exact lt_of_pow_lt_pow_left₀ _ hs.le this
    obtain ⟨⟨ζ, hζ, hζt⟩, h6⟩ := hs1 t (mem_ball_zero_iff.2 h5) j
    refine ⟨j, ?_, ζ, hζ, hζt ▸ htx, hζt ▸ hty⟩
    by_contra h7
    have h8 := norm_sub_le_norm_sub_add_norm_sub (f j 0) (f j t) z₀
    rw [norm_sub_rev (f j 0) (f j t), hty] at h8
    rw [hty] at h6
    linarith [hη1 j h7]
  -- a branch through the centre
  have hcentre (i : Fin N) (hi : y x₀ i = z₀) : ∃ j, f j 0 = z₀ := by
    have h1 := (h.continuousOn (fun z => (max 0 (1 - ‖z - z₀‖ / η) : ℝ)) (by fun_prop)).continuousAt
      (isOpen_ball.mem_nhds hx₀')
    have h2 : ∀ᶠ x in 𝓝 x₀, ∃ i, ‖y x i - z₀‖ < η := by
      have h3 : ∑ i, ((max 0 (1 - ‖y x₀ i - z₀‖ / η) : ℝ) : ℂ) ≠ 0 := by
        rw [← ofReal_sum, ofReal_ne_zero]
        refine (Finset.sum_pos' (fun _ _ => le_max_left _ _) ⟨i, Finset.mem_univ i, ?_⟩).ne'
        simp [hi]
      filter_upwards [h1.eventually_ne h3] with x hx
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      refine ⟨i, ?_⟩
      by_contra h4
      refine hi ?_
      rw [max_eq_left (sub_nonpos.2 ((one_le_div hη).2 (not_lt.1 h4))), ofReal_zero]
    obtain ⟨x, ⟨i, hi⟩, hx⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and hnear).exists
    obtain ⟨j, hj, -⟩ := hx i hi
    exact ⟨j, hj⟩
  have h1 : ∀ᶠ p in 𝓝 (x₀, z₀), p.1 ≠ x₀ → ∀ i, ‖y p.1 i - z₀‖ < η → ∃ j, f j 0 = z₀ ∧
      ∃ ζ ∈ U, x₀ + χ j ζ ^ d j = p.1 ∧ f j (χ j ζ) = y p.1 i :=
    (continuous_fst.tendsto (x₀, z₀)).eventually (eventually_nhdsWithin_iff.1 hnear)
  have h2 : ∀ᶠ p in 𝓝 (x₀, z₀), ‖p.2 - z₀‖ < η :=
    (continuous_snd.tendsto (x₀, z₀)).eventually
      (mem_of_superset (ball_mem_nhds z₀ hη) fun z hz => mem_ball_iff_norm.1 hz)
  filter_upwards [h1, h2] with p h3 h4
  rintro ⟨i, hi⟩
  by_cases hp : p.1 = x₀
  · have h5 : y x₀ i = z₀ := by
      by_contra h5
      have := hη2 i h5
      rw [← hp, hi] at this
      linarith
    obtain ⟨j, hj⟩ := hcentre i h5
    refine ⟨e ⟨j, hj⟩, 0, mem_of_mem_nhds hU, Prod.ext ?_ ?_⟩
    · simp [hχ0, (hf j).1.ne', hp]
    · simp [hχ0, hj, ← hi, hp, h5]
  · obtain ⟨j, hj, ζ, hζ, h5, h6⟩ := h3 hp i (hi ▸ h4)
    refine ⟨e ⟨j, hj⟩, ζ, hζ, Prod.ext ?_ ?_⟩
    · simp [h5]
    · simp [h6, hi]

end EmbeddedContact
