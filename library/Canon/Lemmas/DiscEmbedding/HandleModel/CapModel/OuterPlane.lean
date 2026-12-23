/-
The planar part of the model of a cap.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.KinkFill
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Assembly
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PlanarMoves

/-!
# The planar part of the model of a cap

The disc less the halved parallel subdiscs is carried by a homeomorphism of the plane onto a
slightly smaller disc less the fills of the outlines at given thin places, so that the halved
circles follow the outlines and the rim is only scaled.

## Main definitions

* `DiscEmbedding.CapModel.parallelCentre`, `DiscEmbedding.CapModel.outerDisc`: the planar domain.

## Main results

* `DiscEmbedding.CapModel.exists_outerPlane`: the homeomorphism.
* `DiscEmbedding.CapModel.image_outerDisc`: what it covers.
-/

open Set Metric Function Complex

noncomputable section

namespace DiscEmbedding.CapModel

open StageHandle

/-- The centre of a parallel subdisc. -/
def parallelCentre (N : ℕ) (j : Fin N) : ℂ := (((2 * (j : ℝ) + 1) / N - 1 : ℝ) : ℂ)

/-- The disc less the open halved parallel subdiscs. -/
def outerDisc (N : ℕ) : Set ℂ :=
  closedBall 0 1 ∩ {a | ∀ j, a ∉ parallelDisc N j '' ball 0 (1 / 2)}

variable {N : ℕ}

theorem parallelDisc_eq (j : Fin N) (w : ℂ) :
    parallelDisc N j w = parallelCentre N j + ((2 * N : ℝ))⁻¹ • w := by
  rw [parallelDisc, parallelCentre, Complex.real_smul, div_eq_inv_mul _ ((2 * N : ℝ) : ℂ)]
  push_cast
  rfl

theorem image_half_ball (j : Fin N) :
    parallelDisc N j '' ball 0 (1 / 2) = ball (parallelCentre N j) (4 * N : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < 2 * N := mul_pos two_pos (Nat.cast_pos.2 (Fin.pos j))
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos j).ne'
  ext a
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_eq_norm, parallelDisc_eq, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hn.le)]
    calc (2 * N : ℝ)⁻¹ * ‖w‖ < (2 * N : ℝ)⁻¹ * (1 / 2) :=
          mul_lt_mul_of_pos_left hw (inv_pos.2 hn)
      _ = (4 * N : ℝ)⁻¹ := by field_simp; ring
  · intro ha
    rw [mem_ball, dist_eq_norm] at ha
    refine ⟨(2 * N : ℝ) • (a - parallelCentre N j), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hn.le]
      calc (2 * N : ℝ) * ‖a - parallelCentre N j‖ < (2 * N : ℝ) * (4 * N : ℝ)⁻¹ :=
            mul_lt_mul_of_pos_left ha hn
        _ = 1 / 2 := by field_simp; ring
    · rw [parallelDisc_eq, inv_smul_smul₀ hn.ne', add_sub_cancel]

theorem mem_outerDisc_iff {a : ℂ} :
    a ∈ outerDisc N ↔ ‖a‖ ≤ 1 ∧ ∀ j, (4 * N : ℝ)⁻¹ ≤ ‖a - parallelCentre N j‖ := by
  simp only [outerDisc, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq, image_half_ball,
    mem_ball, dist_eq_norm, not_lt]

theorem isCompact_outerDisc : IsCompact (outerDisc N) := by
  refine (isCompact_closedBall 0 1).inter_right ?_
  simp only [ofPred_forall, image_half_ball]
  exact isClosed_iInter fun j => isOpen_ball.isClosed_compl

/-- A homeomorphism fixed outside a disc keeps the larger closed discs. -/
theorem image_closedBall_of_fixed {h : ℂ ≃ₜ ℂ} {r S : ℝ} (hh : ∀ x, r ≤ ‖x‖ → h x = x)
    (hrS : r ≤ S) : h '' closedBall 0 S = closedBall 0 S := by
  have key : ∀ x, ‖x‖ ≤ S ↔ ‖h x‖ ≤ S := fun x => by
    refine ⟨fun hx => not_lt.1 fun hlt => ?_, fun hx => not_lt.1 fun hlt => ?_⟩
    · have h' := hh _ (hrS.trans hlt.le)
      rw [h.injective h'] at hlt
      linarith
    · rw [hh x (hrS.trans hlt.le)] at hx
      linarith
  ext y
  simp only [mem_image, mem_closedBall_zero_iff]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (key x).1 hx,
    fun hy => ⟨h.symm y, (key _).2 (by rwa [h.apply_symm_apply]), h.apply_symm_apply y⟩⟩

/-- An ellipse about `0` is reached from the circle by a move. -/
theorem exists_ellipseMove {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q ≤ 1) :
    ∃ Q : ℂ ≃ₜ ℂ, (∀ x, 7 ≤ ‖x‖ → Q x = x) ∧ ∀ c, ‖c‖ = 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      Q (s • c) = s • (⟨p * c.re, q * c.im⟩ : ℂ) := by
  set γ : ℂ → ℂ := fun c => ⟨p * c.re, q * c.im⟩ with hγ
  have hne : ∀ c, ‖c‖ = 1 → γ c ≠ 0 := fun c hc h => by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [hγ, Complex.zero_re, Complex.zero_im, mul_eq_zero, hp.ne', hq.ne', false_or]
      at h1 h2
    rw [show c = 0 from Complex.ext h1 h2, norm_zero] at hc
    exact zero_ne_one hc
  have hc' : Continuous γ := by
    have e : γ = fun c => ((p * c.re : ℝ) : ℂ) + ((q * c.im : ℝ) : ℂ) * I := by
      funext c
      apply Complex.ext <;> simp [hγ]
    rw [e]
    fun_prop
  have hdir : ∀ (c : ℂ) (v : ℂ), ‖v‖ = 1 → ∀ t : ℝ, 0 < t → γ c = t • v →
      ‖γ c‖⁻¹ • γ c = v := fun c v hv t ht h => by
    rw [h, norm_smul, hv, mul_one, Real.norm_of_nonneg ht.le, inv_smul_smul₀ ht.ne']
  have hI : circlePoint (1 / 4) = I := by
    rw [circlePoint, show (2 * Real.pi * (1 / 4) : ℝ) = Real.pi / 2 by ring]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have h3 : circlePoint (3 / 4) = -I := by
    rw [show (3 / 4 : ℝ) = 1 / 4 + 1 / 4 + 1 / 4 by norm_num, circlePoint_add, circlePoint_add, hI,
      I_mul_I, neg_one_mul]
  refine exists_homeomorph_star hc'.continuousOn hne (R := 7) (by norm_num) (fun c hc => ?_)
    (fun c hc d hd h => ?_) (t₀ := 0) (t₁ := 1 / 4) (t₂ := 3 / 4) (a₀ := 0) (a₁ := 1 / 4)
    (a₂ := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (hdir _ _ (norm_circlePoint 0) p hp ?_) (hdir _ _ (norm_circlePoint _) q hq ?_)
    (hdir _ _ (norm_circlePoint _) q hq ?_)
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [hγ, abs_mul, abs_of_pos hp, abs_of_pos hq]
    have h1 : |c.re| ≤ 1 := (Complex.abs_re_le_norm c).trans hc.le
    have h2 : |c.im| ≤ 1 := (Complex.abs_im_le_norm c).trans hc.le
    nlinarith
  · rw [mem_sphere_zero_iff_norm] at hc hd
    have h' : ‖γ c‖⁻¹ • γ c = ‖γ d‖⁻¹ • γ d := h
    set k := ‖γ c‖ * ‖γ d‖⁻¹
    have hk : 0 < k := mul_pos (norm_pos_iff.2 (hne c hc)) (inv_pos.2 (norm_pos_iff.2 (hne d hd)))
    have e : γ c = k • γ d := by
      rw [mul_smul, ← h', smul_inv_smul₀ (norm_ne_zero_iff.2 (hne c hc))]
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [hγ, Complex.smul_re, Complex.smul_im, smul_eq_mul] at e1 e2
    have hcd : c = k • d := Complex.ext
      (by rw [Complex.smul_re, smul_eq_mul]; exact mul_left_cancel₀ hp.ne' (by linarith))
      (by rw [Complex.smul_im, smul_eq_mul]; exact mul_left_cancel₀ hq.ne' (by linarith))
    rw [hcd, norm_smul, hd, mul_one, Real.norm_of_nonneg hk.le] at hc
    rw [hcd, hc, one_smul]
  · simp only [hγ, show circlePoint 0 = 1 by simp [circlePoint]]
    apply Complex.ext <;> simp
  · simp only [hγ, hI]
    apply Complex.ext <;> simp
  · simp only [hγ, h3]
    apply Complex.ext <;> simp

/-- **The planar part.** -/
theorem exists_outerPlane (G : Fin N → ℂ ≃ₜ ℂ) {A B δ : ℝ} (hA : 0 < A) (hB : 0 < B) (hδ : 0 < δ)
    (hlin : ∀ j z, ‖z‖ ≤ δ → G j z = G j 0 + ⟨A * z.re, B * z.im⟩)
    (hsep : Pairwise fun i j => Disjoint (G i '' closedBall 0 8) (G j '' closedBall 0 8))
    {M : ℂ ≃ₜ ℂ} {r S : ℝ} (hin : ∀ j, G j '' closedBall 0 8 ⊆ ball 0 r)
    (hM : ∀ x, r ≤ ‖x‖ → M x = x) (hr : r ≤ S) (hS : 0 < S) :
    ∃ Ψ : ℂ ≃ₜ ℂ, (∀ a, ‖a‖ = 1 → Ψ a = S • a) ∧ Ψ '' closedBall 0 1 = closedBall 0 S ∧
      ∀ j c, ‖c‖ = 1 → ∀ s ∈ Icc (0 : ℝ) 1,
        Ψ (parallelDisc N j ((s / 2) • c)) = M (G j (s • kinkOutline c)) := by
  classical
  set r' := min A B * min δ 1 / 6 with hr'
  have hr0 : 0 < r' := div_pos (mul_pos (lt_min hA hB) (lt_min hδ one_pos)) (by norm_num)
  have hpA : ∀ {X : ℝ}, (X = A ∨ X = B) → r' / X ≤ min δ 1 / 6 := fun {X} hX => by
    have h0 : 0 < X := by rcases hX with rfl | rfl <;> assumption
    rw [div_le_iff₀ h0, hr']
    have : min A B ≤ X := by rcases hX with rfl | rfl <;> simp
    nlinarith [lt_min hδ one_pos]
  set D : ℂ → ℂ := fun w => ⟨r' / A * w.re, r' / B * w.im⟩
  have hD : ∀ w : ℂ, ‖w‖ ≤ 3 → ‖D w‖ ≤ min δ 1 := fun w hw => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [D, abs_mul, abs_of_pos (div_pos hr0 hA), abs_of_pos (div_pos hr0 hB)]
    have h1 := (Complex.abs_re_le_norm w).trans hw
    have h2 := (Complex.abs_im_le_norm w).trans hw
    nlinarith [hpA (Or.inl rfl), hpA (Or.inr rfl), div_pos hr0 hA, div_pos hr0 hB, abs_nonneg w.re,
      abs_nonneg w.im]
  have hGD : ∀ j w, ‖w‖ ≤ 3 → G j (D w) = G j 0 + r' • w := fun j w hw => by
    rw [hlin j _ ((hD w hw).trans (min_le_left _ _))]
    congr 1
    apply Complex.ext <;> simp only [D, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> field_simp
  have hball : ∀ j w, ‖w‖ ≤ 3 → G j 0 + r' • w ∈ G j '' closedBall 0 8 := fun j w hw =>
    ⟨D w, mem_closedBall_zero_iff.2 ((hD w hw).trans ((min_le_right _ _).trans (by norm_num))),
      hGD j w hw⟩
  -- round discs at the places, read in the smaller disc
  have hscale : ∀ j, ∀ x ∈ closedBall (S⁻¹ • G j 0) (3 * r' / S), S • x ∈ G j '' closedBall 0 8 :=
    fun j x hx => by
      rw [mem_closedBall, dist_eq_norm] at hx
      have e : S • x = G j 0 + r' • (r'⁻¹ • (S • x - G j 0)) := by
        rw [smul_inv_smul₀ hr0.ne', add_sub_cancel]
      rw [e]
      refine hball j _ ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0]
      calc ‖S • x - G j 0‖ = ‖S • (x - S⁻¹ • G j 0)‖ := by rw [smul_sub, smul_inv_smul₀ hS.ne']
        _ = S * ‖x - S⁻¹ • G j 0‖ := by rw [norm_smul, Real.norm_of_nonneg hS.le]
        _ ≤ S * (3 * r' / S) := mul_le_mul_of_nonneg_left hx hS.le
        _ = r' * 3 := by field_simp
  obtain ⟨P₀, hP₀, hP₀'⟩ := exists_homeomorph_parallelDisc (n := N)
    (p := fun j => S⁻¹ • G j 0) (a := fun _ => 3 * r' / S) (fun _ => by positivity)
    (fun i j hij => disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 (hsep hij) (hscale i x hx) (hscale j x hx'))
    (fun j x hx => by
      have := mem_ball_zero_iff.1 (hin j (hscale j x hx))
      rw [norm_smul, Real.norm_of_nonneg hS.le] at this
      rw [mem_ball_zero_iff]
      nlinarith)
  obtain ⟨Qd, hQd, hQd'⟩ := exists_ellipseMove (div_pos hr0 hA) (div_pos hr0 hB) (by
    linarith [hpA (Or.inl rfl), hpA (Or.inr rfl), min_le_right δ 1])
  obtain ⟨Qo, hQo, hQo', -⟩ := exists_outlineMove
  obtain ⟨E, hE, hE'⟩ := StageEmbedding.exists_homeomorph_combine
    (A := fun j => G j '' closedBall 0 8) hsep
    (fun j => ((G j).symm.trans (Qd.symm.trans Qo)).trans (G j)) fun j y hy => by
      have h8 : 8 < ‖(G j).symm y‖ := not_le.1 fun h =>
        hy ⟨_, mem_closedBall_zero_iff.2 h, (G j).apply_symm_apply y⟩
      have e : Qd.symm ((G j).symm y) = (G j).symm y := by
        rw [Qd.symm_apply_eq, hQd _ (by linarith)]
      simp only [Homeomorph.trans_apply, e, hQo _ (show 7 ≤ ‖(G j).symm y‖ by linarith),
        Homeomorph.apply_symm_apply]
  have hEr : ∀ x, r ≤ ‖x‖ → E x = x := fun x hx => hE x fun j hj => by
    linarith [mem_ball_zero_iff.1 (hin j hj)]
  refine ⟨((P₀.trans (Homeomorph.smulOfNeZero S hS.ne')).trans E).trans M, fun a ha => ?_, ?_,
    fun j c hc s hs => ?_⟩
  · simp only [Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, hP₀ a ha.ge]
    have hn : r ≤ ‖S • a‖ := by rwa [norm_smul, ha, mul_one, Real.norm_of_nonneg hS.le]
    rw [hEr _ hn, hM _ hn]
  · show (M ∘ E ∘ (Homeomorph.smulOfNeZero S hS.ne' : ℂ → ℂ) ∘ P₀) '' closedBall 0 1 = _
    rw [image_comp, image_comp, image_comp, image_closedBall_of_fixed hP₀ le_rfl]
    have e : (Homeomorph.smulOfNeZero S hS.ne' : ℂ → ℂ) '' closedBall 0 1 = closedBall 0 S := by
      have := smul_unitClosedBall (E := ℂ) S
      rw [← image_smul, Real.norm_of_nonneg hS.le] at this
      exact this
    rw [e, image_closedBall_of_fixed hEr hr, image_closedBall_of_fixed hM hr]
  · have hn : ‖(s / 3) • c‖ ≤ 1 := by
      rw [norm_smul, hc, mul_one, Real.norm_of_nonneg (by linarith [hs.1])]
      linarith [hs.2]
    have h1 : P₀ (parallelDisc N j ((s / 2) • c)) = S⁻¹ • G j 0 + (r' / S * s) • c := by
      rw [show (s / 2) • c = (3 / 2 : ℝ) • (s / 3) • c by rw [smul_smul]; congr 1; ring,
        hP₀' j _ hn, smul_smul]
      congr 2
      ring
    have h2 : S • P₀ (parallelDisc N j ((s / 2) • c)) = G j (D (s • c)) := by
      rw [h1, hGD j _ (by rw [norm_smul, hc, mul_one, Real.norm_of_nonneg hs.1]; linarith [hs.2]),
        smul_add, smul_inv_smul₀ hS.ne', smul_smul, smul_smul]
      congr 2
      field_simp
    have h3 : Qd.symm (D (s • c)) = s • c := by
      rw [Qd.symm_apply_eq, hQd' c hc s hs]
      apply Complex.ext <;> simp only [D, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring
    simp only [Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, h2]
    rw [hE' j (G j (D (s • c))) (mem_image_of_mem _ (mem_closedBall_zero_iff.2
      ((hD _ (by rw [norm_smul, hc, mul_one, Real.norm_of_nonneg hs.1]; linarith [hs.2])).trans
        ((min_le_right _ _).trans (by norm_num)))))]
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, h3, hQo' c hc s hs]

/-- **The planar part covers the disc less the fills.** -/
theorem image_outerDisc {G : Fin N → ℂ ≃ₜ ℂ} {M Ψ : ℂ ≃ₜ ℂ} {S : ℝ}
    (hball : Ψ '' closedBall 0 1 = closedBall 0 S)
    (hhole : ∀ j c, ‖c‖ = 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      Ψ (parallelDisc N j ((s / 2) • c)) = M (G j (s • kinkOutline c))) :
    Ψ '' outerDisc N = closedBall 0 S \ ⋃ j, M '' (G j '' kinkFill) := by
  have hj : ∀ j, Ψ '' (parallelDisc N j '' ball 0 (1 / 2)) = M '' (G j '' kinkFill) := fun j => by
    ext y
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [mem_ball_zero_iff] at hw
      rcases eq_or_ne w 0 with rfl | hw0
      · have := hhole j 1 norm_one 0 ⟨le_rfl, zero_le_one⟩
        rw [zero_div, zero_smul, zero_smul] at this
        exact ⟨G j 0, ⟨0, ⟨0, ⟨le_rfl, one_pos⟩, 1, norm_one, by simp⟩, rfl⟩, this.symm⟩
      · have hc : ‖‖w‖⁻¹ • w‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
        have := hhole j _ hc (2 * ‖w‖) ⟨by positivity, by linarith⟩
        rw [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ)), smul_inv_smul₀ (norm_ne_zero_iff.2 hw0)]
          at this
        exact ⟨_, ⟨_, ⟨2 * ‖w‖, ⟨by positivity, by linarith⟩, _, hc, rfl⟩, rfl⟩, this.symm⟩
    · rintro ⟨_, ⟨_, ⟨s, ⟨h0, h1⟩, c, hc, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨(s / 2) • c, ?_, rfl⟩, hhole j c hc s ⟨h0, h1.le⟩⟩
      rw [mem_ball_zero_iff, norm_smul, hc, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
  rw [show outerDisc N = closedBall 0 1 \ ⋃ j, parallelDisc N j '' ball 0 (1 / 2) by
    ext a; simp [outerDisc], image_sdiff Ψ.injective, image_iUnion, hball]
  simp only [hj]

end DiscEmbedding.CapModel
