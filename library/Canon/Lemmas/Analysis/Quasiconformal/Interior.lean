import Canon.Lemmas.Analysis.Quasiconformal.Distortion

/-!
# Quasisymmetry in the interior and the inverse map

A quasiconformal embedding is quasisymmetric on balls well inside its domain, with constants that
depend only on the dimension, the eccentricity bound almost everywhere and the ratio of the radii.
By a packing argument its inverse has bounded eccentricity with such a constant too, so it is again
a quasiconformal embedding.

## Main results

* `Quasiconformal.exists_threePoint_bound`
* `Quasiconformal.exists_inverse_isEmbeddingOn`
-/

open Set Metric Filter MeasureTheory Module Function
open scoped Topology ENNReal NNReal

noncomputable section

namespace Quasiconformal

variable {E : Type*} [NormedAddCommGroup E]

/-- The inverse of an embedding on its image. -/
def inverseOn (f : E → E) (U : Set E) : E → E := invFunOn f U

/-- The inverse undoes the embedding. -/
theorem IsEmbeddingOn.inverseOn_apply {f : E → E} {U : Set E} (hf : IsEmbeddingOn f U) {x : E}
    (hx : x ∈ U) : inverseOn f U (f x) = x :=
  hf.injOn.leftInvOn_invFunOn hx

/-- The image of a set of values under the inverse. -/
theorem IsEmbeddingOn.image_inverseOn {f : E → E} {U V : Set E} (hf : IsEmbeddingOn f U)
    (hV : V ⊆ f '' U) : inverseOn f U '' V = U ∩ f ⁻¹' V := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hV hw
    rw [hf.inverseOn_apply ha]
    exact ⟨ha, hw⟩
  · rintro ⟨hx, hxV⟩
    exact ⟨f x, hxV, hf.inverseOn_apply hx⟩

/-- The inverse is continuous, the embedding being open. -/
theorem IsEmbeddingOn.continuousOn_inverseOn {f : E → E} {U : Set E} (hf : IsEmbeddingOn f U) :
    ContinuousOn (inverseOn f U) (f '' U) := by
  refine continuousOn_iff'.2 fun V hV => ⟨f '' (U ∩ V),
    hf.isOpen_image _ inter_subset_left (hf.isOpen.inter hV), ?_⟩
  ext w
  constructor
  · rintro ⟨hwV, a, ha, rfl⟩
    rw [mem_preimage, hf.inverseOn_apply ha] at hwV
    exact ⟨⟨a, ⟨ha, hwV⟩, rfl⟩, a, ha, rfl⟩
  · rintro ⟨⟨a, ⟨ha, haV⟩, rfl⟩, hw⟩
    exact ⟨by rwa [mem_preimage, hf.inverseOn_apply ha], hw⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A segment issuing from an image point lifts inside a closed ball until it ends or until it
meets the sphere. -/
theorem IsEmbeddingOn.exists_segment_lift {f : E → E} {U : Set E} (hf : IsEmbeddingOn f U)
    {x₀ a : E} {R : ℝ} (hsub : closedBall x₀ R ⊆ U) (ha : a ∈ ball x₀ R) (w : E) :
    ∃ S ⊆ closedBall x₀ R, IsPreconnected S ∧ a ∈ S ∧ (∀ x ∈ S, f x ∈ segment ℝ (f a) w) ∧
      ((∃ b ∈ S, f b = w) ∨ ∃ b ∈ S, dist b x₀ = R) := by
  set γ : ℝ → E := ⇑(AffineMap.lineMap (k := ℝ) (f a) w)
  have hγ : Continuous γ := AffineMap.lineMap_continuous
  have hbU : ball x₀ R ⊆ U := ball_subset_closedBall.trans hsub
  have hopen : IsOpen (f '' ball x₀ R) := hf.isOpen_image _ hbU isOpen_ball
  have mk : ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc 0 t, γ s ∈ f '' closedBall x₀ R) →
      ∃ S ⊆ closedBall x₀ R, IsPreconnected S ∧ a ∈ S ∧ (∀ x ∈ S, f x ∈ segment ℝ (f a) w) ∧
        inverseOn f U (γ t) ∈ S := by
    intro t ht hs
    refine ⟨inverseOn f U '' (γ '' Icc 0 t), ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨_, ⟨s, hsI, rfl⟩, rfl⟩
      obtain ⟨x, hx, hxe⟩ := hs s hsI
      rw [← hxe]
      exact (hf.inverseOn_apply (hsub hx)).symm ▸ hx
    · refine (isPreconnected_Icc.image _ hγ.continuousOn).image _
        (hf.continuousOn_inverseOn.mono ?_)
      rintro _ ⟨s, hsI, rfl⟩
      exact image_mono hsub (hs s hsI)
    · exact ⟨γ 0, ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩,
        by simp only [γ, AffineMap.lineMap_apply_zero]; exact hf.inverseOn_apply (hbU ha)⟩
    · rintro _ ⟨_, ⟨s, hsI, rfl⟩, rfl⟩
      obtain ⟨x, hx, hxe⟩ := hs s hsI
      rw [← hxe, hf.inverseOn_apply (hsub hx), hxe, segment_eq_image_lineMap]
      exact ⟨s, ⟨hsI.1, hsI.2.trans ht.2⟩, rfl⟩
    · exact ⟨γ t, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩, rfl⟩
  set A := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ f '' ball x₀ R}
  rcases A.eq_empty_or_nonempty with hA | hA
  · have hall : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ f '' ball x₀ R := fun s hs => by
      by_contra h
      exact (hA ▸ (show s ∈ A from ⟨hs, h⟩) : s ∈ (∅ : Set ℝ))
    obtain ⟨S, hS, hSc, haS, hSseg, hgS⟩ := mk 1 (right_mem_Icc.2 zero_le_one) fun s hs =>
      image_mono ball_subset_closedBall (hall s hs)
    refine ⟨S, hS, hSc, haS, hSseg, Or.inl ⟨_, hgS, ?_⟩⟩
    obtain ⟨x, hx, hxe⟩ := hall 1 (right_mem_Icc.2 zero_le_one)
    rw [← hxe, hf.inverseOn_apply (hbU hx), hxe]
    exact AffineMap.lineMap_apply_one _ _
  · have hAc : IsClosed A := isClosed_Icc.inter (hopen.isClosed_compl.preimage hγ)
    set t := sInf A
    have hbdd : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
    have htA : t ∈ A := hAc.csInf_mem hA hbdd
    have h0 : γ 0 ∈ f '' ball x₀ R := ⟨a, ha, (AffineMap.lineMap_apply_zero _ _).symm⟩
    have ht0 : 0 < t := htA.1.1.lt_of_ne fun h => htA.2 (h ▸ h0)
    have hlt : ∀ s ∈ Ico 0 t, γ s ∈ f '' ball x₀ R := fun s hs => by
      by_contra h
      exact hs.2.not_ge (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans htA.1.2⟩, h⟩)
    have hle : ∀ s ∈ Icc 0 t, γ s ∈ f '' closedBall x₀ R := fun s hs => by
      have hcl : IsClosed (γ ⁻¹' (f '' closedBall x₀ R)) :=
        ((isCompact_closedBall x₀ R).image_of_continuousOn
          (hf.continuousOn.mono hsub)).isClosed.preimage hγ
      have h := closure_minimal (t := γ ⁻¹' (f '' closedBall x₀ R))
        (fun s hs => image_mono ball_subset_closedBall (hlt s hs)) hcl
      rw [closure_Ico ht0.ne] at h
      exact h hs
    obtain ⟨S, hS, hSc, haS, hSseg, hgS⟩ := mk t htA.1 hle
    refine ⟨S, hS, hSc, haS, hSseg, Or.inr ⟨_, hgS, ?_⟩⟩
    obtain ⟨x, hx, hxe⟩ := hle t (right_mem_Icc.2 htA.1.1)
    rw [← hxe, hf.inverseOn_apply (hsub hx)]
    exact le_antisymm (mem_closedBall.1 hx) (not_lt.1 fun h => htA.2 ⟨x, h, hxe⟩)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Quasisymmetry on balls inside the domain**, with a constant that depends only on the
dimension, the eccentricity bound almost everywhere and the ratio. -/
theorem exists_threePoint_bound (hn : 2 ≤ finrank ℝ E) (K : ℝ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {f : E → E} {U : Set E}, IsEmbeddingOn f U →
      (∀ᵐ x ∂μ, x ∈ U → DistortionAt f K x) → ∀ {x₀ x z : E},
      dist x x₀ ≤ M * dist z x₀ → closedBall x₀ (3 * M * dist z x₀) ⊆ U →
      dist (f x) (f x₀) ≤ H * dist (f z) (f x₀) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨H, hH, hsep⟩ := exists_separation_bound μ hn (δ := 1 / (3 * M)) K one_pos le_rfl
    (by positivity)
  refine ⟨H, hH, fun {f U} hf hfK {x₀ x z} hx hsub => ?_⟩
  rcases eq_or_ne x x₀ with rfl | hxne
  · rw [dist_self]; positivity
  set d := dist z x₀
  have hd : 0 < d := pos_of_mul_pos_right ((dist_pos.2 hxne).trans_le hx) hM0.le
  have hdR : d < 2 * M * d := by nlinarith
  have h2 : closedBall x₀ (2 * M * d) ⊆ U :=
    (closedBall_subset_closedBall (by nlinarith)).trans hsub
  have hzU : z ∈ U := h2 (mem_closedBall.2 hdR.le)
  have hx₀U : x₀ ∈ U := h2 (mem_closedBall_self (by positivity))
  have hxU : x ∈ U := h2 (mem_closedBall.2 (by nlinarith))
  have hl : 0 < dist (f z) (f x₀) :=
    dist_pos.2 (hf.injOn.ne hzU hx₀U (dist_pos.1 hd))
  have hL : 0 < dist (f x) (f x₀) := dist_pos.2 (hf.injOn.ne hxU hx₀U hxne)
  obtain ⟨S, hSb, hSc, hxS, hSseg, hSend⟩ :=
    hf.exists_segment_lift h2 (mem_ball_self (by positivity : 0 < 2 * M * d)) (f z)
  obtain ⟨B, hB⟩ := hf.isBounded_image.subset_closedBall (f x₀)
  set s : ℝ := (|B| + 1) / dist (f x) (f x₀) + 1
  have hs : 1 ≤ s := le_add_of_nonneg_left (by positivity)
  set w := f x₀ + s • (f x - f x₀)
  obtain ⟨T, hTb, hTc, hxT, hTseg, hTend⟩ :=
    hf.exists_segment_lift (a := x) h2 (mem_ball.2 (by nlinarith)) w
  have hTdist : ∀ b ∈ T, dist (f x) (f x₀) ≤ dist (f b) (f x₀) := fun b hb => by
    obtain ⟨t, ht, hte⟩ := (segment_eq_image_lineMap ℝ (f x) w) ▸ hTseg b hb
    have : f b - f x₀ = (1 + t * (s - 1)) • (f x - f x₀) := by
      rw [← hte, AffineMap.lineMap_apply_module]; simp only [w]; module
    rw [dist_eq_norm, dist_eq_norm, this, norm_smul, Real.norm_eq_abs]
    refine le_mul_of_one_le_left (norm_nonneg _) (le_trans ?_ (le_abs_self _))
    nlinarith [ht.1]
  have hsub' : closedBall x₀ (2 * M * d) ⊆ ball x₀ (3 * M * d) :=
    closedBall_subset_ball (by nlinarith)
  refine (hsep hf hfK isOpen_ball (convex_ball x₀ (3 * M * d))
    (ball_subset_closedBall.trans hsub) (by rw [one_mul]) subset_rfl (hSb.trans hsub')
    (hTb.trans hsub') hSc hTc ?_ ?_ hl (fun b hb => ?_) hTdist).le
  · rw [one_div, inv_mul_cancel_left₀ (by positivity : (3 : ℝ) * M ≠ 0)]
    rcases hSend with ⟨b, hb, hbz⟩ | ⟨b, hb, hbR⟩
    · refine ⟨b, hb, x₀, hxS, ?_⟩
      rw [hf.injOn (h2 (hSb hb)) hzU hbz]
    · exact ⟨b, hb, x₀, hxS, by rw [hbR]; exact hdR.le⟩
  · rw [one_div, inv_mul_cancel_left₀ (by positivity : (3 : ℝ) * M ≠ 0)]
    rcases hTend with ⟨b, hb, hbw⟩ | ⟨b, hb, hbR⟩
    · refine absurd (hB ⟨b, h2 (hTb hb), hbw⟩) ?_
      rw [mem_closedBall, not_le]
      simp only [w, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans_le hs), ← dist_eq_norm, s, add_mul, one_mul,
        div_mul_cancel₀ _ hL.ne']
      linarith [le_abs_self B]
    · refine ⟨b, hb, x, hxT, ?_⟩
      nlinarith [dist_triangle b x x₀]
  · obtain ⟨t, ht, hte⟩ := (segment_eq_image_lineMap ℝ (f x₀) (f z)) ▸ hSseg b hb
    rw [← hte, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_comm (f x₀)]
    exact mul_le_of_le_one_left dist_nonneg ht.2

/-- **The inverse of a quasiconformal embedding** has eccentricity bounded by a constant that
depends only on the dimension and the bound almost everywhere. -/
theorem exists_inverse_isEmbeddingOn (hn : 2 ≤ finrank ℝ E) (K : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {f : E → E} {U : Set E}, IsEmbeddingOn f U →
      (∀ᵐ x ∂μ, x ∈ U → DistortionAt f K x) → Bornology.IsBounded U →
      IsEmbeddingOn (inverseOn f U) (f '' U) ∧
        ∀ w ∈ f '' U, DistortionAt (inverseOn f U) H w := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨H₁, hH₁, h1⟩ := exists_threePoint_bound μ hn K le_rfl
  obtain ⟨H₂, hH₂, h2⟩ := exists_threePoint_bound μ hn K one_le_two
  set n := finrank ℝ E with hn'
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 * H₁ ^ 2 * H₂) ^ n)
  refine ⟨2 ^ N, one_le_pow₀ one_le_two, fun {f U} hf hfK hU => ?_⟩
  have hdist : ∀ w ∈ f '' U, DistortionAt (inverseOn f U) (2 ^ N) w := by
    rintro _ ⟨x₀, hx₀, rfl⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hf.isOpen x₀ hx₀
    obtain ⟨η, hη, hηg⟩ := Metric.continuousWithinAt_iff.1
      (hf.continuousOn_inverseOn (f x₀) ⟨x₀, hx₀, rfl⟩) (ε / 16) (by positivity)
    obtain ⟨η', hη', hη'U⟩ := Metric.isOpen_iff.1
      (hf.isOpen_image U subset_rfl hf.isOpen) (f x₀) ⟨x₀, hx₀, rfl⟩
    intro c hc
    have hc0 : 0 < c := zero_lt_one.trans hc
    filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hη hη') hc0)] with s hs w₁ w₂ hw₁ hw₂
    obtain ⟨hs0, hs'⟩ := hs
    rw [lt_div_iff₀ hc0, mul_comm, lt_min_iff] at hs'
    have hlift : ∀ w, dist w (f x₀) ≤ c * s → w ≠ f x₀ →
        ∃ a ∈ U, f a = w ∧ dist a x₀ < ε / 16 ∧ a ≠ x₀ := by
      intro w hw hwne
      have hwU : w ∈ f '' U := hη'U (mem_ball.2 (hw.trans_lt hs'.2))
      have h := hηg hwU (hw.trans_lt hs'.1)
      obtain ⟨a, ha, rfl⟩ := hwU
      rw [hf.inverseOn_apply ha, hf.inverseOn_apply hx₀] at h
      exact ⟨a, ha, rfl, h, fun h' => hwne (congrArg f h')⟩
    obtain ⟨a, ha, rfl, haε, -⟩ := hlift w₁ (hw₁.le.trans (le_mul_of_one_le_left hs0.le hc.le))
      (dist_pos.1 (hw₁ ▸ hs0))
    obtain ⟨z, hz, rfl, hzε, hzne⟩ := hlift w₂ hw₂.le (dist_pos.1 (hw₂ ▸ mul_pos hc0 hs0))
    rw [hf.inverseOn_apply ha, hf.inverseOn_apply hz, hf.inverseOn_apply hx₀]
    by_contra! hcon
    set r := dist z x₀
    have hr : 0 < r := dist_pos.2 hzne
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    set x : ℕ → E := fun k => x₀ + (2 ^ k * r) • e
    have hxd : ∀ k, dist (x k) x₀ = 2 ^ k * r := fun k => by
      simp [x, dist_eq_norm, norm_smul, he, abs_of_pos hr]
    have hk : ∀ k < N, 2 ^ k * r ≤ dist a x₀ := fun k hk =>
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk.le) hr.le) hcon.le
    have hball : ∀ k < N, ∀ b, dist b (x k) ≤ 7 * (ε / 16) → b ∈ U := fun k hkN b hb => by
      refine hεU (mem_ball.2 ?_)
      linarith [dist_triangle b (x k) x₀, hxd k, hk k hkN]
    have hlow : ∀ k < N, s ≤ H₁ * dist (f (x k)) (f x₀) := fun k hkN => by
      refine (le_mul_of_one_le_left hs0.le hc.le).trans ?_
      rw [← hw₂]
      refine h1 hf hfK ?_ fun b hb => hεU (mem_ball.2 ?_)
      · rw [one_mul, hxd]; exact le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two)
      · rw [mem_closedBall, hxd] at hb; nlinarith [hk k hkN]
    have hup : ∀ k < N, dist (f (x k)) (f x₀) ≤ H₁ * s := fun k hkN => by
      rw [← hw₁]
      refine h1 hf hfK (by rw [one_mul, hxd]; exact hk k hkN) fun b hb => hεU (mem_ball.2 ?_)
      rw [mem_closedBall] at hb; linarith
    set τ := s / (2 * H₁ * H₂)
    have hsep : ∀ j k, j < k → k < N → 2 * τ ≤ dist (f (x j)) (f (x k)) := fun j k hjk hkN => by
      have hpow : (2 : ℝ) ^ j * 2 ≤ 2 ^ k := by
        rw [← pow_succ]; exact pow_le_pow_right₀ one_le_two hjk
      have hjk' : dist (x j) (x k) = (2 ^ k - 2 ^ j) * r := by
        simp only [x, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one,
          Real.norm_eq_abs]
        rw [abs_of_nonpos (by nlinarith [mul_pos (pow_pos (two_pos (α := ℝ)) j) hr,
          mul_le_mul_of_nonneg_right hpow hr.le])]
        ring
      have hle : (2 : ℝ) ^ j * r ≥ 0 := by positivity
      have h := h2 hf hfK (x₀ := x k) (x := x₀) (z := x j)
        (by rw [dist_comm, hxd, hjk']; nlinarith)
        fun b hb => hball k hkN b (by
          rw [mem_closedBall, hjk'] at hb; nlinarith [hk k hkN])
      rw [dist_comm (f x₀)] at h
      simp only [τ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h3 := (hlow k hkN).trans (mul_le_mul_of_nonneg_left h (by linarith))
      nlinarith
    have hτ : 0 < τ := by positivity
    have hdis : ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun k => ball (f (x k)) τ := by
      intro j hj k hk' hjk
      refine ball_disjoint_ball ?_
      rw [← two_mul]
      simp only [Finset.coe_range, mem_Iio] at hj hk'
      rcases lt_or_gt_of_ne hjk with h | h
      · exact hsep j k h hk'
      · rw [dist_comm]; exact hsep k j h hj
    have hτs : τ ≤ H₁ * s := by
      refine (div_le_self hs0.le ?_).trans (le_mul_of_one_le_left hs0.le hH₁)
      nlinarith
    have hle := (measure_biUnion_finset hdis fun _ _ => measurableSet_ball).symm.trans_le
      (measure_mono (μ := μ) (iUnion₂_subset fun k hk' => ball_subset_ball'
        (show τ + dist (f (x k)) (f x₀) ≤ 2 * (H₁ * s) by
          linarith [hup k (Finset.mem_range.1 hk')])))
    rw [Measure.addHaar_ball μ (f x₀) (show 0 ≤ 2 * (H₁ * s) by positivity)] at hle
    simp only [Measure.addHaar_ball μ _ hτ.le, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc] at hle
    rw [ENNReal.mul_le_mul_iff_left (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity), ← le_div_iff₀ (by positivity),
      ← div_pow] at hle
    refine hN.not_ge (hle.trans_eq ?_)
    congr 1
    simp only [τ]
    field_simp
    ring
  refine ⟨⟨hf.isOpen_image U subset_rfl hf.isOpen, hf.continuousOn_inverseOn, ?_, ?_, ?_,
    _, hdist⟩, hdist⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hf.inverseOn_apply ha, hf.inverseOn_apply hb] at h
    rw [h]
  · intro V hV hVo
    rw [hf.image_inverseOn hV]
    exact hf.continuousOn.isOpen_inter_preimage hf.isOpen hVo
  · refine hU.subset ?_
    rw [hf.image_inverseOn subset_rfl]
    exact inter_subset_left

end Quasiconformal
