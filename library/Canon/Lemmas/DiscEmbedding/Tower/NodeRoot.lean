/-
The block of thin models on a framed circle, with its edge at a given scale.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.RoomStep
import Canon.Lemmas.DiscEmbedding.HandleModel.CollarModels
import Canon.Lemmas.DiscEmbedding.HandleModel.LastStage

/-!
# The block at the root of a node

Thin models on a framed circle are read on it at a small level and with a small scale, in the fibre
coordinate of the handle.  An attaching map of a node is read at level zero, with a given scale and
in the fibre coordinate of the long handle.  Between the two runs a collar, which at each level is
radial in the fibre.  With this collar in front, the models make a block on the attaching map; its
image has the collar near the edge, and its low part with the room of the leaves covers what the
models were to cover, the circle apart.

## Main results

* `DiscEmbedding.IsTube.exists_shrinkCollar`: the collar.
* `DiscEmbedding.exists_block_of_hasThinModels`: the block.
-/

open Set Metric Function Topology Filter
open scoped Real Manifold ContDiff

noncomputable section

namespace DiscEmbedding

open BingWhitehead (StageKind)
open StageEmbedding (stageFibre)

attribute [local instance] ChartedPattern.finite BingWhitehead.Tower.finite

/-! ### The inverse of the shrink in the fibre -/

/-- The factor which undoes the shrink of the long handle at a radius in the handle. -/
def unshrinkFactor (R T r : ℝ) : ℝ := 2 * T - R - (T - R) / max (1 / 2) r

section Unshrink

variable {R T : ℝ}

theorem le_unshrinkFactor (hT : R ≤ T) (r : ℝ) : R ≤ unshrinkFactor R T r := by
  have h : (T - R) / max (1 / 2) r ≤ (T - R) / (1 / 2) :=
    div_le_div_of_nonneg_left (sub_nonneg.2 hT) (by norm_num) (le_max_left _ _)
  rw [unshrinkFactor]
  linarith [show (T - R) / (1 / 2) = 2 * (T - R) by ring]

theorem continuous_unshrinkFactor (R T : ℝ) : Continuous (unshrinkFactor R T) :=
  continuous_const.sub (continuous_const.div (continuous_const.max continuous_id)
    fun _ => (lt_max_of_lt_left (by norm_num)).ne')

theorem unshrinkFactor_one (R T : ℝ) : unshrinkFactor R T 1 = T := by
  rw [unshrinkFactor, max_eq_right (by norm_num)]
  ring

/-- The unshrunk radius increases at least at the rate `R`. -/
theorem unshrinkFactor_mul_le (hT : R ≤ T) {r r' : ℝ} (h : r ≤ r') :
    unshrinkFactor R T r * r + R * (r' - r) ≤ unshrinkFactor R T r' * r' := by
  have key : ∀ x, unshrinkFactor R T x * x = R * x + 2 * (T - R) * max 0 (x - 1 / 2) := fun x => by
    rw [unshrinkFactor]
    rcases le_total x (1 / 2) with hx | hx
    · rw [max_eq_left hx, max_eq_left (by linarith : x - 1 / 2 ≤ 0)]
      ring
    · have hx0 : x ≠ 0 := by linarith
      rw [max_eq_right hx, max_eq_right (by linarith : 0 ≤ x - 1 / 2), sub_mul,
        div_mul_cancel₀ _ hx0]
      ring
  rw [key, key]
  have := mul_le_mul_of_nonneg_left
    (max_le_max (le_refl (0 : ℝ)) (by linarith : r - 1 / 2 ≤ r' - 1 / 2))
    (by linarith : 0 ≤ 2 * (T - R))
  linarith

/-- The factor undoes the shrink. -/
theorem unshrinkFactor_smul_handleShrink (hR : 0 < R) (hT : R ≤ T) (z : ℂ × ℂ) :
    unshrinkFactor R T ‖(handleShrink R T z).2‖ • (handleShrink R T z).2 = z.2 := by
  have hn := norm_handleShrink_snd hR hT z
  rw [handleShrink, smul_smul]
  change ‖handleShrinkFactor R T ‖z.2‖ • z.2‖ = _ at hn
  rw [hn]
  suffices h : unshrinkFactor R T (handleShrinkFactor R T ‖z.2‖ * ‖z.2‖) *
      handleShrinkFactor R T ‖z.2‖ = 1 by rw [h, one_smul]
  have hd : (0 : ℝ) < 2 * T - R := by linarith
  set s := ‖z.2‖
  rcases le_total s (R / 2) with h | h
  · rw [handleShrinkFactor_of_le hR hT h, unshrinkFactor, max_eq_left]
    · field_simp
      ring
    · rw [inv_mul_le_iff₀ hR]
      linarith
  · have hs : 0 < s := by linarith
    have hst : 0 < s + (T - R) := by linarith
    have he := handleShrinkFactor_mul_of_ge (T := T) hR h
    have hf : handleShrinkFactor R T s = (s + (T - R)) / (2 * T - R) / s := by
      rw [eq_div_iff hs.ne', he]
    rw [he, hf, unshrinkFactor, max_eq_right]
    · field_simp
      ring
    · rw [le_div_iff₀ hd]
      linarith

end Unshrink

/-! ### The collar -/

section Collar

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

omit [TopologicalSpace M] in
/-- A change of scale of a reading is one of the fibre. -/
theorem stateCollar_smul (C : ℂ × ℂ → M) (η c s ρ ν : ℝ) (w : ℂ) :
    stateCollar C η s ρ (stageFibre ν (c • w)) = stateCollar C (η * c) s ρ (stageFibre ν w) := by
  simp only [stateCollar, stageFibre, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring_nf

/-- Between the reading of scale `η₀` on the long edge at level zero and that of scale `η` on the
edge at the level `σ`, the readings at the levels between, radial in the fibre, make a collar; at
the relative level `τ` it reaches all fibres up to `(1 - τ) r` from those up to `r`. -/
theorem IsTube.exists_shrinkCollar {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C) {R T : ℝ}
    (hR : 0 < R) (hT : R ≤ T) {η₀ η σ ν : ℝ} (hη₀ : 0 < η₀) (hη : 0 < η) (hηT : η ≤ η₀ * T)
    (hσ : 0 < σ) (hν : |ν| = 1) :
    ∃ h : ℝ × (ℂ × ℂ) → M, ContinuousOn h (Icc 0 1 ×ˢ handleEdge) ∧
      InjOn h (Icc 0 1 ×ˢ handleEdge) ∧
      EqOn (fun z => h (0, handleShrink R T z))
        (fun z => stateCollar C η₀ (z.1.arg / (2 * π)) 0 (stageFibre ν z.2)) (edge T) ∧
      EqOn (fun z => h (1, z)) (socketReading C η σ ν) handleEdge ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ handleEdge, ∃ w : ℂ, ‖w‖ ≤ T ∧
        h (τ, z) = stateCollar C η₀ (z.1.arg / (2 * π)) (τ * σ) (stageFibre ν w)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (s r : ℝ) (w : ℂ), r ∈ Icc 0 T → ‖w‖ ≤ (1 - τ) * r →
        ∃ v : ℂ, ‖v‖ ≤ r ∧
          h (τ, handleShrink R T (edgePoint s v)) =
            stateCollar C η₀ s (τ * σ) (stageFibre ν w) := by
  let k : ℝ → ℂ → ℝ := fun τ b => (1 - τ) * η₀ * unshrinkFactor R T ‖b‖ + τ * η
  let h : ℝ × (ℂ × ℂ) → M := fun q =>
    socketReading C 1 (q.1 * σ) ν (q.2.1, k q.1 q.2.2 • q.2.2)
  have hk : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → ∀ b, 0 < k τ b := fun {τ} hτ b => by
    have hu : 0 < η₀ * unshrinkFactor R T ‖b‖ := mul_pos hη₀ (hR.trans_le (le_unshrinkFactor hT _))
    have h1 : 0 ≤ 1 - τ := sub_nonneg.2 hτ.2
    rcases hτ.1.eq_or_lt with e | e
    · simp only [k, ← e, sub_zero, one_mul, zero_mul, add_zero]
      exact hu
    · simp only [k]
      rw [mul_assoc]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hu.le) (mul_pos e hη)
  have hmono : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → ∀ a b : ℂ, ‖a‖ < ‖b‖ →
      k τ a * ‖a‖ < k τ b * ‖b‖ := fun {τ} hτ a b hab => by
    have hu := unshrinkFactor_mul_le hT hab.le
    have h1 : 0 ≤ (1 - τ) * η₀ := mul_nonneg (sub_nonneg.2 hτ.2) hη₀.le
    have h2 : 0 < (1 - τ) * η₀ * R + τ * η := by
      rcases hτ.1.eq_or_lt with e | e
      · subst e
        simpa using mul_pos hη₀ hR
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hR.le) (mul_pos e hη)
    simp only [k]
    nlinarith [mul_le_mul_of_nonneg_left hu h1, mul_pos h2 (sub_pos.2 hab)]
  have hshrink : ∀ τ (z : ℂ × ℂ), k τ (handleShrink R T z).2 • (handleShrink R T z).2 =
      ((1 - τ) * η₀) • z.2 + (τ * η) • (handleShrink R T z).2 := fun τ z => by
    rw [show k τ (handleShrink R T z).2 =
      (1 - τ) * η₀ * unshrinkFactor R T ‖(handleShrink R T z).2‖ + τ * η from rfl, add_smul,
      mul_smul, unshrinkFactor_smul_handleShrink hR hT]
  have hread : ∀ τ z (w : ℂ), k τ z.2 • z.2 = η₀ • w →
      h (τ, z) = stateCollar C η₀ (z.1.arg / (2 * π)) (τ * σ) (stageFibre ν w) := fun τ z w e => by
    show stateCollar C 1 (z.1.arg / (2 * π)) (τ * σ) (stageFibre ν (k τ z.2 • z.2)) = _
    rw [e, stateCollar_smul, one_mul]
  refine ⟨h, ?_, ?_, fun z _ => ?_, fun z _ => ?_, fun τ hτ z hz => ?_,
    fun τ hτ s r w hr hw => ?_⟩
  · refine (hC.continuousOn_socketReading 1 ν (σ := fun q : ℝ × (ℂ × ℂ) => q.1 * σ)
      (u := fun q => (q.2.1, k q.1 q.2.2 • q.2.2)) (by fun_prop) ?_).mono fun q hq => ?_
    · have hu := continuous_unshrinkFactor R T
      simp only [k]
      fun_prop
    · exact norm_pos_iff.1 (show (0 : ℝ) < ‖q.2.1‖ by rw [show ‖q.2.1‖ = 1 from hq.2.2]; norm_num)
  · rintro ⟨τ, a, b⟩ ⟨hτ, hz⟩ ⟨τ', a', b'⟩ ⟨hτ', hz'⟩ he
    obtain ⟨hl, hb, harg⟩ := hC.socketReading_inj one_ne_zero hν he
    obtain rfl : τ = τ' := mul_right_cancel₀ hσ.ne' hl
    have hn := congrArg norm hb
    simp only [norm_smul, Real.norm_of_nonneg (hk hτ _).le] at hn
    have hab : ‖b‖ = ‖b'‖ := by
      rcases lt_trichotomy ‖b‖ ‖b'‖ with h' | h' | h'
      · exact absurd hn (hmono hτ _ _ h').ne
      · exact h'
      · exact absurd hn.symm (hmono hτ _ _ h').ne
    rw [show k τ b' = k τ b by simp only [k, hab]] at hb
    exact Prod.ext rfl (Prod.ext (Complex.ext_norm_arg (hz.2.trans hz'.2.symm) harg)
      (smul_right_injective ℂ (hk hτ b).ne' hb))
  · refine (hread 0 _ z.2 ?_).trans ?_
    · rw [hshrink]
      simp
    · rw [zero_mul]
      rfl
  · show stateCollar C 1 (z.1.arg / (2 * π)) (1 * σ) (stageFibre ν (k 1 z.2 • z.2)) = _
    rw [show k 1 z.2 = η by simp [k], stateCollar_smul, one_mul, one_mul]
    rfl
  · refine ⟨η₀⁻¹ • k τ z.2 • z.2, ?_, hread τ z _ (smul_inv_smul₀ hη₀.ne' _).symm⟩
    have hb : ‖z.2‖ ≤ 1 := (handle_bound hz.1).2
    have hu := unshrinkFactor_mul_le hT hb
    rw [unshrinkFactor_one, mul_one] at hu
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη₀.le),
      Real.norm_of_nonneg (hk hτ _).le, inv_mul_le_iff₀ hη₀]
    simp only [k]
    nlinarith [mul_le_mul_of_nonneg_left
        (show unshrinkFactor R T ‖z.2‖ * ‖z.2‖ ≤ T by
          nlinarith [mul_nonneg hR.le (sub_nonneg.2 hb)])
        (mul_nonneg (sub_nonneg.2 hτ.2) hη₀.le),
      mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hη.le hb).trans hηT) hτ.1]
  · let φ : ℝ → ℝ := fun x => (1 - τ) * η₀ * x + τ * η * (handleShrinkFactor R T x * x)
    have hφ : ContinuousOn φ (Icc 0 r) := by
      have hf : Continuous (handleShrinkFactor R T) :=
        ((continuous_const.div (continuous_const.max continuous_id)
          fun _ => (lt_max_of_lt_left (half_pos hR)).ne').const_add _).div_const _
      exact Continuous.continuousOn (by fun_prop)
    have hr0 : 0 ≤ handleShrinkFactor R T r * r :=
      mul_nonneg (handleShrinkFactor_pos hR hT r).le hr.1
    obtain ⟨x, hx, hφx⟩ := intermediate_value_Icc hr.1 hφ
      (show η₀ * ‖w‖ ∈ Icc (φ 0) (φ r) from ⟨by simpa [φ] using mul_nonneg hη₀.le (norm_nonneg w),
        by
          simp only [φ]
          nlinarith [mul_le_mul_of_nonneg_left hw hη₀.le, mul_nonneg (mul_nonneg hτ.1 hη.le) hr0]⟩)
    refine ⟨(x / ‖w‖) • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hx.1 (norm_nonneg w))]
      exact (mul_le_of_le_one_right hx.1 (div_self_le_one ‖w‖) |>.trans hx.2).trans'
        (le_of_eq (by ring))
    · refine (hread τ _ w ?_).trans ?_
      · rw [hshrink]
        rcases eq_or_ne w 0 with rfl | hw0
        · simp [handleShrink, edgePoint]
        have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
        show ((1 - τ) * η₀) • (x / ‖w‖) • w +
          (τ * η) • handleShrinkFactor R T ‖(x / ‖w‖) • w‖ • (x / ‖w‖) • w = η₀ • w
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hx.1 (norm_nonneg w)),
          div_mul_cancel₀ _ hn, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        simp only [φ] at hφx
        field_simp
        linarith
      · exact hC.apply_arg s rfl _ _

end Collar

/-! ### The block -/

/-- **The block of thin models** on a framed circle, on the reading of its edge at any scale. -/
theorem exists_block_of_hasThinModels {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] {End : LeafCondition M}
    {L : List StageKind} {k : ℕ} (hk : L.foldl (fun a K => K.next a) k = 0)
    {R T : ℝ} (hR : 0 < R) (hT : R ≤ T) {C : ℂ × ℂ → M}
    (hC : IsTube (𝓡∂ 4) circlePeriods C) {η₀ ν : ℝ} (hη₀ : 0 < η₀) (hν : |ν| = 1)
    {Y : Set M} (hY : IsOpen Y)
    (hedge : ∀ (s : ℝ) (w : ℂ), ‖w‖ ≤ T → stateCollar C η₀ s 0 (stageFibre ν w) ∉ Y)
    (hbox : ∃ ρ₀ > (0 : ℝ), ∀ (s ρ : ℝ) (w : ℂ), ρ ∈ Ioc 0 ρ₀ → ‖w‖ ≤ T →
      stateCollar C η₀ s ρ (stageFibre ν w) ∈ Y)
    {K : Set M} (hK : IsCompact K)
    (hKY : K \ range (fun s : ℝ => C ((s : ℂ), 0)) ⊆ Y)
    (hKcol : ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C (z, w) ∈ K →
      z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re)
    (h : HasThinModels (HasLastModels End) L (fun _ : Unit => C) K) :
    ∃ (B : Block Unit k) (H : B.Handles) (ψ : ℂ × ℂ → M) (α : B.Child → ℂ × ℂ → M)
      (U Q : Set M),
      ContinuousOn ψ (blockDom R T H.map) ∧ InjOn ψ (blockDom R T H.map) ∧
      EqOn ψ (fun z => stateCollar C η₀ (z.1.arg / (2 * Real.pi)) 0 (stageFibre ν z.2)) (edge T) ∧
      MapsTo ψ (blockDom R T H.map ∩ {z | ‖z.1‖ < 1}) Y ∧
      (∀ c, EqOn (fun z => ψ (longMap R (H.map c) z)) (α c ∘ handleShrink R T) (edge T)) ∧
      (∀ t t', t < t' → t' ≤ T → ∃ ρ₁ > (0 : ℝ), ∀ (s ρ : ℝ) (w : ℂ),
        ρ ∈ Ioc 0 ρ₁ → ‖w‖ ≤ t → stateCollar C η₀ s ρ (stageFibre ν w) ∈
          ψ '' (blockDom R T H.map ∩ {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < t'})) ∧
      K \ range (fun s : ℝ => C ((s : ℂ), 0)) ⊆
        ψ '' (blockDom R T H.map ∩ {z | ‖z.1‖ < 1 ∧ ‖z.2‖ ≤ R / 2}) ∪ Q ∧
      U ⊆ Y \ ψ '' blockDom R T H.map ∧ End _ α U Q := by
  obtain ⟨ρ₀, hρ₀, hbox⟩ := hbox
  obtain ⟨δ, hδ, hcol⟩ := hKcol
  obtain ⟨κ₀, hκ₀, hmod⟩ := h
  have hT0 : 0 < T := hR.trans_le hT
  have hηT0 : 0 < η₀ * T := mul_pos hη₀ hT0
  -- fibres in the two coordinates
  have hνν : ν * ν = 1 := by rw [← abs_mul_abs_self ν, hν, one_mul]
  have hnorm : ∀ v : ℂ, ‖stageFibre ν v‖ = ‖v‖ := norm_stageFibre hν
  have hfibre : ∀ w : ℂ, ∃ v : ℂ, η₀ • stageFibre ν v = w ∧ η₀ * ‖v‖ = ‖w‖ := fun w => by
    have e : η₀ • stageFibre ν ⟨ν * (w.im / η₀), w.re / η₀⟩ = w := by
      apply Complex.ext <;> simp [stageFibre] <;> field_simp
      linear_combination w.im * hνν
    refine ⟨_, e, ?_⟩
    conv_rhs => rw [← e, norm_smul, hnorm, Real.norm_of_nonneg hη₀.le]
  set κ := min κ₀ (δ / 2)
  have hκ : κ ∈ Ioc 0 κ₀ := ⟨lt_min hκ₀ (half_pos hδ), min_le_left _ _⟩
  -- off the thin tube the collar misses `K` at small levels
  let P : ℝ × (ℝ × ℂ) → M := fun q => stateCollar C 1 q.2.1 q.1 q.2.2
  have hP : Continuous P := by
    refine hC.contMDiff.continuous.comp ?_
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  let A : Set (ℝ × ℂ) := Icc 0 1 ×ˢ {w | κ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ η₀ * T}
  have hA : IsCompact A := isCompact_Icc.prod <|
    (isCompact_closedBall 0 (η₀ * T)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun w hw => mem_closedBall_zero_iff.2 hw.2
  obtain ⟨ρ₂, hρ₂, hPK⟩ : ∃ ρ₂ > (0 : ℝ), ∀ ρ ∈ Icc 0 ρ₂, ∀ a ∈ A, P (ρ, a) ∉ K := by
    have hev : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ a ∈ A, P (ρ, a) ∉ K := by
      refine hA.eventually_forall_of_forall_eventually fun a ha => ?_
      refine (hK.isClosed.isOpen_compl.preimage hP).mem_nhds fun hm : P (0, a) ∈ K => ?_
      obtain ⟨v, hv, hvn⟩ := hfibre a.2
      by_cases hc : P (0, a) ∈ range fun s : ℝ => C ((s : ℂ), 0)
      · obtain ⟨s', hs'⟩ := hc
        obtain ⟨h2, hp⟩ := (hC.eq_iff _ _).1 hs'
        obtain ⟨m, hm⟩ := mem_circlePeriods.1 hp
        have e1 := congrArg Complex.im h2
        have e2 := congrArg Complex.im hm
        simp at e1 e2
        have hw : a.2 = 0 := Complex.ext e2.symm e1.symm
        have := ha.2.1
        rw [hw, norm_zero] at this
        linarith [hκ.1]
      · refine hedge a.1 v ?_ ?_
        · nlinarith [ha.2.2]
        · have := hKY ⟨hm, hc⟩
          rwa [show P (0, a) = stateCollar C η₀ a.1 0 (stageFibre ν v) by
            simp only [P, stateCollar, ← hv, Complex.smul_re, Complex.smul_im, smul_eq_mul,
              one_mul]] at this
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε / 2, half_pos hε, fun ρ hρ => hball ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg hρ.1]
    linarith [hρ.2]
  set F := P '' (Icc 0 ρ₂ ×ˢ A)
  have hF : IsClosed F := ((isCompact_Icc.prod hA).image hP).isClosed
  have hFmem : ∀ (s : ℝ) (w : ℂ), ∀ ρ ∈ Icc 0 ρ₂, κ / 2 ≤ ‖w‖ → ‖w‖ ≤ η₀ * T →
      stateCollar C 1 s ρ w ∈ F := fun s w ρ hρ h1 h2 => by
    refine ⟨(ρ, Int.fract s, w), ⟨hρ, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, h1, h2⟩, ?_⟩
    refine (hC.eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2 ⟨⌊s⌋, ?_⟩⟩
    apply Complex.ext <;> simp [Int.self_sub_fract]
  -- near the circle above a level the models lie in `Y`
  set δ' := min κ (min ρ₀ (η₀ * T / 2))
  have hδ' : 0 < δ' := lt_min hκ.1 (lt_min hρ₀ (half_pos hηT0))
  set O := C '' {p | |p.1.im| < δ' ∧ ‖p.2‖ < δ'}
  have hO : IsOpen O := hC.isOpen_image
    ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))
  have hKW : K ⊆ (Y ∪ O) \ F := fun y hy => by
    refine ⟨?_, fun ⟨q, hq, he⟩ => hPK q.1 hq.1 q.2 hq.2 (by rwa [← he] at hy)⟩
    by_cases hc : y ∈ range fun s : ℝ => C ((s : ℂ), 0)
    · obtain ⟨s, rfl⟩ := hc
      exact Or.inr ⟨_, ⟨by simpa using hδ', by simpa using hδ'⟩, rfl⟩
    · exact Or.inl (hKY ⟨hy, hc⟩)
  obtain ⟨η₁, hη₁, hmod⟩ := hmod κ hκ _ ((hY.union hO).sdiff hF) hKW
  set η := min η₁ (min (κ / 3) (η₀ * T))
  have hη : 0 < η := lt_min hη₁ (lt_min (by linarith [hκ.1]) hηT0)
  have hηκ : η ≤ κ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hηT : η ≤ η₀ * T := (min_le_right _ _).trans (min_le_right _ _)
  set σ := min η (min ρ₂ ρ₀)
  have hσ : 0 < σ := lt_min hη (lt_min hρ₂ hρ₀)
  have hσρ₂ : σ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hσρ₀ : σ ≤ ρ₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hσI : σ ∈ Icc 0 (2 * η) := ⟨hσ.le, by linarith [min_le_left η (min ρ₂ ρ₀)]⟩
  have htree := hmod η ⟨hη, min_le_left _ _⟩ σ hσI (fun _ => ν) fun _ => hν
  set α₀ := socketReading C η σ ν
  set U₀ := ((Y ∪ O) \ F) \ ⋃ _ : Unit, lowBox C κ σ
  have hU₀Y : U₀ ⊆ Y := by
    rintro y ⟨⟨hy | ⟨p, ⟨h1, h2⟩, rfl⟩, -⟩, hlow⟩
    · exact hy
    have hre : σ < p.2.re := not_le.1 fun hle => hlow (mem_iUnion.2 ⟨(), p,
      ⟨h1.le.trans (min_le_left _ _), h2.le.trans (min_le_left _ _), hle⟩, rfl⟩)
    obtain ⟨v, hv, hvn⟩ := hfibre ⟨p.1.im, p.2.im⟩
    have hvT : ‖v‖ ≤ T := by
      have := Complex.norm_le_abs_re_add_abs_im ⟨p.1.im, p.2.im⟩
      have := min_le_right κ (min ρ₀ (η₀ * T / 2))
      have := min_le_right ρ₀ (η₀ * T / 2)
      have := Complex.abs_im_le_norm p.2
      nlinarith
    have hρ : p.2.re ≤ ρ₀ := (Complex.re_le_norm _).trans
      (h2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    convert hbox p.1.re p.2.re v ⟨hσ.trans hre, hρ⟩ hvT using 1
    have e1 := congrArg Complex.re hv
    have e2 := congrArg Complex.im hv
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at e1 e2
    simp [stateCollar, e1, e2]
  obtain ⟨hcol₀, hhc, hhi, hh0, hh1, hform, hreach⟩ :=
    hC.exists_shrinkCollar hR hT hη₀ hη hηT hσ hν
  have hcolF : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ handleEdge, hcol₀ q ∉ U₀ := by
    rintro ⟨τ, z⟩ ⟨hτ, hz⟩ ⟨⟨-, hnF⟩, hlow⟩
    obtain ⟨w, hwT, he⟩ := hform τ hτ z hz
    have hwn : ‖η₀ • stageFibre ν w‖ = η₀ * ‖w‖ := by
      rw [norm_smul, hnorm, Real.norm_of_nonneg hη₀.le]
    have he' : stateCollar C 1 (z.1.arg / (2 * π)) (τ * σ) (η₀ • stageFibre ν w) =
        hcol₀ (τ, z) := by
      rw [he]
      simp [stateCollar]
    have hτσ : τ * σ ∈ Icc 0 σ := ⟨mul_nonneg hτ.1 hσ.le, mul_le_of_le_one_left hσ.le hτ.2⟩
    rcases le_or_gt (κ / 2) ‖η₀ • stageFibre ν w‖ with hbig | hsmall
    · exact hnF (he' ▸ hFmem _ _ _ ⟨hτσ.1, hτσ.2.trans hσρ₂⟩ hbig (hwn.trans_le (by nlinarith)))
    · refine hlow (mem_iUnion.2 ⟨(), _, ⟨?_, ?_, hτσ.2⟩, he'⟩)
      · show |1 * (η₀ • stageFibre ν w).re| ≤ κ
        rw [one_mul]
        linarith [Complex.abs_re_le_norm (η₀ • stageFibre ν w), hκ.1]
      · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        show |τ * σ| + |1 * (η₀ • stageFibre ν w).im| ≤ κ
        rw [one_mul, abs_of_nonneg hτσ.1]
        linarith [Complex.abs_im_le_norm (η₀ • stageFibre ν w), hτσ.2,
          min_le_left η (min ρ₂ ρ₀)]
  have hα₀ : ∀ {z}, z ∈ handleEdge → hcol₀ (1, z) = α₀ z := fun hz => hh1 hz
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hc : ContinuousOn α₀ handleEdge :=
    (hC.continuousOn_socketReading η ν (σ := fun _ : ℂ × ℂ => σ) continuous_const
      continuous_id).mono fun z hz => norm_pos_iff.1
        (show (0 : ℝ) < ‖z.1‖ by rw [show ‖z.1‖ = 1 from hz.2]; norm_num)
  have hi : InjOn α₀ handleEdge := fun z hz z' hz' he =>
    (Prod.ext_iff.1 (hhi ⟨h1I, hz⟩ ⟨h1I, hz'⟩ ((hα₀ hz).trans (he.trans (hα₀ hz').symm)))).2
  have hαU : Disjoint (α₀ '' handleEdge) U₀ := disjoint_left.2 fun y ⟨z, hz, he⟩ hy =>
    hcolF (1, z) ⟨h1I, hz⟩ (by rwa [hα₀ hz, he])
  obtain ⟨B, H, W, β, hchild, hβ, Q', hQ', hEnd⟩ :=
    exists_blockModels_of_hasStageModels hc hi hαU hk htree
  obtain ⟨W', -, hchild', -, hatt', himage, hfib, -⟩ := W.exists_extendCollar
    (U' := Y) (fun c => hchild ▸ H.norm_fst_lt c) (fun _ => hαU) hU₀Y (fun _ => hcol₀)
    (fun _ => hhc) (fun _ => hhi) (fun _ => hh1)
    (fun _ q hq => by
      obtain ⟨w, hwT, he⟩ := hform q.1 (Ioc_subset_Icc_self hq.1) q.2 hq.2
      rw [he]
      exact hbox _ _ _ ⟨mul_pos hq.1.1 hσ,
        (mul_le_of_le_one_left hσ.le hq.1.2).trans hσρ₀⟩ hwT)
    (fun _ _ => disjoint_left.2 fun y hy hy' => by
      obtain ⟨q, hq, rfl⟩ := hy
      obtain ⟨u, hu, he⟩ := hy'
      rcases handleModel_cases hu with hue | hun
      · rw [W.eqOn_edge _ hue, ← hα₀ hue] at he
        exact hq.1.2.ne (congrArg Prod.fst
          (hhi ⟨Ico_subset_Icc_self hq.1, hq.2⟩ ⟨h1I, hue⟩ he.symm))
      · exact hcolF q ⟨Ico_subset_Icc_self hq.1, hq.2⟩ (he ▸ W.mapsTo _ hun))
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  -- the models of the long children
  have hW : W'.child = H.map := hchild'.trans hchild
  have hfam : handleModel (W'.family ()) = handleModel H.map :=
    handleModel_congr (e := Subtype.val) (fun c => ⟨⟨c, rfl⟩, rfl⟩) fun c => congrFun hW c.1
  have hlev : ∀ c, IsLevelled (H.map c) (W'.back c) := fun c => hW ▸ W'.isLevelled c
  have hmaps : MapsTo (handleShrink R T) (blockDom R T H.map) (handleModel (W'.family ())) :=
    hfam ▸ mapsTo_handleShrink_blockDom hR hT hlev
  have hsur : handleShrink R T '' blockDom R T H.map = handleModel (W'.family ()) :=
    (image_handleShrink_blockDom hR hT hlev).trans hfam.symm
  have hedge' : MapsTo (handleShrink R T) (edge T) handleEdge := fun z hz =>
    ⟨mapsTo_handleShrink hR hT hz.1.le hz.2, hz.1⟩
  set ψ := W'.map () ∘ handleShrink R T
  have hψim : ψ '' blockDom R T H.map =
      W.map () '' handleModel (W.family ()) ∪ hcol₀ '' (Icc 0 1 ×ˢ handleEdge) := by
    rw [show ψ = W'.map () ∘ handleShrink R T from rfl, image_comp, hsur, himage]
  -- a point over a shrunk fibre coordinate
  have hover : ∀ (b : ℂ) (y : M), y ∈ W'.map () ''
      (handleModel (W'.family ()) ∩ {z | ‖z.1‖ < 1 ∧ z.2 = b}) →
      ∃ z ∈ blockDom R T H.map, ‖z.1‖ < 1 ∧ (handleShrink R T z).2 = b ∧ ψ z = y := by
    rintro b _ ⟨u, ⟨hu, hu1, hu2⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hsur.superset hu
    exact ⟨z, hz, hu1, hu2, rfl⟩
  have hsame : ∀ {z : ℂ × ℂ} {v : ℂ}, (handleShrink R T z).2 = (handleShrink R T (1, v)).2 →
      z.2 = v := fun {z v} e =>
    (Prod.ext_iff.1 (injective_handleShrink hR hT (a₁ := (1, z.2)) (a₂ := (1, v))
      (Prod.ext rfl e))).2
  refine ⟨B, H, ψ, β, W.rest, Q', (W'.continuousOn ()).comp
    (continuous_handleShrink hR).continuousOn hmaps,
    (W'.injOn ()).comp (injective_handleShrink hR hT).injOn hmaps,
    fun z hz => (W'.eqOn_edge () (hedge' hz)).trans (hh0 hz),
    fun z hz => W'.mapsTo () ⟨hmaps hz.1, hz.2⟩, fun c z hz => ?_,
    fun t t' htt' ht'T => ?_, fun y ⟨hyK, hyc⟩ => ?_, fun y hy => ⟨hU₀Y hy.1, fun hm => ?_⟩, hEnd⟩
  · show W'.map () (handleShrink R T (longMap R (H.map c) z)) = _
    rw [handleShrink_longMap hR hT (hlev c) hz.1.le hz.2, ← hW]
    exact (hatt' c (hedge' hz)).trans (hβ c (hedge' hz))
  · set r := (t + t') / 2 with hr
    obtain ⟨τ₀, hτ₀, hsmall⟩ := Metric.eventually_nhds_iff.1
      ((continuous_const.sub continuous_id).mul continuous_const |>.continuousAt.eventually_const_lt
        (show t < (1 - (0 : ℝ)) * r by rw [sub_zero, one_mul, hr]; linarith) :
          ∀ᶠ τ in 𝓝 (0 : ℝ), t < (1 - τ) * r)
    refine ⟨min (τ₀ / 2) 1 * σ, mul_pos (lt_min (half_pos hτ₀) one_pos) hσ,
      fun s ρ w hρ hw => ?_⟩
    have hτ : ρ / σ ∈ Ioc (0 : ℝ) (min (τ₀ / 2) 1) :=
      ⟨div_pos hρ.1 hσ, (div_le_iff₀ hσ).2 hρ.2⟩
    have hτI : ρ / σ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans (min_le_right _ _)⟩
    have hτlt : t < (1 - ρ / σ) * r := hsmall (by
      rw [Real.dist_0_eq_abs, abs_of_pos hτ.1]
      linarith [hτ.2.trans (min_le_left _ _)])
    have hr0 : 0 ≤ r := by
      have := norm_nonneg w
      rw [hr]
      linarith
    obtain ⟨v, hv, he⟩ := hreach _ hτI s r w ⟨hr0, by rw [hr]; linarith⟩ (hw.trans hτlt.le)
    rw [div_mul_cancel₀ _ hσ.ne'] at he
    have hvT : ‖v‖ ≤ T := hv.trans (by rw [hr]; linarith)
    obtain ⟨z, hz, hz1, hz2, hzy⟩ := hover (handleShrink R T (edgePoint s v)).2 _
      (hfib () {(handleShrink R T (edgePoint s v)).2} (Or.inr ⟨(ρ / σ, _),
        ⟨⟨hτ.1, hτI.2⟩, hedge' (edgePoint_mem hvT), rfl⟩, he⟩))
    refine ⟨z, ⟨hz, hz1, ?_⟩, hzy⟩
    show ‖z.2‖ < t'
    rw [hsame (v := v) (hz2.trans rfl)]
    exact hv.trans_lt (by rw [hr]; linarith)
  · by_cases hlow : y ∈ lowBox C κ σ
    · obtain ⟨⟨z, w⟩, ⟨h1, h2, h3⟩, rfl⟩ := hlow
      have hκδ : κ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
      obtain ⟨hz, hw, hw0⟩ := hcol z w (h1.trans_lt hκδ) (h2.trans_lt hκδ) hyK
      have hwpos : 0 < w.re := hw0.lt_of_ne fun e => hyc ⟨z.re,
        congrArg C (Prod.ext (Complex.ext rfl hz.symm) (Complex.ext e hw.symm))⟩
      have hτI : w.re / σ ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_pos hwpos hσ).le, (div_le_one hσ).2 h3⟩
      obtain ⟨v, hv, he⟩ := hreach _ hτI z.re 0 0 ⟨le_rfl, hT0.le⟩ (by simp)
      obtain rfl : v = 0 := norm_le_zero_iff.1 hv
      obtain ⟨u, hu, hu1, hu2, huy⟩ := hover (handleShrink R T (edgePoint z.re 0)).2 _
        (hfib () {(handleShrink R T (edgePoint z.re 0)).2} (Or.inr ⟨(w.re / σ, _),
          ⟨⟨div_pos hwpos hσ, hτI.2⟩, hedge' (edgePoint_mem (by simpa using hT0.le)), rfl⟩,
          he⟩))
      refine Or.inl ⟨u, ⟨hu, hu1, ?_⟩, huy.trans ?_⟩
      · show ‖u.2‖ ≤ R / 2
        rw [hsame (v := 0) (hu2.trans rfl), norm_zero]
        linarith
      · rw [div_mul_cancel₀ _ hσ.ne']
        refine congrArg C (Prod.ext (Complex.ext rfl ?_) (Complex.ext rfl ?_)) <;>
          simp [stageFibre, hz, hw]
    · by_cases hyW : y ∈ W.lowImage
      · obtain ⟨i, z, ⟨hz, -, hz2⟩, rfl⟩ := mem_iUnion.1 hyW
        obtain ⟨u, ⟨hu, hu1, hu2⟩, he⟩ := hfib i {b | ‖b‖ ≤ 1 / 2}
          (Or.inl ⟨z, ⟨hz, hz2⟩, rfl⟩)
        obtain ⟨x, hx, rfl⟩ := hsur.superset hu
        refine Or.inl ⟨x, ⟨hx, hu1, show ‖x.2‖ ≤ R / 2 from ?_⟩, he⟩
        by_contra hlt
        push Not at hlt
        have h' : ‖(handleShrink R T x).2‖ ≤ 1 / 2 := hu2
        rw [norm_handleShrink_snd hR hT, handleShrinkFactor_mul_of_ge hR hlt.le,
          div_le_iff₀ (by linarith)] at h'
        linarith
      · exact Or.inr (hQ' ⟨⟨hyK, fun h => hlow (by simpa using h)⟩, hyW⟩)
  · rw [hψim] at hm
    rcases hm with hm | ⟨q, hq, he⟩
    · exact hy.2 (mem_iUnion.2 ⟨(), hm⟩)
    · exact hcolF q hq (he ▸ hy.1)

end DiscEmbedding
