/-
The retreat of the face of the twisted child.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Levelled
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Linearise

/-!
# The retreat of the face

At the time `u` a point of the levelled attaching region is pushed up to the mean of its level
and the full push and its fibre is shrunk towards a small disc.  Distinct times and fibres give
distinct pairs of a push and a fibre, and only the time `0` stays on the rest of the handle.

## Main definitions

* `DiscEmbedding.CapModel.retreat`: the push and the fibre at a time.
* `DiscEmbedding.CapModel.retreatPlace`: the retreating face.

## Main results

* `DiscEmbedding.CapModel.injOn_retreat`: times and fibres are recovered.
* `DiscEmbedding.CapModel.eq_of_retreatPlace_eq`: the retreating face is embedded in a plumbed
  disc.
* `DiscEmbedding.CapModel.exists_smallFibreSweep`: the fibres of the face of a small disc moved
  onto the frames of the socket through small fibres.
-/

open Set Metric

namespace DiscEmbedding

namespace CapModel

open StageHandle SaddleBlock

noncomputable section

variable {n : ℤ} {κ u : ℝ} {b : ℂ}

/-- The push and the fibre of the retreating face at the time `u`. -/
def retreat (κ u : ℝ) (b : ℂ) : ℝ × ℂ :=
  ((1 - u) * levelPush b + u / 4, (1 - u) • levelBase b + (u * κ) • b)

/-- The retreating face in the plumbed disc. -/
def retreatPlace (n : ℤ) (κ u a : ℝ) (b : ℂ) : ℂ × ℂ :=
  thicken (retreat κ u b).1 (kinkPlace n (kinkCore n (loopPoint a, (retreat κ u b).2)))

theorem retreat_fst_mem (hu : u ∈ Icc (0 : ℝ) 1) (hb : ‖b‖ ≤ 1) :
    (retreat κ u b).1 ∈ Icc (u / 4) (1 / 4) := by
  obtain ⟨h1, h2⟩ := levelPush_mem hb
  constructor <;> simp only [retreat] <;> nlinarith [hu.1, hu.2]

theorem norm_retreat_snd (hκ : 0 ≤ κ) (hu : u ∈ Icc (0 : ℝ) 1) (b : ℂ) :
    ‖(retreat κ u b).2‖ = ((1 - u) / levelRadius b + u * κ) * ‖b‖ := by
  have h : (retreat κ u b).2 = ((1 - u) / levelRadius b + u * κ) • b := by
    simp only [retreat, levelBase, smul_smul, add_smul, div_eq_mul_inv]
  rw [h, norm_smul, Real.norm_of_nonneg (add_nonneg (div_nonneg (sub_nonneg.2 hu.2)
    (levelRadius_pos b).le) (mul_nonneg hu.1 hκ))]

theorem levelRadius_cases (b : ℂ) :
    ‖b‖ ≤ 1 / 2 ∧ levelRadius b = 1 / 2 ∨ 1 / 2 < ‖b‖ ∧ levelRadius b = ‖b‖ :=
  (le_or_gt ‖b‖ (1 / 2)).imp (fun h => ⟨h, max_eq_left h⟩) fun h => ⟨h, max_eq_right h.le⟩

theorem norm_retreat_snd_le (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hu : u ∈ Icc (0 : ℝ) 1) (hb : ‖b‖ ≤ 1) :
    ‖(retreat κ u b).2‖ ≤ 1 ∧ (‖(retreat κ u b).2‖ = 1 → u = 0) := by
  obtain ⟨u0, u1⟩ := hu
  rw [norm_retreat_snd hκ ⟨u0, u1⟩]
  rcases levelRadius_cases b with ⟨h, hr⟩ | ⟨h, hr⟩ <;> rw [hr]
  · have : ((1 - u) / (1 / 2) + u * κ) * ‖b‖ ≤ 1 - u + u * κ / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * (1 - u) + u * κ by nlinarith)]
    exact ⟨this.trans (by nlinarith), fun e => le_antisymm (by nlinarith) u0⟩
  · have e : ((1 - u) / ‖b‖ + u * κ) * ‖b‖ = 1 - u + u * κ * ‖b‖ := by
      field_simp [(lt_trans (by norm_num) h : 0 < ‖b‖).ne']
    rw [e]
    have h' : κ * ‖b‖ ≤ κ := mul_le_of_le_one_right hκ hb
    exact ⟨by nlinarith, fun e => le_antisymm (by nlinarith) u0⟩

/-- **Times and fibres are recovered.** -/
theorem injOn_retreat (hκ : 0 < κ) (hκ1 : κ < 1) :
    InjOn (fun p : ℝ × ℂ => retreat κ p.1 p.2) (Icc 0 1 ×ˢ closedBall 0 1) := by
  rintro ⟨u, b⟩ ⟨hu, hb⟩ ⟨u', b'⟩ ⟨hu', hb'⟩ he
  rw [mem_closedBall_zero_iff] at hb hb'
  obtain ⟨hs, hv⟩ := Prod.ext_iff.1 he
  wlog hle : u ≤ u' generalizing u b u' b'
  · exact (this u' b' hu' hb' u b hu hb he.symm hs.symm hv.symm (le_of_not_ge hle)).symm
  obtain ⟨u0, u1⟩ := hu
  obtain ⟨u0', u1'⟩ := hu'
  have hN := congrArg norm hv
  simp only [norm_retreat_snd hκ.le ⟨u0, u1⟩, norm_retreat_snd hκ.le ⟨u0', u1'⟩] at hN
  simp only [retreat, levelPush] at hs
  -- it is enough that the times and the radii agree
  suffices key : u = u' ∧ ‖b‖ = ‖b'‖ by
    obtain ⟨rfl, hr⟩ := key
    have hr' : levelRadius b = levelRadius b' := by rw [levelRadius, levelRadius, hr]
    simp only [retreat, levelBase, smul_smul, ← add_smul, hr'] at hv
    have hc : 0 < (1 - u) * (levelRadius b')⁻¹ + u * κ := by
      rcases u0.eq_or_lt with rfl | h
      · simp [levelRadius_pos]
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (by linarith) (inv_nonneg.2 (levelRadius_pos _).le)) (mul_pos h hκ)
    exact Prod.ext rfl (smul_right_injective ℂ hc.ne' hv)
  rcases levelRadius_cases b with ⟨h, hr⟩ | ⟨h, hr⟩ <;>
    rcases levelRadius_cases b' with ⟨h', hr'⟩ | ⟨h', hr'⟩ <;>
    rw [hr, hr'] at hN hs
  · obtain rfl : u = u' := by linarith
    refine ⟨rfl, mul_left_cancel₀ ?_ hN⟩
    rcases u0.eq_or_lt with rfl | h0
    · norm_num
    · have := mul_pos h0 hκ
      exact (add_pos_of_nonneg_of_pos (div_nonneg (by linarith) (by norm_num)) this).ne'
  · exfalso
    have hS : u = 1 - 2 * (1 - u') * (1 - ‖b'‖) := by linarith
    rcases u1'.eq_or_lt with rfl | h1
    · obtain rfl : u = 1 := by linarith
      simp at hN
      rcases hN with hN | hN <;> linarith
    · nlinarith [mul_pos (sub_pos.2 h1) (show 0 < ‖b'‖ - 1 / 2 by linarith)]
  · exfalso
    have hS : u' = 1 - 2 * (1 - u) * (1 - ‖b‖) := by linarith
    rcases u1.eq_or_lt with rfl | h1
    · obtain rfl : u' = 1 := le_antisymm u1' hle
      simp at hN
      rcases hN with hN | hN <;> linarith
    · have hlt : u < u' := by nlinarith
      have e : ((1 - u) / ‖b‖ + u * κ) * ‖b‖ = 1 - u + u * κ * ‖b‖ := by
        field_simp [(lt_trans (by norm_num) h : 0 < ‖b‖).ne']
      rw [e] at hN
      have := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * (1 - u') + u' * κ by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left h.le (mul_nonneg u0 hκ.le)]
  · have hpos : ∀ {x : ℂ}, 1 / 2 < ‖x‖ → ‖x‖ ≠ 0 := fun hx => by linarith
    rw [add_mul, div_mul_cancel₀ _ (hpos h), add_mul, div_mul_cancel₀ _ (hpos h')] at hN
    rcases hle.eq_or_lt with rfl | hlt
    · refine ⟨rfl, ?_⟩
      rcases u1.eq_or_lt with rfl | h1
      · exact mul_left_cancel₀ hκ.ne' (by linarith)
      · exact mul_left_cancel₀ (sub_pos.2 h1).ne' (by linarith)
    · exfalso
      rcases u1'.eq_or_lt with rfl | h1
      · have : (1 - u) * (1 - ‖b‖) = 0 := by linarith
        rcases mul_eq_zero.1 this with e | e
        · linarith
        · rw [show ‖b‖ = 1 by linarith] at hN
          nlinarith [mul_le_mul_of_nonneg_left hb' hκ.le]
      · have hle' : ‖b'‖ ≤ ‖b‖ := by
          nlinarith [mul_nonneg (sub_pos.2 hlt).le (sub_nonneg.2 hb)]
        nlinarith [mul_le_mul_of_nonneg_left hle' (mul_nonneg u0' hκ.le),
          mul_pos (sub_pos.2 hlt) (show 0 < 1 - κ * ‖b‖ by nlinarith)]

/-! ### The face -/

theorem kinkCore_mem_kinkBody (n : ℤ) {c : ℂ} (hc : ‖c‖ = 1) (hb : ‖b‖ ≤ 1) :
    kinkCore n (c, b) ∈ kinkBody n := by
  obtain ⟨p, hp, e, he, hpe⟩ := exists_twistedStage_eq n (z := (c, b)) hc hb
  exact Or.inl ⟨(p, e), ⟨hp, mem_closedBall_zero_iff.2 he⟩, hpe⟩

/-- The retreat starts at the place of the levelled child. -/
theorem retreatPlace_zero (n : ℤ) (κ a : ℝ) (hb : ‖b‖ ≤ 1) :
    retreatPlace n κ 0 a b = levelPlace n (levelKink n (loopPoint a, b)) := by
  obtain ⟨h1, h2⟩ := levelKink_base n (z := (loopPoint a, b)) (mem_handle (norm_loopPoint a).le hb)
  rw [retreatPlace, levelPlace, h2]
  simp only [retreat, levelPush, h1]
  simp

variable {X : Type*} [TopologicalSpace X] {K : ℂ × ℂ → X}

/-- The retreating face is continuous. -/
theorem continuousOn_retreatPlace (hn : n = 1 ∨ n = -1) (hK : IsPlumbed n K) (hκ : 0 ≤ κ)
    (hκ1 : κ < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℂ => K (retreatPlace n κ p.1 p.2.1 p.2.2))
      (Icc 0 1 ×ˢ (univ ×ˢ closedBall 0 1)) := by
  set D : Set (ℝ × ℝ × ℂ) := Icc 0 1 ×ˢ (univ ×ˢ closedBall 0 1) with hD
  have hmem : ∀ p ∈ D, ‖(retreat κ p.1 p.2.2).2‖ ≤ 1 := fun p hp =>
    (norm_retreat_snd_le hκ hκ1 hp.1 (mem_closedBall_zero_iff.1 hp.2.2)).1
  have hl : Continuous loopPoint := by unfold loopPoint; fun_prop
  have hs : Continuous fun p : ℝ × ℝ × ℂ => retreat κ p.1 p.2.2 :=
    (((continuous_const.sub continuous_fst).mul (((continuous_const.mul (continuous_levelRadius.comp
        continuous_snd.snd)).sub continuous_const).div_const _)).add
      (continuous_fst.div_const _)).prodMk
      (((continuous_const.sub continuous_fst).smul (continuous_levelBase.comp continuous_snd.snd)).add
        ((continuous_fst.mul continuous_const).smul continuous_snd.snd))
  have hcore : ContinuousOn
      (fun p : ℝ × ℝ × ℂ => kinkCore n (loopPoint p.2.1, (retreat κ p.1 p.2.2).2)) D :=
    (continuousOn_kinkCore n).comp ((hl.comp continuous_snd.fst).prodMk hs.snd).continuousOn
      fun p hp => ⟨mem_closedBall_zero_iff.2 (norm_loopPoint _).le,
        mem_closedBall_zero_iff.2 (hmem p hp)⟩
  have h : ContinuousOn (fun p : ℝ × ℝ × ℂ => pushPath hK (kinkPlace n
      (kinkCore n (loopPoint p.2.1, (retreat κ p.1 p.2.2).2)))) D :=
    (continuousOn_comp_kinkPlace hn (isPlumbed_pushPath hK)).comp hcore
      fun p hp => kinkCore_mem_kinkBody n (norm_loopPoint _) (hmem p hp)
  rw [continuousOn_iff_continuous_domRestrict] at h ⊢
  have hs' : Continuous fun p : D => (⟨(retreat κ p.1.1 p.1.2.2).1, by
      obtain ⟨hu, -, hb⟩ := p.2
      have h := retreat_fst_mem (κ := κ) hu (mem_closedBall_zero_iff.1 hb)
      exact ⟨le_trans (by linarith [hu.1]) h.1, h.2⟩⟩ : ↥(Icc (0 : ℝ) (1 / 4))) :=
    Continuous.subtype_mk (hs.fst.comp continuous_subtype_val) _
  refine (h.eval hs').congr fun p => ?_
  exact pushPath_apply hK (mem_domain_kinkPlace hn
    (kinkCore_mem_kinkBody n (norm_loopPoint _) (hmem _ p.2))) _

/-- **The retreating face is embedded.** -/
theorem eq_of_retreatPlace_eq (hn : n = 1 ∨ n = -1) (hK : IsPlumbed n K) (hκ : 0 < κ)
    (hκ1 : κ < 1) {u' a a' : ℝ} {b' : ℂ} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (hb : ‖b‖ ≤ 1) (hb' : ‖b'‖ ≤ 1)
    (h : K (retreatPlace n κ u a b) = K (retreatPlace n κ u' a' b')) :
    u = u' ∧ loopPoint a = loopPoint a' ∧ b = b' := by
  have key : ∀ {u a : ℝ} {b : ℂ}, u ∈ Icc (0 : ℝ) 1 → ‖b‖ ≤ 1 →
      kinkCore n (loopPoint a, (retreat κ u b).2) ∈ kinkBody n ∧
        (retreat κ u b).1 ∈ Ico (0 : ℝ) 1 ∧
        IsTopPoint n (kinkCore n (loopPoint a, (retreat κ u b).2)) := fun hu hb => by
    have h1 := (norm_retreat_snd_le hκ.le hκ1 hu hb).1
    obtain ⟨h2, h3⟩ := retreat_fst_mem (κ := κ) hu hb
    exact ⟨kinkCore_mem_kinkBody n (norm_loopPoint _) h1, ⟨by linarith [hu.1], by linarith⟩,
      Or.inr ⟨_, _, norm_loopPoint _, h1, rfl⟩⟩
  obtain ⟨k1, k2, k3⟩ := key (a := a) hu hb
  obtain ⟨k1', k2', k3'⟩ := key (a := a') hu' hb'
  obtain ⟨es, ew⟩ := eq_of_thicken_eq hn hK k1 k1' k2 k2' (fun _ => k3) (fun _ => k3') h
  have hmem : ∀ {u a : ℝ} {b : ℂ}, u ∈ Icc (0 : ℝ) 1 → ‖b‖ ≤ 1 →
      ((loopPoint a, (retreat κ u b).2) : ℂ × ℂ) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    fun hu hb => ⟨mem_closedBall_zero_iff.2 (norm_loopPoint _).le,
      mem_closedBall_zero_iff.2 (norm_retreat_snd_le hκ.le hκ1 hu hb).1⟩
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (injOn_kinkCore hn (hmem hu hb) (hmem hu' hb') ew)
  obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (injOn_retreat hκ hκ1 (x₁ := (u, b)) (x₂ := (u', b'))
    ⟨hu, mem_closedBall_zero_iff.2 hb⟩ ⟨hu', mem_closedBall_zero_iff.2 hb'⟩ (Prod.ext es e2))
  exact ⟨e3, e1, e4⟩

/-- The retreat meets the rest of the handle only at the start. -/
theorem eq_zero_of_retreatPlace_eq (hn : n = 1 ∨ n = -1) (hK : IsPlumbed n K) (hκ : 0 ≤ κ)
    (hκ1 : κ < 1) {a : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hb : ‖b‖ ≤ 1) {w : ℂ × ℂ}
    (hw : w ∈ levelBody n) (h : K (retreatPlace n κ u a b) = K (levelPlace n w)) : u = 0 := by
  obtain ⟨h1, h2⟩ := norm_retreat_snd_le hκ hκ1 hu hb
  obtain ⟨g1, g2⟩ := retreat_fst_mem (κ := κ) hu hb
  obtain ⟨p1, p2⟩ := levelPush_mem (handle_bound hw.1).2
  obtain ⟨es, ew⟩ := eq_of_thicken_eq hn hK (kinkCore_mem_kinkBody n (norm_loopPoint _) h1) hw.2
    ⟨le_trans (by linarith [hu.1]) g1, by linarith⟩ ⟨p1, by linarith⟩
    (fun _ => Or.inr ⟨_, _, norm_loopPoint _, h1, rfl⟩)
    (fun hs => Or.inl (norm_levelBase_of_push hs)) h
  rcases p1.eq_or_lt with e | e
  · exact le_antisymm (by linarith [es, e]) hu.1
  · refine h2 ((norm_kinkCore_snd_eq_one_iff n (z := (loopPoint a, (retreat κ u b).2))
      (norm_loopPoint _).le h1).1 ?_)
    rw [ew]
    exact norm_levelBase_of_push e

/-- **The fibres of the face of a small disc moved onto the frames of the socket**, through small
fibres. -/
theorem exists_smallFibreSweep {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc (-Real.pi) Real.pi))
    (hθm : MapsTo θ (Icc (-Real.pi) Real.pi) (Icc 0 (Real.pi / 2))) (hθ1 : θ Real.pi = Real.pi / 2)
    (hθ0 : θ (-Real.pi) = 0) :
    ∃ κ ∈ Ioc (0 : ℝ) (1 / 64), ∀ n : ℤ, n = 1 ∨ n = -1 → ∃ G : ℝ → ℝ → ℂ → ℝ × ℝ,
      ContinuousOn (fun p : ℝ × ℝ × ℂ => G p.1 p.2.1 p.2.2)
        (Icc 0 1 ×ˢ (Icc (-Real.pi) Real.pi ×ˢ closedBall 0 1)) ∧
      (∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ,
        G 0 a b = faceFibre n (1 / 4) a (faceSquare n (loopPoint a) (κ • b))) ∧
      (∀ a b, G 1 a b = κ • loopTwist n (θ a) (b.im, b.re)) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (-Real.pi) Real.pi, InjOn (G μ a) (closedBall 0 1)) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (-Real.pi) Real.pi, G μ a 0 = 0) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 →
        |(G μ a b).1| ≤ 1 / 32 ∧ |(G μ a b).2| ≤ 1 / 32) ∧
      ∀ μ ∈ Icc (0 : ℝ) 1, ∀ b : ℂ, ‖b‖ ≤ 1 →
        G μ (-Real.pi) b =
          ((n : ℝ) * (G μ Real.pi b).2, -((n : ℝ) * (G μ Real.pi b).1)) := by
  have hkey : ∀ n : ℤ, n = 1 ∨ n = -1 → ∃ δ > (0 : ℝ), ∀ δ', 0 < δ' → δ' ≤ δ → δ' ≤ 1 →
      ∃ G : ℝ → ℝ → ℂ → ℝ × ℝ,
      ContinuousOn (fun p : ℝ × ℝ × ℂ => G p.1 p.2.1 p.2.2)
        (Icc 0 1 ×ˢ (Icc (-Real.pi) Real.pi ×ˢ closedBall 0 1)) ∧
      (∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ,
        G 0 a b = faceFibre n (1 / 4) a (faceSquare n (loopPoint a) ((δ' / 64) • b))) ∧
      (∀ a b, G 1 a b = (δ' / 64) • loopTwist n (θ a) (b.im, b.re)) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (-Real.pi) Real.pi, InjOn (G μ a) (closedBall 0 1)) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (-Real.pi) Real.pi, G μ a 0 = 0) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 →
        |(G μ a b).1| ≤ 1 / 32 ∧ |(G μ a b).2| ≤ 1 / 32) ∧
      ∀ μ ∈ Icc (0 : ℝ) 1, ∀ b : ℂ, ‖b‖ ≤ 1 →
        G μ (-Real.pi) b =
          ((n : ℝ) * (G μ Real.pi b).2, -((n : ℝ) * (G μ Real.pi b).1)) := by
    intro n hn
    obtain ⟨G, hc, h0, h1, hi, hz, -, hg⟩ :=
      exists_fibreSweep hn (κ := 1 / 64) (by norm_num) le_rfl hθ hθm hθ1 hθ0
    have hK : IsCompact
        ((Icc 0 1 ×ˢ (Icc (-Real.pi) Real.pi ×ˢ closedBall 0 1)) : Set (ℝ × ℝ × ℂ)) :=
      isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hc) (1 / 32) (by norm_num)
    refine ⟨δ / 2, half_pos hδ, fun δ' hδ' hle h1' => ?_⟩
    have hsm : ∀ {b : ℂ}, ‖b‖ ≤ 1 → ‖δ' • b‖ ≤ 1 ∧ ‖δ' • b‖ < δ := fun {b} hb => by
      rw [norm_smul, Real.norm_of_nonneg hδ'.le]
      constructor <;> nlinarith [norm_nonneg b]
    refine ⟨fun μ a b => G μ a (δ' • b), ?_, fun a ha b => ?_, fun a b => ?_,
      fun μ hμ a ha b hb b' hb' e => ?_, fun μ hμ a ha => ?_, fun μ hμ a ha b hb => ?_,
      fun μ hμ b hb => hg μ hμ _ (hsm hb).1⟩
    · exact hc.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
        (continuous_snd.snd.const_smul δ'))).continuousOn fun p hp =>
        ⟨hp.1, hp.2.1, mem_closedBall_zero_iff.2 (hsm (mem_closedBall_zero_iff.1 hp.2.2)).1⟩
    · beta_reduce
      rw [h0 a ha, smul_smul, div_mul_eq_mul_div, one_mul]
    · simp only [h1, loopTwist, Complex.smul_im, Complex.smul_re, smul_eq_mul, Prod.smul_mk]
      exact Prod.ext (by ring) (by ring)
    · rw [mem_closedBall_zero_iff] at hb hb'
      exact smul_right_injective ℂ hδ'.ne' (hi μ hμ a ha (mem_closedBall_zero_iff.2 (hsm hb).1)
        (mem_closedBall_zero_iff.2 (hsm hb').1) e)
    · beta_reduce
      rw [smul_zero, hz μ hμ a ha]
    · have hd := hu (μ, a, δ' • b) ⟨hμ, ha, mem_closedBall_zero_iff.2 (hsm hb).1⟩ (μ, a, 0)
        ⟨hμ, ha, mem_closedBall_self zero_le_one⟩ (by
          rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, dist_zero_right]
          exact max_lt hδ (max_lt hδ (hsm hb).2))
      simp only [hz μ hμ a ha, dist_zero_right] at hd
      exact ⟨(norm_fst_le _).trans hd.le, (norm_snd_le _).trans hd.le⟩
  obtain ⟨δ₁, h₁, k₁⟩ := hkey 1 (Or.inl rfl)
  obtain ⟨δ₂, h₂, k₂⟩ := hkey (-1) (Or.inr rfl)
  set δ := min (min δ₁ δ₂) 1
  have hδ : 0 < δ := lt_min (lt_min h₁ h₂) one_pos
  refine ⟨δ / 64, ⟨by positivity, by linarith [min_le_right (min δ₁ δ₂) 1]⟩, fun n hn => ?_⟩
  rcases hn with rfl | rfl
  · exact k₁ δ hδ ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _)
  · exact k₂ δ hδ ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)

end

end CapModel

end DiscEmbedding
