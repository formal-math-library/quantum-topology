/-
The sweep of the face of a twisted child to the front of its corner.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.BodyChart
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Fronts
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Retreat
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Shadow

/-!
# The sweep of the face to the corner

Over the circle of a twisted child the collar of its levelled attaching region is mapped into the
chart of the pair: first the face retreats into a small disc of fibres, then its real coordinates
follow the fronts up to the front of the corner while, on the second half of the way, the small
fibres turn onto the frames of the socket.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.isShadowed_stretch`: the fronts stay in the shadow.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.quadrantGlue_stretch`: their two ends are glued.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_sweepPart`: the sweep.
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace DiscEmbedding

open StageHandle

namespace CapModel

theorem loopPoint_neg_pi : loopPoint (-Real.pi) = loopPoint Real.pi := by
  simp [loopPoint, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- Over small square coordinates the angles of the face are acute. -/
theorem cos_faceAngles_nonneg {n : ℤ} (hn : n = 1 ∨ n = -1) {a : ℝ}
    (ha : a ∈ Icc (-Real.pi) Real.pi) {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1 / 64) :
    0 ≤ Real.cos (faceAngles n a v).1 ∧ 0 ≤ Real.cos (faceAngles n a v).2 := by
  obtain ⟨-, h1, h2⟩ := abs_anglePath_le hn ⟨le_rfl, zero_le_one⟩ ha hv
  rw [show anglePath n 0 a v = faceAngles n a v by simp [anglePath, faceAngles]] at h1 h2
  exact ⟨Real.cos_nonneg_of_mem_Icc (abs_le.1 (h1.trans (by linarith [Real.pi_gt_three]))),
    Real.cos_nonneg_of_mem_Icc (abs_le.1 (h2.trans (by linarith [Real.pi_gt_three])))⟩

theorem norm_faceSquare (n : ℤ) (c b : ℂ) : ‖faceSquare n c b‖ = ‖b‖ :=
  (norm_square _).trans (norm_kinkFibre _ _)

theorem abs_chartFibre {e B₁ B₂ c : ℝ} (he : 0 ≤ e) (r : Bool) (h1 : |B₁| ≤ c) (h2 : |B₂| ≤ c) :
    |(chartFibre r (e • (B₁, B₂))).re| ≤ e * c ∧ |(chartFibre r (e • (B₁, B₂))).im| ≤ e * c := by
  cases r <;>
    simp only [chartFibre, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Bool.false_eq_true, if_false,
      if_true, abs_neg, abs_mul, abs_of_nonneg he] <;>
    exact ⟨mul_le_mul_of_nonneg_left h1 he, mul_le_mul_of_nonneg_left h2 he⟩

end CapModel

open CapModel

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq pq' : (ι × ℂ) × (ι × ℂ)}
  {e X₀ R v a : ℝ} {B : ℝ × ℝ}

/-- **The fronts stay in the shadow**, and where the chart is used. -/
theorem isShadowed_stretch
    (hrise : IsRising (Icc (-1) 2) (Icc (-Real.pi) Real.pi) {a | socketParam a ≤ 5 / 8}
      (fun u a => P.stretch e X₀ u a B) ∧ ∀ u ∈ Icc (-1 : ℝ) 2, ∀ a ∈ Icc (-Real.pi) Real.pi,
        0 ≤ (P.stretch e X₀ u a B).1 ∧ 0 ≤ (P.stretch e X₀ u a B).2)
    (hR : 8 * R ≤ P.scale) (he : 0 ≤ e) (heR : 6 * e ≤ R) (hX : 0 ≤ X₀) (hXR : X₀ ≤ R)
    (hB1 : |B.1| ≤ 1 / 32) (hB2 : |B.2| ≤ 1 / 32) (r : Bool) (hv : v ∈ Icc (-1 : ℝ) 2)
    (ha : a ∈ Icc (-Real.pi) Real.pi) :
    P.IsShadowed e X₀ (P.stretch e X₀ v a B, chartFibre r (e • B)) ∧
      (P.stretch e X₀ v a B, chartFibre r (e • B)) ∈ P.quadrantDom (2 * R) ∧
      (0 ≤ (P.stretch e X₀ v a B).1 ∧ 0 ≤ (P.stretch e X₀ v a B).2) ∧
      |(chartFibre r (e • B)).re| ≤ e / 8 ∧ |(chartFibre r (e • B)).im| ≤ e / 8 := by
  obtain ⟨hr, h0⟩ := hrise
  obtain ⟨p0, q0⟩ := h0 v hv a ha
  have hp := hr.fst_le v hv 2 ⟨by norm_num, le_rfl⟩ hv.2 a ha
  have hq := hr.snd_le v hv 2 ⟨by norm_num, le_rfl⟩ hv.2 a ha
  rw [P.stretch_two] at hp hq
  obtain ⟨A1, A2⟩ := abs_chartFibre (B₁ := B.1) (B₂ := B.2) he r hB1 hB2
  rw [Prod.mk.eta] at A1 A2
  have hs := socketParam_mem ha
  have hsh : P.IsShadowed e X₀ (P.stretch e X₀ v a B, chartFibre r (e • B)) :=
    ⟨A1.trans (by linarith), A2.trans (by linarith), by dsimp only; linarith,
      by dsimp only; linarith, _, hs, hp, hq⟩
  exact ⟨hsh, hsh.mem_quadrantDom hR heR (by rwa [abs_of_nonneg hX]), ⟨p0, q0⟩,
    A1.trans (by linarith), A2.trans (by linarith)⟩

/-- **The two ends of a family of fronts are glued**, the fibres turned by a quarter. -/
theorem quadrantGlue_stretch (he : 0 < e) (h6 : 6 * e ≤ P.scale) (r : Bool) (v : ℝ) (B : ℝ × ℝ) :
    P.QuadrantGlue pq (P.stretch e X₀ v Real.pi B, chartFibre r (e • B))
      (P.stretch e X₀ v (-Real.pi) ((rowSense (C.sign pq) r : ℝ) * B.2,
          -((rowSense (C.sign pq) r : ℝ) * B.1)),
        chartFibre r (e • ((rowSense (C.sign pq) r : ℝ) * B.2,
          -((rowSense (C.sign pq) r : ℝ) * B.1)))) := by
  obtain hn | hn := rowSense_eq (C.sign pq) r <;>
    obtain ⟨g1, g2, g3⟩ := P.stretch_ends (X₀ := X₀) (n := (rowSense (C.sign pq) r : ℝ))
      (by rw [hn]; norm_num) he h6 v B <;>
    obtain ⟨-, g2', -⟩ := P.stretch_ends (X₀ := X₀) (n := (1 : ℝ)) (one_mul 1) he h6 v
      ((rowSense (C.sign pq) r : ℝ) * B.2, -((rowSense (C.sign pq) r : ℝ) * B.1)) <;>
    refine ⟨g1, g2', g3, ?_⟩ <;>
    cases r <;> cases hb : C.sign pq <;>
    simp_all [rowSense, signValue, chartFibre]

/-- A place of the chart at the same point as a front of a family is a front of it at the same
point of the circle. -/
theorem eq_stretch_of_quadrant_eq {r : Bool} (hR : 8 * R ≤ P.scale) (hrow : P.RowsIn (2 * R))
    (he : 0 < e) (heR : 6 * e ≤ R) (hX : 0 ≤ X₀) (hXR : X₀ ≤ R)
    (hrise : ∀ B : ℝ × ℝ, |B.1| ≤ 1 / 32 → |B.2| ≤ 1 / 32 →
      IsRising (Icc (-1) 2) (Icc (-Real.pi) Real.pi) {a | socketParam a ≤ 5 / 8}
        (fun u a => P.stretch e X₀ u a B) ∧ ∀ u ∈ Icc (-1 : ℝ) 2, ∀ a ∈ Icc (-Real.pi) Real.pi,
          0 ≤ (P.stretch e X₀ u a B).1 ∧ 0 ≤ (P.stretch e X₀ u a B).2)
    (hpq : pq ∈ C.pairs) (hpq' : pq' ∈ C.pairs) {B : ℝ → ℝ × ℝ}
    (hB : ∀ a ∈ Icc (-Real.pi) Real.pi, |(B a).1| ≤ 1 / 32 ∧ |(B a).2| ≤ 1 / 32)
    (hBg : B (-Real.pi) = ((rowSense (C.sign pq) r : ℝ) * (B Real.pi).2,
      -((rowSense (C.sign pq) r : ℝ) * (B Real.pi).1)))
    (hv : v ∈ Icc (-1 : ℝ) 2) (ha : a ∈ Icc (-Real.pi) Real.pi) {y : (ℝ × ℝ) × ℂ}
    (hy : y ∈ P.quadrantDom (2 * R))
    (h : P.quadrant pq' y = P.quadrant pq (P.stretch e X₀ v a (B a), chartFibre r (e • B a))) :
    pq' = pq ∧ ∃ a' ∈ Icc (-Real.pi) Real.pi, loopPoint a' = loopPoint a ∧
      y = (P.stretch e X₀ v a' (B a'), chartFibre r (e • B a')) := by
  have ht := P.scale_pos.1
  have h6 : 6 * e ≤ P.scale := by linarith
  have hπ := Real.pi_pos
  obtain ⟨b1, b2⟩ := hB a ha
  obtain ⟨hr, -⟩ := hrise _ b1 b2
  obtain ⟨-, hdom, -, -⟩ :=
    P.isShadowed_stretch (hrise _ b1 b2) hR he.le heR hX hXR b1 b2 r hv ha
  obtain ⟨t1, t2, -⟩ := P.stretch_ends (X₀ := X₀) (n := (1 : ℝ)) (one_mul 1) he h6 v (B a)
  obtain ⟨rfl, e1 | hg | hg⟩ := P.quadrant_eq_cases (by linarith) hrow hpq' hpq hy hdom h
  · exact ⟨rfl, a, ha, rfl, e1⟩
  · obtain rfl : a = -Real.pi := by
      by_contra hne
      have hlt := (hr.isFront v hv).snd_lt (-Real.pi) ⟨le_rfl, by linarith⟩ a ha
        (lt_of_le_of_ne ha.1 (Ne.symm hne))
        (show socketParam (-Real.pi) ≤ 5 / 8 by rw [socketParam_neg_pi]; norm_num)
      exact hlt.ne (hg.2.1.trans t2.symm)
    refine ⟨rfl, Real.pi, ⟨by linarith, le_rfl⟩, loopPoint_neg_pi.symm, ?_⟩
    have hg' := P.quadrantGlue_stretch (X₀ := X₀) (pq := pq') he h6 r v (B Real.pi)
    rw [← hBg] at hg'
    obtain ⟨g1, g2, g3, g4⟩ := hg
    obtain ⟨f1, f2, f3, f4⟩ := hg'
    refine Prod.ext (Prod.ext (g1.trans f1.symm) (g3.symm.trans f3)) ?_
    have e5 := Complex.ext_iff.1 (g4.symm.trans f4)
    have hs : signValue (C.sign pq') ≠ 0 := fun e => by
      have := abs_signValue (C.sign pq'); rw [e, abs_zero] at this; exact zero_ne_one this
    simp only [neg_inj, mul_eq_mul_left_iff, hs, or_false] at e5
    exact Complex.ext e5.2 e5.1
  · obtain rfl : a = Real.pi := by
      by_contra hne
      have hlt := (hr.isFront v hv).fst_lt a ha Real.pi ⟨by linarith, le_rfl⟩
        (lt_of_le_of_ne ha.2 hne) (show ¬socketParam Real.pi ≤ 5 / 8 by
          rw [socketParam_pi]; norm_num)
      exact hlt.ne (hg.1.trans t1.symm)
    refine ⟨rfl, -Real.pi, ⟨le_rfl, by linarith⟩, loopPoint_neg_pi, ?_⟩
    have hg' := P.quadrantGlue_stretch (X₀ := X₀) (pq := pq') he h6 r v (B Real.pi)
    rw [← hBg] at hg'
    obtain ⟨g1, g2, g3, g4⟩ := hg
    obtain ⟨f1, f2, f3, f4⟩ := hg'
    exact Prod.ext (Prod.ext (g3.trans f3.symm) (g2.trans f2.symm)) (g4.trans f4.symm)

/-- **The sweep of the face to the front of the corner.** -/
theorem exists_sweepPart : ∃ κ ∈ Ioc (0 : ℝ) (1 / 64), ∀ R : ℝ, 0 < R → 8 * R ≤ P.scale →
    P.RowsIn (2 * R) → ∃ c ∈ Ioc (0 : ℝ) R, ∀ X₀ ∈ Ioc (0 : ℝ) c, ∀ e, 0 < e → 16 * e ≤ X₀ →
      ∀ r : Bool, ∀ pq ∈ C.pairs, ∃ F : ℝ → ℝ → ℂ → M,
        ContinuousOn (fun p : ℝ × ℝ × ℂ => F p.1 p.2.1 p.2.2)
          (Icc 0 3 ×ˢ (Icc (-Real.pi) Real.pi ×ˢ closedBall 0 1)) ∧
        (∀ u ∈ Icc (0 : ℝ) 3, ∀ b : ℂ, ‖b‖ ≤ 1 → F u (-Real.pi) b = F u Real.pi b) ∧
        (∀ a, ∀ b : ℂ, ‖b‖ ≤ 1 → F 0 a b = P.rowPlumbing pq e r
          (levelPlace (rowSense (C.sign pq) r) (levelKink (rowSense (C.sign pq) r)
            (loopPoint a, b)))) ∧
        (∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 → F 3 a b = P.loop pq
          ((socketParam a : ℂ) + ((e * κ * b.im : ℝ) : ℂ) * Complex.I,
            cornerPhase * ((X₀ : ℂ) +
              ((e * κ * ((if r then 1 else -1) * b.re) : ℝ) : ℂ) * Complex.I))) ∧
        (∀ u ∈ Icc (0 : ℝ) 3, ∀ u' ∈ Icc (0 : ℝ) 3, ∀ a ∈ Icc (-Real.pi) Real.pi,
          ∀ a' ∈ Icc (-Real.pi) Real.pi, ∀ b b' : ℂ, ‖b‖ ≤ 1 → ‖b'‖ ≤ 1 →
            F u a b = F u' a' b' → u = u' ∧ loopPoint a = loopPoint a' ∧ b = b') ∧
        (∀ u ∈ Icc (0 : ℝ) 3, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 →
          ∀ w ∈ levelBody (rowSense (C.sign pq) r),
            F u a b = P.rowPlumbing pq e r (levelPlace (rowSense (C.sign pq) r) w) → u = 0) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 →
          ∃ s ∈ Icc (0 : ℝ) (1 / 4), ∃ w ∈ kinkBody (rowSense (C.sign pq) r),
            F u a b = P.rowPlumbing pq e r (thicken s (kinkPlace (rowSense (C.sign pq) r) w))) ∧
        (∀ u ∈ Icc (1 : ℝ) 3, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 →
          ∃ y : (ℝ × ℝ) × ℂ, P.IsShadowed e X₀ y ∧ y ∈ P.quadrantDom (2 * R) ∧ 0 ≤ y.1.1 ∧
            0 ≤ y.1.2 ∧ |y.2.re| ≤ e / 8 ∧ |y.2.im| ≤ e / 8 ∧ F u a b = P.quadrant pq y) ∧
        ∀ u ∈ Icc (0 : ℝ) 3, ∀ a ∈ Icc (-Real.pi) Real.pi,
          F u a 0 = P.quadrant pq (P.stretch e X₀ (u - 1) a (0, 0), 0) := by
  have hθ : ContinuousOn (fun a => cornerAngle (4 * socketParam a - 2))
      (Icc (-Real.pi) Real.pi) :=
    contDiff_cornerAngle.continuous.comp_continuousOn
      ((continuousOn_const.mul continuousOn_socketParam).sub continuousOn_const)
  obtain ⟨κ, hκ, hG⟩ := exists_smallFibreSweep hθ (fun a _ => cornerAngle_mem _)
    (by rw [socketParam_pi]; exact cornerAngle_of_ge (by norm_num))
    (by rw [socketParam_neg_pi]; exact cornerAngle_of_le (by norm_num))
  refine ⟨κ, hκ, fun R hR0 hR hrow => ?_⟩
  obtain ⟨c, hc, -, hrise⟩ := P.exists_isRising_stretch
  refine ⟨min c R, ⟨lt_min hc hR0, min_le_right _ _⟩, fun X₀ hX e he h16 r pq hpq => ?_⟩
  obtain ⟨hX0, hXc⟩ := hX
  obtain ⟨hXc, hXR⟩ := le_min_iff.1 hXc
  replace hrise := hrise X₀ ⟨hX0, hXc⟩ e he h16
  have ht := P.scale_pos.1
  have heR : 6 * e ≤ R := by linarith
  have h6R : 6 * e ≤ 2 * R := by linarith
  have h6 : 6 * e ≤ P.scale := by linarith
  have hπ := Real.pi_pos
  set n := rowSense (C.sign pq) r with hndef
  have hn : n = 1 ∨ n = -1 := rowSense_eq _ _
  obtain ⟨G, hGc, hG0, hG1, hGi, hGz, hGs, hGg⟩ := hG n hn
  have hK : IsPlumbed n (P.rowPlumbing pq e r) :=
    P.isPlumbed_rowPlumbing he h6R (by linarith) hrow hpq r
  have hκ1 : κ < 1 := by linarith [hκ.2]
  -- the places of the second stage
  set μ : ℝ → ℝ := fun v => max 0 (v - 1) with hμdef
  have hμ : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 2 → μ v ∈ Icc (0 : ℝ) 1 := fun hv =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [hv.2])⟩
  set Z : ℝ → ℝ → ℂ → (ℝ × ℝ) × ℂ := fun v a b =>
    (P.stretch e X₀ v a (G (μ v) a b), chartFibre r (e • G (μ v) a b)) with hZdef
  have hZ : ∀ v ∈ Icc (0 : ℝ) 2, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 →
      P.IsShadowed e X₀ (Z v a b) ∧ Z v a b ∈ P.quadrantDom (2 * R) ∧
        (0 ≤ (Z v a b).1.1 ∧ 0 ≤ (Z v a b).1.2) ∧
        |(Z v a b).2.re| ≤ e / 8 ∧ |(Z v a b).2.im| ≤ e / 8 := fun v hv a ha b hb =>
    have hB := hGs _ (hμ hv) a ha b hb
    P.isShadowed_stretch (hrise _ hB.1 hB.2) hR he.le heR hX0.le hXR hB.1 hB.2 r
      ⟨by linarith [hv.1], hv.2⟩ ha
  have hzero : Z 0 = fun a b => (loopFront P.scale P.len e (1 / 4) a (G 0 a b),
      chartFibre r (e • G 0 a b)) := by
    funext a b
    simp only [hZdef, hμdef, P.stretch_push le_rfl, zero_add,
      show max (0 : ℝ) (0 - 1) = 0 by norm_num]
  have hface : ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 →
      P.rowPlumbing pq e r (retreatPlace n κ 1 a b) = P.quadrant pq (Z 0 a b) := by
    intro a ha b hb
    have hv : ‖κ • b‖ ≤ 1 / 64 := by
      rw [norm_smul, Real.norm_of_nonneg hκ.1.le]
      exact (mul_le_of_le_one_right hκ.1.le hb).trans hκ.2
    obtain ⟨c1, c2⟩ := cos_faceAngles_nonneg hn ha
      (v := faceSquare n (loopPoint a) (κ • b)) ((norm_faceSquare _ _ _).trans_le hv)
    simp only [retreatPlace, retreat, sub_self, zero_mul, zero_smul, zero_add, one_mul]
    rw [P.rowPlumbing_thicken_face he h6 hpq r ⟨by norm_num, by norm_num⟩ ha (by linarith) c1 c2]
    simp only [← hndef, hzero, hG0 a ha b]
  have hbody : ∀ {v a : ℝ} {b : ℂ}, v ∈ Ioc (0 : ℝ) 2 → a ∈ Icc (-Real.pi) Real.pi → ‖b‖ ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) (1 / 4), ∀ w ∈ kinkBody n,
        P.quadrant pq (Z v a b) ≠ P.rowPlumbing pq e r (thicken s (kinkPlace n w)) := by
    intro v a b hv ha hb s hs w hw h
    have hz := mapsTo_thicken (s := s) ⟨hs.1, by linarith [hs.2]⟩ (mem_domain_kinkPlace hn hw)
    rw [← P.quadrant_rowChart he h6 r hpq hz] at h
    have hv' : v ∈ Icc (0 : ℝ) 2 := Ioc_subset_Icc_self hv
    obtain ⟨-, a', ha', -, hy⟩ := P.eq_stretch_of_quadrant_eq (r := r) hR hrow he heR hX0.le hXR
      hrise hpq hpq (B := fun a => G (μ v) a b) (fun a ha => hGs _ (hμ hv') a ha b hb)
      (hGg _ (hμ hv') b hb) ⟨by linarith [hv.1], hv.2⟩ ha
      (P.rowChart_mem he h6R (by linarith) r hz) h.symm
    obtain ⟨y1, y2⟩ := Prod.ext_iff.1 hy
    obtain ⟨a'', ha'', l1, l2⟩ := P.exists_rowChart_le_loopFront he h6 r hn hs hw y2.symm
    obtain ⟨b1, b2⟩ := hGs _ (hμ hv') a' ha' b hb
    obtain ⟨hr, -⟩ := hrise _ b1 b2
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := by norm_num
    have hv1 : v ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hv.1], hv.2⟩
    rw [y1] at l1 l2
    refine (hr.isFront 0 h0).ne_of_le_of_lt ha'' ha' (x := (P.stretch e X₀ v a' (G (μ v) a' b)))
      ?_ ?_ (hr.fst_le 0 h0 v hv1 hv.1.le a' ha') (hr.snd_le 0 h0 v hv1 hv.1.le a' ha')
      (hr.fst_lt 0 h0 v hv1 hv.1 a' ha') (hr.snd_lt 0 h0 v hv1 hv.1 a' ha') rfl
    all_goals simp only [P.stretch_push le_rfl, zero_add]
    exacts [l1, l2]
  set F : ℝ → ℝ → ℂ → M := fun u a b =>
    if u ≤ 1 then P.rowPlumbing pq e r (retreatPlace n κ u a b)
    else P.quadrant pq (Z (u - 1) a b) with hFdef
  have hlo : ∀ {u : ℝ} (a : ℝ) (b : ℂ), u ≤ 1 →
      F u a b = P.rowPlumbing pq e r (retreatPlace n κ u a b) := fun a b hu => by
    simp only [hFdef, if_pos hu]
  have hhi : ∀ {u a : ℝ} {b : ℂ}, 1 ≤ u → a ∈ Icc (-Real.pi) Real.pi → ‖b‖ ≤ 1 →
      F u a b = P.quadrant pq (Z (u - 1) a b) := fun {u a b} hu ha hb => by
    rcases hu.eq_or_lt with rfl | h
    · rw [hlo a b le_rfl, hface a ha b hb, sub_self]
    · simp only [hFdef, if_neg (not_le.2 h)]
  have hsub : ∀ {u : ℝ}, u ∈ Icc (1 : ℝ) 3 → u - 1 ∈ Icc (0 : ℝ) 2 := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hretreat : ∀ {u : ℝ} {a : ℝ} {b : ℂ}, u ∈ Icc (0 : ℝ) 1 → ‖b‖ ≤ 1 →
      ∃ s ∈ Icc (0 : ℝ) (1 / 4), ∃ w ∈ kinkBody n,
        retreatPlace n κ u a b = thicken s (kinkPlace n w) := fun {u a b} hu hb => by
    obtain ⟨g1, g2⟩ := retreat_fst_mem (κ := κ) hu hb
    exact ⟨_, ⟨le_trans (by linarith [hu.1]) g1, g2⟩, _,
      kinkCore_mem_kinkBody n (norm_loopPoint a) (norm_retreat_snd_le hκ.1.le hκ1 hu hb).1, rfl⟩
  refine ⟨F, ?_, fun u hu b hb => ?_, fun a b hb => ?_, fun a ha b hb => ?_, ?_, ?_,
    fun u hu a ha b hb => ?_, fun u hu a ha b hb => ?_, fun u hu a ha => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 3 by norm_num),
      union_prod]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Icc.prod (isClosed_Icc.prod isClosed_closedBall))
      (isClosed_Icc.prod (isClosed_Icc.prod isClosed_closedBall))
    · exact ((continuousOn_retreatPlace hn hK hκ.1.le hκ1).mono
        (prod_mono le_rfl (prod_mono (subset_univ _) le_rfl))).congr
        fun p hp => hlo p.2.1 p.2.2 hp.1.2
    · have hB : ContinuousOn (fun p : ℝ × ℝ × ℂ => G (μ (p.1 - 1)) p.2.1 p.2.2)
          (Icc 1 3 ×ˢ (Icc (-Real.pi) Real.pi ×ˢ closedBall 0 1)) :=
        hGc.comp (f := fun p : ℝ × ℝ × ℂ => (μ (p.1 - 1), p.2.1, p.2.2))
          (by rw [hμdef]; fun_prop) fun p hp => ⟨hμ (hsub hp.1), hp.2⟩
      have hA : Continuous fun B : ℝ × ℝ => chartFibre r (e • B) := by
        refine Continuous.congr (f := fun B : ℝ × ℝ => ((e * B.1 : ℝ) : ℂ) +
          (((if r then 1 else -1) * (e * B.2) : ℝ) : ℂ) * Complex.I) (by fun_prop) fun B => ?_
        cases r <;> apply Complex.ext <;> simp [chartFibre]
      have hZc : ContinuousOn (fun p : ℝ × ℝ × ℂ => Z (p.1 - 1) p.2.1 p.2.2)
          (Icc 1 3 ×ˢ (Icc (-Real.pi) Real.pi ×ˢ closedBall 0 1)) :=
        ((P.continuousOn_stretch (e := e) (X₀ := X₀)).comp
          (f := fun p : ℝ × ℝ × ℂ => (p.1 - 1, p.2.1, G (μ (p.1 - 1)) p.2.1 p.2.2))
          (((continuous_fst.sub continuous_const).continuousOn).prodMk
            (continuous_snd.fst.continuousOn.prodMk hB))
          fun p hp => ⟨⟨by linarith [(hsub hp.1).1], (hsub hp.1).2⟩, hp.2.1, mem_univ _⟩).prodMk
          (hA.comp_continuousOn hB)
      exact ((P.continuousOn_quadrant (by linarith) hrow hpq).comp hZc fun p hp =>
        (hZ _ (hsub hp.1) _ hp.2.1 _ (mem_closedBall_zero_iff.1 hp.2.2)).2.1).congr
        fun p hp => hhi hp.1.1 hp.2.1 (mem_closedBall_zero_iff.1 hp.2.2)
  · rcases le_or_gt u 1 with h | h
    · rw [hlo _ b h, hlo _ b h]
      simp only [retreatPlace, loopPoint_neg_pi]
    · have hv := hsub ⟨h.le, hu.2⟩
      rw [hhi h.le ⟨le_rfl, by linarith⟩ hb, hhi h.le ⟨by linarith, le_rfl⟩ hb]
      have hg := P.quadrantGlue_stretch (X₀ := X₀) (pq := pq) he h6 r (u - 1)
        (G (μ (u - 1)) Real.pi b)
      rw [← hndef, ← hGg _ (hμ hv) b hb] at hg
      obtain ⟨-, hdom, -, hA, -⟩ := hZ _ hv Real.pi ⟨by linarith, le_rfl⟩ b hb
      refine (P.quadrant_glue ?_ hpq (hA.trans (by linarith)) hg).symm
      -- near the first axis at this end
      obtain ⟨hr, -⟩ := hrise _ (hGs _ (hμ hv) _ ⟨by linarith, le_rfl⟩ b hb).1
        (hGs _ (hμ hv) _ ⟨by linarith, le_rfl⟩ b hb).2
      refine (hr.snd_le _ ⟨by linarith [hv.1], hv.2⟩ 2 ⟨by norm_num, le_rfl⟩ hv.2 Real.pi
        ⟨by linarith, le_rfl⟩).trans ?_
      rw [P.stretch_two, socketParam_pi, cornerPlaces,
        if_pos (show (1 / 4 : ℝ) ≤ 51 / 64 by norm_num),
        cornerFoot_of_nonpos (show (1 - (4 * (51 / 64) - 2) : ℝ) ≤ 0 by norm_num),
        cornerAngle_of_ge (show (2 / 3 : ℝ) ≤ 4 * (51 / 64) - 2 by norm_num), Real.sin_pi_div_two]
      dsimp only
      linarith
  · rw [hlo a b zero_le_one, retreatPlace_zero n κ a hb]
  · rw [hhi (by norm_num) ha hb]
    simp only [hZdef, hμdef]
    norm_num only [P.stretch_two, max_eq_right, zero_le_one, hG1]
    have hR' : |e * κ * b.im| ≤ R ∧ |e * κ * ((if r then 1 else -1) * b.re)| ≤ R := by
      have hk : e * κ ≤ R := (mul_le_of_le_one_right he.le hκ1.le).trans (by linarith)
      have hk0 : 0 ≤ e * κ := mul_nonneg he.le hκ.1.le
      constructor <;> rw [abs_mul, abs_of_nonneg hk0]
      · exact (mul_le_of_le_one_right hk0 ((Complex.abs_im_le_norm b).trans hb)).trans hk
      · refine (mul_le_of_le_one_right hk0 ?_).trans hk
        cases r <;> simpa using (Complex.abs_re_le_norm b).trans hb
    rw [← P.quadrant_corner hpq hR (socketParam_mem ha) (by rwa [abs_of_pos hX0]) hR'.1 hR'.2]
    refine congrArg (fun A => P.quadrant pq (P.cornerPlaces (socketParam a) X₀, A)) ?_
    rcases hn with hn' | hn' <;> cases r <;> cases hb' : C.sign pq <;>
      simp [hndef, rowSense, hb'] at hn' <;>
      simp [chartFibre, loopTwist, cornerTwist, signValue, hndef, rowSense, hb', Complex.ext_iff] <;>
      constructor <;> ring
  · -- injectivity
    intro u hu u' hu' a ha a' ha' b b' hb hb' h
    wlog hle : u' ≤ u generalizing u u' a a' b b'
    · obtain ⟨e1, e2, e3⟩ := this u' hu' u hu a' ha' a ha b' b hb' hb h.symm (le_of_not_ge hle)
      exact ⟨e1.symm, e2.symm, e3.symm⟩
    rcases le_or_gt u 1 with hu1 | hu1
    · rw [hlo a b hu1, hlo a' b' (hle.trans hu1)] at h
      exact eq_of_retreatPlace_eq hn hK hκ.1 hκ1 ⟨hu.1, hu1⟩ ⟨hu'.1, hle.trans hu1⟩ hb hb' h
    have hv := hsub ⟨hu1.le, hu.2⟩
    rw [hhi hu1.le ha hb] at h
    rcases le_or_gt u' 1 with hu1' | hu1'
    · obtain ⟨s, hs, w, hw, hsw⟩ := hretreat (a := a') ⟨hu'.1, hu1'⟩ hb'
      rw [hlo a' b' hu1', hsw] at h
      exact absurd h (hbody ⟨by linarith, hv.2⟩ ha hb s hs w hw)
    have hv' := hsub ⟨hu1'.le, hu'.2⟩
    rw [hhi hu1'.le ha' hb'] at h
    obtain ⟨-, a'', ha'', hl, hy⟩ := P.eq_stretch_of_quadrant_eq (r := r) hR hrow he heR hX0.le hXR
      hrise hpq hpq (B := fun a => G (μ (u - 1)) a b) (fun a ha => hGs _ (hμ hv) a ha b hb)
      (hGg _ (hμ hv) b hb) ⟨by linarith [hv.1], hv.2⟩ ha
      (hZ _ hv' a' ha' b' hb').2.1 h.symm
    obtain ⟨y1, y2⟩ := Prod.ext_iff.1 hy
    have hBB : G (μ (u' - 1)) a' b' = G (μ (u - 1)) a'' b :=
      smul_right_injective _ he.ne' (chartFibre_injective r y2)
    obtain ⟨B1, B2⟩ := hGs _ (hμ hv) a'' ha'' b hb
    simp only [hZdef, hBB] at y1
    obtain ⟨e1, rfl⟩ := (hrise _ B1 B2).1.eq_of_eq ⟨by linarith [hv'.1], hv'.2⟩
      ⟨by linarith [hv.1], hv.2⟩ ha' ha'' y1
    obtain rfl : u' = u := by linarith
    exact ⟨rfl, hl.symm, (hGi _ (hμ hv) a' ha' (mem_closedBall_zero_iff.2 hb')
      (mem_closedBall_zero_iff.2 hb) hBB).symm⟩
  · -- the rest of the handle
    intro u hu a ha b hb w hw h
    rcases le_or_gt u 1 with hu1 | hu1
    · rw [hlo a b hu1] at h
      exact eq_zero_of_retreatPlace_eq hn hK hκ.1.le hκ1 ⟨hu.1, hu1⟩ hb hw h
    · rw [hhi hu1.le ha hb] at h
      exact absurd h (hbody ⟨by linarith, (hsub ⟨hu1.le, hu.2⟩).2⟩ ha hb _
        (levelPush_mem (handle_bound hw.1).2) _ hw.2)
  · obtain ⟨s, hs, w, hw, hsw⟩ := hretreat (a := a) hu hb
    exact ⟨s, hs, w, hw, by rw [hlo a b hu.2, hsw]⟩
  · obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6'⟩ := hZ _ (hsub hu) a ha b hb
    exact ⟨_, h1, h2, h3, h4, h5, h6', hhi hu.1 ha hb⟩
  · have hz : chartFibre r (0 : ℝ × ℝ) = 0 := by cases r <;> simp [chartFibre, Complex.ext_iff]
    rcases le_or_gt u 1 with hu1 | hu1
    · have h0 : faceSquare n (loopPoint a) (0 : ℂ) = 0 :=
        norm_eq_zero.1 ((norm_faceSquare _ _ _).trans norm_zero)
      have hf : faceFibre n (u / 4) a (0 : ℝ × ℝ) = 0 := by
        have hl : loopLag a 0 = 0 := by simpa using (abs_loopLag_le (ψ := 0) ha (by norm_num)).1
        simp [faceFibre, faceAngles, hl]
      obtain ⟨c1, c2⟩ := cos_faceAngles_nonneg hn ha
        (v := faceSquare n (loopPoint a) (0 : ℂ)) (by rw [h0]; simp)
      rw [hlo a 0 hu1, retreatPlace,
        show retreat κ u 0 = (u / 4, 0) by simp [retreat, levelPush, levelRadius, levelBase],
        P.rowPlumbing_thicken_face he h6 hpq r ⟨by linarith [hu.1], by linarith⟩ ha (by simp) c1 c2,
        h0, hf, smul_zero, hz, P.stretch_push (by linarith), sub_add_cancel]
      rfl
    · have hv := hsub ⟨hu1.le, hu.2⟩
      rw [hhi hu1.le ha (by simp)]
      simp only [hZdef, hGz _ (hμ hv) a ha, smul_zero, hz]
      rfl

end PlumbedDiscs.CornerPlan

end DiscEmbedding
