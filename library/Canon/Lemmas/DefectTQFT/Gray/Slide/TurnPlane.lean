import Canon.Lemmas.DefectTQFT.Gray.ZigzagPlane

/-!
# A window of a zigzag turned into a box

Straightening a zigzag with a gap in its middle leg turns a window of that leg by half a turn.
After a shear that makes the straight levels upright, and a move along them that makes the image
of the window a box, the turn is exact and affine there.

## Main results

* `DefectTQFT.exists_upright_window`: the shear and the move.
* `DefectTQFT.exists_zigzag_turn`.
-/

open Set

namespace DefectTQFT

/-- A homeomorphism of the plane carries upright lines to slanted ones, increasingly in the last
coordinate, and a box onto the straightened image of a window of the middle leg. -/
theorem exists_upright_window {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hw : 0 < w) :
    ∃ (R : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (c : ℝ), IsPiecewiseAffine R ∧ IsPiecewiseAffine R.symm ∧
      0 < c ∧ c + δ * w / 32 < 2 + w ∧
      (∀ p : ℝ × ℝ, p.1 ≤ -3 ∨ 6 ≤ p.1 → R p = p) ∧
      (∀ u : ℝ, R (u, 0) = (u, 0) ∧ (R (u, 2 + w)).2 = 2 + w ∧
        StrictMono fun z => (R (u, z)).2) ∧
      (∀ p : ℝ × ℝ, p.2 ∈ Icc 0 (2 + w) →
        (p.1 ∈ Icc (0 : ℝ) 4 → (R p).1 = p.1 - 2 / (2 + w) * (R p).2) ∧
        (p.1 < 0 → (R p).1 ≤ p.1) ∧ (4 < p.1 → 4 - 2 / (2 + w) * (R p).2 ≤ (R p).1)) ∧
      ∀ u ∈ Icc (2 + 2 * δ) (3 - 2 * δ), ∀ z ∈ Icc c (c + δ * w / 32),
        (R (u, z)).1 = 4 - u - δ / 16 * (1 - (1 + w - 32 / δ * (z - c)) / (2 + w)) ∧
        (R (u, z)).2 = (2 + w) / 2 *
          (4 - 2 * (4 - u) + δ / 16 * (1 - (1 + w - 32 / δ * (z - c)) / (2 + w))) := by
  have hn : (0 : ℝ) < 2 + w := by linarith
  obtain ⟨τ₁, hτ₁⟩ : ∃ x, x = δ / (16 * (2 + w)) := ⟨_, rfl⟩
  obtain ⟨τ₀, hτ₀⟩ : ∃ x, x = δ * (1 + w) / (16 * (2 + w)) := ⟨_, rfl⟩
  have eK₁ : (2 + w) / 2 * τ₁ = δ / 32 := by rw [hτ₁]; field_simp; ring
  have eK₀ : (2 + w) / 2 * τ₀ = δ * (1 + w) / 32 := by rw [hτ₀]; field_simp; ring
  have hτ : 0 < τ₁ ∧ τ₁ ≤ δ / 16 ∧ 0 < τ₀ ∧ τ₀ ≤ δ / 16 := by
    refine ⟨by rw [hτ₁]; positivity, ?_, by rw [hτ₀]; positivity, ?_⟩
    · rw [hτ₁, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    · rw [hτ₀, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  obtain ⟨c, hc⟩ : ∃ x, x = (2 + w) / 2 * (4 * δ + τ₁) := ⟨_, rfl⟩
  have hc0 : 0 < c := by linarith [mul_pos hn hδ]
  obtain ⟨μ, hμ⟩ : ∃ x, x = max 1 ((2 + w) / c) := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ x, x = 2 * δ - τ₀ / 2 := ⟨_, rfl⟩
  have hν0 : 0 < ν := by linarith
  have hν1 : ν ≤ 1 := by linarith
  have hμ1 : 1 ≤ μ := hμ ▸ le_max_left _ _
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ1
  have hμc : 2 + w ≤ μ * c := (div_le_iff₀ hc0).1 (hμ ▸ le_max_right _ _)
  -- the amounts of the move along upright lines and of the shear
  let g : ℝ → ℝ := fun u => max 0 ((2 + w) * min (u - 2 - 2 * δ) (4 - u))
  let k : ℝ → ℝ := fun z => 2 / (2 + w) * max 0 (min (2 + w) z)
  have hgPA : IsPiecewiseAffine g := (IsPiecewiseAffine.const 0).max
    ((((IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const 2)).sub
      (IsPiecewiseAffine.const (2 * δ))).min
      ((IsPiecewiseAffine.const 4).sub IsPiecewiseAffine.id)).const_mul _)
  have hkPA : IsPiecewiseAffine k := ((IsPiecewiseAffine.const 0).max
    ((IsPiecewiseAffine.const (2 + w)).min IsPiecewiseAffine.id)).const_mul _
  let V := pushHomeomorph g hgPA.continuous 0 (2 + w) hμ0 hν0
  let S := ((Homeomorph.prodComm ℝ ℝ).trans
    (pushHomeomorph k hkPA.continuous (-3) 6 (μ := 3) (ν := 1 / 2) (by norm_num)
      (by norm_num)).symm).trans (Homeomorph.prodComm ℝ ℝ)
  have hR : ∀ u z, (V.trans S) (u, z) = (pull (k (push (g u) 0 (2 + w) μ ν z)) (-3) 6 3 (1 / 2) u,
      push (g u) 0 (2 + w) μ ν z) := fun _ _ => rfl
  have hPA : IsPiecewiseAffine (V.trans S) := ((isPiecewiseAffine_pull _ _ _ _
    (hkPA.comp IsPiecewiseAffine.snd) IsPiecewiseAffine.fst).prodMk IsPiecewiseAffine.snd).comp
    (IsPiecewiseAffine.fst.prodMk (isPiecewiseAffine_push _ _ _ _
      (hgPA.comp IsPiecewiseAffine.fst) IsPiecewiseAffine.snd))
  have hPA' : IsPiecewiseAffine (V.trans S).symm := (IsPiecewiseAffine.fst.prodMk
    (isPiecewiseAffine_pull _ _ _ _ (hgPA.comp IsPiecewiseAffine.fst) IsPiecewiseAffine.snd)).comp
    ((isPiecewiseAffine_push _ _ _ _ (hkPA.comp IsPiecewiseAffine.snd)
      IsPiecewiseAffine.fst).prodMk IsPiecewiseAffine.snd)
  have hm : ∀ u, StrictMono (push (g u) 0 (2 + w) μ ν) := fun u => strictMono_push hμ0 hν0
  have ends : ∀ u, push (g u) 0 (2 + w) μ ν 0 = 0 ∧
      push (g u) 0 (2 + w) μ ν (2 + w) = 2 + w := fun u =>
    ⟨push_eq_self hμ1 hν1 (.inl le_rfl), push_eq_self hμ1 hν1 (.inr le_rfl)⟩
  have hk : ∀ z ∈ Icc 0 (2 + w), k z = 2 / (2 + w) * z ∧ 0 ≤ k z ∧ k z ≤ 2 := fun z hz => by
    have e : k z = 2 / (2 + w) * z := by
      show _ * max 0 (min (2 + w) z) = _
      rw [min_eq_right hz.2, max_eq_right hz.1]
    refine ⟨e, e ▸ mul_nonneg (by positivity) hz.1, ?_⟩
    rw [e, div_mul_eq_mul_div, div_le_iff₀ hn]
    linarith [hz.2]
  have slant : ∀ u z, z ∈ Icc 0 (2 + w) → u ∈ Icc (0 : ℝ) 4 →
      pull (k z) (-3) 6 3 (1 / 2) u = u - 2 / (2 + w) * z := fun u z hz hu => by
    obtain ⟨e, h₀, h₂⟩ := hk z hz
    rw [pull_eq_sub h₀ (by linarith [hu.1]) (by linarith [hu.2]), e]
  refine ⟨V.trans S, c, hPA, hPA', hc0, ?_, ?_, fun u => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · linarith [mul_lt_mul_of_pos_left hδ' hn, mul_pos hn hδ]
  · rintro ⟨u, z⟩ hu
    have h0 : g u = 0 := max_eq_left (mul_nonpos_of_nonneg_of_nonpos hn.le (by
      rcases hu with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)))
    rw [hR, h0, push_zero, pull_eq_self (by norm_num) (by norm_num) (by norm_num) hu]
  · rw [hR, (ends u).1, (hk 0 ⟨le_rfl, hn.le⟩).1, mul_zero]
    congr 1
    conv_lhs => rw [← push_zero (l := -3) (r := 6) (μ := 3) (ν := 1 / 2) u]
    exact pull_push (by norm_num) (by norm_num) u
  · rw [hR, (ends u).2]
  · simpa only [hR] using hm u
  · rintro ⟨u, z⟩ hz
    have hz' : push (g u) 0 (2 + w) μ ν z ∈ Icc 0 (2 + w) :=
      ⟨(ends u).1.symm.trans_le ((hm u).monotone hz.1),
        ((hm u).monotone hz.2).trans_eq (ends u).2⟩
    simp only [hR]
    refine ⟨fun hu => slant u _ hz' hu, fun _ => min_le_left _ _, fun hu => ?_⟩
    have h := (strictMono_pull (g := k (push (g u) 0 (2 + w) μ ν z)) (l := -3) (r := 6) (μ := 3)
      (ν := 1 / 2) (by norm_num) (by norm_num)).monotone hu.le
    rwa [slant 4 _ hz' ⟨by norm_num, le_rfl⟩] at h
  · intro u hu z hz
    have hgu : g u = (2 + w) * (u - 2 - 2 * δ) := by
      show max 0 ((2 + w) * min _ _) = _
      rw [min_eq_left (by linarith [hu.2]), max_eq_right (mul_nonneg hn.le (by linarith [hu.1]))]
    have hg0 : 0 ≤ g u := le_max_left _ _
    have hgle : g u ≤ (2 + w) * (1 - 4 * δ) :=
      hgu.trans_le (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hn.le)
    have hνr : (2 + w) * ν ≤ 2 + w - (z + g u) := by
      rw [hν]
      linarith [hz.2]
    have hv : push (g u) 0 (2 + w) μ ν z = z + g u := by
      refine push_eq_add hg0 ?_ ?_
      · linarith [mul_le_mul_of_nonneg_left hz.1 hμ0.le, mul_pos hn hν0]
      · linarith [mul_nonneg hν0.le (hc0.trans_le hz.1).le]
    have hz2 : z + g u ∈ Icc 0 (2 + w) :=
      ⟨by linarith [hz.1], by linarith [mul_pos hn hν0]⟩
    have et : δ / 16 * (1 - (1 + w - 32 / δ * (z - c)) / (2 + w)) =
        (z - c) * (2 / (2 + w)) + τ₁ := by
      rw [hτ₁]
      field_simp
      ring
    have e₂ : z + g u = (2 + w) / 2 * (4 - 2 * (4 - u) + ((z - c) * (2 / (2 + w)) + τ₁)) := by
      have : (2 + w) / 2 * ((z - c) * (2 / (2 + w))) = z - c := by field_simp
      linarith
    simp only [hR, hv, et]
    refine ⟨?_, e₂⟩
    rw [slant u _ hz2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, e₂, ← mul_assoc,
      show 2 / (2 + w) * ((2 + w) / 2) = 1 by field_simp]
    ring

/-- A homeomorphism of the plane carries upright lines, away from margins of their levels, to the
levels of a zigzag with a gap: it is affine and a half turn on a box, which goes onto a window in
the middle leg, and along an upright line the last coordinate rises on the outer legs and falls on
the middle one. -/
theorem exists_zigzag_turn {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hw : 0 < w) :
    ∃ (Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (c : ℝ), IsPiecewiseAffine Q ∧ IsPiecewiseAffine Q.symm ∧
      0 < c ∧ c + δ * w / 32 < 2 + w ∧
      (∀ p : ℝ × ℝ, p.1 ≤ -3 ∨ 6 ≤ p.1 → Q p = p) ∧
      (∀ u : ℝ, Q (u, 0) = (u, 0) ∧ (Q (u, 2 + w)).2 = 2 + w ∧
        (u ∈ Icc (0 : ℝ) 4 → Q (u, 2 + w) = (u - 2, 2 + w))) ∧
      (∀ p : ℝ × ℝ, ((Q p).2 ∈ Icc 0 (2 + w) ↔ p.2 ∈ Icc 0 (2 + w)) ∧
        (p.2 ∈ Icc 0 (2 + w) → max δ (min (1 - δ) (zigzagHeight w (Q p).1 (Q p).2)) =
          max δ (min (1 - δ) (p.1 - 2)))) ∧
      (∀ u ∈ Icc (2 + 2 * δ) (3 - 2 * δ), ∀ z ∈ Icc c (c + δ * w / 32),
        Q (u, z) = (4 - u, 1 + w - 32 / δ * (z - c))) ∧
      ∀ r ∈ Ioo δ (1 - δ), ∀ z ∈ Icc 0 (2 + w), ∀ z' ∈ Icc 0 (2 + w),
        (Q (r + 2, z)).2 < (Q (r + 2, z')).2 →
          ((Q (r + 2, z)).1 ≤ 1 ∧ (Q (r + 2, z')).1 ≤ 1 ∨
              2 ≤ (Q (r + 2, z)).1 ∧ 2 ≤ (Q (r + 2, z')).1 → z < z') ∧
            ((Q (r + 2, z)).1 ∈ Icc 1 2 → (Q (r + 2, z')).1 ∈ Icc 1 2 → z' < z) := by
  obtain ⟨P, hP, hP', hout, -, hlev, hmid, hdir⟩ := exists_zigzag_plane hδ (by linarith) hw.le
  obtain ⟨R, c, hR, hR', hc, hce, hfar, hend, hslant, hwin⟩ := exists_upright_window hδ hδ' hw
  have hn : (0 : ℝ) < 2 + w := by linarith
  have strip : ∀ p : ℝ × ℝ, (R p).2 ∈ Icc 0 (2 + w) ↔ p.2 ∈ Icc 0 (2 + w) := fun ⟨u, z⟩ => by
    obtain ⟨h0, h1, hm⟩ := hend u
    rw [Prod.ext_iff] at h0
    constructor <;> rintro ⟨a, b⟩
    · exact ⟨hm.le_iff_le.1 (h0.2.trans_le a), hm.le_iff_le.1 (b.trans_eq h1.symm)⟩
    · exact ⟨h0.2.symm.trans_le (hm.monotone a), (hm.monotone b).trans_eq h1⟩
  have hin : ∀ p : ℝ × ℝ, (P p).2 ∈ Icc 0 (2 + w) ↔ p.2 ∈ Icc 0 (2 + w) := fun p => by
    by_cases hb : p.1 ∈ Ioo 0 3 ∧ p.2 ∈ Ioo 0 (2 + w)
    · refine iff_of_true ?_ (Ioo_subset_Icc_self hb.2)
      by_contra h
      have := hout (P p) (.inr fun h' => h (Ioo_subset_Icc_self h'))
      rw [P.injective this] at h
      exact h (Ioo_subset_Icc_self hb.2)
    · rw [hout p (not_and_or.1 hb)]
  have top : ∀ u, P (R (u, 2 + w)) = R (u, 2 + w) := fun u =>
    hout _ (.inr fun h => h.2.ne (hend u).2.1)
  refine ⟨R.trans P, c, hP.comp hR, hR'.comp hP', hc, hce, fun p hp => ?_,
    fun u => ⟨?_, ?_, fun hu => ?_⟩, fun p => ⟨?_, fun hp => ?_⟩, fun u hu z hz => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hfar p hp]
    exact hout _ (.inl fun h => by rcases hp with e | e <;> linarith [h.1, h.2])
  · rw [Homeomorph.trans_apply, (hend u).1]
    exact hout _ (.inr fun h => lt_irrefl _ h.1)
  · rw [Homeomorph.trans_apply, top, (hend u).2.1]
  · rw [Homeomorph.trans_apply, top]
    refine Prod.ext ?_ (hend u).2.1
    rw [(hslant (u, 2 + w) ⟨hn.le, le_rfl⟩).1 hu, (hend u).2.1, div_mul_cancel₀ _ hn.ne']
  · rw [Homeomorph.trans_apply, hin, strip]
  · rw [Homeomorph.trans_apply, hlev _ ((strip p).2 hp)]
    obtain ⟨h₁, h₂, h₃⟩ := hslant p hp
    have hs := (strip p).2 hp
    have : 2 / (2 + w) * (R p).2 ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn]
      linarith [hs.2]
    rcases lt_or_ge p.1 0 with hu | hu
    · have := h₂ hu
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)),
        max_eq_left ((min_le_right _ _).trans (by linarith))]
    rcases le_or_gt p.1 4 with hu' | hu'
    · rw [h₁ ⟨hu, hu'⟩]
      congr 2
      ring
    · have := h₃ hu'
      rw [min_eq_left (by linarith), min_eq_left (by linarith)]
  · obtain ⟨e₁, e₂⟩ := hwin u hu z hz
    have hzI : 1 + w - 32 / δ * (z - c) ∈ Icc 1 (1 + w) := by
      have : 32 / δ * (z - c) ≤ w := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
        linarith [hz.2]
      exact ⟨by linarith, sub_le_self _ (mul_nonneg (by positivity) (by linarith [hz.1]))⟩
    refine (congrArg P (Prod.ext (x := R (u, z)) (y := (_, _)) e₁ e₂)).trans ?_
    exact hmid hδ' (4 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ hzI
  · intro r hr z hz z' hz' hlt
    have hu : r + 2 ∈ Icc (0 : ℝ) 4 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have lvl : ∀ z ∈ Icc 0 (2 + w),
        (R (r + 2, z)).1 - 2 + 2 / (2 + w) * (R (r + 2, z)).2 = r := fun z hz => by
      rw [(hslant (r + 2, z) hz).1 hu]
      ring
    obtain ⟨h₁, h₂⟩ := hdir _ _ ((strip _).2 hz) ((strip _).2 hz') r hr (lvl z hz) (lvl z' hz') hlt
    exact ⟨fun h => (hend _).2.2.lt_iff_lt.1 (h₁ h),
      fun a b => (hend _).2.2.lt_iff_lt.1 (h₂ a b)⟩

end DefectTQFT
