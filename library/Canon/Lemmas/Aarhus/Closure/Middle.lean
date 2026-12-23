/-
The returning arcs of a roomy picture are isotopic to standard ones.
-/
import Canon.Lemmas.Aarhus.Closure.Sides
import Canon.Lemmas.Aarhus.Closure.Standard

/-!
# From returning arcs to standard arcs

The returning arcs are pushed to different depths, an arc of the right the deeper the more to the
left it starts, those of the left deeper still, the deeper the more to the right. An arc then
only has to avoid the ends of the deeper ones, which lie in a rectangle beside it, and in polar
coordinates around that rectangle it moves straight to the standard arc with the same turn.

* `Aarhus.Closure.exists_polar_family`: two paths with the same turn around a rounded rectangle.
* `Aarhus.Closure.IsRoomy.returnIsotopic_standard`: the returning arcs may be replaced by the
  standard ones.
-/

open Set Filter Topology Complex Function
open scoped ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {n : ℕ}

/-- Smooth paths with the same turn that agree within the time `τ` of `π` and of `2π` are joined
by a family which agrees with them there and stays outside the rounded square where they do. -/
theorem exists_polar_family {k : ℕ} (hk : k ≠ 0) {w w' : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hw' : ContDiff ℝ ∞ w') (h0 : ∀ t ∈ Icc π (2 * π), w t ≠ 0)
    (h0' : ∀ t ∈ Icc π (2 * π), w' t ≠ 0) {m : ℤ} (hm : IsTurn w m) (hm' : IsTurn w' m)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτπ : τ ≤ π)
    (he : EqOn w w' (Icc π (π + τ) ∪ Icc (2 * π - τ) (2 * π))) :
    ∃ M : ℝ → ℝ → ℂ,
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => M q.1 q.2) (univ ×ˢ Ioo π (2 * π)) ∧
      EqOn (M 0) w (Icc π (2 * π)) ∧ EqOn (M 1) w' (Icc π (2 * π)) ∧
      (∀ a, EqOn (M a) w (Icc π (π + τ) ∪ Icc (2 * π - τ) (2 * π))) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc π (2 * π),
        1 < gauge k (w t) → 1 < gauge k (w' t) → 1 < gauge k (M a t) := by
  obtain ⟨L, hL, hLe, hL0, hL1⟩ := hm
  obtain ⟨L', hL', hLe', hL0', hL1'⟩ := hm'
  have hlow : Icc π (π + τ) ⊆ Icc π (2 * π) := Icc_subset_Icc le_rfl (by linarith)
  have hhigh : Icc (2 * π - τ) (2 * π) ⊆ Icc π (2 * π) := Icc_subset_Icc (by linarith) le_rfl
  have hLL : EqOn L L' (Icc π (π + τ) ∪ Icc (2 * π - τ) (2 * π)) := by
    rintro t (ht | ht)
    · refine eqOn_of_exp_eqOn isPreconnected_Icc (hL.mono hlow) (hL'.mono hlow)
        (fun x hx => (hLe (hlow hx)).trans ((he (Or.inl hx)).trans (hLe' (hlow hx)).symm))
        (show π ∈ Icc π (π + τ) from ⟨le_rfl, by linarith⟩) ?_ ht
      rw [hL0, hL0', he (Or.inl ⟨le_rfl, by linarith⟩)]
    · refine eqOn_of_exp_eqOn isPreconnected_Icc (hL.mono hhigh) (hL'.mono hhigh)
        (fun x hx => (hLe (hhigh hx)).trans ((he (Or.inr hx)).trans (hLe' (hhigh hx)).symm))
        (show 2 * π ∈ Icc (2 * π - τ) (2 * π) from ⟨by linarith, le_rfl⟩) ?_ ht
      rw [hL1, hL1', he (Or.inr ⟨by linarith, le_rfl⟩)]
  set M : ℝ → ℝ → ℂ := fun a t => polar k
    ((1 - a) * Real.log (gauge k (w t)) + a * Real.log (gauge k (w' t)))
    ((1 - a) * (L t).im + a * (L' t).im) with hM
  refine ⟨M, fun q hq => ?_, fun t ht => ?_, fun t ht => ?_, fun a t ht => ?_,
    fun a ha t ht h1 h1' => ?_⟩
  · have hq' : q.2 ∈ Icc π (2 * π) := Ioo_subset_Icc_self hq.2
    have hnhds : Icc π (2 * π) ∈ 𝓝 q.2 := Icc_mem_nhds hq.2.1 hq.2.2
    have hLs := contDiffAt_log_path hw.contDiffAt (hL.continuousAt hnhds)
      (eventually_of_mem hnhds hLe)
    have hLs' := contDiffAt_log_path hw'.contDiffAt (hL'.continuousAt hnhds)
      (eventually_of_mem hnhds hLe')
    have hg := (((contDiff_gauge k).comp hw).contDiffAt (x := q.2)).log
      (gauge_pos k (h0 _ hq')).ne'
    have hg' := (((contDiff_gauge k).comp hw').contDiffAt (x := q.2)).log
      (gauge_pos k (h0' _ hq')).ne'
    refine ContDiffAt.contDiffWithinAt ((contDiff_polar k).contDiffAt.comp q
      (ContDiffAt.prodMk (𝕜 := ℝ) ?_ ?_))
    · exact ((contDiffAt_const.sub contDiffAt_fst).mul (hg.comp q contDiffAt_snd)).add
        (contDiffAt_fst.mul (hg'.comp q contDiffAt_snd))
    · exact ((contDiffAt_const.sub contDiffAt_fst).mul
          ((Complex.imCLM.contDiff.contDiffAt.comp q.2 hLs).comp q contDiffAt_snd)).add
        (contDiffAt_fst.mul
          ((Complex.imCLM.contDiff.contDiffAt.comp q.2 hLs').comp q contDiffAt_snd))
  · simp only [hM, sub_zero, one_mul, zero_mul, add_zero]
    exact polar_eq hk (hLe ht)
  · simp only [hM, sub_self, one_mul, zero_mul, zero_add]
    exact polar_eq hk (hLe' ht)
  · have ht' : t ∈ Icc π (2 * π) := ht.elim (fun h => hlow h) fun h => hhigh h
    simp only [hM, ← hLL ht, ← he ht, ← add_mul, sub_add_cancel, one_mul]
    exact polar_eq hk (hLe ht')
  · rw [gauge_polar hk, Real.one_lt_exp_iff]
    have e := Real.log_pos h1
    have e' := Real.log_pos h1'
    rcases ha.1.eq_or_lt with rfl | ha0
    · simpa using e
    · nlinarith [mul_pos ha0 e', mul_nonneg (sub_nonneg.2 ha.2) e.le]

/-- A set of reals that do not collide is numbered by levels at least `1` apart. -/
theorem exists_levels {key : Fin n → ℝ} (hkey : Injective key) :
    ∃ c : Fin n → ℝ, (∀ i, 2 ≤ c i) ∧ (∀ i j, i ≠ j → 1 ≤ |c i - c j|) ∧
      ∀ i j, c j < c i + 1 → key j ≤ key i := by
  classical
  set c : Fin n → ℕ := fun i => (Finset.univ.filter fun j => key j < key i).card with hc
  have hmono : ∀ i j, key i < key j → c i + 1 ≤ c j := fun i j hij => by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, by simp [hij], by simp⟩)
    exact fun x hx => by simpa using ((Finset.mem_filter.1 hx).2.trans hij)
  have hmono' : ∀ i j, key i < key j → (2 + (c i : ℝ)) + 1 ≤ 2 + c j := fun i j hij => by
    have : ((c i + 1 : ℕ) : ℝ) ≤ c j := Nat.cast_le.2 (hmono i j hij)
    push_cast at this
    linarith
  refine ⟨fun i => 2 + c i, fun i => le_add_of_nonneg_right (Nat.cast_nonneg _), fun i j hij => ?_,
    fun i j hlt => not_lt.1 fun h => ?_⟩
  · rcases lt_or_gt_of_ne (hkey.ne hij) with h | h
    · rw [abs_sub_comm]
      exact (le_sub_iff_add_le'.2 (hmono' i j h)).trans (le_abs_self _)
    · exact (le_sub_iff_add_le'.2 (hmono' j i h)).trans (le_abs_self _)
  · linarith [hmono' i j h]

variable {p : Fin n → ℝ} {h δ ε : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ}

/-- The turns in the frames beside the ends agree with those around the box. -/
theorem IsRoomy.isTurn_frame (hR : IsRoomy p h δ γ) {l r : ℝ} (hlr : l < r)
    (hc : (l + r) / 2 ∈ Icc (0 : ℝ) 1) (i : Fin n) {m : ℤ}
    (hm : IsTurn (fun t => frame (-δ) (1 + δ) h δ (planar (γ i t))) m) :
    IsTurn (fun t => frame l r h δ (planar (γ i t))) m := by
  have hδ := hR.delta_pos
  have hh := hR.normal.picture.height_pos
  set fl : ℝ → ℝ := fun a => (1 - a) * -δ + a * l with hfl
  set fr : ℝ → ℝ := fun a => (1 - a) * (1 + δ) + a * r with hfr
  have hlt : ∀ a ∈ Icc (0 : ℝ) 1, fl a < fr a := fun a ha => by
    rcases ha.1.eq_or_lt with rfl | ha0
    · simp only [hfl, hfr]; linarith
    · simp only [hfl, hfr]
      nlinarith [mul_pos ha0 (sub_pos.2 hlr), mul_nonneg (sub_nonneg.2 ha.2) hδ.le, ha.2]
  have hmid : ∀ a ∈ Icc (0 : ℝ) 1, (fl a + fr a) / 2 ∈ Icc (0 : ℝ) 1 := fun a ha => by
    have e : (fl a + fr a) / 2 = (1 - a) * (1 / 2) + a * ((l + r) / 2) := by
      simp only [hfl, hfr]; ring
    rw [e]
    constructor <;> nlinarith [ha.1, ha.2, hc.1, hc.2]
  have key := IsTurn.of_family (m := m)
    (w := fun a t => frame (fl a) (fr a) h δ (planar (γ i t))) ?_ ?_ ?_ ?_ (by simpa [hfl, hfr])
  · simpa [hfl, hfr] using key
  · have hγc : Continuous fun q : ℝ × ℝ => planar (γ i q.2) :=
      contDiff_planar.continuous.comp
        ((hR.normal.picture.isLink.contDiff i).continuous.comp continuous_snd)
    have hfc : Continuous fun q : ℝ × ℝ => fl q.1 :=
      ((continuous_const.sub continuous_fst).mul continuous_const).add
        (continuous_fst.mul continuous_const)
    have hfc' : Continuous fun q : ℝ × ℝ => fr q.1 :=
      ((continuous_const.sub continuous_fst).mul continuous_const).add
        (continuous_fst.mul continuous_const)
    unfold frame
    refine ((Complex.continuous_ofReal.comp_continuousOn
      ((((continuous_const.mul hγc.fst).sub hfc).sub hfc').continuousOn.div
        (hfc'.sub hfc).continuousOn fun q hq => (sub_pos.2 (hlt _ hq.1)).ne')).add ?_)
    exact ((Complex.continuous_ofReal.comp (((continuous_const.mul hγc.snd).sub
      continuous_const).div_const _)).mul continuous_const).continuousOn
  · exact fun a ha t ht => hR.frame_ne_zero (hlt a ha) (hmid a ha) i ht
  · intro a _
    rw [frame_im, planar, hR.normal.picture.bottom i]
    exact div_neg_of_neg_of_pos (by simpa using hh) (by linarith)
  · intro a _
    rw [frame_im, planar, hR.eq_high i ⟨by linarith, le_rfl⟩]
    exact div_pos (by simp only [add_sub_cancel_right]; linarith) (by linarith)

/-- **The returning arcs are standard.** The returning arcs of a roomy picture may be replaced by
the standard arcs of the sign `1` at the depth `2`. -/
theorem IsRoomy.returnIsotopic_standard (hR : IsRoomy p h δ γ) (hε : 0 < ε)
    (hsep : ∀ i j, i ≠ j → 2 * ε < |p i - p j|) (hεp : ∀ i, ε < p i ∧ ε < 1 - p i) :
    ReturnIsotopic γ γ (standardArc p h δ ε (fun _ => 1) (flatDepth δ)) := by
  classical
  have hP := hR.normal.picture
  have hh := hP.height_pos
  have hδ := hR.delta_pos
  have hδπ := hR.le_pi
  have hπ := Real.pi_pos
  have hhδ : 0 < h + 2 * δ := by linarith
  have hN : IsNormal p h δ γ := hR.normal.mono hδ (by linarith)
  obtain ⟨right, hturn, horder⟩ := hR.exists_side
  -- the signs, the levels and the frames
  set s : Fin n → ℝ := fun i => if right i then 1 else -1 with hs
  have hs1 : ∀ i, s i = 1 ∨ s i = -1 := fun i => by cases hri : right i <;> simp [hs, hri]
  set key : Fin n → ℝ := fun i => if right i then -p i else 2 + p i with hkey
  have hkinj : Injective key := fun i j he => by
    have := hP.mem i
    have := hP.mem j
    cases hri : right i <;> cases hrj : right j <;> simp [hkey, hri, hrj] at he <;>
      first
        | exact hP.inj he
        | (exfalso; linarith [(hP.mem i).1, (hP.mem j).1, (hP.mem i).2, (hP.mem j).2])
  obtain ⟨c, hc2, hcne, hckey⟩ := exists_levels hkinj
  set l : Fin n → ℝ := fun i => if right i then -δ else p i - ε / 2 with hl
  set r : Fin n → ℝ := fun i => if right i then p i + ε / 2 else 1 + δ with hr
  have hlr : ∀ i, l i < r i ∧ -δ ≤ l i ∧ r i ≤ 1 + δ ∧ (l i + r i) / 2 ∈ Icc (0 : ℝ) 1 := by
    intro i
    have := hR.lt_end i
    have := hεp i
    cases hri : right i <;> simp only [hl, hr, hri, if_true, Bool.false_eq_true, if_false] <;>
      exact ⟨by linarith, by linarith, by linarith, by constructor <;> linarith⟩
  have hinside : ∀ i j, key j ≤ key i → p i ∈ Ioo (l j) (r j) := by
    intro i j hij
    have hmi := hP.mem i
    have hmj := hP.mem j
    cases hri : right i <;> cases hrj : right j <;>
      simp only [hkey, hl, hr, hri, hrj, if_true, Bool.false_eq_true, if_false] at hij ⊢ <;>
      first
        | exact ⟨by linarith [hmi.1], by linarith [hmi.2]⟩
        | exact ⟨by linarith [hmi.1], by linarith [horder j i hrj hri]⟩
  obtain ⟨k, hk, hkin⟩ : ∃ k : ℕ, k ≠ 0 ∧ ∀ i j, key j ≤ key i →
      ∀ z ∈ Icc (-(δ / 2)) (h + δ / 2), gauge k (frame (l j) (r j) h δ (p i, z)) < 1 := by
    have hev : ∀ᶠ k : ℕ in atTop, ∀ i j, key j ≤ key i →
        ∀ z ∈ Icc (-(δ / 2)) (h + δ / 2), gauge k (frame (l j) (r j) h δ (p i, z)) < 1 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : key j ≤ key i
      · exact (eventually_gauge_frame_lt (hinside i j hij) hh hδ).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hij
    obtain ⟨k, hk', hk⟩ := (hev.and (eventually_ne_atTop (0 : ℕ))).exists
    exact ⟨k, hk, hk'⟩
  set Y : Fin n → ℝ → ℝ := fun i => level δ (c i) with hY
  set Q : Fin n → ℝ → ℝ × ℝ × ℝ := standardArc p h δ ε s Y with hQ
  set w : Fin n → ℝ → ℂ := fun i t => frame (l i) (r i) h δ (planar (γ i t)) with hw
  set w' : Fin n → ℝ → ℂ := fun i t => frame (l i) (r i) h δ (planar (Q i t)) with hw'
  have hwc : ∀ i, ContDiff ℝ ∞ (w i) := fun i =>
    (contDiff_frame _ _ _ _).comp (contDiff_planar.comp (hP.isLink.contDiff i))
  have hwc' : ∀ i, ContDiff ℝ ∞ (w' i) := fun i =>
    (contDiff_frame _ _ _ _).comp ((contDiff_const.add (contDiff_const.mul
      (contDiff_const.mul (contDiff_swing δ)))).prodMk (contDiff_rise h δ))
  -- the two paths near the ends
  have hQlow : ∀ i, ∀ t ≤ π + δ, planar (Q i t) = (p i, π - t) := fun i t ht => by
    simp [hQ, standardArc, planar, swing_eq_zero hδ (t := t) (Or.inl (by linarith)),
      rise_low (h := h) hδ hδπ (t := t) (by linarith)]
  have hQhigh : ∀ i t, 2 * π - δ ≤ t → planar (Q i t) = (p i, h + 2 * π - t) := fun i t ht => by
    simp [hQ, standardArc, planar, swing_eq_zero hδ (t := t) (Or.inr (by linarith)),
      rise_high (h := h) hδ (t := t) (by linarith)]
  have hγlow : ∀ i, ∀ t ∈ Icc π (π + δ), γ i t = (p i, 0, π - t) := fun i t ht =>
    hR.eq_low i ⟨ht.1, by linarith [ht.2]⟩
  have hγhigh : ∀ i, ∀ t ∈ Icc (2 * π - δ) (2 * π), γ i t = (p i, 0, h + 2 * π - t) :=
    fun i t ht => hR.eq_high i ⟨by linarith [ht.1], ht.2⟩
  have heq : ∀ i, EqOn (w i) (w' i) (Icc π (π + δ) ∪ Icc (2 * π - δ) (2 * π)) := by
    rintro i t (ht | ht)
    · simp only [hw, hw']
      rw [hQlow i t ht.2, hγlow i t ht]
      rfl
    · simp only [hw, hw']
      rw [hQhigh i t ht.1, hγhigh i t ht]
      rfl
  have hw0 : ∀ i, ∀ t ∈ Icc π (2 * π), w i t ≠ 0 := fun i t ht =>
    hR.frame_ne_zero (hlr i).1 (hlr i).2.2.2 i ht
  -- the standard paths keep to their sides
  have hside : ∀ i t, if right i then 0 < (w' i t).re else (w' i t).re < 0 := by
    intro i t
    have h1 := mul_nonneg hε.le (swing_mem δ t).1
    have := hεp i
    cases hri : right i
    · simp only [Bool.false_eq_true, if_false, hw', frame_re, hQ, standardArc, planar, hs, hl, hr,
        hri]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    · simp only [if_true, hw', frame_re, hQ, standardArc, planar, hs, hl, hr, hri]
      exact div_pos (by linarith) (by linarith)
  have hw0' : ∀ i, ∀ t ∈ Icc π (2 * π), w' i t ≠ 0 := fun i t _ h' => by
    have := hside i t
    rw [h'] at this
    split_ifs at this <;> simp at this
  have hm : ∀ i, IsTurn (w i) (if right i then 0 else -1) := fun i =>
    hR.isTurn_frame (hlr i).1 (hlr i).2.2.2 i (hturn i)
  have hm' : ∀ i, IsTurn (w' i) (if right i then 0 else -1) := by
    intro i
    cases hri : right i
    · simp only [Bool.false_eq_true, if_false]
      refine isTurn_neg_one_of_re_neg (hwc' i).continuous.continuousOn
        (fun t _ => by simpa [hri] using hside i t) ?_ ?_
      · simp only [hw', frame_im, hQlow i π (by linarith), sub_self]
        exact div_neg_of_neg_of_pos (by linarith) hhδ
      · simp only [hw', frame_im, hQhigh i (2 * π) (by linarith), add_sub_cancel_right]
        exact div_pos (by linarith) hhδ
    · exact isTurn_zero_of_re_pos (hwc' i).continuous.continuousOn
        fun t _ => by simpa [hri] using hside i t
  choose M hMc hM0 hM1 hMe hMg using fun i => exists_polar_family hk (hwc i) (hwc' i) (hw0 i)
    (hw0' i) (hm i) (hm' i) hδ.le (show δ ≤ π by linarith) (heq i)
  -- the family
  set C : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun a i t =>
    ((unframe (l i) (r i) h δ (M i a t)).1, Y i t, (unframe (l i) (r i) h δ (M i a t)).2) with hC
  have hCP : ∀ a i t, planar (C a i t) = unframe (l i) (r i) h δ (M i a t) := fun a i t => rfl
  have hCc : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => C q.1 i q.2) (univ ×ˢ Ioo π (2 * π)) :=
    fun i => (contDiff_fst.comp_contDiffOn ((contDiff_unframe _ _ _ _).comp_contDiffOn
      (hMc i))).prodMk (((contDiff_level δ (c i)).comp contDiff_snd).contDiffOn.prodMk
        (contDiff_snd.comp_contDiffOn ((contDiff_unframe _ _ _ _).comp_contDiffOn (hMc i))))
  have hback : ∀ i q, unframe (l i) (r i) h δ (frame (l i) (r i) h δ q) = q := fun i q =>
    unframe_frame (hlr i).1 hhδ q
  have hClow : ∀ a i, ∀ t ∈ Icc π (π + δ), C a i t = (p i, Y i t, π - t) := fun a i t ht => by
    simp only [hC, hMe i a (Or.inl ht), hw, hback, hγlow i t ht, planar]
  have hChigh : ∀ a i, ∀ t ∈ Icc (2 * π - δ) (2 * π), C a i t = (p i, Y i t, h + 2 * π - t) :=
    fun a i t ht => by simp only [hC, hMe i a (Or.inr ht), hw, hback, hγhigh i t ht, planar]
  have hYone : ∀ i t, π + δ / 2 ≤ t → t ≤ 2 * π - δ / 2 →
      Y i t = c i + (t - π) / (4 * π) := fun i t h1 h2 => by
    simp [hY, level, bump_eq_one hδ h1 h2]
  have hquart : ∀ t ∈ Ioo π (2 * π), 0 < (t - π) / (4 * π) ∧ (t - π) / (4 * π) < 1 / 4 :=
    fun t ht => ⟨div_pos (by linarith [ht.1]) (by positivity),
      by rw [div_lt_iff₀ (by positivity)]; linarith [ht.2]⟩
  have hYle : ∀ i, ∀ t ∈ Ioo π (2 * π), Y i t ≤ c i + 1 / 4 := fun i t ht => by
    have h1 := hquart t ht
    have h2 : bump δ t * (c i + (t - π) / (4 * π)) ≤ 1 * (c i + (t - π) / (4 * π)) :=
      mul_le_mul_of_nonneg_right (bump_mem δ t).2 (by linarith [hc2 i, h1.1])
    simp only [hY, level]
    linarith
  have hfar : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioo (π + δ) (2 * π - δ),
      1 < gauge k (M i a t) := by
    intro a ha i t ht
    refine hMg i a ha t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (one_lt_gauge_frame hk (hlr i).1 hhδ fun hcon => hR.margin i t ht
        ⟨⟨(hlr i).2.1.trans hcon.1.1, hcon.1.2.trans (hlr i).2.2.1⟩, hcon.2⟩)
      (one_lt_gauge_frame hk (hlr i).1 hhδ ?_)
    rcases lt_or_ge t (π + 3 * δ) with h1 | h1
    · exact fun hcon => absurd hcon.2.1 (rise_lt hh hδ hδπ ht.1 h1).not_ge
    rcases lt_or_ge (2 * π - 3 * δ) t with h2 | h2
    · exact fun hcon => absurd hcon.2.2 (lt_rise hh hδ hδπ h2 ht.2).not_ge
    rcases swing_cases hδ hδπ t with h3 | h3 | ⟨-, h3⟩ | h3 | h3
    · exact absurd h3.1 (by linarith)
    · exact absurd h3.1.2 (by linarith)
    · intro hcon
      have hx := hcon.1
      cases hri : right i
      · simp only [hQ, standardArc, planar, hs, hl, hri, h3, Bool.false_eq_true, if_false] at hx
        linarith [hx.1]
      · simp only [hQ, standardArc, planar, hs, hr, hri, h3, if_true] at hx
        linarith [hx.2]
    · exact absurd h3.1.1 (by linarith)
    · exact absurd h3.1 (by linarith)
  have key₀ := returnIsotopic_depth hN Y (fun i => contDiff_level δ (c i))
    (show 0 < δ / 4 by linarith)
    (fun i t ht => level_eq_zero hδ _ (ht.imp (fun h' => h'.2.le) fun h' => h'.1.le))
    (by linarith)
  have key₁ := returnIsotopic_of_family hN C hCc (show 0 < δ / 4 by linarith)
    (fun a i t ht => ?_) (fun a ha i t ht hd => ?_) (fun a ha i j x hx t ht he => ?_)
    (fun a ha i t ht => ?_)
  · refine (((key₀.trans key₁ fun i t ht => ?_).trans
      (returnIsotopic_flatten hN hδπ hε hsep hs1 hc2) fun i t ht => ?_).trans
      (returnIsotopic_turn hN hδπ hε hsep hs1) fun i t _ => rfl)
    · simp only [hC, hM0 i (Ioo_subset_Icc_self ht), hw, hback, planar]
    · simp only [hC, hM1 i (Ioo_subset_Icc_self ht), hw', hback, planar]
      rfl
  · rcases ht with ht | ht
    · rw [hClow a i t ⟨ht.1.le, by linarith [ht.2]⟩, hγlow i t ⟨ht.1.le, by linarith [ht.2]⟩]
      simp [hY, level_eq_zero hδ _ (Or.inl ht.2.le)]
    · rw [hChigh a i t ⟨by linarith [ht.1], ht.2.le⟩,
        hγhigh i t ⟨by linarith [ht.1], ht.2.le⟩]
      simp [hY, level_eq_zero hδ _ (Or.inr ht.1.le)]
  · have hdiff : DifferentiableAt ℝ (C a i) t :=
      (((hCc i).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show ((a, t) : ℝ × ℝ) ∈ univ ×ˢ Ioo π (2 * π) from ⟨mem_univ _, ht⟩))).comp t
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    obtain ⟨-, hdy, hdz⟩ := TangleB.hasDerivAt_coords hdiff.hasDerivAt
    rw [hd] at hdy hdz
    rcases lt_or_ge t (π + δ) with h1 | h1
    · have e : (fun x => (C a i x).2.2) =ᶠ[𝓝 t] fun x => π - x := by
        filter_upwards [Icc_mem_nhds ht.1 h1] with x hx
        rw [hClow a i x hx]
      exact absurd ((hdz.congr_of_eventuallyEq e.symm).unique
        ((hasDerivAt_id' t).const_sub π)) (by norm_num)
    rcases lt_or_ge (2 * π - δ) t with h2 | h2
    · have e : (fun x => (C a i x).2.2) =ᶠ[𝓝 t] fun x => h + 2 * π - x := by
        filter_upwards [Icc_mem_nhds h2 ht.2] with x hx
        rw [hChigh a i x hx]
      exact absurd ((hdz.congr_of_eventuallyEq e.symm).unique
        ((hasDerivAt_id' t).const_sub (h + 2 * π))) (by norm_num)
    · have e : (fun x => (C a i x).2.1) =ᶠ[𝓝 t] fun x => c i + (x - π) / (4 * π) := by
        filter_upwards [Icc_mem_nhds (show π + δ / 2 < t by linarith)
          (show t < 2 * π - δ / 2 by linarith)] with x hx using hYone i x hx.1 hx.2
      have := (hdy.congr_of_eventuallyEq e.symm).unique
        ((((hasDerivAt_id' t).sub_const π).div_const (4 * π)).const_add (c i))
      exact absurd this.symm (div_pos one_pos (by positivity : (0 : ℝ) < 4 * π)).ne'
  · by_cases hb : x ∈ Icc (π + δ / 2) (2 * π - δ / 2) ∧ t ∈ Icc (π + δ / 2) (2 * π - δ / 2)
    · have he' : Y i x = Y j t := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
      rw [hYone i x hb.1.1 hb.1.2, hYone j t hb.2.1 hb.2.2] at he'
      have h1 := hquart x hx
      have h2 := hquart t ht
      obtain rfl : i = j := by
        by_contra hij
        have := hcne i j hij
        rw [le_abs] at this
        rcases this with h' | h' <;> linarith
      exact ⟨rfl, by have := (div_left_inj' (by positivity : 4 * π ≠ 0)).1 (add_left_cancel he')
                     linarith⟩
    · have hpl : planar (C a i x) = planar (C a j t) := congrArg planar he
      have straight : ∀ i t, t ∈ Ioo π (2 * π) → (t ≤ π + δ ∨ 2 * π - δ ≤ t) →
          ∃ z, planar (C a i t) = (p i, z) ∧
            (t ≤ π + δ ∧ z = π - t ∨ 2 * π - δ ≤ t ∧ z = h + 2 * π - t) := by
        intro i t ht h'
        rcases h' with h' | h'
        · exact ⟨_, by rw [hClow a i t ⟨ht.1.le, h'⟩]; rfl, Or.inl ⟨h', rfl⟩⟩
        · exact ⟨_, by rw [hChigh a i t ⟨h', ht.2.le⟩]; rfl, Or.inr ⟨h', rfl⟩⟩
      have apart : ∀ i j x t, x ∈ Ioo π (2 * π) → (x < π + δ / 2 ∨ 2 * π - δ / 2 < x) →
          t ∈ Ioo (π + δ) (2 * π - δ) → C a i x ≠ C a j t := by
        intro i j x t hx hx' ht' he
        have ht : t ∈ Ioo π (2 * π) := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
        have he' : Y i x = Y j t := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
        rw [hYone j t (by linarith [ht'.1]) (by linarith [ht'.2])] at he'
        have hle := hckey i j (by linarith [hYle i x hx, (hquart t ht).1])
        obtain ⟨z, hz, hz'⟩ := straight i x hx
          (hx'.imp (fun h' => by linarith) fun h' => by linarith)
        have hz'' : z ∈ Icc (-(δ / 2)) (h + δ / 2) := by
          rcases hz' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> rcases hx' with h'' | h'' <;>
            constructor <;> linarith [hx.1, hx.2]
        have h1 := hfar a ha j t ht'
        have hMne : frame (l j) (r j) h δ (p i, z) = M j a t := by
          rw [← hz, congrArg planar he, hCP, frame_unframe (hlr j).1 hhδ]
        rw [← hMne] at h1
        exact absurd (hkin i j hle z hz'') h1.not_gt
      by_cases hx' : x ≤ π + δ ∨ 2 * π - δ ≤ x
      · by_cases ht' : t ≤ π + δ ∨ 2 * π - δ ≤ t
        · obtain ⟨z, hz, hz'⟩ := straight i x hx hx'
          obtain ⟨z', hzt, hzt'⟩ := straight j t ht ht'
          rw [hz, hzt, Prod.mk.injEq] at hpl
          refine ⟨hP.inj hpl.1, ?_⟩
          rcases hz' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hzt' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
            linarith [hx.1, hx.2, ht.1, ht.2, hpl.2]
        · push Not at ht'
          refine absurd he (apart i j x t hx ?_ ht')
          by_contra h'
          push Not at h'
          exact hb ⟨h', by linarith [ht'.1], by linarith [ht'.2]⟩
      · push Not at hx'
        refine absurd he.symm (apart j i t x ht ?_ hx')
        by_contra h'
        push Not at h'
        exact hb ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩, h'⟩
  · rcases le_or_gt t (π + δ) with h1 | h1
    · rw [hClow a i t ⟨ht.1.le, h1⟩]
      exact Or.inl fun hcon => by linarith [hcon.2.1, ht.1]
    rcases le_or_gt (2 * π - δ) t with h2 | h2
    · rw [hChigh a i t ⟨h2, ht.2.le⟩]
      exact Or.inl fun hcon => by linarith [hcon.2.2, ht.2]
    · refine Or.inr ?_
      show 1 ≤ Y i t
      rw [hYone i t (by linarith) (by linarith)]
      linarith [hc2 i, (hquart t ht).1]

end Aarhus.Closure

end
