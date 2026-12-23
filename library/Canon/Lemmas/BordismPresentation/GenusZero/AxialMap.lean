/-
Homeomorphisms of the plane carrying one row of round holes on the real axis onto another.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Lemmas.Topology.OrientationPreserving

/-!
# Moving rows of round holes along the real axis

Two round discs with round holes whose centres lie on the real axis, the holes in the same order,
differ by an orientation-preserving homeomorphism of the plane which keeps the axis and its two
sides and is affine on each hole and outside the disc.  Holes are shrunk by radial stretchings,
moved one by one by horizontal shears supported near the axis, and blown up again.

## Main definitions

* `BordismPresentation.IsAxial`: keeps the orientation, the axis and its two sides.
* `BordismPresentation.IsRow`: a disc and a row of round holes in it with centres on the axis.

## Main results

* `BordismPresentation.exists_axial_map`: the homeomorphism between two rows.
-/

open Set Metric Filter Topology
open scoped ComplexConjugate
open Surface

noncomputable section

namespace BordismPresentation

/-- A homeomorphism of the plane is axial when it preserves the orientation and the sign of the
imaginary part and commutes with conjugation. -/
structure IsAxial (T : ℂ ≃ₜ ℂ) : Prop where
  orientation : ∀ z, IsOrientationPreservingAt T z
  sign_im : ∀ z, SignType.sign (T z).im = SignType.sign z.im
  map_conj : ∀ z, T (conj z) = conj (T z)

/-- An axial homeomorphism keeps the upper half plane. -/
theorem IsAxial.im_pos {T : ℂ ≃ₜ ℂ} (h : IsAxial T) {z : ℂ} (hz : 0 < z.im) : 0 < (T z).im :=
  sign_eq_one_iff.1 ((h.sign_im z).trans (sign_pos hz))

theorem IsAxial.refl : IsAxial (Homeomorph.refl ℂ) :=
  ⟨isOrientationPreservingAt_id, fun _ => rfl, fun _ => rfl⟩

theorem IsAxial.trans {T T' : ℂ ≃ₜ ℂ} (h : IsAxial T) (h' : IsAxial T') :
    IsAxial (T.trans T') :=
  ⟨fun z => (h'.orientation _).comp (h.orientation z),
    fun z => (h'.sign_im _).trans (h.sign_im z),
    fun z => by simp [Homeomorph.trans_apply, h.map_conj, h'.map_conj]⟩

theorem IsAxial.symm {T : ℂ ≃ₜ ℂ} (h : IsAxial T) : IsAxial T.symm := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have := (h.orientation (T.symm z)).of_leftInverse (T.symm_apply_apply _)
      (Eventually.of_forall fun _ => T.symm.continuous.continuousAt)
      (Eventually.of_forall T.apply_symm_apply)
    rwa [T.apply_symm_apply] at this
  · simpa using (h.sign_im (T.symm z)).symm
  · rw [Homeomorph.symm_apply_eq, h.map_conj, T.apply_symm_apply]

/-- A radial stretching about a real point: the disc of radius `r₀` is scaled to radius `r₁` and
nothing at distance `s` or more moves. -/
theorem exists_axial_stretch (c : ℝ) {r₀ r₁ s : ℝ} (h0 : 0 < r₀) (h1 : 0 < r₁) (hs : r₀ < s)
    (hs' : r₁ < s) :
    ∃ T : ℂ ≃ₜ ℂ, IsAxial T ∧ (∀ z : ℂ, s ≤ ‖z - c‖ → T z = z) ∧
      ∀ z : ℂ, ‖z - c‖ ≤ r₀ → T z = c + (r₁ / r₀ : ℝ) * (z - c) := by
  set μ := Jordan.radialProfile r₀ r₁ s with hμ
  have hzero : ∀ {a b : ℝ}, 0 < a → Jordan.radialProfile a b s 0 = 0 := fun ha => by
    rw [Jordan.radialProfile_of_le ha.le, mul_zero]
  have hnn : ∀ x, 0 ≤ x → 0 ≤ μ x := fun x hx => Jordan.radialProfile_nonneg h0 hs h1 hs' hx
  set T : ℂ ≃ₜ ℂ := Schoenflies.radialHomeo (c : ℂ) μ (Jordan.radialProfile r₁ r₀ s)
    (Jordan.continuous_radialProfile h0 hs) (Jordan.continuous_radialProfile h1 hs') (hzero h0)
    (hzero h1) hnn (fun x hx => Jordan.radialProfile_nonneg h1 hs' h0 hs hx)
    (fun x _ => Jordan.radialProfile_radialProfile h0 hs h1 hs' x)
    (fun x _ => Jordan.radialProfile_radialProfile h1 hs' h0 hs x)
  have happ : ∀ z : ℂ, T z = (c : ℂ) + ((μ ‖z - c‖ / ‖z - c‖ : ℝ) : ℂ) * (z - c) := fun z => by
    rw [Schoenflies.radialHomeo_apply, Schoenflies.radialFun, Complex.real_smul]
  have hout : ∀ z : ℂ, s ≤ ‖z - c‖ → T z = z := fun z hz => by
    rw [Schoenflies.radialHomeo_apply]
    exact Schoenflies.radialFun_eq_self (Jordan.radialProfile_of_ge hs hz)
  refine ⟨T, ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩, hout, fun z hz => ?_⟩
  · set p : ℂ := ((c + s + 1 : ℝ) : ℂ) with hp
    have hT : IsOrientationPreservingAt T p := by
      refine (isOrientationPreservingAt_id p).congr ?_
      filter_upwards [ball_mem_nhds p one_pos] with w hw
      refine (hout w ?_).symm
      rw [mem_ball, dist_eq_norm] at hw
      have h := norm_sub_norm_le (p - c) (p - w)
      rw [show p - c - (p - w) = w - c by ring, norm_sub_rev p w] at h
      rw [show p - c = ((s + 1 : ℝ) : ℂ) by rw [hp]; push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at h
      linarith
    exact LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) isOpen_univ T.continuous.continuousOn T.injective.injOn
      isPreconnected_univ Subset.rfl (mem_univ _) (mem_univ z) hT
  · rcases eq_or_ne (z - c) 0 with h | h
    · rw [happ, h, mul_zero, add_zero, ← sub_eq_zero.1 h]
    · have hn : 0 < ‖z - c‖ := norm_pos_iff.2 h
      have hpos : 0 < μ ‖z - c‖ := (hnn _ hn.le).lt_of_ne fun e => hn.ne' <| by
        rw [← Jordan.radialProfile_radialProfile h0 hs h1 hs' ‖z - c‖, ← hμ, ← e, hzero h1]
      simp [happ, sign_mul, sign_pos (div_pos hpos hn)]
  · have e : ‖conj z - (c : ℂ)‖ = ‖z - c‖ := by
      rw [← Complex.norm_conj (z - c), map_sub, Complex.conj_ofReal]
    simp [happ, e]
  · rw [happ]
    rcases eq_or_ne (z - c) 0 with h | h
    · simp [h]
    · congr 3
      rw [hμ, Jordan.radialProfile_of_le hz, mul_div_assoc, div_self (norm_ne_zero_iff.2 h),
        mul_one]

/-- The affine map `z ↦ p z + q` with real coefficients and `0 < p`. -/
def axialAffine (p q : ℝ) (hp : 0 < p) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (p : ℂ) (by simpa using hp.ne')).trans (Homeomorph.addRight (q : ℂ))

theorem axialAffine_apply {p q : ℝ} (hp : 0 < p) (z : ℂ) :
    axialAffine p q hp z = p * z + q := rfl

theorem isAxial_axialAffine {p q : ℝ} (hp : 0 < p) : IsAxial (axialAffine p q hp) := by
  refine ⟨fun x => ?_, fun z => ?_, fun z => by simp [axialAffine_apply]⟩
  · refine isOrientationPreservingAt_of_segment one_pos
      (axialAffine p q hp).continuous.continuousOn fun t ht y hy => ?_
    have h : (1 - t) • (axialAffine p q hp y - axialAffine p q hp x) + t • (y - x) =
        (((1 - t) * p + t : ℝ) : ℂ) * (y - x) := by
      simp only [axialAffine_apply, Complex.real_smul]
      push_cast
      ring
    rw [h]
    refine mul_ne_zero ?_ (sub_ne_zero.2 hy.2)
    have : 0 < (1 - t) * p + t := by
      rcases ht.1.eq_or_lt with e | e
      · rw [← e]; simpa using hp
      · linarith [mul_nonneg (sub_nonneg.2 ht.2) hp.le]
    exact_mod_cast this.ne'
  · simp [axialAffine_apply, sign_mul, sign_pos hp]

/-! ### Moving one hole along the axis -/

/-- The displacement which is `1` on `[u, v]`, vanishes off `(lo, hi)` and is affine between. -/
private def bump (lo u v hi x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - lo) / (u - lo)) ((hi - x) / (hi - v))))

/-- The bump rises and falls no faster than its two sloping sides. -/
private theorem bump_sub_le {lo u v hi : ℝ} (hu : lo < u) (hv : v < hi) {x y : ℝ} (h : x ≤ y) :
    bump lo u v hi y - bump lo u v hi x ≤ (y - x) / (u - lo) ∧
      bump lo u v hi x - bump lo u v hi y ≤ (y - x) / (hi - v) := by
  have lip : ∀ p q p' q' D : ℝ, 0 ≤ D → p ≤ p' + D → q ≤ q' + D →
      max 0 (min 1 (min p q)) - max 0 (min 1 (min p' q')) ≤ D := by
    intro p q p' q' D hD hp hq
    have hmin : min 1 (min p q) ≤ min 1 (min p' q') + D := by
      rw [← min_add_add_right, ← min_add_add_right]
      exact le_min ((min_le_left _ _).trans (by linarith)) (le_min
        (((min_le_right _ _).trans (min_le_left _ _)).trans hp)
        (((min_le_right _ _).trans (min_le_right _ _)).trans hq))
    have hA := le_max_left 0 (min 1 (min p' q'))
    have hB := le_max_right 0 (min 1 (min p' q'))
    have : max 0 (min 1 (min p q)) ≤ max 0 (min 1 (min p' q')) + D :=
      max_le (by linarith) (by linarith)
    linarith
  have hl : (y - lo) / (u - lo) = (x - lo) / (u - lo) + (y - x) / (u - lo) := by
    rw [← add_div]; ring_nf
  have hr : (hi - x) / (hi - v) = (hi - y) / (hi - v) + (y - x) / (hi - v) := by
    rw [← add_div]; ring_nf
  have hle : (hi - y) / (hi - v) ≤ (hi - x) / (hi - v) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hle' : (x - lo) / (u - lo) ≤ (y - lo) / (u - lo) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hd : 0 ≤ (y - x) / (u - lo) := div_nonneg (by linarith) (by linarith)
  have hd' : 0 ≤ (y - x) / (hi - v) := div_nonneg (by linarith) (by linarith)
  exact ⟨lip _ _ _ _ _ hd hl.le (by linarith), lip _ _ _ _ _ hd' (by linarith) hr.le⟩

private theorem bump_of_mem {lo u v hi x : ℝ} (hu : lo < u) (hv : v < hi) (hx : x ∈ Icc u v) :
    bump lo u v hi x = 1 := by
  have h1 : 1 ≤ (x - lo) / (u - lo) := by rw [le_div_iff₀ (sub_pos.2 hu)]; linarith [hx.1]
  have h2 : 1 ≤ (hi - x) / (hi - v) := by rw [le_div_iff₀ (sub_pos.2 hv)]; linarith [hx.2]
  rw [bump, min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

private theorem bump_of_notMem {lo u v hi x : ℝ} (hu : lo < u) (hv : v < hi)
    (hx : x ∉ Ioo lo hi) : bump lo u v hi x = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  rcases le_or_gt x lo with h | h
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · have : hi ≤ x := not_lt.1 fun h' => hx ⟨h, h'⟩
    exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- Moving the box `[p - ε, p + ε] × [-ε, ε]` horizontally inside a strip over `(lo, hi)`. -/
theorem exists_box_move {lo hi p q ε : ℝ} (hε : 0 < ε) (hp : lo < p - ε) (hq : lo < q - ε)
    (hp' : p + ε < hi) (hq' : q + ε < hi) :
    ∃ T : ℂ ≃ₜ ℂ, IsAxial T ∧ (∀ z : ℂ, z.re ∉ Ioo lo hi ∨ 2 * ε ≤ |z.im| → T z = z) ∧
      ∀ z : ℂ, |z.re - p| ≤ ε → |z.im| ≤ ε → T z = z + (q - p : ℝ) := by
  set B : ℝ → ℝ := bump lo (p - ε) (p + ε) hi with hB
  set w : ℝ → ℝ := fun y => Planar.profile ε (2 * ε) |y| with hw
  have hwmem : ∀ y, w y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hB' : ∀ x, 0 ≤ B x := fun x => le_max_left _ _
  have hBc : Continuous B := by rw [hB]; unfold bump; fun_prop
  have hwc : Continuous w := (Planar.continuous_profile _ _).comp continuous_abs
  -- every horizontal line is moved increasingly
  have hmono : ∀ k ∈ Icc (0 : ℝ) 1, StrictMono fun x => x + k * ((q - p) * B x) := by
    intro k hk x y hxy
    obtain ⟨h1, h2⟩ := bump_sub_le hp hp' hxy.le (lo := lo) (u := p - ε) (v := p + ε) (hi := hi)
    have key : -(y - x) < (q - p) * (B y - B x) := by
      rcases le_or_gt p q with hpq | hpq
      · have h3 : (q - p) * ((y - x) / (hi - (p + ε))) < y - x := by
          rw [← mul_div_assoc, div_lt_iff₀ (sub_pos.2 hp')]
          nlinarith
        have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hpq)
        nlinarith
      · have h3 : (p - q) * ((y - x) / (p - ε - lo)) < y - x := by
          rw [← mul_div_assoc, div_lt_iff₀ (sub_pos.2 hp)]
          nlinarith
        have h4 := mul_le_mul_of_nonneg_left h1 (sub_pos.2 hpq).le
        nlinarith
    rcases hk.1.eq_or_lt with e | e
    · simpa [← e] using hxy
    · have h5 := mul_le_mul_of_nonneg_left key.le hk.1
      rcases hk.2.eq_or_lt with e' | e' <;> subst_vars <;> nlinarith
  set F : ℂ → ℂ := fun z => z + ((w z.im * ((q - p) * B z.re) : ℝ) : ℂ) with hF
  have hFc : Continuous F := by fun_prop
  have hre : ∀ z, (F z).re = z.re + w z.im * ((q - p) * B z.re) := fun z => by simp [hF]
  have him : ∀ z, (F z).im = z.im := fun z => by simp [hF]
  have hinj : Function.Injective F := by
    intro z z' h
    have hi' : z.im = z'.im := by rw [← him z, ← him z', h]
    refine Complex.ext ((hmono _ (hwmem z.im)).injective ?_) hi'
    have hr := congrArg Complex.re h
    rw [hre, hre, ← hi'] at hr
    exact hr
  have hsurj : Function.Surjective F := by
    intro z
    have h0 : ∀ x, x ∉ Ioo lo hi → x + w z.im * ((q - p) * B x) = x := fun x hx => by
      simp [hB, bump_of_notMem hp hp' hx]
    have hc : Continuous fun x => x + w z.im * ((q - p) * B x) := by fun_prop
    obtain ⟨x, hx⟩ := hc.surjective
      (tendsto_id.congr' (eventually_atTop.2 ⟨hi, fun x hx =>
        (h0 x fun h => not_lt.2 hx h.2).symm⟩))
      (tendsto_id.congr' (eventually_atBot.2 ⟨lo, fun x hx =>
        (h0 x fun h => not_lt.2 hx h.1).symm⟩))
      z.re
    exact ⟨⟨x, z.im⟩, Complex.ext (by rw [hre]; exact hx) (by rw [him])⟩
  refine ⟨(Brouwer.isOpenEmbedding_of_injective_of_finrank_eq rfl hFc hinj).toHomeomorphOfSurjective
    hsurj, ⟨fun x => ?_, fun z => ?_, fun z => ?_⟩, fun z hz => ?_, fun z hz hz' => ?_⟩
  · change IsOrientationPreservingAt F x
    refine isOrientationPreservingAt_of_segment one_pos hFc.continuousOn fun t ht y hy h => hy.2 ?_
    have hi' : y.im = x.im := by
      have := congrArg Complex.im h
      simp [him] at this
      linarith
    refine Complex.ext ?_ hi'
    have hk : (1 - t) * w x.im ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (sub_nonneg.2 ht.2) (hwmem _).1,
        mul_le_one₀ (by linarith [ht.1]) (hwmem _).1 (hwmem _).2⟩
    refine (hmono _ hk).injective ?_
    have := congrArg Complex.re h
    simp [hre, hi'] at this
    change y.re + (1 - t) * w x.im * ((q - p) * B y.re) =
      x.re + (1 - t) * w x.im * ((q - p) * B x.re)
    linarith
  · exact congrArg SignType.sign (him z)
  · change F (conj z) = conj (F z)
    simp [hF, hw]
  · change F z = z
    rcases hz with hz | hz
    · simp [hF, hB, bump_of_notMem hp hp' hz]
    · simp [hF, hw, Planar.profile_eq_zero (by linarith : ε < 2 * ε) hz]
  · change F z = _
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    simp [hF, hw, hB, Planar.profile_eq_one (by linarith : ε < 2 * ε) hz',
      bump_of_mem hp hp' (x := z.re) ⟨by linarith, by linarith⟩]

/-- Moving finitely many boxes to the left, keeping their order. -/
theorem exists_boxes_move_left {ε lo : ℝ} (hε : 0 < ε) :
    ∀ {k : ℕ} (c d : Fin k → ℝ) (hi : ℝ), (∀ i, d i ≤ c i) → (∀ i, lo < d i - ε) →
      (∀ i, c i + ε < hi) → (∀ i j, i < j → c i + ε < c j - ε) →
      (∀ i j, i < j → d i + ε < d j - ε) →
      ∃ T : ℂ ≃ₜ ℂ, IsAxial T ∧ (∀ z : ℂ, z.re ∉ Ioo lo hi ∨ 2 * ε ≤ |z.im| → T z = z) ∧
        ∀ i, ∀ z : ℂ, |z.re - c i| ≤ ε → |z.im| ≤ ε → T z = z + (d i - c i : ℝ) := by
  intro k
  induction k with
  | zero => exact fun c d hi _ _ _ _ _ => ⟨_, .refl, fun _ _ => rfl, fun i => i.elim0⟩
  | succ k ih =>
    intro c d hi hle hlo hhi hc hd
    obtain ⟨T, hT, hT0, hT1⟩ := ih (fun i => c i.castSucc) (fun i => d i.castSucc)
      (c (Fin.last k) - ε) (fun i => hle _) (fun i => hlo _)
      (fun i => hc _ _ (Fin.castSucc_lt_last i))
      (fun i j h => hc _ _ (Fin.castSucc_lt_castSucc_iff.2 h))
      (fun i j h => hd _ _ (Fin.castSucc_lt_castSucc_iff.2 h))
    obtain ⟨lo', hlo', hmem, hlt⟩ : ∃ lo', lo ≤ lo' ∧ (∀ i : Fin k, d i.castSucc + ε ≤ lo') ∧
        lo' < d (Fin.last k) - ε := by
      refine ⟨(insert lo (Finset.univ.image fun i : Fin k => d i.castSucc + ε)).max'
        (Finset.insert_nonempty _ _), Finset.le_max' _ _ (Finset.mem_insert_self _ _),
        fun i => Finset.le_max' _ _ (by simp), ?_⟩
      rw [Finset.max'_lt_iff]
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact hlo _
      · exact hd _ _ (Fin.castSucc_lt_last i)
    have hlast := hle (Fin.last k)
    have hhi' := hhi (Fin.last k)
    obtain ⟨U, hU, hU0, hU1⟩ := exists_box_move (lo := lo') (hi := hi) (p := c (Fin.last k))
      (q := d (Fin.last k)) hε (by linarith) hlt hhi' (by linarith)
    refine ⟨T.trans U, hT.trans hU, fun z hz => ?_, fun i z hz hz' => ?_⟩
    · have e : T z = z := hT0 z (hz.imp_left fun h h' => h ⟨h'.1, h'.2.trans (by linarith)⟩)
      rw [Homeomorph.trans_apply, e]
      exact hU0 z (hz.imp_left fun h h' => h ⟨hlo'.trans_lt h'.1, h'.2⟩)
    · obtain ⟨h1, h2⟩ := abs_le.1 hz
      induction i using Fin.lastCases with
      | last =>
        rw [Homeomorph.trans_apply, hT0 z (Or.inl fun h => by linarith [h.2]), hU1 z hz hz']
      | cast i =>
        rw [Homeomorph.trans_apply, hT1 i z hz hz']
        refine hU0 _ (Or.inl fun h => ?_)
        have h3 := h.1
        simp only [Complex.add_re, Complex.ofReal_re] at h3
        linarith [hmem i]

/-- Moving finitely many boxes along the axis, keeping their order. -/
theorem exists_boxes_move {ε lo hi : ℝ} (hε : 0 < ε) {k : ℕ} (c d : Fin k → ℝ)
    (hlo : ∀ i, lo < c i - ε ∧ lo < d i - ε) (hhi : ∀ i, c i + ε < hi ∧ d i + ε < hi)
    (hc : ∀ i j, i < j → c i + ε < c j - ε) (hd : ∀ i j, i < j → d i + ε < d j - ε) :
    ∃ T : ℂ ≃ₜ ℂ, IsAxial T ∧ (∀ z : ℂ, z.re ∉ Ioo lo hi ∨ 2 * ε ≤ |z.im| → T z = z) ∧
      ∀ i, ∀ z : ℂ, |z.re - c i| ≤ ε → |z.im| ≤ ε → T z = z + (d i - c i : ℝ) := by
  set m := fun i => min (c i) (d i) with hm
  have hm' : ∀ i j, i < j → m i + ε < m j - ε := fun i j h => by
    have h1 := hc i j h
    have h2 := hd i j h
    have h3 := min_le_left (c i) (d i)
    have h4 := min_le_right (c i) (d i)
    rcases min_choice (c j) (d j) with e | e <;> simp only [hm, e] <;> linarith
  have hml : ∀ i, lo < m i - ε := fun i => by
    rcases min_choice (c i) (d i) with e | e <;> simp only [hm, e] <;> linarith [hlo i]
  obtain ⟨A, hA, hA0, hA1⟩ := exists_boxes_move_left hε c m hi (fun i => min_le_left _ _) hml
    (fun i => (hhi i).1) hc hm'
  obtain ⟨B, hB, hB0, hB1⟩ := exists_boxes_move_left hε d m hi (fun i => min_le_right _ _) hml
    (fun i => (hhi i).2) hd hm'
  refine ⟨A.trans B.symm, hA.trans hB.symm, fun z hz => ?_, fun i z hz hz' => ?_⟩
  · rw [Homeomorph.trans_apply, hA0 z hz, Homeomorph.symm_apply_eq, hB0 z hz]
  · rw [Homeomorph.trans_apply, hA1 i z hz hz', Homeomorph.symm_apply_eq,
      hB1 i _ (by rwa [Complex.add_re, Complex.ofReal_re,
        show z.re + (d i - c i) - d i = z.re - c i by ring]) (by simpa using hz'),
      add_assoc, ← Complex.ofReal_add]
    congr 2
    ring

/-! ### Rows of holes -/

/-- The disc of centre `a` and radius `R` and in it a row of disjoint holes, listed from the left,
with centres `c i` on the real axis and radii `ρ i`. -/
structure IsRow (a R : ℝ) {k : ℕ} (c ρ : Fin k → ℝ) : Prop where
  radius_pos : 0 < R
  pos : ∀ i, 0 < ρ i
  left : ∀ i, a - R < c i - ρ i
  right : ∀ i, c i + ρ i < a + R
  lt : ∀ i j, i < j → c i + ρ i < c j - ρ j

/-- For all small margins the holes of a row keep that much room. -/
theorem IsRow.eventually_room {a R : ℝ} {k : ℕ} {c ρ : Fin k → ℝ} (h : IsRow a R c ρ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, a - R + η < c i - ρ i ∧ c i + ρ i + η < a + R ∧
      ∀ j, i < j → c i + ρ i + η < c j - ρ j := by
  have key : ∀ x y : ℝ, x < y → ∀ᶠ η in 𝓝[>] (0 : ℝ), x + η < y := fun x y hxy =>
    nhdsWithin_le_nhds <| mem_of_superset (Iio_mem_nhds (sub_pos.2 hxy)) fun η hη => by
      simp only [mem_Iio] at hη
      simp only [mem_ofPred_eq]
      linarith
  refine eventually_all.2 fun i => (key _ _ (h.left i)).and <| (key _ _ (h.right i)).and <|
    eventually_all.2 fun j => ?_
  by_cases hij : i < j
  · exact (key _ _ (h.lt i j hij)).mono fun η hη _ => hη
  · exact Eventually.of_forall fun η h => absurd h hij

/-- The distance of a point from one real centre bounds its distance from another. -/
private theorem le_norm_sub_ofReal {z : ℂ} {c d r : ℝ} (hz : ‖z - c‖ ≤ r) :
    |c - d| - r ≤ ‖z - d‖ := by
  have h := norm_sub_norm_le ((c : ℂ) - d) ((c : ℂ) - z)
  rw [norm_sub_rev (c : ℂ) z, show ((c : ℂ) - d) - ((c : ℂ) - z) = z - d by ring,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  linarith

/-- Holes which keep room `η` are shrunk to radius `ε` inside their margins. -/
theorem IsRow.exists_shrink {a R : ℝ} {k : ℕ} {c ρ : Fin k → ℝ} (h : IsRow a R c ρ) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hερ : ∀ i, ε ≤ ρ i)
    (hroom : ∀ i, a - R + η < c i - ρ i ∧ c i + ρ i + η < a + R ∧
      ∀ j, i < j → c i + ρ i + η < c j - ρ j) :
    ∃ A : ℂ ≃ₜ ℂ, IsAxial A ∧ (∀ z : ℂ, R ≤ ‖z - a‖ → A z = z) ∧
      ∀ i, ∀ z : ℂ, ‖z - c i‖ ≤ ρ i → A z = c i + (ε / ρ i : ℝ) * (z - c i) := by
  set s := fun i => ρ i + η / 2 with hs
  have hsep : ∀ i j, i ≠ j → s i + s j ≤ |c i - c j| := fun i j hij => by
    simp only [hs]
    rcases lt_or_gt_of_ne hij with h' | h' <;> have := (hroom _).2.2 _ h'
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [h.pos i, h.pos j])]; linarith
    · rw [abs_of_nonneg (by linarith [h.pos i, h.pos j])]; linarith
  have key : ∀ t : Finset (Fin k), ∃ A : ℂ ≃ₜ ℂ, IsAxial A ∧
      (∀ z : ℂ, (∀ i ∈ t, s i ≤ ‖z - c i‖) → A z = z) ∧
      ∀ i ∈ t, ∀ z : ℂ, ‖z - c i‖ ≤ ρ i → A z = c i + (ε / ρ i : ℝ) * (z - c i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨_, .refl, fun _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | @insert j t hj ih =>
      obtain ⟨A, hA, hA0, hA1⟩ := ih
      have hsj : ρ j < s j := by simp only [hs]; linarith
      have hεs : ε < s j := (hερ j).trans_lt hsj
      obtain ⟨B, hB, hB0, hB1⟩ := exists_axial_stretch (c j) (h.pos j) hε hsj hεs
      refine ⟨B.trans A, hB.trans hA, fun z hz => ?_, fun i hi z hz => ?_⟩
      · rw [Homeomorph.trans_apply, hB0 z (hz j (Finset.mem_insert_self _ _))]
        exact hA0 z fun i hi => hz i (Finset.mem_insert_of_mem hi)
      · rw [Homeomorph.trans_apply]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hB1 z hz]
          refine hA0 _ fun l hl => ?_
          have hle : ‖(c i : ℂ) + (ε / ρ i : ℝ) * (z - c i) - c i‖ ≤ ε := by
            rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_pos hε (h.pos i)).le]
            calc ε / ρ i * ‖z - c i‖ ≤ ε / ρ i * ρ i :=
                  mul_le_mul_of_nonneg_left hz (div_pos hε (h.pos i)).le
              _ = ε := div_mul_cancel₀ _ (h.pos i).ne'
          have := le_norm_sub_ofReal (d := c l) hle
          have := hsep i l fun e => hj (e ▸ hl)
          linarith
        · have hij : i ≠ j := fun e => hj (e ▸ hi)
          rw [hB0 z ?_, hA1 i hi z hz]
          have := le_norm_sub_ofReal (d := c j) hz
          have := hsep i j hij
          simp only [hs] at *
          linarith
  obtain ⟨A, hA, hA0, hA1⟩ := key Finset.univ
  refine ⟨A, hA, fun z hz => hA0 z fun i _ => ?_, fun i => hA1 i (Finset.mem_univ i)⟩
  have h1 := norm_sub_norm_le (z - a) ((c i : ℂ) - a)
  rw [show z - (a : ℂ) - ((c i : ℂ) - a) = z - c i by ring, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h1
  obtain ⟨hl, hr, -⟩ := hroom i
  rcases abs_choice (c i - a) with e | e <;> rw [e] at h1 <;> simp only [hs] <;> linarith

/-- **Rows of holes in the same order differ by an axial homeomorphism** which is affine on each
hole and outside the disc. -/
theorem exists_axial_map {k : ℕ} {a R a' R' : ℝ} {c ρ c' ρ' : Fin k → ℝ}
    (h : IsRow a R c ρ) (h' : IsRow a' R' c' ρ') :
    ∃ T : ℂ ≃ₜ ℂ, IsAxial T ∧ (∀ z : ℂ, R ≤ ‖z - a‖ → T z = a' + (R' / R : ℝ) * (z - a)) ∧
      ∀ i, ∀ z : ℂ, ‖z - c i‖ ≤ ρ i → T z = c' i + (ρ' i / ρ i : ℝ) * (z - c i) := by
  set l := R / R' with hl
  have hlpos : 0 < l := div_pos h.radius_pos h'.radius_pos
  set d := fun i => a + l * (c' i - a') with hd
  set σ := fun i => l * ρ' i with hσ
  have hrow : IsRow a R d σ := by
    have e : l * R' = R := div_mul_cancel₀ _ h'.radius_pos.ne'
    refine ⟨h.radius_pos, fun i => mul_pos hlpos (h'.pos i), fun i => ?_, fun i => ?_,
      fun i j hij => ?_⟩ <;> simp only [hd, hσ]
    · nlinarith [mul_lt_mul_of_pos_left (h'.left i) hlpos]
    · nlinarith [mul_lt_mul_of_pos_left (h'.right i) hlpos]
    · nlinarith [mul_lt_mul_of_pos_left (h'.lt i j hij) hlpos]
  obtain ⟨η, hηc, hηd, hη : 0 < η⟩ := (h.eventually_room.and
    (hrow.eventually_room.and self_mem_nhdsWithin)).exists
  have small : ∀ b : ℝ, 0 < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < b := fun b hb =>
    nhdsWithin_le_nhds (Iio_mem_nhds hb)
  obtain ⟨ε, hεi, hεη, hε : 0 < ε⟩ :=
    ((eventually_all.2 fun i => small _ (lt_min (h.pos i) (hrow.pos i))).and
      ((small (η / 4) (by linarith)).and self_mem_nhdsWithin)).exists
  have hερ : ∀ i, ε ≤ ρ i := fun i => ((hεi i).trans_le (min_le_left _ _)).le
  have hεσ : ∀ i, ε ≤ σ i := fun i => ((hεi i).trans_le (min_le_right _ _)).le
  obtain ⟨A, hA, hA0, hA1⟩ := h.exists_shrink hη hε hερ hηc
  obtain ⟨A', hA', hA'0, hA'1⟩ := hrow.exists_shrink hη hε hεσ hηd
  obtain ⟨M, hM, hM0, hM1⟩ := exists_boxes_move (lo := a - R + η / 2) (hi := a + R - η / 2) hε c d
    (fun i => ⟨by linarith [(hηc i).1, hερ i], by linarith [(hηd i).1, hεσ i]⟩)
    (fun i => ⟨by linarith [(hηc i).2.1, hερ i], by linarith [(hηd i).2.1, hεσ i]⟩)
    (fun i j hij => by linarith [(hηc i).2.2 j hij, hερ i, hερ j])
    (fun i j hij => by linarith [(hηd i).2.2 j hij, hεσ i, hεσ j])
  set L := axialAffine (R' / R) (a' - R' / R * a) (div_pos h'.radius_pos h.radius_pos) with hL
  refine ⟨((A.trans M).trans A'.symm).trans L,
    ((hA.trans hM).trans hA'.symm).trans (isAxial_axialAffine _), fun z hz => ?_,
    fun i z hz => ?_⟩
  · have e : M z = z := hM0 z <| by
      by_contra hne
      simp only [not_or, not_not, not_le, mem_Ioo] at hne
      have := Complex.norm_le_abs_re_add_abs_im (z - a)
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        sub_zero] at this
      have h1 : |z.re - a| < R - η / 2 := abs_lt.2 ⟨by linarith [hne.1.1], by linarith [hne.1.2]⟩
      linarith [hne.2]
    simp only [Homeomorph.trans_apply, hA0 z hz, e, (A'.symm_apply_eq).2 (hA'0 z hz).symm, hL,
      axialAffine_apply]
    push_cast
    ring
  · simp only [Homeomorph.trans_apply, hA1 i z hz]
    set u : ℂ := (ε / ρ i : ℝ) * (z - c i) with hu
    have hun : ‖u‖ ≤ ε := by
      rw [hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hε (h.pos i)).le]
      calc ε / ρ i * ‖z - c i‖ ≤ ε / ρ i * ρ i :=
            mul_le_mul_of_nonneg_left hz (div_pos hε (h.pos i)).le
        _ = ε := div_mul_cancel₀ _ (h.pos i).ne'
    have hre : |((c i : ℂ) + u).re - c i| ≤ ε := by
      simpa using (Complex.abs_re_le_norm u).trans hun
    have him : |((c i : ℂ) + u).im| ≤ ε := by simpa using (Complex.abs_im_le_norm u).trans hun
    rw [hM1 i _ hre him]
    have hpre : A' ((d i : ℂ) + (σ i / ρ i : ℝ) * (z - c i)) =
        (c i : ℂ) + u + (d i - c i : ℝ) := by
      rw [hA'1 i _ (by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_pos (hrow.pos i) (h.pos i)).le]
        calc σ i / ρ i * ‖z - c i‖ ≤ σ i / ρ i * ρ i :=
              mul_le_mul_of_nonneg_left hz (div_pos (hrow.pos i) (h.pos i)).le
          _ = σ i := div_mul_cancel₀ _ (h.pos i).ne'), hu]
      have : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hrow.pos i).ne'
      push_cast
      field_simp
      ring
    rw [(A'.symm_apply_eq).2 hpre.symm, hL, axialAffine_apply]
    simp only [hd, hσ, hl]
    have : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.radius_pos.ne'
    have : (R' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h'.radius_pos.ne'
    push_cast
    field_simp
    ring

end BordismPresentation
