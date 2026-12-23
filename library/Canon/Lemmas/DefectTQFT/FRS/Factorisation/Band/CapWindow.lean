/-
The lines of a bent collar through a thin part of a half-disc of a cut sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Collar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapPolarMap
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapCollar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PoleLeg

/-!
# The collar in a thin window at a half-disc

In the part `-w ≤ side b * z` of a half-disc, `w` small against `δ`, a collar bent in the
half-discs has only its lines over the angles of the half turn and a little beyond, so what it
moves into the window or projects out of it is near the window, and its depth `1` there is the
curve `ρ = r φ`.

## Main results

* `DefectTQFT.FRS.IntervalCut.CapCollar.point_mem_capRegion_of_point_mem`: lines near the window.
* `DefectTQFT.FRS.IntervalCut.CapCollar.mem_capRegion_of_push_mem`,
  `DefectTQFT.FRS.IntervalCut.CapCollar.proj_mem_capRegion`: what is moved into it.
* `DefectTQFT.FRS.IntervalCut.CapCollar.exists_arch_of_depth_eq_one`,
  `DefectTQFT.FRS.IntervalCut.CapCollar.depth_arch`: the depth `1` in it.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open BandProfile (radiusAt lt_radiusAt)
open FlatDisc

namespace CapBand

variable {b : Bool} {r : ℝ → ℝ} {δ κ : ℝ} (B : CapBand b r δ κ)

/-- The radii at the depths up to `5` are between `4/25` and `1`. -/
theorem radius_mem (hr : IsLineRadius r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 5) (φ : ℝ) :
    B.radius t φ ∈ Icc (4 / 25 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [B.radius_eq]
    exact (lt_radiusAt
      ⟨(show (4 / 25 : ℝ) < 2 / 5 by norm_num).trans_le (hr.mem φ).1, (hr.mem φ).2⟩ t).le
  · rw [← B.radius_zero φ]
    exact (B.radius_anti φ).antitoneOn (left_mem_Icc.2 (by norm_num)) ht ht.1

end CapBand

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

namespace IntervalCut.CapCollar

variable {Y : IntervalCut X f ε M N U U' ψ ψ'} {r : ℝ → ℝ} {δ κ : ℝ} (K : Y.CapCollar r δ κ)
  (hr : IsLineRadius r) (hδ : δ ∈ Ioo 0 ε) {b : Bool} {w a : ℝ}

include hr hδ in
/-- The points of the lines over the half turn and a little beyond in polar coordinates. -/
theorem exists_point_polar (b : Bool) {t φ : ℝ} (ht : t ∈ Icc (0 : ℝ) 5)
    (hφ : φ ∈ Icc (-δ / 4) (π + δ / 4)) :
    ∃ ρ χ : ℝ, capPolar b ρ χ ∈ discCap ε b ∧
      K.collar.point t (K.bottom b φ) = Y.cap b (capPolar b ρ χ) := by
  have hmem : ∀ ρ χ : ℝ, ρ ∈ Icc (0 : ℝ) 1 → -(δ / 4) ≤ Real.sin χ →
      capPolar b ρ χ ∈ discCap ε b := fun ρ χ hρ hχ => by
    refine ⟨capPolar_mem_disc b _ hρ, ?_⟩
    show -ε < side b * (capPolar b ρ χ).2
    rw [side_mul_capPolar_snd]
    rcases le_or_gt 0 (Real.sin χ) with h | h
    · exact lt_of_lt_of_le (by linarith [hδ.1, hδ.2]) (mul_nonneg hρ.1 h)
    · nlinarith [hρ.2, hδ.1, hδ.2]
  have hR := (K.band b).radius_mem hr ht
  by_cases h : 1 / 10 ≤ t ∨ φ ∉ Ioo (π / 2 - 1 / 10) (π / 2 + 1 / 10) ∨ φ = π / 2
  · refine ⟨_, _, hmem _ _ ⟨by linarith [(hR ((K.band b).angle t φ)).1],
      (hR ((K.band b).angle t φ)).2⟩ ?_, K.point_eq b t ht φ hφ h⟩
    rcases le_or_gt φ 0 with h0 | h0
    · rw [(K.band b).angle_of_le_zero h0]
      linarith [abs_le.1 (Real.abs_sin_le_abs (x := φ)) |>.1, abs_of_nonpos h0, hφ.1,
        neg_abs_le (Real.sin φ), Real.abs_sin_le_abs (x := φ)]
    rcases le_or_gt π φ with h1 | h1
    · rw [(K.band b).angle_of_pi_le h1,
        show Real.sin φ = -Real.sin (φ - π) by rw [Real.sin_sub_pi, neg_neg]]
      linarith [le_abs_self (Real.sin (φ - π)), Real.abs_sin_le_abs (x := φ - π),
        abs_of_nonneg (sub_nonneg.2 h1), hφ.2]
    · have ha := (K.band b).angle_mem (t := t) ⟨h0.le, h1.le⟩
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2, hδ.1]
  · simp only [not_or, not_le, not_not] at h
    obtain ⟨ρ, hρ, χ, hχ, he⟩ := K.point_pole b t ⟨ht.1, h.1.le⟩ φ (Ioo_subset_Icc_self h.2.1)
    refine ⟨ρ, χ, hmem ρ χ ⟨by linarith [hρ.1], hρ.2⟩ ?_, he⟩
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := χ) (by linarith [hχ.1, Real.two_le_pi])
      (by linarith [hχ.2, Real.two_le_pi]), hδ.1]

include hr hδ in
/-- A line through the window is over the half turn or a little beyond. -/
theorem exists_bottom_of_point_mem (hwδ : 100 * w ≤ δ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 5) {n : K.collar.base.carrier}
    (h : K.collar.point t n ∈ Y.capRegion w b) :
    ∃ φ ∈ Icc (-δ / 4) (π + δ / 4), n = K.bottom b φ := by
  obtain ⟨p, ⟨hp, hp2⟩, he⟩ := h
  have hpc : p ∈ discCap ε b := ⟨hp, by linarith [hδ.1, hδ.2]⟩
  by_cases hn : ∃ b', ∃ φ ∈ Icc (-δ / 4) (π + δ / 4), K.bottom b' φ = n
  · obtain ⟨b', φ, hφ, rfl⟩ := hn
    obtain ⟨ρ, χ, hmem, he'⟩ := K.exists_point_polar hr hδ b' ht hφ
    obtain rfl := (Y.cap_injective b b' _ _ hpc hmem (he.trans he')).1
    exact ⟨φ, hφ, rfl⟩
  · push Not at hn
    linarith [K.outside t ht n hn b p hpc he.symm, hδ.1]

include hr hδ in
/-- **A line through the window stays near it.** -/
theorem point_mem_capRegion_of_point_mem (hw : 0 ≤ w) (hwδ : 100 * w ≤ δ) (hwa : 25 / 4 * w ≤ a)
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 5) (ht' : t' ∈ Icc (0 : ℝ) 5)
    {n : K.collar.base.carrier} (h : K.collar.point t n ∈ Y.capRegion w b) :
    K.collar.point t' n ∈ Y.capRegion a b := by
  obtain ⟨φ, hφ, rfl⟩ := K.exists_bottom_of_point_mem hr hδ hwδ ht h
  have hπ := Real.two_le_pi
  by_cases hin : φ ∈ Icc 0 π
  · obtain ⟨p, hp, he⟩ := K.point_mem_capRegion hδ.1 b ht' hin
    exact ⟨p, ⟨hp.1, by linarith [hp.2]⟩, he⟩
  have hang : ∀ s, (K.band b).angle s φ = φ := fun s => by
    rcases not_and_or.1 hin with h' | h'
    · exact (K.band b).angle_of_le_zero (le_of_not_ge h')
    · exact (K.band b).angle_of_pi_le (le_of_not_ge h')
  have hout : φ ∉ Ioo (π / 2 - 1 / 10) (π / 2 + 1 / 10) := fun h' =>
    hin ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hpt : ∀ s ∈ Icc (0 : ℝ) 5, K.collar.point s (K.bottom b φ) =
      Y.cap b (capPolar b ((K.band b).radius s φ) φ) := fun s hs => by
    have e := K.point_eq b s hs φ hφ (Or.inr (Or.inl hout))
    rwa [hang s] at e
  obtain ⟨p, ⟨hp, hp2⟩, he⟩ := h
  obtain ⟨ρ, χ, hmem, he'⟩ := K.exists_point_polar hr hδ b ht hφ
  have hR := (K.band b).radius_mem hr ht φ
  have hR' := (K.band b).radius_mem hr ht' φ
  have hmem' : capPolar b ((K.band b).radius t φ) φ ∈ discCap ε b := by
    refine ⟨capPolar_mem_disc b _ ⟨by linarith [hR.1], hR.2⟩, ?_⟩
    show -ε < side b * (capPolar b ((K.band b).radius t φ) φ).2
    rw [side_mul_capPolar_snd]
    have hs : |Real.sin φ| ≤ δ / 4 := by
      rcases not_and_or.1 hin with h' | h'
      · refine Real.abs_sin_le_abs.trans ?_
        rw [abs_of_nonpos (le_of_not_ge h')]
        linarith [hφ.1]
      · rw [show Real.sin φ = -Real.sin (φ - π) by rw [Real.sin_sub_pi, neg_neg], abs_neg]
        refine Real.abs_sin_le_abs.trans ?_
        rw [abs_of_nonneg (sub_nonneg.2 (le_of_not_ge h'))]
        linarith [hφ.2]
    nlinarith [(abs_le.1 hs).1, hR.1, hR.2, hδ.1, hδ.2]
  have hsin : -w ≤ (K.band b).radius t φ * Real.sin φ := by
    have e := (Y.cap_injective b b p _ ⟨hp, by linarith [hδ.1, hδ.2]⟩ hmem'
      (he.trans (hpt t ht))).2
    rw [← side_mul_capPolar_snd b, ← e]
    exact hp2
  refine ⟨_, ⟨capPolar_mem_disc b _ ⟨by linarith [hR'.1], hR'.2⟩, ?_⟩, (hpt t' ht').symm⟩
  rw [side_mul_capPolar_snd]
  rcases le_or_gt 0 (Real.sin φ) with h0 | h0
  · nlinarith [mul_nonneg (show 0 ≤ (K.band b).radius t' φ by linarith [hR'.1]) h0]
  · nlinarith [mul_le_mul_of_nonpos_right hR.1 h0.le, mul_le_mul_of_nonpos_right hR'.2 h0.le]

include hr hδ in
/-- **What is moved into the window is near it.** -/
theorem mem_capRegion_of_push_mem (hw : 0 ≤ w) (hwδ : 100 * w ≤ δ) (hwa : 25 / 4 * w ≤ a)
    {y : Y.sheet.carrier} (h : K.collar.push y ∈ Y.capRegion w b) : y ∈ Y.capRegion a b := by
  by_cases hy : ∃ t ∈ Icc (0 : ℝ) 4, ∃ n, K.collar.point t n = y
  · obtain ⟨t, ht, n, rfl⟩ := hy
    rw [K.collar.push_point ht.1] at h
    exact K.point_mem_capRegion_of_point_mem hr hδ hw hwδ hwa
      ⟨zero_le_one.trans (BoundaryCollar.one_le_shift ht.1),
        ((BoundaryCollar.strictMono_shift.monotone ht.2).trans_eq
          (BoundaryCollar.shift_of_ge (by norm_num))).trans (by norm_num)⟩
      ⟨ht.1, ht.2.trans (by norm_num)⟩ h
  · push Not at hy
    rw [K.collar.push_eq_self fun p hp he => hy _ ⟨Manifold.halfLineCoord_nonneg _, hp⟩ p.2
      ((congrArg K.collar.map (show (Manifold.halfLineMk (Manifold.halfLineCoord p.1), p.2) = p
        from Prod.ext (Manifold.halfLineMk_coord _) rfl)).trans he)] at h
    obtain ⟨p, hp, he⟩ := h
    exact ⟨p, ⟨hp.1, by linarith [hp.2]⟩, he⟩

include hr hδ in
/-- **A shallow point of the window lies over a boundary point near it.** -/
theorem proj_mem_capRegion (hw : 0 ≤ w) (hwδ : 100 * w ≤ δ) (hwa : 25 / 4 * w ≤ a)
    {x : Y.sheet.carrier} (h : x ∈ Y.capRegion w b) (hx : K.collar.depth x ≤ 1) :
    K.collar.proj x ∈ Y.capRegion a b := by
  obtain ⟨t, ht, n, rfl⟩ := K.collar.exists_point_eq one_lt_two hx
  have e : K.collar.proj (K.collar.point t n) = K.collar.point 0 n := K.collar.proj_point _ _
  rw [e]
  exact K.point_mem_capRegion_of_point_mem hr hδ hw hwδ hwa ⟨ht.1, ht.2.trans (by norm_num)⟩
    (left_mem_Icc.2 (by norm_num)) h

include hr hδ in
/-- **The depth `1` in the window** is on the curve `ρ = r φ`. -/
theorem exists_arch_of_depth_eq_one (hw : 0 ≤ w) (hwδ : 100 * w ≤ δ) {p : ℝ × ℝ}
    (hp : p ∈ unitDisc) (hp2 : -w ≤ side b * p.2) (hd : K.collar.depth (Y.cap b p) = 1) :
    ∃ χ ∈ Icc (-δ / 4) (π + δ / 4), p = capPolar b (r χ) χ := by
  obtain ⟨t, ht, n, he⟩ := K.collar.exists_point_eq one_lt_two hd.le
  have ht1 : t = 1 := by
    rw [← hd, ← he, K.collar.depth_point ht.1 (ht.2.trans one_le_two)]
  subst ht1
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 5 := ⟨zero_le_one, by norm_num⟩
  obtain ⟨φ, hφ, rfl⟩ := K.exists_bottom_of_point_mem hr hδ hwδ h1
    (show K.collar.point 1 n ∈ Y.capRegion w b from ⟨p, ⟨hp, hp2⟩, he.symm⟩)
  obtain ⟨ρ, χ, hmem, he'⟩ := K.exists_point_polar hr hδ b h1 hφ
  have e₁ := K.point_eq b 1 h1 φ hφ (Or.inl (by norm_num))
  rw [(K.band b).radius_band 1 (right_mem_Icc.2 zero_le_one), one_mul, sub_sub_cancel] at e₁
  refine ⟨(K.band b).angle 1 φ, ?_, ?_⟩
  · rcases le_or_gt φ 0 with h0 | h0
    · rwa [(K.band b).angle_of_le_zero h0]
    rcases le_or_gt π φ with h2 | h2
    · rwa [(K.band b).angle_of_pi_le h2]
    · have ha := (K.band b).angle_mem (t := 1) ⟨h0.le, h2.le⟩
      exact ⟨by linarith [ha.1, hδ.1], by linarith [ha.2, hδ.1]⟩
  · have hpc : p ∈ discCap ε b := ⟨hp, by linarith [hδ.1, hδ.2]⟩
    rw [(Y.cap_injective b b p _ hpc hmem (he.symm.trans he')).2]
    refine (Y.cap_injective b b _ _ hmem ?_ (he'.symm.trans e₁)).2
    refine ⟨capPolar_mem_disc b _ ⟨?_, (hr.mem _).2.le⟩, ?_⟩
    · linarith [(hr.mem ((K.band b).angle 1 φ)).1]
    · show -ε < side b * _
      rw [side_mul_capPolar_snd]
      have hs : -(δ / 4) ≤ Real.sin ((K.band b).angle 1 φ) := by
        rcases le_or_gt φ 0 with h0 | h0
        · rw [(K.band b).angle_of_le_zero h0]
          linarith [neg_abs_le (Real.sin φ), Real.abs_sin_le_abs (x := φ), abs_of_nonpos h0, hφ.1]
        rcases le_or_gt π φ with h2 | h2
        · rw [(K.band b).angle_of_pi_le h2,
            show Real.sin φ = -Real.sin (φ - π) by rw [Real.sin_sub_pi, neg_neg]]
          linarith [le_abs_self (Real.sin (φ - π)), Real.abs_sin_le_abs (x := φ - π),
            abs_of_nonneg (sub_nonneg.2 h2), hφ.2]
        · have ha := (K.band b).angle_mem (t := 1) ⟨h0.le, h2.le⟩
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2, hδ.1]
      nlinarith [(hr.mem ((K.band b).angle 1 φ)).1, (hr.mem ((K.band b).angle 1 φ)).2, hδ.1, hδ.2]

include hδ in
/-- The curve `ρ = r φ` has depth `1`. -/
theorem depth_arch {χ : ℝ} (hχ : χ ∈ Icc (-δ / 4) (π + δ / 4)) :
    K.collar.depth (Y.cap b (capPolar b (r χ) χ)) = 1 := by
  obtain ⟨φ, hφ, hang⟩ : ∃ φ ∈ Icc (-δ / 4) (π + δ / 4), (K.band b).angle 1 φ = χ := by
    rcases le_or_gt χ 0 with h0 | h0
    · exact ⟨χ, hχ, (K.band b).angle_of_le_zero h0⟩
    rcases le_or_gt π χ with h1 | h1
    · exact ⟨χ, hχ, (K.band b).angle_of_pi_le h1⟩
    obtain ⟨φ, hφ, e⟩ := intermediate_value_Icc (f := (K.band b).angle 1) Real.pi_pos.le
      ((K.band b).continuous_angle 1).continuousOn (show χ ∈ Icc _ _ by
        rw [(K.band b).angle_of_le_zero le_rfl, (K.band b).angle_of_pi_le le_rfl]
        exact ⟨h0.le, h1.le⟩)
    exact ⟨φ, half_turn_subset hδ.1 hφ, e⟩
  have e := K.point_eq b 1 ⟨zero_le_one, by norm_num⟩ φ hφ (Or.inl (by norm_num))
  rw [(K.band b).radius_band 1 (right_mem_Icc.2 zero_le_one), one_mul, sub_sub_cancel, hang] at e
  rw [← e, K.collar.depth_point zero_le_one one_le_two]

end IntervalCut.CapCollar

end DefectTQFT.FRS

end
