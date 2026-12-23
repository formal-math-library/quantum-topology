/-
The squares across the glued discs are stretched to standard size.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.BentArc
import Canon.DefectTQFT.Proofs.RT.Surgery.CoreGraph
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleTube.VerticalShear

/-!
# The squares across the glued discs at standard size

Near each of the angles `π / 2` and `3 π / 2` of the new core the tube is squeezed along the core
and across it by shears which are the identity one unit of angle or `1 / 12` of radius away.  One
squeeze undone followed by another takes squares of one size to squares of any other, and near the
core it is an increasing change of the angle with a positive scale of the disc at each angle.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.exists_handleStretch`: the equivalence of the new bordism.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Function Real Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

namespace HandleStretch

/-- The fade about a place: one up to `1 / 2`, none from `1` on. -/
def fade (t : ℝ) : ℝ :=
  smoothTransition ((1 - t ^ 2) * (4 / 3))

/-- A place weighted by the fade. -/
def squeeze (t : ℝ) : ℝ :=
  t * fade t

/-- The fade about the angles of the glued discs. -/
def discsFade (u : ℝ) : ℝ :=
  fade (u - π / 2) + fade (u - 3 * π / 2)

/-- The displacement from the angles of the glued discs, faded. -/
def discsSqueeze (u : ℝ) : ℝ :=
  squeeze (u - π / 2) + squeeze (u - 3 * π / 2)

/-- The angle after the squeeze by `4 s`. -/
def shrinkAngle (s u : ℝ) : ℝ :=
  u - (1 - 4 * s) * discsSqueeze u

/-- The scale of the disc at an angle in the squeeze by `δ`. -/
def shrinkFactor (δ u : ℝ) : ℝ :=
  1 - (1 - δ) * discsFade u

/-- The angles which the squeezes move. -/
def angles : Set ℝ :=
  Icc (π / 2 - 1) (π / 2 + 1) ∪ Icc (3 * π / 2 - 1) (3 * π / 2 + 1)

/-- Where the squeezes act. -/
def region : Set (ℝ × ℝ × ℝ) :=
  angles ×ˢ Icc (-(1 / 12) : ℝ) (1 / 12) ×ˢ Icc (-(1 / 12) : ℝ) (1 / 12)

theorem fade_eq_zero {t : ℝ} (h : 1 ≤ |t|) : fade t = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t])

theorem fade_eq_one {t : ℝ} (h : |t| ≤ 1 / 2) : fade t = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs t, abs_nonneg t])

theorem fade_mem (t : ℝ) : fade t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem contDiff_fade : ContDiff ℝ ∞ fade :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  contDiff_id.mul contDiff_fade

theorem deriv_squeeze_le (t : ℝ) : deriv squeeze t ≤ fade t := by
  have h : HasDerivAt (fun x : ℝ => (1 - x ^ 2) * (4 / 3)) (-(8 / 3) * t) t :=
    (((hasDerivAt_pow 2 t).const_sub 1).mul_const _).congr_deriv (by simp; ring)
  have hd := (hasDerivAt_id t).mul (((smoothTransition.contDiff (n := ⊤)).differentiable
    (by simp) _).hasDerivAt.comp t h)
  refine (hd.deriv.trans (show _ = fade t + t * (deriv smoothTransition ((1 - t ^ 2) * (4 / 3)) *
    (-(8 / 3) * t)) by simp [fade])).le.trans ?_
  nlinarith [smoothTransition.monotone.deriv_nonneg (x := (1 - t ^ 2) * (4 / 3)), sq_nonneg t]

theorem contDiff_discsFade : ContDiff ℝ ∞ discsFade :=
  (contDiff_fade.comp (by fun_prop)).add (contDiff_fade.comp (by fun_prop))

theorem contDiff_discsSqueeze : ContDiff ℝ ∞ discsSqueeze :=
  (contDiff_squeeze.comp (by fun_prop)).add (contDiff_squeeze.comp (by fun_prop))

theorem discsFade_mem (u : ℝ) : discsFade u ∈ Icc (0 : ℝ) 1 := by
  have hπ := pi_gt_three
  obtain ⟨h1, h2⟩ := fade_mem (u - π / 2)
  obtain ⟨h3, h4⟩ := fade_mem (u - 3 * π / 2)
  refine ⟨add_nonneg h1 h3, ?_⟩
  rcases le_total u π with h | h
  · rw [discsFade, fade_eq_zero (t := u - 3 * π / 2) (le_trans (by linarith) (neg_le_abs _))]
    linarith
  · rw [discsFade, fade_eq_zero (t := u - π / 2) (le_trans (by linarith) (le_abs_self _))]
    linarith

theorem deriv_discsSqueeze_le (u : ℝ) : deriv discsSqueeze u ≤ discsFade u := by
  have hd : ∀ c : ℝ, HasDerivAt (fun u => squeeze (u - c)) (deriv squeeze (u - c)) u := fun c =>
    ((contDiff_squeeze.differentiable (by simp) _).hasDerivAt.comp u
      ((hasDerivAt_id u).sub_const c)).congr_deriv (by simp)
  rw [show discsSqueeze = fun u => squeeze (u - π / 2) + squeeze (u - 3 * π / 2) from rfl,
    ((hd _).fun_add (hd _)).deriv]
  exact add_le_add (deriv_squeeze_le _) (deriv_squeeze_le _)

theorem discs_of_notMem {u : ℝ} (h : u ∉ angles) : discsFade u = 0 ∧ discsSqueeze u = 0 := by
  simp only [angles, mem_union, mem_Icc, not_or, not_and_or, not_le] at h
  have h1 : 1 ≤ |u - π / 2| := by
    rcases h.1 with h | h
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  have h2 : 1 ≤ |u - 3 * π / 2| := by
    rcases h.2 with h | h
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  simp [discsFade, discsSqueeze, squeeze, fade_eq_zero h1, fade_eq_zero h2]

theorem discs_of_near {u c : ℝ} (hc : c ∈ ({π / 2, 3 * π / 2} : Set ℝ))
    (h : |u - c| ≤ 1 / 2) : discsFade u = 1 ∧ discsSqueeze u = u - c := by
  have hπ := pi_gt_three
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases hc with rfl | rfl
  · simp [discsFade, discsSqueeze, squeeze, fade_eq_one h,
      fade_eq_zero (t := u - 3 * π / 2) (le_trans (by linarith) (neg_le_abs _))]
  · simp [discsFade, discsSqueeze, squeeze, fade_eq_one h,
      fade_eq_zero (t := u - π / 2) (le_trans (by linarith) (le_abs_self _))]

theorem angles_subset {u : ℝ} (h : u ∈ angles) : u ∈ Ioo 0 (2 * π) := by
  have hπ := pi_gt_three
  rcases h with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem isCompact_region : IsCompact region :=
  (isCompact_Icc.union isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)

/-- A shear along the vertical by a weight `r c (h, x) β (z)`. -/
theorem exists_shear {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {c : ℝ × ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc01 : ∀ p, c p ∈ Icc (0 : ℝ) 1) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβ1 : ∀ z, deriv β z ≤ 1) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hfix : ∀ p ∉ K, c (p.1, p.2.1) * β p.2.2 = 0) :
    ∃ S : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      ∀ p, S p = (p.1, p.2.1, p.2.2 - r * (c (p.1, p.2.1) * β p.2.2)) := by
  have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => -(r * (c (q.1, q.2.1) * β q.2.2)) :=
    (contDiff_const.mul ((hc.comp (by fun_prop)).mul (hβ.comp (by fun_prop)))).neg
  have hd : ∀ p : ℝ × ℝ × ℝ,
      -1 < fderiv ℝ (fun q => -(r * (c (q.1, q.2.1) * β q.2.2))) p (0, 0, 1) := fun p => by
    have h1 := ((hw.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq p.2.2
      ((hasDerivAt_const p.2.2 p.1).prodMk ((hasDerivAt_const p.2.2 p.2.1).prodMk
        (hasDerivAt_id p.2.2))) (by simp)).deriv
    have h2 := ((((hβ.differentiable (by simp) p.2.2).hasDerivAt.const_mul
      (c (p.1, p.2.1))).const_mul r).fun_neg).deriv
    simp only [Function.comp_def, id] at h1
    rw [← h1, h2]
    have hrc : r * c (p.1, p.2.1) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right hr.1 (hc01 _).2) hr.2
    nlinarith [mul_nonneg hr.1 (hc01 (p.1, p.2.1)).1, hβ1 p.2.2]
  obtain ⟨S, hS, -, -⟩ := exists_verticalShear hw hd
    (HasCompactSupport.intro hK fun p hp => by simp [hfix p hp])
  exact ⟨S, fun p => by rw [hS, sub_eq_add_neg]⟩

/-- The squeeze by `4 s` along the core and by `δ` across it. -/
theorem exists_squeeze {s δ : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ K : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ p ∉ region, K p = p) ∧ ∀ u a b : ℝ, |a| ≤ 1 / 24 → |b| ≤ 1 / 24 →
        K (u, a, b) = (shrinkAngle s u, shrinkFactor δ u * a, shrinkFactor δ u * b) := by
  let F : ℝ → ℝ := fun t => fade (12 * t)
  let B : ℝ → ℝ := fun t => squeeze (12 * t) / 12
  have hF : ContDiff ℝ ∞ F := contDiff_fade.comp (by fun_prop)
  have hB : ContDiff ℝ ∞ B := (contDiff_squeeze.comp (by fun_prop)).div_const _
  have hF0 : ∀ t, t ∉ Icc (-(1 / 12) : ℝ) (1 / 12) → F t = 0 ∧ B t = 0 := fun t ht => by
    have h : 1 ≤ |12 * t| := by
      by_contra h
      obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 h)
      exact ht ⟨by linarith, by linarith⟩
    simp [F, B, squeeze, fade_eq_zero h]
  have hB' : ∀ t, deriv B t ≤ 1 := fun t => by
    have h : HasDerivAt B (deriv squeeze (12 * t)) t :=
      (((contDiff_squeeze.differentiable (by simp) _).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul 12)).div_const 12).congr_deriv (by simp)
    rw [h.deriv]
    exact (deriv_squeeze_le _).trans (fade_mem _).2
  have hF01 : ∀ t, F t ∈ Icc (0 : ℝ) 1 := fun t => fade_mem _
  have hI : IsCompact (Icc (-(1 / 12) : ℝ) (1 / 12)) := isCompact_Icc
  have hA : IsCompact angles := isCompact_Icc.union isCompact_Icc
  have hrδ : 1 - δ ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hrs : 1 - 4 * s ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  -- across the core along `b`
  obtain ⟨Sb, hSb⟩ := exists_shear hrδ (c := fun p => discsFade p.1 * F p.2)
    ((contDiff_discsFade.comp contDiff_fst).mul (hF.comp contDiff_snd))
    (fun p => ⟨mul_nonneg (discsFade_mem _).1 (hF01 _).1,
      mul_le_one₀ (discsFade_mem _).2 (hF01 _).1 (hF01 _).2⟩) hB hB'
    (hA.prod (hI.prod hI)) (fun p hp => by
      simp only [mem_prod, not_and_or] at hp
      rcases hp with h | h | h
      exacts [by simp [(discs_of_notMem h).1], by simp [(hF0 _ h).1], by simp [(hF0 _ h).2]])
  -- along `a`, in the coordinates `(b, u, a)`
  obtain ⟨Sa, hSa⟩ := exists_shear hrδ (c := fun p => discsFade p.2 * F p.1)
    ((contDiff_discsFade.comp contDiff_snd).mul (hF.comp contDiff_fst))
    (fun p => ⟨mul_nonneg (discsFade_mem _).1 (hF01 _).1,
      mul_le_one₀ (discsFade_mem _).2 (hF01 _).1 (hF01 _).2⟩) hB hB'
    (hI.prod (hA.prod hI)) (fun p hp => by
      simp only [mem_prod, not_and_or] at hp
      rcases hp with h | h | h
      exacts [by simp [(hF0 _ h).1], by simp [(discs_of_notMem h).1], by simp [(hF0 _ h).2]])
  -- along the core, in the coordinates `(a, b, u)`
  obtain ⟨Su, hSu⟩ := exists_shear hrs (c := fun p => F p.1 * F p.2)
    ((hF.comp contDiff_fst).mul (hF.comp contDiff_snd))
    (fun p => ⟨mul_nonneg (hF01 _).1 (hF01 _).1, mul_le_one₀ (hF01 _).2 (hF01 _).1 (hF01 _).2⟩)
    contDiff_discsSqueeze (fun u => (deriv_discsSqueeze_le u).trans (discsFade_mem u).2)
    (hI.prod (hI.prod hA)) (fun p hp => by
      simp only [mem_prod, not_and_or] at hp
      rcases hp with h | h | h
      exacts [by simp [(hF0 _ h).1], by simp [(hF0 _ h).1], by simp [(discs_of_notMem h).2]])
  let P : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := fun p => (p.2.2, p.1, p.2.1)
      invFun := fun p => (p.2.1, p.2.2, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := (show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.2, p.1, p.2.1) by
        fun_prop).contMDiff
      contMDiff_invFun := (show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, p.2.2, p.1) by
        fun_prop).contMDiff }
  have hP : ∀ p, P p = (p.2.2, p.1, p.2.1) := fun _ => rfl
  refine ⟨(((Sb.trans P).trans Sa).trans P).trans (Su.trans P), ?_, ?_⟩
  · rintro ⟨u, a, b⟩ hp
    simp only [region, mem_prod, not_and_or] at hp
    change P (Su (P (Sa (P (Sb (u, a, b)))))) = _
    rcases hp with h | h | h
    · simp [hP, hSb, hSa, hSu, discs_of_notMem h]
    · simp [hP, hSb, hSa, hSu, hF0 a h]
    · simp [hP, hSb, hSa, hSu, hF0 b h]
  · intro u a b ha hb
    have hFB : ∀ t : ℝ, |t| ≤ 1 / 24 → F t = 1 ∧ B t = t := fun t ht => by
      have h : fade (12 * t) = 1 := fade_eq_one (by
        rw [abs_mul]
        norm_num
        linarith)
      simp [F, B, squeeze, h]
    have hd : |shrinkFactor δ u| ≤ 1 := by
      obtain ⟨h1, h2⟩ := discsFade_mem u
      rw [shrinkFactor, abs_le]
      constructor <;> nlinarith [hδ.1, hδ.2]
    have hmul : ∀ t : ℝ, |t| ≤ 1 / 24 → |shrinkFactor δ u * t| ≤ 1 / 24 := fun t ht => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg t) hd).trans ht
    change P (Su (P (Sa (P (Sb (u, a, b)))))) = _
    obtain ⟨ea, ea'⟩ := hFB a ha
    obtain ⟨eb, eb'⟩ := hFB b hb
    have e : ∀ t : ℝ, t - (1 - δ) * (discsFade u * t) = shrinkFactor δ u * t := fun t => by
      rw [shrinkFactor]
      ring
    simp only [hP, hSb, hSa, ea, eb', mul_one, e,
      (hFB _ (hmul b hb)).1, ea', hSu, (hFB _ (hmul a ha)).1, one_mul]
    rfl

/-- A function without effect off the angles, repeated in every period. -/
def periodic (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  f (toIcoMod two_pi_pos 0 u)

/-- Near any angle the repeated function is one translate of the function. -/
theorem periodic_eventuallyEq {f : ℝ → ℝ} (hf : ∀ u ∉ angles, f u = 0) (u : ℝ) :
    periodic f =ᶠ[𝓝 u] fun w => f (w - toIcoDiv two_pi_pos 0 u • (2 * π)) := by
  have hπ := pi_gt_three
  set c := toIcoDiv two_pi_pos 0 u • (2 * π) with hc
  obtain ⟨h0, h1⟩ := toIcoMod_mem_Ico two_pi_pos 0 u
  rw [← self_sub_toIcoDiv_zsmul, ← hc] at h0 h1
  rw [zero_add] at h1
  have hn : ∀ᶠ w in 𝓝 u, w - c ∈ Ioo (-(1 / 4) : ℝ) (2 * π + 1 / 4) :=
    (continuous_sub_right c).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hn] with w hw
  have hmod : toIcoMod two_pi_pos 0 w = toIcoMod two_pi_pos 0 (w - c) := by
    rw [hc, toIcoMod_sub_zsmul]
  have hout : ∀ z, z < 1 / 4 ∨ 2 * π - 1 / 4 < z → f z = 0 := fun z hz => hf z <| by
    rintro (h | h) <;> rcases hz with hz | hz <;> linarith [h.1, h.2]
  rw [periodic, hmod]
  rcases lt_or_ge (w - c) 0 with h | h
  · rw [hout (w - c) (Or.inl (by linarith)), hout]
    have e : toIcoMod two_pi_pos 0 (w - c) = w - c + 2 * π :=
      (toIcoMod_eq_iff _).2 ⟨⟨by linarith [hw.1], by linarith⟩, -1, by simp⟩
    exact Or.inr (by linarith [hw.1])
  rcases lt_or_ge (w - c) (2 * π) with h' | h'
  · rw [(toIcoMod_eq_self _).2 ⟨h, by linarith⟩]
  · rw [hout (w - c) (Or.inr (by linarith)), hout]
    have e : toIcoMod two_pi_pos 0 (w - c) = w - c - 2 * π :=
      (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith [hw.2]⟩, 1, by simp⟩
    exact Or.inl (by linarith [hw.2])

/-- One squeeze undone and another: the change of size in the coordinates of the tube. -/
theorem exists_resize {s δ s' δ' : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) (1 / 4)) (hδ' : δ' ∈ Ioo (0 : ℝ) 1) :
    ∃ (φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) (g m : ℝ → ℝ),
      (∀ p ∉ region, φ p = p) ∧
      (∀ x, 0 < det3 (fderiv ℝ φ x (1, 0, 0)) (fderiv ℝ φ x (0, 1, 0))
        (fderiv ℝ φ x (0, 0, 1))) ∧
      (ContDiff ℝ ∞ g ∧ ∀ u, 0 < m u ∧ 0 < deriv g u) ∧
      (∀ u ∉ angles, g u = u ∧ m u = 1) ∧
      (∀ u a b : ℝ, |a| < δ / 24 → |b| < δ / 24 → φ (u, a, b) = (g u, m u * a, m u * b)) ∧
      ∀ c ∈ ({π / 2, 3 * π / 2} : Set ℝ), ∀ t : ℝ, |t| ≤ π * s / 2 →
        g (c + t) = c + s' / s * t ∧ m (c + t) = δ' / δ := by
  obtain ⟨K, hK, hKc⟩ := exists_squeeze hs hδ
  obtain ⟨K', hK', hKc'⟩ := exists_squeeze hs' hδ'
  have hpos : ∀ {e : ℝ}, e ∈ Ioo (0 : ℝ) 1 → ∀ u, e ≤ shrinkFactor e u := fun {e} he u => by
    obtain ⟨h1, h2⟩ := discsFade_mem u
    rw [shrinkFactor]
    nlinarith [he.2]
  have hG : ∀ {e : ℝ}, e ∈ Ioo (0 : ℝ) (1 / 4) → ∀ u,
      ∃ d > 0, HasDerivAt (shrinkAngle e) d u := fun {e} he u => by
    refine ⟨1 - (1 - 4 * e) * deriv discsSqueeze u, ?_, (hasDerivAt_id u).sub
      ((contDiff_discsSqueeze.differentiable (by simp) u).hasDerivAt.const_mul _)⟩
    nlinarith [(deriv_discsSqueeze_le u).trans (discsFade_mem u).2, he.1, he.2]
  let back : ℝ → ℝ := fun u => (K.symm (u, 0, 0)).1
  have hback : ∀ v, back (shrinkAngle s v) = v := fun v => by
    have h := hKc v 0 0 (by norm_num) (by norm_num)
    rw [mul_zero] at h
    simp only [back, ← h, K.symm_apply_apply]
  have hsurj : ∀ u, ∃ v, shrinkAngle s v = u := fun u => by
    have hc : Continuous (shrinkAngle s) :=
      continuous_id.sub (continuous_const.mul contDiff_discsSqueeze.continuous)
    have hb : ∀ v, |(1 - 4 * s) * discsSqueeze v| ≤ 2 := fun v => by
      have hq : ∀ t, |squeeze t| ≤ 1 := fun t => by
        rcases le_or_gt 1 |t| with h | h
        · simp [squeeze, fade_eq_zero h]
        · rw [squeeze, abs_mul, abs_of_nonneg (fade_mem t).1]
          exact mul_le_one₀ h.le (fade_mem t).1 (fade_mem t).2
      rw [abs_mul, abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - 4 * s)]
      calc (1 - 4 * s) * |discsSqueeze v| ≤ 1 * |discsSqueeze v| :=
            mul_le_mul_of_nonneg_right (by linarith [hs.1]) (abs_nonneg _)
        _ ≤ 2 := by
          rw [one_mul]
          exact (abs_add_le _ _).trans (by linarith [hq (v - π / 2), hq (v - 3 * π / 2)])
    obtain ⟨v, -, hv⟩ := intermediate_value_Icc (show u - 2 ≤ u + 2 by linarith) hc.continuousOn
      (show u ∈ Icc (shrinkAngle s (u - 2)) (shrinkAngle s (u + 2)) from
        ⟨by simp only [shrinkAngle]; linarith [(abs_le.1 (hb (u - 2))).1],
          by simp only [shrinkAngle]; linarith [(abs_le.1 (hb (u + 2))).2]⟩)
    exact ⟨v, hv⟩
  have hbacks : ContDiff ℝ ∞ back := contDiff_fst.comp (K.symm.contDiff.comp (by fun_prop))
  let g : ℝ → ℝ := fun u => shrinkAngle s' (back u)
  let m : ℝ → ℝ := fun u => shrinkFactor δ' (back u) / shrinkFactor δ (back u)
  refine ⟨K.symm.trans K', g, m, fun p hp => ?_, fun x => ?_, ⟨?_, fun u => ⟨?_, ?_⟩⟩,
    fun u hu => ?_, fun u a b ha hb => ?_, fun c hc t ht => ?_⟩
  · change K' (K.symm p) = p
    rw [show K.symm p = p by conv_lhs => rw [← hK p hp, K.symm_apply_apply]]
    exact hK' p hp
  · refine Skein.det3_fderiv_pos_of_leftInverse (G := (K.symm.trans K').symm)
      ((K.symm.trans K').contDiff.of_le (by simp))
      ((K.symm.trans K').symm.contDiff.differentiable (by simp))
      (K.symm.trans K').symm_apply_apply (p₀ := ((0 : ℝ), (3 : ℝ), (0 : ℝ))) ?_ x
    have hev : (K.symm.trans K' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =ᶠ[𝓝 ((0 : ℝ), (3 : ℝ), (0 : ℝ))] id := by
      filter_upwards [isCompact_region.isClosed.isOpen_compl.mem_nhds fun h =>
        absurd h.2.1.2 (by norm_num)] with p hp
      change K' (K.symm p) = p
      rw [show K.symm p = p by conv_lhs => rw [← hK p hp, K.symm_apply_apply]]
      exact hK' p hp
    rw [hev.fderiv_eq, fderiv_id]
    simp [GaussLinking.det3]
  · exact (contDiff_id.sub (contDiff_const.mul contDiff_discsSqueeze)).comp hbacks
  · exact div_pos (hδ'.1.trans_le (hpos hδ' _)) (hδ.1.trans_le (hpos hδ _))
  · obtain ⟨v, rfl⟩ := hsurj u
    obtain ⟨d, hd, hdv⟩ := hG hs v
    obtain ⟨d', hd', hdv'⟩ := hG hs' v
    have hb := (hbacks.differentiable (by simp) (shrinkAngle s v)).hasDerivAt
    have h1 : deriv back (shrinkAngle s v) * d = 1 :=
      (hb.comp v hdv).unique ((hasDerivAt_id v).congr_of_eventuallyEq
        (Eventually.of_forall hback))
    have hv' : HasDerivAt (shrinkAngle s') d' (back (shrinkAngle s v)) := by rwa [hback]
    rw [show g = shrinkAngle s' ∘ back from rfl, (hv'.comp _ hb).deriv]
    nlinarith
  · have h := discs_of_notMem hu
    have hv : back u = u := by
      conv_lhs => rw [show u = shrinkAngle s u by simp [shrinkAngle, h.2]]
      exact hback u
    simp [g, m, hv, shrinkAngle, shrinkFactor, h]
  · obtain ⟨v, rfl⟩ := hsurj u
    simp only [g, m, hback]
    have hd := hpos hδ v
    have hsmall : ∀ t : ℝ, |t| < δ / 24 → |t / shrinkFactor δ v| ≤ 1 / 24 := fun t ht => by
      rw [abs_div, abs_of_pos (hδ.1.trans_le hd), div_le_iff₀ (hδ.1.trans_le hd)]
      linarith
    have hne : shrinkFactor δ v ≠ 0 := (hδ.1.trans_le hd).ne'
    have h := hKc v _ _ (hsmall a ha) (hsmall b hb)
    rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne] at h
    change K' (K.symm (shrinkAngle s v, a, b)) = _
    rw [← h, K.symm_apply_apply, hKc' v _ _ (hsmall a ha) (hsmall b hb)]
    simp only [Prod.mk.injEq, true_and]
    constructor <;> ring
  · have hπ := pi_lt_four
    have hs0 := hs.1
    set w := t / (4 * s) with hw
    have hw2 : |w| ≤ 1 / 2 := by
      rw [hw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * s), div_le_iff₀ (by positivity)]
      nlinarith
    obtain ⟨hf, hq⟩ := discs_of_near (u := c + w) hc (by simpa using hw2)
    have hv : shrinkAngle s (c + w) = c + t := by
      rw [shrinkAngle, hq, hw]
      field_simp
      ring
    have hb : back (c + t) = c + w := hv ▸ hback _
    refine ⟨?_, ?_⟩
    · simp only [g, hb, shrinkAngle, hq]
      rw [hw]
      field_simp
      ring
    · simp [m, hb, shrinkFactor, hf]

end HandleStretch

open HandleStretch

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The squares across the glued discs at standard size.** -/
theorem exists_handleStretch {P Q : DecoratedSurface C} {W : BordismB P.surface Q.surface}
    {τ : Circle × ℂ → W.carrier} (Sg : RT.TubeSurgery W τ) {s δ s' δ' : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) (1 / 4)) (hδ' : δ' ∈ Ioo (0 : ℝ) 1) :
    ∃ (H : Sg.manifold.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Sg.manifold.carrier) (g m : ℝ → ℝ),
      CGP.IsBordismEquiv Sg.manifold Sg.manifold H ∧
      (∀ x ∉ tubePlace Sg '' {p | (|p.1 - π / 2| < π / 3 ∨ |p.1 - 3 * π / 2| < π / 3) ∧
        p.2.1 ^ 2 + p.2.2 ^ 2 < 1 / 64}, ∀ᶠ y in 𝓝 x, H y = y) ∧
      (StrictMono g ∧ ContDiff ℝ ∞ g ∧ ∀ u, 0 < m u ∧ 0 < deriv g u) ∧
      g (π / 2 - π * s / 2) = π / 2 - π * s' / 2 ∧ g (π / 2 + π * s / 2) = π / 2 + π * s' / 2 ∧
      g (3 * π / 2 - π * s / 2) = 3 * π / 2 - π * s' / 2 ∧
      g (3 * π / 2 + π * s / 2) = 3 * π / 2 + π * s' / 2 ∧
      (∀ u, g (u + 2 * π) = g u + 2 * π) ∧
      (∀ u, ∃ O ∈ nhds ((u, 0, 0) : ℝ × ℝ × ℝ), ∀ p ∈ O,
        H (tubePlace Sg p) = tubePlace Sg (g p.1, m p.1 * p.2.1, m p.1 * p.2.2)) ∧
      ∀ q : unitSquare, ∀ c ∈ ({π / 2, 3 * π / 2} : Set ℝ), ∀ σ ∈ ({1, -1} : Set ℝ),
        H (Sg.newTube (Circle.exp (c + σ * (π * (s * (2 * (q : ℝ × ℝ).2 - 1)) / 2)),
          ((δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16 : ℝ) : ℂ))) =
        Sg.newTube (Circle.exp (c + σ * (π * (s' * (2 * (q : ℝ × ℝ).2 - 1)) / 2)),
          ((δ' * ((q : ℝ × ℝ).1 - 1 / 2) / 16 : ℝ) : ℂ)) := by
  obtain ⟨φ, g, m, hfix, hdet, ⟨hg, hgm⟩, hout, hcore, hdisc⟩ := exists_resize hs hδ hs' hδ'
  have hπ := pi_gt_three
  let χ : ℝ × ℝ × ℝ → Sg.manifold.carrier := fun p =>
    Sg.newTube (Circle.exp p.1, ⟨p.2.1, -p.2.2⟩)
  have hχ : ∀ u a b : ℝ, χ (u, a, b) = tubePlace Sg (u, a, -b) := fun _ _ _ => rfl
  have htube : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (tubePlace Sg) :=
    Sg.isLocalDiffeomorph_newTube.contMDiff.comp
      ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
        ((Complex.equivRealProdCLM.symm.contDiff).comp contDiff_snd).contMDiff)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ :=
    htube.comp (show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, -p.2.2) by fun_prop).contMDiff
  let U : Set (ℝ × ℝ × ℝ) := Ioo 0 (2 * π) ×ˢ univ
  have hinj : InjOn χ U := fun p hp p' hp' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ Sg.isOpenEmbedding_newTube.injective h
    rw [Complex.ext_iff] at h2
    refine Prod.ext ?_ (Prod.ext h2.1 (neg_injective h2.2))
    obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 h1
    obtain rfl : z = 0 := by
      have h3 := hp.1
      have h4 := hp'.1
      have : (z : ℝ) < 1 := by nlinarith [h3.1, h3.2, h4.1, h4.2]
      have : (-1 : ℝ) < z := by nlinarith [h3.1, h3.2, h4.1, h4.2]
      have : z < 1 ∧ -1 < z := ⟨by exact_mod_cast ‹(z : ℝ) < 1›, by exact_mod_cast ‹(-1 : ℝ) < z›⟩
      omega
    simpa using hz
  obtain ⟨H, hH, happ, -, hHfix⟩ := exists_chartDiffeo (isOpen_Ioo.prod isOpen_univ)
    hsm.contMDiffOn hinj (fun p _ => Sg.preservesAt_newTube p) φ hdet isCompact_region
    (fun p hp => ⟨angles_subset hp.1, mem_univ _⟩) hfix
  -- the change of the angle and the scale, in every period
  have hg0 : ∀ u ∉ angles, g u - u = 0 := fun u hu => by rw [(hout u hu).1, sub_self]
  let G : ℝ → ℝ := fun u => u + periodic (fun w => g w - w) u
  let M : ℝ → ℝ := periodic m
  have hGeq : ∀ u, G =ᶠ[𝓝 u]
      fun w => g (w - toIcoDiv two_pi_pos 0 u • (2 * π)) + toIcoDiv two_pi_pos 0 u • (2 * π) :=
    fun u => (periodic_eventuallyEq hg0 u).mono fun w hw => by
      simp only [G, hw]
      ring
  have hGd : ∀ u, 0 < deriv G u := fun u => by
    rw [(hGeq u).deriv_eq, deriv_add_const, deriv_comp_sub_const]
    exact (hgm _).2
  have hGs : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun u =>
    ((hg.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt.congr_of_eventuallyEq
      (hGeq u)
  have hself : ∀ u ∈ Ico (0 : ℝ) (2 * π), G u = g u ∧ M u = m u := fun u hu => by
    have h : toIcoMod two_pi_pos 0 u = u := (toIcoMod_eq_self _).2 ⟨hu.1, by linarith [hu.2]⟩
    simp [G, M, periodic, h]
  have hnear : ∀ p : ℝ × ℝ × ℝ, |p.2.1| < δ / 24 → |p.2.2| < δ / 24 →
      H (tubePlace Sg p) = tubePlace Sg (G p.1, M p.1 * p.2.1, M p.1 * p.2.2) := by
    rintro ⟨u, a, b⟩ ha hb
    set v := toIcoMod two_pi_pos 0 u with hv
    obtain ⟨hv0, hv1⟩ := toIcoMod_mem_Ico two_pi_pos 0 u
    have hu : u = v + toIcoDiv two_pi_pos 0 u • (2 * π) :=
      (toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 u).symm
    have hexp : ∀ x, Circle.exp (x + toIcoDiv two_pi_pos 0 u • (2 * π)) = Circle.exp x := fun x =>
      Circle.exp_eq_exp.2 ⟨toIcoDiv two_pi_pos 0 u, by simp⟩
    have hplace : ∀ x y z : ℝ, tubePlace Sg (x + toIcoDiv two_pi_pos 0 u • (2 * π), y, z) =
        tubePlace Sg (x, y, z) := fun x y z => by simp only [tubePlace, hexp]
    have hl : tubePlace Sg (u, a, b) = χ (v, a, -b) := by
      rw [hχ, neg_neg]
      conv_lhs => rw [hu, hplace]
    have hr : tubePlace Sg (G u, M u * a, M u * b) = χ (g v, m v * a, m v * -b) := by
      rw [hχ, mul_neg, neg_neg, show M u = m v from rfl,
        show G u = g v + toIcoDiv two_pi_pos 0 u • (2 * π) by
          simp only [G, periodic, ← hv]
          linarith [hu], hplace]
    rw [hl, hr]
    rcases eq_or_lt_of_le hv0 with h0 | h0
    · have hv' : v ∉ angles := fun h => (angles_subset h).1.ne h0
      rw [hHfix]
      · rw [(hout v hv').1, (hout v hv').2, one_mul, one_mul]
      rintro ⟨p, hp, hpe⟩
      obtain ⟨h1, -⟩ := Prod.mk.injEq _ _ _ _ ▸ Sg.isOpenEmbedding_newTube.injective hpe
      obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 h1
      obtain ⟨hp0, hp1⟩ := angles_subset hp.1
      have hz0 : (0 : ℝ) < z := by
        by_contra h
        nlinarith [not_lt.1 h, h0]
      have hz1 : (z : ℝ) < 1 := by nlinarith [h0]
      have : 0 < z ∧ z < 1 := ⟨by exact_mod_cast hz0, by exact_mod_cast hz1⟩
      omega
    · rw [happ _ ⟨⟨h0, by linarith⟩, mem_univ _⟩, hcore v a (-b) ha (by rwa [abs_neg])]
  have hends : ∀ c ∈ ({π / 2, 3 * π / 2} : Set ℝ), ∀ t : ℝ, |t| ≤ π * s / 2 →
      c + t ∈ Ioo (0 : ℝ) (2 * π) ∧ G (c + t) = c + s' / s * t ∧ M (c + t) = δ' / δ :=
    fun c hc t ht => by
      have hb : |t| ≤ 1 := ht.trans (by nlinarith [hs.2, pi_lt_four, hs.1])
      have hmem : c + t ∈ Ioo (0 : ℝ) (2 * π) := by
        obtain ⟨h1, h2⟩ := abs_le.1 hb
        rcases hc with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      obtain ⟨e1, e2⟩ := hself (c + t) ⟨hmem.1.le, hmem.2⟩
      exact ⟨hmem, by rw [e1, (hdisc c hc t ht).1], by rw [e2, (hdisc c hc t ht).2]⟩
  have hns := hs.1.ne'
  have hhalf : |π * s / 2| = π * s / 2 := abs_of_pos (by have := hs.1; positivity)
  refine ⟨H, G, M, hH, fun x hx => Filter.mem_of_superset
      ((isCompact_region.image hsm.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨p, hp, hpx⟩ => hx ⟨(p.1, p.2.1, -p.2.2), ?_, hpx⟩) fun y hy => hHfix y hy,
    ⟨strictMono_of_deriv_pos hGd, hGs, fun u => ⟨(hgm _).1, hGd u⟩⟩, ?_, ?_, ?_, ?_,
    fun u => by simp only [G, periodic, toIcoMod_add_right]; ring,
    fun u => ?_, fun q c hc σ hσ => ?_⟩
  · obtain ⟨hu, ⟨ha, ha'⟩, hb, hb'⟩ := hp
    refine ⟨?_, by nlinarith⟩
    rcases hu with hu | hu
    · refine Or.inl (lt_of_le_of_lt (b := 1) ?_ (by linarith))
      exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · refine Or.inr (lt_of_le_of_lt (b := 1) ?_ (by linarith))
      exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [sub_eq_add_neg, (hends _ (Or.inl rfl) _ (by rw [abs_neg, hhalf])).2.1]
    field_simp
    ring
  · rw [(hends _ (Or.inl rfl) _ hhalf.le).2.1]
    field_simp
  · rw [sub_eq_add_neg, (hends _ (Or.inr rfl) _ (by rw [abs_neg, hhalf])).2.1]
    field_simp
    ring
  · rw [(hends _ (Or.inr rfl) _ hhalf.le).2.1]
    field_simp
  · refine ⟨univ ×ˢ Ioo (-(δ / 24)) (δ / 24) ×ˢ Ioo (-(δ / 24)) (δ / 24),
      (isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨mem_univ _, ?_, ?_⟩, fun p hp =>
      hnear p (abs_lt.2 hp.2.1) (abs_lt.2 hp.2.2)⟩ <;>
      exact ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
  · obtain ⟨⟨hq1, hq1'⟩, hq2, hq2'⟩ := q.2
    set t := σ * (π * (s * (2 * (q : ℝ × ℝ).2 - 1)) / 2) with ht
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have htb : |t| ≤ π * s / 2 := by
      rw [ht, abs_mul, hσ1, one_mul, abs_div, abs_mul, abs_mul, abs_of_pos pi_pos,
        abs_of_pos hs.1, abs_two]
      have : |2 * (q : ℝ × ℝ).2 - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [mul_pos pi_pos hs.1]
    have hnewl : ∀ x y : ℝ, Sg.newTube (Circle.exp x, (y : ℂ)) = tubePlace Sg (x, y, 0) :=
      fun _ _ => rfl
    rw [hnewl, hnewl, hnear _ ?_ (by simpa using hδ.1)]
    · rw [(hends c hc t htb).2.1, (hends c hc t htb).2.2, mul_zero, ht]
      have hδn := hδ.1.ne'
      congr 2
      · field_simp
      · congr 1
        field_simp
    · have : |(q : ℝ × ℝ).1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [abs_div, abs_mul, abs_of_pos hδ.1, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      nlinarith [hδ.1]

end DefectTQFT.FRS

end
