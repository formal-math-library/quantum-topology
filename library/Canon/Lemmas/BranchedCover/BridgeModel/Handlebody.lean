/-
The standard handlebody as the preimage of a ball under squaring the normal coordinate.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.RadialBend
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# A handlebody as a double cover of a region

Let `body g` be the region of `ℂ × ℝ`, with coordinates `(u + i v, x)`, bounded below by the
graphs of `4 v² - 1/16` and of the humps `1/16 - (x - k)²`, `k < g`, and above by the graph of
`(g + 1)² - x²`.  Its preimage under `(a, x) ↦ (a², x)` is, in the coordinates `z = x + i re a`,
`s = 4 im a`, the slab `|s| ≤ 1` over a disc with `g` holes whose radii grow a little with `|s|`:
a standard handlebody of genus `g`.

## Main results

* `BranchedCover.BridgeModel.body`, `isCompact_body`.
* `BranchedCover.BridgeModel.exists_homeomorph_handlebody`: a homeomorphism of space that
  carries the preimage of the body onto the standard handlebody.
-/

open Set Metric

noncomputable section

namespace BranchedCover.BridgeModel

/-- The region below the outer cap and above the strip and the humps. -/
def body (g : ℕ) : Set (ℂ × ℝ) :=
  {q | q.1.re ≤ (g + 1) ^ 2 - q.2 ^ 2 ∧ 4 * q.1.im ^ 2 - 1 / 16 ≤ q.1.re ∧
    ∀ k : ℕ, k < g → 1 / 16 - (q.2 - k) ^ 2 ≤ q.1.re}

theorem isClosed_body (g : ℕ) : IsClosed (body g) := by
  have hset : body g = {q : ℂ × ℝ | q.1.re ≤ (g + 1) ^ 2 - q.2 ^ 2} ∩
      ({q | 4 * q.1.im ^ 2 - 1 / 16 ≤ q.1.re} ∩
        ⋂ (k : ℕ) (_ : k < g), {q | 1 / 16 - (q.2 - k) ^ 2 ≤ q.1.re}) := by
    ext
    simp [body]
  exact hset ▸ (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun k =>
      isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)))

theorem isCompact_body (g : ℕ) : IsCompact (body g) := by
  set R : ℝ := g + 1
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_body g)
    (isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 2 * R ^ 2 + 2) |>.subset fun q hq => ?_)
  obtain ⟨h1, h2, -⟩ := hq
  have hR : 1 ≤ R := by simp [R]
  have hx : q.2 ^ 2 ≤ R ^ 2 + 1 := by nlinarith [sq_nonneg q.1.im]
  have hv : q.1.im ^ 2 ≤ R ^ 2 + 1 := by nlinarith [sq_nonneg q.2]
  have hu : |q.1.re| ≤ R ^ 2 + 1 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg q.1.im], by nlinarith [sq_nonneg q.2]⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, ?_⟩
  · have : |q.1.im| ≤ R ^ 2 + 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    linarith
  · rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- The coordinates `z = x + i re a`, `s = 4 im a`. -/
def coords : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) where
  toFun q := (⟨q.2, q.1.re⟩, 4 * q.1.im)
  invFun q := (⟨q.1.im, q.2 / 4⟩, q.1.re)
  left_inv q := Prod.ext (Complex.ext rfl (by simp)) rfl
  right_inv q := Prod.ext (Complex.ext rfl rfl) (by simp; ring)
  continuous_toFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_snd.prodMk (Complex.continuous_re.comp continuous_fst)) :)
  continuous_invFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_im.comp continuous_fst).prodMk (continuous_snd.div_const 4)) :)

/-- The radius of the holes at the height `s`. -/
def holeRadius (s : ℝ) : ℝ := √(1 + min (s ^ 2) 1) / 4

/-- The radius of the outer wall at the height `s`. -/
def wallRadius (g : ℕ) (s : ℝ) : ℝ := √((g + 1) ^ 2 + min (s ^ 2) 1 / 16)

theorem holeRadius_mem (s : ℝ) : holeRadius s ∈ Ioo (0 : ℝ) (9 / 20) := by
  have h2 : √(1 + min (s ^ 2) 1) < 9 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [min_le_right (s ^ 2) 1]
  have h3 : 0 < √(1 + min (s ^ 2) 1) := Real.sqrt_pos.2 (by positivity)
  exact ⟨by rw [holeRadius]; linarith, by rw [holeRadius]; linarith⟩

theorem wallRadius_mem (g : ℕ) (s : ℝ) :
    wallRadius g s ∈ Ioo ((g : ℝ) + 1 / 2) (g + 3) := by
  constructor
  · rw [wallRadius, Real.lt_sqrt (by positivity)]
    have : (0 : ℝ) ≤ min (s ^ 2) 1 := by positivity
    nlinarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  · rw [wallRadius, Real.sqrt_lt' (by positivity)]
    nlinarith [min_le_right (s ^ 2) 1, (g.cast_nonneg : (0 : ℝ) ≤ g)]

/-- A point of the preimage of the body, in the coordinates `z`, `s`. -/
theorem mem_preimage_body_iff (g : ℕ) (q : ℂ × ℝ) :
    (q.1 ^ 2, q.2) ∈ body g ↔ (coords q).2 ^ 2 ≤ 1 ∧
      ‖(coords q).1‖ ≤ wallRadius g (coords q).2 ∧
      ∀ k : ℕ, k < g → holeRadius (coords q).2 ≤ ‖(coords q).1 - k‖ := by
  obtain ⟨a, x⟩ := q
  set y := a.re
  set s := 4 * a.im with hs
  have hc : coords (a, x) = (⟨x, y⟩, s) := rfl
  have hre : (a ^ 2).re = y ^ 2 - s ^ 2 / 16 := by simp [sq, Complex.mul_re, hs, y]; ring
  have him : (a ^ 2).im = y * s / 2 := by simp [sq, Complex.mul_im, hs, y]; ring
  have hstrip : 4 * (a ^ 2).im ^ 2 - 1 / 16 ≤ (a ^ 2).re ↔ s ^ 2 ≤ 1 := by
    rw [hre, him]
    have key : 4 * (y * s / 2) ^ 2 - 1 / 16 - (y ^ 2 - s ^ 2 / 16) =
        (s ^ 2 - 1) * (y ^ 2 + 1 / 16) := by ring
    constructor
    · intro h
      by_contra hcon
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hcon)) (show 0 < y ^ 2 + 1 / 16 by positivity)]
    · intro h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h)
        (show 0 ≤ y ^ 2 + 1 / 16 by positivity)]
  simp only [body, mem_ofPred_eq, hc]
  rw [hstrip]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, ?_, fun k hk => ?_⟩
    · rw [wallRadius, min_eq_left h2, Complex.norm_eq_sqrt_sq_add_sq]
      exact Real.sqrt_le_sqrt (by rw [hre] at h1; simp only; linarith)
    · have h4 := h3 k hk
      rw [hre] at h4
      rw [holeRadius, min_eq_left h2, div_le_iff₀ (by norm_num), Complex.norm_eq_sqrt_sq_add_sq,
        Real.sqrt_le_left (by positivity), mul_pow _ (4 : ℝ), Real.sq_sqrt (by positivity)]
      simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im, sub_zero]
      linarith
  · rintro ⟨h2, h1, h3⟩
    refine ⟨?_, h2, fun k hk => ?_⟩
    · rw [wallRadius, min_eq_left h2, Complex.norm_eq_sqrt_sq_add_sq,
        Real.sqrt_le_sqrt_iff (by positivity)] at h1
      rw [hre]
      simp only at h1
      linarith
    · have h4 := h3 k hk
      rw [holeRadius, min_eq_left h2, div_le_iff₀ (by norm_num), Complex.norm_eq_sqrt_sq_add_sq,
        Real.sqrt_le_left (by positivity), mul_pow _ (4 : ℝ), Real.sq_sqrt (by positivity)] at h4
      simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
        sub_zero] at h4
      rw [hre]
      linarith

/-- The wall and the first `m` holes are bent to their round places. -/
theorem exists_homeomorph_rounded (g m : ℕ) (hm : m ≤ g) :
    ∃ Θ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), ∀ q, (Θ q).2 = q.2 ∧
      (‖(Θ q).1‖ ≤ g + 1 ↔ ‖q.1‖ ≤ wallRadius g q.2) ∧
      ∀ k : ℕ, k < g → ((if k < m then 1 / 4 else holeRadius q.2) ≤ ‖(Θ q).1 - k‖ ↔
        holeRadius q.2 ≤ ‖q.1 - k‖) := by
  have hA : Continuous holeRadius := by unfold holeRadius; fun_prop
  have hW : Continuous (wallRadius g) := by unfold wallRadius; fun_prop
  induction m with
  | zero =>
    obtain ⟨Θ, h2, hn, hfix⟩ := exists_homeomorph_radial ((g : ℝ) + 1 / 2) (g + 3)
      (by positivity) (0 : ℂ) hW (continuous_const (y := (g : ℝ) + 1))
      (fun u => (wallRadius_mem g u).1) (fun u => (wallRadius_mem g u).2) (fun _ => by linarith)
      (fun _ => by linarith)
    simp only [sub_zero] at hn hfix
    refine ⟨Θ, fun q => ⟨h2 q, ?_, fun k hk => ?_⟩⟩
    · have hb : StrictMono fun r => bend ((g : ℝ) + 1 / 2) (wallRadius g q.2) (g + 1) (g + 3) r :=
        fun r r' h => bend_lt_bend (wallRadius_mem g _).1 (wallRadius_mem g _).2 (by linarith)
          (by linarith) h
      rw [hn, ← hb.le_iff_le (b := wallRadius g q.2)]
      rw [bend_apply_self (wallRadius_mem g _).1 (wallRadius_mem g _).2]
    · rw [if_neg (Nat.not_lt_zero k)]
      rcases le_or_gt ‖q.1‖ ((g : ℝ) + 1 / 2) with h | h
      · rw [hfix q (.inl h)]
      · -- moved points are far from the holes
        have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
        have hfar : ∀ z : ℂ, (g : ℝ) + 1 / 2 ≤ ‖z‖ → holeRadius q.2 ≤ ‖z - k‖ := fun z hz => by
          have := norm_sub_norm_le z (k : ℂ)
          rw [Complex.norm_natCast] at this
          linarith [(holeRadius_mem q.2).2]
        have hmoved : (g : ℝ) + 1 / 2 ≤ ‖(Θ q).1‖ := by
          have := (bend_lt_bend (wallRadius_mem g q.2).1 (wallRadius_mem g q.2).2
            (show (g : ℝ) + 1 / 2 < g + 1 by linarith) (show (g : ℝ) + 1 < g + 3 by linarith) h).le
          rw [bend_of_le (wallRadius_mem g q.2).1 le_rfl] at this
          rwa [hn]
        exact iff_of_true (hfar _ hmoved) (hfar _ h.le)
  | succ m ih =>
    obtain ⟨Θ, hΘ⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨Φ, h2, hn, hfix⟩ := exists_homeomorph_radial 0 (9 / 20) le_rfl (m : ℂ) hA
      (continuous_const (y := (1 : ℝ) / 4)) (fun u => (holeRadius_mem u).1)
      (fun u => (holeRadius_mem u).2) (fun _ => by norm_num) (fun _ => by norm_num)
    have hmg : (m : ℝ) + 1 ≤ g := by exact_mod_cast hm
    -- a moved point stays near the centre `m`
    have hnear : ∀ q : ℂ × ℝ, ‖q.1 - m‖ < 9 / 20 → ‖(Φ q).1 - m‖ < 9 / 20 := fun q hq => by
      rw [hn]
      have := bend_lt_bend (holeRadius_mem q.2).1 (holeRadius_mem q.2).2
        (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 : ℝ) / 4 < 9 / 20 by norm_num) hq
      rwa [bend_of_ge (holeRadius_mem q.2).2 le_rfl] at this
    refine ⟨Θ.trans Φ, fun q => ?_⟩
    obtain ⟨e2, ew, eh⟩ := hΘ q
    refine ⟨(h2 _).trans e2, ?_, fun k hk => ?_⟩
    · show ‖(Φ (Θ q)).1‖ ≤ _ ↔ _
      rcases lt_or_ge ‖(Θ q).1 - m‖ (9 / 20) with h | h
      · have hin : ∀ z : ℂ, ‖z - m‖ < 9 / 20 → ‖z‖ ≤ (g : ℝ) + 1 := fun z hz => by
          have := norm_sub_norm_le z (m : ℂ)
          rw [Complex.norm_natCast] at this
          linarith
        exact iff_of_true (hin _ (hnear _ h)) (ew.1 (hin _ h))
      · rw [hfix _ (.inr h), ew]
    · show _ ≤ ‖(Φ (Θ q)).1 - k‖ ↔ _
      rw [← eh k hk]
      rcases eq_or_ne k m with rfl | hkm
      · rw [if_pos (Nat.lt_succ_self k), if_neg (lt_irrefl k), hn, e2]
        have hb : StrictMono fun r => bend 0 (holeRadius q.2) (1 / 4) (9 / 20) r :=
          fun r r' h => bend_lt_bend (holeRadius_mem _).1 (holeRadius_mem _).2 (by norm_num)
            (by norm_num) h
        rw [← hb.le_iff_le (a := holeRadius q.2)]
        rw [bend_apply_self (holeRadius_mem _).1 (holeRadius_mem _).2]
      · have hiff : k < m + 1 ↔ k < m := by omega
        simp only [hiff]
        rcases lt_or_ge ‖(Θ q).1 - m‖ (9 / 20) with h | h
        · have hfar : ∀ z : ℂ, ‖z - m‖ < 9 / 20 →
              (if k < m then 1 / 4 else holeRadius q.2) ≤ ‖z - k‖ := fun z hz => by
            have h1 : (1 : ℝ) ≤ ‖((m : ℂ) - k)‖ := by
              rw [show ((m : ℂ) - k) = (((m : ℝ) - k : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_eq_abs]
              have : (1 : ℤ) ≤ |(m : ℤ) - k| :=
                Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hkm.symm))
              exact_mod_cast this
            have h3 : ‖((m : ℂ) - k)‖ ≤ ‖z - k‖ + ‖z - m‖ := by
              calc ‖((m : ℂ) - k)‖ = ‖(z - k) - (z - m)‖ := by ring_nf
                _ ≤ _ := norm_sub_le _ _
            have := (holeRadius_mem q.2).2
            split <;> linarith
          exact iff_of_true (hfar _ (hnear _ h)) (hfar _ h)
        · rw [hfix _ (.inr h)]

/-- **The preimage of the body is the standard handlebody.** -/
theorem exists_homeomorph_handlebody (g : ℕ) :
    ∃ Θ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ),
      Θ '' ((fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' body g) = Manifold3.handlebody g := by
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_rounded g g le_rfl
  let T : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
    (Homeomorph.refl ℂ).prodCongr ((Homeomorph.addRight (1 : ℝ)).trans
      (Homeomorph.mulRight₀ (1 / 2 : ℝ) (by norm_num)))
  refine ⟨(coords.trans Θ).trans T, ?_⟩
  ext w
  obtain ⟨q, rfl⟩ := ((coords.trans Θ).trans T).surjective w
  rw [((coords.trans Θ).trans T).injective.mem_set_image]
  obtain ⟨e2, ew, eh⟩ := hΘ (coords q)
  show (q.1 ^ 2, q.2) ∈ body g ↔ T (Θ (coords q)) ∈ _
  rw [mem_preimage_body_iff]
  simp only [Manifold3.handlebody, Manifold3.discWithHoles, mem_prod, mem_ofPred_eq, mem_Icc]
  show _ ↔ (‖(Θ (coords q)).1‖ ≤ _ ∧ _) ∧ 0 ≤ ((Θ (coords q)).2 + 1) * (1 / 2) ∧
    ((Θ (coords q)).2 + 1) * (1 / 2) ≤ 1
  rw [ew, e2]
  have eh' : ∀ k : ℕ, k < g →
      (1 / 4 ≤ ‖(Θ (coords q)).1 - k‖ ↔ holeRadius (coords q).2 ≤ ‖(coords q).1 - k‖) :=
    fun k hk => by simpa [hk] using eh k hk
  rw [show (coords q).2 ^ 2 ≤ 1 ↔ 0 ≤ ((coords q).2 + 1) * (1 / 2) ∧
      ((coords q).2 + 1) * (1 / 2) ≤ 1 by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith]
  constructor
  · rintro ⟨hs, hw, hh⟩
    exact ⟨⟨hw, fun k hk => (eh' k hk).2 (hh k hk)⟩, hs⟩
  · rintro ⟨⟨hw, hh⟩, hs⟩
    exact ⟨hs, hw, fun k hk => (eh' k hk).1 (hh k hk)⟩

end BranchedCover.BridgeModel
