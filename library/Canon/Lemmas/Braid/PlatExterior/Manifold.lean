/-
The exterior of a plat is a compact manifold with boundary.
-/
import Canon.Lemmas.Braid.PlatExterior.Model
import Canon.Lemmas.TopManifold.SubsetLocalForm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The exterior of a plat is a manifold

Every point of the exterior of a plat is interior or lies on the walls of the box or on a tube,
and then a vector points into the exterior, along which all the functions that vanish there
increase.  So the exterior is a compact manifold, whose boundary consists of the points which are
not interior.

## Main results

* `Braid.PlatExterior.straight_iff_slice`: between the levels `-1` and `1` the exterior of the
  empty word is the product of the slice and the interval.
* `Braid.PlatExterior.hasLocalForm_carrier`: the local form of the exterior of any plat.
* `Braid.PlatExterior.isTopologicalManifold_carrier`, `Braid.PlatExterior.isCompact_carrier`,
  `Braid.PlatExterior.manifoldBoundary_carrier`: the manifold and its boundary.
-/

noncomputable section

open Set Filter Topology

namespace Braid

namespace PlatExterior

open Straighten

variable {m r : ℕ}

/-- Between the levels `-1` and `1` the radius is the horizontal distance from the centre of the
pair. -/
theorem loopRadius_of_abs_le {i : ℕ} {q : ℂ × ℝ} (hq : |q.2| ≤ 1) :
    loopRadius m i q = |q.1.re - pairCentre m i| := by
  rw [loopRadius, max_eq_left (by linarith), zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

/-- Where the function of a pair is not positive the point is near the pair. -/
theorem bounds_of_loopFun_nonpos {i : ℕ} {q : ℂ × ℝ} (h : loopFun m i q ≤ 0) :
    |q.1.re - pairCentre m i| ≤ 5 / 8 ∧ |q.1.im| ≤ 1 / 8 ∧ |q.2| ≤ 13 / 8 ∧
      3 / 8 ≤ loopRadius m i q := by
  rw [loopFun] at h
  have h1 : |loopRadius m i q - 1 / 2| ≤ 1 / 8 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    nlinarith [sq_nonneg q.1.im]
  have h2 : |q.1.im| ≤ 1 / 8 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    nlinarith [sq_nonneg (loopRadius m i q - 1 / 2)]
  rw [abs_le] at h1
  have h3 : |q.1.re - pairCentre m i| ≤ loopRadius m i q := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h4 : max 0 (|q.2| - 1) ≤ loopRadius m i q := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  exact ⟨by linarith, h2, by linarith [le_max_right (0 : ℝ) (|q.2| - 1)], by linarith⟩

/-- The two places of a pair. -/
theorem loopFun_nonneg_iff {i : ℕ} {q : ℂ × ℝ} (hq : |q.2| ≤ 1) :
    0 ≤ loopFun m i q ↔
      1 / 8 ≤ ‖q.1 - ((m + 2 * i : ℕ) : ℂ)‖ ∧ 1 / 8 ≤ ‖q.1 - ((m + 2 * i + 1 : ℕ) : ℂ)‖ := by
  rw [loopFun, loopRadius_of_abs_le hq]
  have key : ∀ x : ℝ, 1 / 8 ≤ ‖q.1 - (x : ℂ)‖ ↔ 1 / 64 ≤ (q.1.re - x) ^ 2 + q.1.im ^ 2 := by
    intro x
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring_nf
  rw [show ((m + 2 * i : ℕ) : ℂ) = ((pairCentre m i - 1 / 2 : ℝ) : ℂ) by simp [pairCentre],
    show ((m + 2 * i + 1 : ℕ) : ℂ) = ((pairCentre m i + 1 / 2 : ℝ) : ℂ) by
      simp [pairCentre]; ring, key, key]
  rcases le_total 0 (q.1.re - pairCentre m i) with hd | hd
  · rw [abs_of_nonneg hd]
    refine ⟨fun h => ⟨by nlinarith, by nlinarith⟩, fun h => ?_⟩
    nlinarith [h.2]
  · rw [abs_of_nonpos hd]
    refine ⟨fun h => ⟨by nlinarith, by nlinarith⟩, fun h => ?_⟩
    nlinarith [h.1]

/-- Between the levels `-1` and `1` the exterior of the empty word is a product. -/
theorem straight_iff_slice {q : ℂ × ℝ} (hq : |q.2| ≤ 1) :
    q ∈ straight m r ↔ q.1 ∈ slice (m + 2 * r) := by
  have hz : q.2 ∈ Icc (-2 : ℝ) 2 := by
    rw [abs_le] at hq
    exact ⟨by linarith, by linarith⟩
  simp only [straight, slice, mem_ofPred_eq, hz, true_and]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ k => ?_, fun h => ⟨fun k => ?_, fun i => ?_⟩⟩
  · rcases lt_or_ge k.val m with hk | hk
    · exact h1 ⟨k, hk⟩
    · obtain ⟨i, s, hs, hks⟩ : ∃ i s, s < 2 ∧ k.val = m + 2 * i + s :=
        ⟨(k.val - m) / 2, (k.val - m) % 2, by omega, by omega⟩
      have := (loopFun_nonneg_iff hq).1 (h2 ⟨i, by omega⟩)
      interval_cases s
      · simpa [hks] using this.1
      · simpa [hks] using this.2
  · exact h ⟨k, by omega⟩
  · exact (loopFun_nonneg_iff hq).2 ⟨h ⟨m + 2 * i, by omega⟩, h ⟨m + 2 * i + 1, by omega⟩⟩

/-- The function that vanishes on a bent tube is continuous. -/
theorem continuous_loopFun (i : ℕ) : Continuous (loopFun m i) := by
  unfold loopFun loopRadius
  fun_prop

/-- Along a radial vector the distance from the centre increases. -/
theorem norm_lt_norm_add_smul {u d : ℂ} {t : ℝ} (ht : 0 < t) (h : 0 < u.re * d.re + u.im * d.im) :
    ‖u‖ < ‖u + t • d‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  nlinarith [mul_pos ht h, sq_nonneg (t * d.re), sq_nonneg (t * d.im)]

/-- Near the tube of a pair its function increases along some vector. -/
theorem exists_vector_loopFun {i : ℕ} {q : ℂ × ℝ} (h : loopFun m i q = 0) :
    ∃ (v : ℂ × ℝ) (U : Set (ℂ × ℝ)), v ≠ 0 ∧ IsOpen U ∧ q ∈ U ∧
      ∀ p ∈ U, ∀ t : ℝ, 0 < t → p + t • v ∈ U → loopFun m i p < loopFun m i (p + t • v) := by
  obtain ⟨-, -, -, hρ⟩ := bounds_of_loopFun_nonpos h.le
  by_cases hy : q.1.im = 0
  · -- the point lies in the plane of the curve
    set d := loopRadius m i q - 1 / 2 with hd
    have hd0 : d ≠ 0 := fun h0 => by
      have h' := h
      rw [loopFun, ← hd, h0, hy] at h'
      norm_num at h'
    have hc : Continuous fun p : ℂ × ℝ => loopRadius m i p := by unfold loopRadius; fun_prop
    set s : ℝ := if 0 < d then 1 else -1 with hs
    have hs1 : s * s = 1 := by rw [hs]; split_ifs <;> norm_num
    have hsd : 0 < s * d := by
      rw [hs]; split_ifs with hp
      · linarith
      · rcases lt_or_gt_of_ne hd0 with h' | h'
        · linarith
        · exact absurd h' hp
    -- along the vector the distance from the axis moves away from `1 / 2`
    suffices ∀ (v : ℂ × ℝ) (W : Set (ℂ × ℝ)), v ≠ 0 → v.1.im = 0 → IsOpen W → q ∈ W →
        (∀ p ∈ W, ∀ t : ℝ, 0 < t → p + t • v ∈ W →
          0 < s * (loopRadius m i (p + t • v) - loopRadius m i p)) →
        ∃ (v : ℂ × ℝ) (U : Set (ℂ × ℝ)), v ≠ 0 ∧ IsOpen U ∧ q ∈ U ∧
          ∀ p ∈ U, ∀ t : ℝ, 0 < t → p + t • v ∈ U → loopFun m i p < loopFun m i (p + t • v) by
      by_cases hx : q.1.re - pairCentre m i = 0
      · have hz : 1 < |q.2| := by
          by_contra hle
          rw [loopRadius_of_abs_le (not_lt.1 hle), hx, abs_zero] at hρ
          norm_num at hρ
        refine this ((0 : ℂ), s * q.2) {p | 1 < |p.2| ∧ 0 < q.2 * p.2} ?_ rfl ?_
          ⟨hz, mul_self_pos.2 fun h0 => by rw [h0, abs_zero] at hz; linarith⟩ ?_
        · simp only [ne_eq, Prod.mk_eq_zero, true_and, mul_eq_zero]
          rintro (h0 | h0)
          · rw [h0] at hs1; norm_num at hs1
          · rw [h0, abs_zero] at hz; linarith
        · have h1 : Continuous fun p : ℂ × ℝ => |p.2| := by fun_prop
          have h2 : Continuous fun p : ℂ × ℝ => q.2 * p.2 := by fun_prop
          exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)
        · rintro p ⟨hp1, hp2⟩ t ht ⟨hq1, hq2⟩
          simp only [Prod.smul_mk, smul_zero, Prod.snd_add, smul_eq_mul] at hq1 hq2
          have hmax : ∀ z : ℝ, 1 < |z| → max 0 (|z| - 1) = |z| - 1 := fun z hz =>
            max_eq_right (by linarith)
          have habs : 0 < s * (|p.2 + t * (s * q.2)| - |p.2|) := by
            have e : s * s * (t * q.2) = t * q.2 := by rw [hs1, one_mul]
            rcases lt_trichotomy q.2 0 with g | g | g
            · rw [abs_of_neg (by nlinarith), abs_of_neg (show p.2 < 0 by nlinarith)]
              linarith [mul_pos ht (neg_pos.2 g)]
            · rw [g, abs_zero] at hz; linarith
            · rw [abs_of_pos (by nlinarith), abs_of_pos (show 0 < p.2 by nlinarith)]
              linarith [mul_pos ht g]
          simp only [loopRadius, Prod.smul_mk, smul_zero, Prod.fst_add, Prod.snd_add,
            add_zero, smul_eq_mul, hmax _ hp1, hmax _ hq1]
          rcases (show s = 1 ∨ s = -1 by rw [hs]; split_ifs <;> simp) with g | g
          · rw [g, one_mul, sub_pos] at habs ⊢
            exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
          · rw [g] at hq1
            rw [g, neg_one_mul, neg_sub, sub_pos] at habs ⊢
            exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      · refine this (((s * (q.1.re - pairCentre m i) : ℝ) : ℂ), 0)
          {p | 0 < (q.1.re - pairCentre m i) * (p.1.re - pairCentre m i)} ?_ (Complex.ofReal_im _)
          (isOpen_lt continuous_const (by fun_prop)) (mul_self_pos.2 hx) ?_
        · simp only [ne_eq, Prod.mk_eq_zero, and_true, Complex.ofReal_eq_zero, mul_eq_zero]
          rintro (h0 | h0)
          · rw [h0] at hs1; norm_num at hs1
          · exact hx h0
        · intro p hp t ht hpt
          simp only [mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Complex.add_re, Complex.real_smul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hp hpt
          simp only [loopRadius, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_zero, add_zero,
            Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          set a := p.1.re - pairCentre m i
          set e := q.1.re - pairCentre m i
          have habs : 0 < s * ((p.1.re + t * (s * e) - pairCentre m i) ^ 2 - a ^ 2) := by
            nlinarith [mul_pos ht hp, mul_pos ht hpt]
          rcases (show s = 1 ∨ s = -1 by rw [hs]; split_ifs <;> simp) with g | g
          · rw [g, one_mul, sub_pos] at habs
            rw [g, one_mul, sub_pos]
            exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
          · rw [g, neg_one_mul, neg_sub, sub_pos] at habs
            rw [g, neg_one_mul, neg_sub, sub_pos]
            exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    intro v W hv hv1 hW hqW hmono
    refine ⟨v, W ∩ {p | 0 < s * (loopRadius m i p - 1 / 2)}, hv,
      hW.inter (isOpen_lt continuous_const (by fun_prop)), ⟨hqW, hsd⟩, ?_⟩
    rintro p ⟨hpW, hp⟩ t ht ⟨hptW, hpt⟩
    simp only [mem_ofPred_eq] at hp hpt
    have hi : (p + t • v).1.im = p.1.im := by simp [hv1]
    have hgt := hmono p hpW t ht hptW
    simp only [loopFun, hi]
    nlinarith
  · refine ⟨(⟨0, q.1.im⟩, 0), {p | 0 < q.1.im * p.1.im}, ?_,
      isOpen_lt continuous_const (by fun_prop), mul_self_pos.2 hy, fun p hp t ht hpt => ?_⟩
    · simp [Prod.ext_iff, Complex.ext_iff, hy]
    · have hre : loopRadius m i (p + t • ((⟨0, q.1.im⟩ : ℂ), (0 : ℝ))) = loopRadius m i p := by
        simp [loopRadius]
      have him : (p + t • ((⟨0, q.1.im⟩ : ℂ), (0 : ℝ))).1.im = p.1.im + t * q.1.im := by simp
      simp only [mem_ofPred_eq, him] at hp hpt
      simp only [loopFun, hre, him]
      nlinarith [mul_pos ht hp, sq_nonneg (t * q.1.im)]

/-- The functions that cut out the exterior of the empty word. -/
def straightFun (m r : ℕ) : Fin 6 ⊕ Fin m ⊕ Fin r → ℂ × ℝ → ℝ
  | .inl j, q => ![q.1.re + 1, ((m + 2 * r : ℕ) : ℝ) - 1 / 8 - q.1.re, q.1.im + 3, 3 - q.1.im,
      q.2 + 2, 2 - q.2] j
  | .inr (.inl k), q => ‖q.1 - (k.val : ℂ)‖ - 1 / 8
  | .inr (.inr i), q => loopFun m i q

/-- The functions that cut out the exterior of the empty word are continuous. -/
theorem continuous_straightFun (j : Fin 6 ⊕ Fin m ⊕ Fin r) : Continuous (straightFun m r j) := by
  rcases j with j | k | i
  · change Continuous fun q => straightFun m r (Sum.inl j) q
    fin_cases j <;> simp [straightFun] <;> fun_prop
  · change Continuous fun q : ℂ × ℝ => ‖q.1 - (k.val : ℂ)‖ - 1 / 8
    fun_prop
  · exact continuous_loopFun _

/-- The exterior of the empty word is where all its functions are non-negative. -/
theorem mem_straight_iff {q : ℂ × ℝ} : q ∈ straight m r ↔ ∀ j, 0 ≤ straightFun m r j q := by
  simp only [straight, box, mem_ofPred_eq, mem_Icc, Sum.forall, straightFun, Fin.forall_fin_succ,
    Fin.forall_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, and_true, sub_nonneg]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩, h7, h8⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      h7, h8⟩

/-- The functions that vanish at a point increase in a common direction. -/
theorem exists_vector_straightFun {q : ℂ × ℝ} (hq : q ∈ straight m r)
    {j₀ : Fin 6 ⊕ Fin m ⊕ Fin r} (hj₀ : straightFun m r j₀ q = 0) :
    ∃ (v : ℂ × ℝ) (U : Set (ℂ × ℝ)), v ≠ 0 ∧ IsOpen U ∧ q ∈ U ∧
      ∀ j, straightFun m r j q = 0 → ∀ p ∈ U, ∀ t : ℝ, 0 < t → p + t • v ∈ U →
        straightFun m r j p < straightFun m r j (p + t • v) := by
  have hnn := mem_straight_iff.1 hq
  set zs : ℝ := if q.2 = -2 then 1 else if q.2 = 2 then -1 else 0 with hzs
  by_cases hhole : ∃ k : Fin m, ‖q.1 - (k.val : ℂ)‖ = 1 / 8
  · -- on the tube of a free end
    obtain ⟨k, hk⟩ := hhole
    have hkm : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hre := abs_le.1 ((Complex.abs_re_le_norm (q.1 - (k.val : ℂ))).trans hk.le)
    have him := abs_le.1 ((Complex.abs_im_le_norm (q.1 - (k.val : ℂ))).trans hk.le)
    simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im] at hre him
    set u := q.1 - (k.val : ℂ) with hu
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hk; norm_num at hk
    refine ⟨(u, zs), {p | 0 < (p.1 - (k.val : ℂ)).re * u.re + (p.1 - (k.val : ℂ)).im * u.im},
      fun h0 => hu0 (congrArg Prod.fst h0), isOpen_lt continuous_const (by fun_prop), ?_, ?_⟩
    · have : 0 < Complex.normSq u := Complex.normSq_pos.2 hu0
      rwa [Complex.normSq_apply] at this
    intro j hj p hp t ht _
    rcases j with j | k' | i
    · fin_cases j <;>
        simp only [straightFun, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hj ⊢
      · linarith
      · have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      · linarith
      · linarith
      · have : zs = 1 := by rw [hzs, if_pos (by linarith)]
        simp [this, ht]
      · have : zs = -1 := by rw [hzs, if_neg (by linarith), if_pos (by linarith)]
        simp [this, ht]
    · obtain rfl : k' = k := by
        by_contra hne
        simp only [straightFun] at hj
        have h1 : (1 : ℝ) ≤ ‖((k'.val : ℂ)) - (k.val : ℂ)‖ := by
          rw [show ((k'.val : ℂ)) - (k.val : ℂ) = (((k'.val : ℝ) - k.val : ℝ) : ℂ) by simp,
            Complex.norm_real, Real.norm_eq_abs]
          rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with g | g
          · rw [abs_of_nonpos] <;> linarith [(by exact_mod_cast g : (k'.val : ℝ) + 1 ≤ k.val)]
          · rw [abs_of_nonneg] <;> linarith [(by exact_mod_cast g : (k.val : ℝ) + 1 ≤ k'.val)]
        have h2 := norm_sub_le_norm_sub_add_norm_sub (k'.val : ℂ) q.1 (k.val : ℂ)
        rw [norm_sub_rev (k'.val : ℂ) q.1] at h2
        linarith
      simp only [straightFun, Prod.smul_mk, Prod.fst_add]
      rw [show p.1 + t • u - (k'.val : ℂ) = (p.1 - (k'.val : ℂ)) + t • u by ring]
      linarith [norm_lt_norm_add_smul (u := p.1 - (k'.val : ℂ)) (d := u) ht hp]
    · exfalso
      obtain ⟨h1, -⟩ := bounds_of_loopFun_nonpos (show loopFun m i q ≤ 0 from hj.le)
      rw [abs_le, pairCentre] at h1
      have h2 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      linarith
  by_cases hloop : ∃ i : Fin r, loopFun m i q = 0
  · -- on the tube of a pair
    obtain ⟨i, hi⟩ := hloop
    obtain ⟨v, U, hv, hU, hqU, hmono⟩ := exists_vector_loopFun hi
    refine ⟨v, U, hv, hU, hqU, fun j hj p hp t ht hpt => ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := bounds_of_loopFun_nonpos hi.le
    rw [abs_le, pairCentre] at h1
    rw [abs_le] at h2 h3
    have hi' : (i.val : ℝ) + 1 ≤ r := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rcases j with j | k' | i'
    · exfalso
      fin_cases j <;>
        simp only [straightFun, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hj <;>
        linarith
    · exact absurd ⟨k', by simp only [straightFun] at hj; linarith⟩ hhole
    · obtain rfl : i' = i := by
        by_contra hne
        obtain ⟨g1, -⟩ := bounds_of_loopFun_nonpos (show loopFun m i' q ≤ 0 from hj.le)
        rw [abs_le, pairCentre] at g1
        rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with g | g
        · linarith [(by exact_mod_cast g : (i'.val : ℝ) + 1 ≤ i.val)]
        · linarith [(by exact_mod_cast g : (i.val : ℝ) + 1 ≤ i'.val)]
      exact hmono p hp t ht hpt
  -- only on the walls of the box
  set xs : ℝ := if q.1.re = -1 then 1 else
    if q.1.re = ((m + 2 * r : ℕ) : ℝ) - 1 / 8 then -1 else 0 with hxs
  set ys : ℝ := if q.1.im = -3 then 1 else if q.1.im = 3 then -1 else 0 with hys
  refine ⟨(⟨xs, ys⟩, zs), univ, ?_, isOpen_univ, mem_univ _, ?_⟩
  · intro h0
    simp only [Prod.ext_iff, Complex.ext_iff, Prod.fst_zero, Prod.snd_zero, Complex.zero_re,
      Complex.zero_im] at h0
    obtain ⟨⟨h0x, h0y⟩, h0z⟩ := h0
    rcases j₀ with j | k | i
    · fin_cases j <;>
        simp only [straightFun, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk] at hj₀
      · rw [hxs, if_pos (by linarith)] at h0x; linarith
      · rw [hxs] at h0x
        split_ifs at h0x with g1 g2 <;> first | linarith | exact g2 (by linarith)
      · rw [hys, if_pos (by linarith)] at h0y; linarith
      · rw [hys, if_neg (by linarith), if_pos (by linarith)] at h0y; linarith
      · rw [hzs, if_pos (by linarith)] at h0z; linarith
      · rw [hzs, if_neg (by linarith), if_pos (by linarith)] at h0z; linarith
    · exact hhole ⟨k, by simp only [straightFun] at hj₀; linarith⟩
    · exact hloop ⟨i, hj₀⟩
  · intro j hj p _ t ht _
    rcases j with j | k | i
    · fin_cases j <;>
        simp only [straightFun, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk] at hj ⊢
      · have : xs = 1 := by rw [hxs, if_pos (by linarith)]
        simp [this, ht]
      · have : xs = -1 := by
          rw [hxs, if_neg ?_, if_pos (by linarith)]
          intro g
          by_cases hM : m + 2 * r = 0
          · rw [hM, Nat.cast_zero, g] at hj; linarith
          · have : (1 : ℝ) ≤ ((m + 2 * r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM
            linarith
        simp [this, ht]
      · have : ys = 1 := by rw [hys, if_pos (by linarith)]
        simp [this, ht]
      · have : ys = -1 := by rw [hys, if_neg (by linarith), if_pos (by linarith)]
        simp [this, ht]
      · have : zs = 1 := by rw [hzs, if_pos (by linarith)]
        simp [this, ht]
      · have : zs = -1 := by rw [hzs, if_neg (by linarith), if_pos (by linarith)]
        simp [this, ht]
    · exact absurd ⟨k, by simp only [straightFun] at hj; linarith⟩ hhole
    · exact absurd ⟨i, hj⟩ hloop

/-- The exterior of the empty word has the local form at each of its points. -/
theorem hasLocalForm_straight {q : ℂ × ℝ} (hq : q ∈ straight m r) :
    TopManifold.HasLocalForm 3 (straight m r) q := by
  classical
  by_cases h : ∀ j, 0 < straightFun m r j q
  · refine Or.inl (mem_of_superset ?_ fun p (hp : ∀ j, 0 < straightFun m r j p) =>
      mem_straight_iff.2 fun j => (hp j).le)
    refine eventually_all.2 fun j => ?_
    exact (continuous_straightFun j).continuousAt.eventually (lt_mem_nhds (h j))
  · simp only [not_forall, not_lt] at h
    obtain ⟨j₀, hj₀⟩ := h
    have hj₀' : straightFun m r j₀ q = 0 := le_antisymm hj₀ (mem_straight_iff.1 hq j₀)
    obtain ⟨v, U, hv, hU, hqU, hmono⟩ := exists_vector_straightFun hq hj₀'
    let Z := {j : Fin 6 ⊕ Fin m ⊕ Fin r // straightFun m r j q = 0}
    have : Nonempty Z := ⟨⟨j₀, hj₀'⟩⟩
    let V := U ∩ ⋂ j ∈ {j | straightFun m r j q ≠ 0}, {p | 0 < straightFun m r j p}
    have hV : IsOpen V := hU.inter ((Set.toFinite _).isOpen_biInter fun j _ =>
      isOpen_lt continuous_const (continuous_straightFun j))
    have hqV : q ∈ V := ⟨hqU, mem_iInter₂.2 fun j hj =>
      lt_of_le_of_ne (mem_straight_iff.1 hq j) (Ne.symm hj)⟩
    have hfin : Module.finrank ℝ (ℂ × ℝ) = 3 := by simp [Complex.finrank_real_complex]
    obtain ⟨Φ, h1, h2⟩ := TopManifold.exists_halfSpaceChart_of_forall_le (n := 3)
      (S := straight m r) (p := ⟨q, hq⟩) hfin hv
      (f := fun j : Z => straightFun m r j.1) (fun j => continuous_straightFun _) hV hqV
      (fun j p hp t ht hpt => hmono j.1 j.2 p hp.1 t ht hpt.1)
      (fun p hp => by
        rw [mem_straight_iff]
        refine ⟨fun h j => h j.1, fun h j => ?_⟩
        by_cases hj : straightFun m r j q = 0
        · exact h ⟨j, hj⟩
        · exact (mem_iInter₂.1 hp.2 j hj).le) (i := ⟨j₀, hj₀'⟩) hj₀'
    exact Or.inr ⟨hq, Φ, h1, h2⟩

/-- The exterior of a plat has the local form at each of its points. -/
theorem hasLocalForm_carrier (w : List (Fin (m + 2 * r - 1) × Bool)) {q : ℂ × ℝ}
    (hq : q ∈ carrier m r w) : TopManifold.HasLocalForm 3 (carrier m r w) q := by
  rcases lt_or_ge q.2 1 with hz | hz
  · -- below the level `1` it is the exterior of the empty word
    have hiff : ∀ x ∈ {x : ℂ × ℝ | x.2 < 1}, x ∈ carrier m r w ↔ x ∈ straight m r := by
      intro x (hx : x.2 < 1)
      simp only [carrier, mem_ofPred_eq]
      rcases le_or_gt x.2 0 with h0 | h0
      · simp [h0, not_lt.2 h0]
      · have habs : |x.2| ≤ 1 := abs_le.2 ⟨by linarith, hx.le⟩
        simp only [h0, not_le.2 h0, IsEmpty.forall_iff, true_and, forall_const]
        rw [straight_iff_slice (q := ((twistHomeo w).symm x.1, x.2)) habs, straight_iff_slice habs,
          ← (twist_mem_slice_iff w).1 ((twistHomeo w).symm x.1), Homeomorph.apply_symm_apply]
    exact TopManifold.HasLocalForm.of_eq_near (Homeomorph.refl _)
      (isOpen_lt continuous_snd continuous_const) hz hiff
      (hasLocalForm_straight ((hiff q hz).1 hq))
  · -- above the level `0` it is its image under the map of the word
    let e : ℂ × ℝ ≃ₜ ℂ × ℝ := (twistHomeo w).prodCongr (Homeomorph.refl ℝ)
    have hiff : ∀ x ∈ {x : ℂ × ℝ | 0 < x.2}, x ∈ carrier m r w ↔ e.symm x ∈ straight m r := by
      intro x (hx : 0 < x.2)
      simp only [carrier, mem_ofPred_eq, hx, not_le.2 hx, IsEmpty.forall_iff, true_and,
        forall_const]
      rfl
    have h0 : (0 : ℝ) < q.2 := by linarith
    have := TopManifold.HasLocalForm.of_eq_near e (q := e.symm q)
      (isOpen_lt continuous_const continuous_snd) (by rwa [e.apply_symm_apply]) hiff
      (hasLocalForm_straight ((hiff q h0).1 hq))
    rwa [e.apply_symm_apply] at this

/-- The exterior of any plat is a topological 3-manifold. -/
theorem isTopologicalManifold_carrier (w : List (Fin (m + 2 * r - 1) × Bool)) :
    TopManifold.IsTopologicalManifold 3 (carrier m r w) :=
  TopManifold.isTopologicalManifold_of_hasLocalForm (by simp [Complex.finrank_real_complex])
    fun _ hq => hasLocalForm_carrier w hq

/-- The boundary of the exterior consists of the points that are not interior. -/
theorem manifoldBoundary_carrier (w : List (Fin (m + 2 * r - 1) × Bool)) :
    TopManifold.manifoldBoundary 3 (carrier m r w) =
      {x : carrier m r w | carrier m r w ∉ 𝓝 (x : ℂ × ℝ)} :=
  TopManifold.manifoldBoundary_of_hasLocalForm (by simp [Complex.finrank_real_complex])
    fun _ hq => hasLocalForm_carrier w hq

/-- The exterior of the empty word is closed. -/
theorem isClosed_straight : IsClosed (straight m r) := by
  have : straight m r = ⋂ j, {q | 0 ≤ straightFun m r j q} := by
    ext q
    simp [mem_straight_iff]
  rw [this]
  exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_straightFun j)

/-- The exterior of a plat is compact. -/
theorem isCompact_carrier (w : List (Fin (m + 2 * r - 1) × Bool)) :
    IsCompact (carrier m r w) := by
  let e : ℂ × ℝ ≃ₜ ℂ × ℝ := (twistHomeo w).prodCongr (Homeomorph.refl ℝ)
  have heq : carrier m r w = (straight m r ∩ {q | q.2 ≤ 0}) ∪
      (e.symm ⁻¹' straight m r ∩ {q | 0 ≤ q.2}) := by
    ext q
    simp only [carrier, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage]
    constructor
    · intro ⟨h1, h2⟩
      rcases le_or_gt q.2 0 with h | h
      · exact Or.inl ⟨h1 h, h⟩
      · exact Or.inr ⟨h2 h, h.le⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨fun _ => h1, fun h => absurd h (not_lt.2 h2)⟩
      · refine ⟨fun h => ?_, fun _ => h1⟩
        have hz : q.2 = 0 := le_antisymm h h2
        have habs : |q.2| ≤ 1 := by rw [hz, abs_zero]; norm_num
        have h1' : ((twistHomeo w).symm q.1, q.2) ∈ straight m r := h1
        rw [straight_iff_slice (q := ((twistHomeo w).symm q.1, q.2)) habs,
          ← (twist_mem_slice_iff w).1, Homeomorph.apply_symm_apply] at h1'
        exact (straight_iff_slice habs).2 h1'
  have hbox : straight m r ⊆ (Icc (-1 : ℝ) (((m + 2 * r : ℕ) : ℝ) - 1 / 8) ×ℂ Icc (-3 : ℝ) 3) ×ˢ
      Icc (-2 : ℝ) 2 := fun q hq => ⟨hq.1, hq.2.1⟩
  have hc : IsCompact (straight m r) :=
    ((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc).of_isClosed_subset
      isClosed_straight hbox
  rw [heq]
  refine (hc.inter_right (isClosed_le continuous_snd continuous_const)).union ?_
  exact ((e.symm.isCompact_preimage).2 hc).inter_right (isClosed_le continuous_const continuous_snd)

end PlatExterior

end Braid
