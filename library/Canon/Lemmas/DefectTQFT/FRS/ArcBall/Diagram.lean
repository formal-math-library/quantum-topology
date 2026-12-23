/-
The drawing of two bands that end at one coupon.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Tube
import Canon.Lemmas.CGP.UnitBall.Diagram
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# The drawing of the arc with a coupon

In the cube two bands come down from the top face and end at the two bases of one coupon on the
rising branch of the cup.

## Main definitions

* `DefectTQFT.ArcBall.arcGraph`: the ribbon graph.
* `DefectTQFT.ArcBall.arcDiagram c e`: its drawing, coloured by the objects `c` and the morphism
  `e`.
-/

open CategoryTheory MonoidalCategory CGP.UnitBall RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.ArcBall

/-- The side of a ribbon: the first runs to the positive end of the diameter. -/
def ribbonSign (r : Fin 2) : ℝ :=
  if r = 0 then 1 else -1

theorem ribbonSign_cases (r : Fin 2) : ribbonSign r = 1 ∨ ribbonSign r = -1 := by
  unfold ribbonSign
  split_ifs <;> simp

theorem ribbonSign_injective : Function.Injective ribbonSign := by
  intro a b h
  fin_cases a <;> fin_cases b <;> norm_num [ribbonSign] at h <;> rfl

/-- The parameter of a point of a ribbon. -/
def param (r : Fin 2) (s : ℝ) : ℝ :=
  ribbonSign r * (1 / 4 + 3 / 4 * s)

theorem abs_param (r : Fin 2) {s : ℝ} (hs : 0 ≤ s) : |param r s| = 1 / 4 + 3 / 4 * s := by
  have hpos : 0 ≤ 1 / 4 + 3 / 4 * s := by linarith
  rcases ribbonSign_cases r with h | h
  · rw [param, h, one_mul, abs_of_nonneg hpos]
  · rw [param, h, neg_one_mul, abs_neg, abs_of_nonneg hpos]

/-- A ribbon. -/
def band (r : Fin 2) (s : ℝ) : ℝ × ℝ × ℝ :=
  cupTube (param r s, 0, 0)

theorem hasDerivAt_band (r : Fin 2) (s : ℝ) :
    HasDerivAt (band r) ((ribbonSign r * (3 / 4)) • fderiv ℝ cupTube (param r s, 0, 0) (1, 0, 0))
      s := by
  have h1 : HasDerivAt (fun t => ((param r t, 0, 0) : ℝ × ℝ × ℝ))
      ((ribbonSign r * (3 / 4)) • ((1, 0, 0) : ℝ × ℝ × ℝ)) s := by
    have h2 : HasDerivAt (param r) (ribbonSign r * (3 / 4)) s := by
      refine ((((hasDerivAt_id s).const_mul (3 / 4 : ℝ)).const_add (1 / 4)).const_mul
        (ribbonSign r)).congr_deriv ?_
      simp
    refine (h2.prodMk (hasDerivAt_const s ((0, 0) : ℝ × ℝ))).congr_deriv ?_
    simp [Prod.ext_iff]
  have h := ((contDiff_cupTube.differentiable (by simp))
    ((param r s, 0, 0) : ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s h1
  rwa [map_smul] at h

theorem contDiff_band (r : Fin 2) : ContDiff ℝ ∞ (band r) := by
  refine contDiff_cupTube.comp (ContDiff.prodMk ?_ contDiff_const)
  unfold param
  fun_prop

theorem axis_mem {u : ℝ} (h : |u| < 1) : ((u, 0, 0) : ℝ × ℝ × ℝ) ∈ tubeDomain :=
  ⟨h, by norm_num⟩

theorem param_mem (r : Fin 2) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ((param r s, 0, 0) : ℝ × ℝ × ℝ) ∈ tubeDomain :=
  axis_mem (by rw [abs_param r hs.1]; linarith [hs.2])

theorem band_mem_openCube (r : Fin 2) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : band r s ∈ openCube :=
  cubeTube_mem_openCube (mem_tubeDomain_shift (param_mem r hs))

theorem band_mem_tubeNhd (r : Fin 2) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : band r s ∈ tubeNhd :=
  ⟨_, mem_tubeDomain_shift (param_mem r hs), rfl⟩

theorem le_abs_shift {u : ℝ} (h : 17 / 20 ≤ |u|) (h' : |u| ≤ 1) :
    1 / 2 ≤ |shift u| ∧ (0 < shift u ↔ 0 < u) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h'
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu] at h
    have : 1 / 2 ≤ shift u := by unfold shift; nlinarith
    exact ⟨this.trans (le_abs_self _), iff_of_true (by linarith) (by linarith)⟩
  · rw [abs_of_neg hu] at h
    have : shift u ≤ -(1 / 2) := by unfold shift; nlinarith
    exact ⟨(show 1 / 2 ≤ -shift u by linarith).trans (neg_le_abs _),
      iff_of_false (by linarith) (by linarith)⟩

/-- Near their ends the ribbons are vertical. -/
theorem band_of_ge (r : Fin 2) {s : ℝ} (hs : 4 / 5 ≤ s) (hs' : s ≤ 1) :
    band r s = (1 / 2 - ribbonSign r / 4, 1 / 2, 1 / 2 + shift (param r s) ^ 2 / 2) := by
  have ha : |param r s| = 1 / 4 + 3 / 4 * s := abs_param r (by linarith)
  obtain ⟨h1, h2⟩ := le_abs_shift (u := param r s) (by rw [ha]; linarith) (by rw [ha]; linarith)
  have hside : bendSide (shift (param r s)) = ribbonSign r := by
    rcases ribbonSign_cases r with h | h
    · have hp : 0 < shift (param r s) := h2.2 (by simp [param, h]; linarith)
      rw [h, bendSide_of_ge (by rwa [abs_of_pos hp] at h1)]
    · have hn : ¬ 0 < shift (param r s) := fun hc => by
        have := h2.1 hc
        simp [param, h] at this
        linarith
      rw [h, bendSide_of_le (by rw [abs_of_nonpos (not_lt.1 hn)] at h1; linarith)]
  simp only [band, cupTube, cubeTube, hside, bendCap_of_le_abs h1]
  ext <;> simp <;> ring

theorem band_one (r : Fin 2) :
    band r 1 = (1 / 2 - ribbonSign r / 4, 1 / 2, 1) := by
  rw [band_of_ge r (by norm_num) le_rfl]
  rcases ribbonSign_cases r with h | h <;> norm_num [param, shift, h]

/-- The velocity of a ribbon and its framing are independent. -/
theorem band_independent (r : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (band r) s, ((0, 1, 0) : ℝ × ℝ × ℝ)] := by
  have hk : ribbonSign r * (3 / 4) ≠ 0 := by
    rcases ribbonSign_cases r with h | h <;> simp [h]
  have hne : (fderiv ℝ cupTube (param r s, 0, 0) (1, 0, 0)).1 ≠ 0 ∨
      (fderiv ℝ cupTube (param r s, 0, 0) (1, 0, 0)).2.2 ≠ 0 := by
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · subst h1
      right
      rw [fderiv_cupTube_one, CGP.UnitBall.fderiv_cubeTube_one]
      rcases ribbonSign_cases r with h | h
      · have hp : param r 1 = 1 := by norm_num [param, h]
        have hd : deriv bendCap 1 = 0 := by
          have e : bendCap =ᶠ[𝓝 1] fun _ => 0 := by
            filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
            exact bendCap_of_le_abs (le_of_lt (lt_of_lt_of_le hx (le_abs_self x)))
          rw [e.deriv_eq, deriv_const]
        simp [hp, shift, hd]
        norm_num
      · have hp : param r 1 = -1 := by norm_num [param, h]
        have hd : deriv bendCap (-1) = 0 := by
          have e : bendCap =ᶠ[𝓝 (-1)] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < -(1 / 2))] with x hx
            exact bendCap_of_le_abs ((show 1 / 2 ≤ -x by linarith [Set.mem_Iio.1 hx]).trans
              (neg_le_abs x))
          rw [e.deriv_eq, deriv_const]
        simp [hp, shift, hd]
        norm_num
    · have hd := det3_fderiv_cupTube_pos (param_mem r ⟨hs.1, h1⟩)
      rw [fderiv_cupTube_two, fderiv_cupTube_three, CGP.UnitBall.fderiv_cubeTube_three] at hd
      by_contra hc
      push Not at hc
      simp [det3, hc.1, hc.2] at hd
  rw [(hasDerivAt_band r s).deriv, LinearIndependent.pair_iff]
  intro a b hab
  have e1 := congrArg Prod.fst hab
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hab
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hab
  simp at e1 e2 e3
  have ha : a = 0 := by
    rcases hne with h | h
    · rcases e1 with e | e | e
      · exact e
      · exact absurd e (by rcases ribbonSign_cases r with h' | h' <;> simp [h'])
      · exact absurd e h
    · rcases e3 with e | e | e
      · exact e
      · exact absurd e (by rcases ribbonSign_cases r with h' | h' <;> simp [h'])
      · exact absurd e h
  subst ha
  exact ⟨rfl, by simpa using e2⟩

/-- A smooth function that is `1 / √(1 - w²)` for small `w`. -/
def stretchFactor (w : ℝ) : ℝ :=
  (Real.sqrt (1 - w ^ 2 * bendCap w))⁻¹

theorem sq_mul_bendCap_lt (w : ℝ) : w ^ 2 * bendCap w < 1 := by
  rcases le_or_gt (1 / 2) |w| with h | h
  · rw [bendCap_of_le_abs h]
    norm_num
  · have h1 : w ^ 2 < 1 / 4 := by
      obtain ⟨a, b⟩ := abs_lt.1 h
      nlinarith
    nlinarith [bendCap_le_one w, bendCap_nonneg w, sq_nonneg w]

theorem contDiff_stretchFactor : ContDiff ℝ ∞ stretchFactor :=
  (((contDiff_const.sub ((contDiff_id.pow 2).mul contDiff_bendCap))).sqrt
    fun w => (sub_pos.2 (sq_mul_bendCap_lt w)).ne').inv
    fun w => (Real.sqrt_pos.2 (sub_pos.2 (sq_mul_bendCap_lt w))).ne'

theorem stretchFactor_pos (w : ℝ) : 0 < stretchFactor w :=
  inv_pos.2 (Real.sqrt_pos.2 (sub_pos.2 (sq_mul_bendCap_lt w)))

/-- The coordinate across the diameter of a point of the coupon. -/
def across (q : ℝ × ℝ) : ℝ :=
  -(1 / 6) * (q.1 - 1 / 2)

/-- The coordinate along the diameter of a point of the coupon. -/
def along (q : ℝ × ℝ) : ℝ :=
  1 / 4 * (1 - 2 * q.2) * stretchFactor (across q)

/-- The coupon. -/
def square (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cupTube (along q, 0, across q)

theorem contDiff_across : ContDiff ℝ ∞ across := by
  unfold across
  fun_prop

theorem contDiff_along : ContDiff ℝ ∞ along :=
  (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_snd))).mul
    (contDiff_stretchFactor.comp contDiff_across)

theorem contDiff_square : ContDiff ℝ ∞ square :=
  contDiff_cupTube.comp (contDiff_along.prodMk (contDiff_const.prodMk contDiff_across))

theorem square_bounds {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    |across q| ≤ 1 / 12 ∧ |along q| ≤ 13 / 50 ∧
      stretchFactor (across q) * Real.sqrt (1 - across q ^ 2) = 1 := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  have hw : |across q| ≤ 1 / 12 := abs_le.2 ⟨by unfold across; linarith, by unfold across; linarith⟩
  have hcap : bendCap (across q) = 1 := bendCap_of_abs_le (hw.trans (by norm_num))
  have hsq : (across q) ^ 2 ≤ 1 / 144 := by
    obtain ⟨x, y⟩ := abs_le.1 hw
    nlinarith
  have hf : stretchFactor (across q) = (Real.sqrt (1 - across q ^ 2))⁻¹ := by
    rw [stretchFactor, hcap, mul_one]
  have hs : 0 < Real.sqrt (1 - across q ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hs' : 25 / 26 ≤ Real.sqrt (1 - across q ^ 2) :=
    (Real.le_sqrt' (by norm_num)).2 (by linarith)
  refine ⟨hw, ?_, by rw [hf, inv_mul_cancel₀ hs.ne']⟩
  have hf' : stretchFactor (across q) ≤ 26 / 25 := by
    rw [hf]
    calc (Real.sqrt (1 - across q ^ 2))⁻¹ ≤ (25 / 26 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hs'
      _ = 26 / 25 := by norm_num
  rw [along, abs_mul, abs_of_pos (stretchFactor_pos _)]
  have hz : |1 / 4 * (1 - 2 * q.2)| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [stretchFactor_pos (across q), abs_nonneg (1 / 4 * (1 - 2 * q.2))]

theorem square_mem {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((along q, 0, across q) : ℝ × ℝ × ℝ) ∈ tubeDomain := by
  obtain ⟨hw, hu, -⟩ := square_bounds hq
  refine ⟨lt_of_le_of_lt hu (by norm_num), ?_⟩
  obtain ⟨x, y⟩ := abs_le.1 hw
  show (0 : ℝ) ^ 2 + across q ^ 2 < (1 / 8) ^ 2
  nlinarith

theorem square_mem_openCube {q : ℝ × ℝ} (hq : q ∈ unitSquare) : square q ∈ openCube :=
  cubeTube_mem_openCube (mem_tubeDomain_shift (square_mem hq))

theorem square_mem_tubeNhd {q : ℝ × ℝ} (hq : q ∈ unitSquare) : square q ∈ tubeNhd :=
  ⟨_, mem_tubeDomain_shift (square_mem hq), rfl⟩

theorem hasFDerivAt_square (q : ℝ × ℝ) :
    HasFDerivAt square ((fderiv ℝ cupTube (along q, 0, across q)).comp
      ((fderiv ℝ along q).prod ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
        (-(1 / 6 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)))) q := by
  have hw : HasFDerivAt across (-(1 / 6 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const (1 / 2)).const_mul (-(1 / 6 : ℝ))
  exact ((contDiff_cupTube.differentiable (by simp))
    ((along q, 0, across q) : ℝ × ℝ × ℝ)).hasFDerivAt.comp q
    ((((contDiff_along.differentiable (by simp)) q).hasFDerivAt).prodMk
      ((hasFDerivAt_const (0 : ℝ) q).prodMk hw))

theorem fderiv_square (q v : ℝ × ℝ) :
    fderiv ℝ square q v =
      fderiv ℝ cupTube (along q, 0, across q) (fderiv ℝ along q v, 0, -(1 / 6) * v.1) := by
  rw [(hasFDerivAt_square q).fderiv]
  simp

theorem fderiv_along_snd (q : ℝ × ℝ) :
    fderiv ℝ along q (0, 1) = -(1 / 2) * stretchFactor (across q) := by
  have h := ((contDiff_along.differentiable (by simp)) q).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => ((q.1, q.2 + t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) q.1).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).const_add q.2)
  have h1 := h.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h2 : HasDerivAt (along ∘ fun t : ℝ => ((q.1, q.2 + t) : ℝ × ℝ))
      (-(1 / 2) * stretchFactor (across q)) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => 1 / 4 * (1 - 2 * (q.2 + t))) (-(1 / 2)) 0 := by
      refine (((((hasDerivAt_id (0 : ℝ)).const_add q.2).const_mul 2).const_sub 1).const_mul
        (1 / 4)).congr_deriv ?_
      norm_num
    refine (h3.mul_const (stretchFactor (across q))).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun t => by simp [along, across]
  exact h1.unique h2

theorem fderiv_square_snd (q : ℝ × ℝ) :
    fderiv ℝ square q (0, 1) = (-(1 / 2) * stretchFactor (across q)) •
      fderiv ℝ cupTube (along q, 0, across q) (1, 0, 0) := by
  rw [fderiv_square, fderiv_along_snd, ← map_smul]
  simp

theorem square_upward {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ square q (0, 1)).2.2 := by
  obtain ⟨hw, hu, -⟩ := square_bounds hq
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have ht : shift (along q) < 0 := by unfold shift; nlinarith
  have hd : 0 ≤ deriv bendCap (shift (along q)) := by
    have hm : MonotoneOn bendCap (Iic 0) := fun x hx y hy hxy => by
      rw [← bendCap_neg x, ← bendCap_neg y]
      exact antitoneOn_bendCap (mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hy)))
        (mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hx))) (neg_le_neg hxy)
    have h := hm.derivWithin_nonneg (x := shift (along q))
    rwa [derivWithin_of_mem_nhds (Iic_mem_nhds ht)] at h
  rw [fderiv_square_snd, fderiv_cupTube_one, CGP.UnitBall.fderiv_cubeTube_one]
  simp only [Prod.smul_snd, smul_eq_mul]
  have hf := stretchFactor_pos (across q)
  have hN : 0 < 1 + 4 / 5 * along q := by linarith
  have hin : shift (along q) - (1 / 4 + across q) * deriv bendCap (shift (along q)) < 0 := by
    nlinarith
  nlinarith [mul_pos hf (mul_pos hN (neg_pos.2 hin))]

theorem square_immersion {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ square q) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [fderiv_square] at hv
  have h0 := injective_of_det3_pos _ (det3_fderiv_cupTube_pos (square_mem hq))
    (hv.trans (map_zero _).symm)
  simp [Prod.ext_iff] at h0
  obtain ⟨h1, h2⟩ := h0
  have e : v = v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp [h2]) (by simp)
  rw [e, map_smul, fderiv_along_snd] at h1
  simp [(stretchFactor_pos (across q)).ne'] at h1
  exact Prod.ext h2 h1

theorem square_injective {q q' : ℝ × ℝ} (hq : q ∈ unitSquare) (hq' : q' ∈ unitSquare)
    (h : square q = square q') : q = q' := by
  have h' := injOn_cupTube (square_mem hq) (square_mem hq') h
  simp [Prod.ext_iff] at h'
  obtain ⟨h1, h2⟩ := h'
  have ha : q.1 = q'.1 := by unfold across at h2; linarith
  unfold along at h1
  rw [h2] at h1
  have := mul_right_cancel₀ (stretchFactor_pos (across q')).ne' h1
  exact Prod.ext ha (by linarith)

theorem band_ne_band {r r' : Fin 2} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : band r s = band r' s') : r = r' ∧ s = s' := by
  rcases eq_or_lt_of_le hs.2 with h1 | h1 <;> rcases eq_or_lt_of_le hs'.2 with h2 | h2
  · subst h1 h2
    rw [band_one, band_one] at h
    have e := congrArg Prod.fst h
    exact ⟨ribbonSign_injective (by simp at e; linarith), rfl⟩
  · subst h1
    have := (band_mem_openCube r' ⟨hs'.1, h2⟩).2.2
    rw [← h, band_one] at this
    exact absurd this (lt_irrefl _)
  · subst h2
    have := (band_mem_openCube r ⟨hs.1, h1⟩).2.2
    rw [h, band_one] at this
    exact absurd this (lt_irrefl _)
  · have e : param r s = param r' s' := congrArg Prod.fst
      (injOn_cupTube (param_mem r ⟨hs.1, h1⟩) (param_mem r' ⟨hs'.1, h2⟩) h)
    have ea := congrArg abs e
    rw [abs_param r hs.1, abs_param r' hs'.1] at ea
    have hse : s = s' := by linarith
    subst hse
    refine ⟨ribbonSign_injective ?_, rfl⟩
    exact mul_right_cancel₀ (by linarith [hs.1] : (1 / 4 + 3 / 4 * s) ≠ 0) e

theorem band_eq_square {r : Fin 2} {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : band r s = square q) :
    s = 0 ∧ q.2 = level (decide (r = 1)) := by
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · subst h1
    have := (square_mem_openCube hq).2.2
    rw [← h, band_one] at this
    exact absurd this (lt_irrefl _)
  · have e := injOn_cupTube (param_mem r ⟨hs.1, h1⟩) (square_mem hq) h
    simp [Prod.ext_iff] at e
    obtain ⟨e1, e2⟩ := e
    have hf : stretchFactor (across q) = 1 := by rw [← e2]; simp [stretchFactor]
    rw [along, hf, mul_one] at e1
    obtain ⟨-, b0, b1⟩ := hq
    fin_cases r <;> simp [param, ribbonSign, level] at e1 ⊢ <;> constructor <;> linarith [hs.1]

/-- The graph of two bands that end at one coupon: the first at its bottom and the second at its
top base, both directed towards it. -/
abbrev arcGraph : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir _ := false
  annular _ := false
  legs _ top := if top then [((1 : Fin 2), false)] else [((0 : Fin 2), false)]
  legs_nodup _ top := by cases top <;> simp
  legs_disjoint c top c' top' h := by
    cases top <;> cases top' <;> simp_all [Subsingleton.elim c c']
  annular_not_leg r e c top h := absurd h (by simp)

theorem isFree_arcGraph (b : Fin arcGraph.ribbons × Bool) : arcGraph.IsFree b ↔ b.2 = true := by
  obtain ⟨r, e⟩ := b
  constructor
  · rintro ⟨-, h⟩
    cases e
    · refine absurd ?_ (h (0 : Fin 1) (decide ((r : Fin 2) = 1)))
      revert r
      show ∀ r : Fin 2, _
      intro r
      fin_cases r <;> simp [arcGraph]
    · rfl
  · rintro rfl
    exact ⟨rfl, fun c top h => by cases top <;> simp at h⟩

variable {C : Type u}

/-- The end of a ribbon on the top face. -/
def topPoint (c : Fin 2 → C) (r : Fin 2) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((1 / 2 - ribbonSign r / 4, 1 / 2), (0, 1), c r, false)

/-- The two ends on the top face. -/
def topPoints (c : Fin 2 → C) : Boundary C where
  pts := range (topPoint c)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨r, rfl⟩
    rcases ribbonSign_cases r with h | h <;>
      simp only [topPoint, h, openSquare, mem_prod, mem_Ioo] <;> norm_num
  framing_ne_zero := by
    rintro _ ⟨r, rfl⟩
    simp [topPoint]
  position_injective := by
    rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ h
    simp [topPoint] at h
    rw [ribbonSign_injective (a₁ := r) (a₂ := r') (by linarith)]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The drawing: the bands coloured by `c 0` and `c 1`, the coupon by `e`. -/
def arcDiagram (c : Fin 2 → C) (e : c 0 ⟶ (c 1)ᘁ) :
    Diagram (Boundary.empty : Boundary C) (topPoints c) where
  graph := arcGraph
  colouring := ⟨c, fun _ => e⟩
  strand := band
  framing _ _ := (0, 1, 0)
  plaque _ := square
  boundary_covered top a ha := by
    cases top
    · simp [Boundary.empty] at ha
    · obtain ⟨r, rfl⟩ := ha
      exact ⟨(r, true), (isFree_arcGraph _).2 rfl, band_one r⟩
  plaque_upward _ q hq := square_upward hq
  strand_contDiff := contDiff_band
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := contDiff_square
  framing_independent r s hs := band_independent r hs
  plaque_immersion _ q hq := square_immersion hq
  annular_periodic r hr := absurd hr (by simp)
  strand_injective r r' s s' hs hs' h := 
    ⟨(band_ne_band hs hs' h).1, Or.inl (band_ne_band hs hs' h).2⟩
  plaque_injective c' c'' q q' hq hq' h :=
    ⟨Subsingleton.elim (α := Fin 1) c' c'', square_injective hq hq' h⟩
  strand_plaque r c' s q hs hq h := by
    obtain ⟨h1, h2⟩ := band_eq_square hs hq h
    refine ⟨false, decide ((r : Fin 2) = 1), ?_, by simpa [level] using h1, h2⟩
    revert h2
    revert h
    revert r
    show ∀ r : Fin 2, _
    intro r _ _
    fin_cases r <;> simp [arcGraph]
  legs_attached c' top := by
    refine ⟨[1 / 2], List.Pairwise.sortedLT (List.pairwise_singleton _ _), by simp; norm_num, ?_⟩
    have hp : ∀ b : ℝ, (1 / 2, b) ∈ univ := fun b => trivial
    have hacross : ∀ b : ℝ, across (1 / 2, b) = 0 := fun b => by simp [across]
    have hf : stretchFactor 0 = 1 := by simp [stretchFactor]
    have halong : ∀ b : ℝ, along (1 / 2, b) = 1 / 4 * (1 - 2 * b) := fun b => by
      rw [along, hacross, hf, mul_one]
    have key : ∀ (r : Fin 2) (t : Bool), ribbonSign r = (if t then -1 else 1) →
        IsLegAt (band r) (fun _ => (0, 1, 0)) square false t (1 / 2) := by
      intro r t hr
      have hpt : (along (1 / 2, level t), (0 : ℝ), across (1 / 2, level t)) =
          ((param r 0, 0, 0) : ℝ × ℝ × ℝ) := by
        rw [halong, hacross]
        cases t <;> simp [param, hr, level] <;> norm_num
      refine ⟨?_, ⟨0, 3 / 2, by norm_num, ?_⟩, ?_⟩
      · show band r (level false) = square (1 / 2, level t)
        rw [square, hpt]
        simp [band, level]
      · rw [fderiv_square_snd, hpt, hacross, hf,
          show deriv (band r) (level false) = _ from (hasDerivAt_band r _).deriv]
        simp [level, outward, smul_smul, hr]
        cases t <;> simp <;> norm_num
      · show 0 < det3 _ _ ((0, 1, 0) : ℝ × ℝ × ℝ)
        rw [fderiv_square_snd, fderiv_square, hpt, hacross, hf]
        have hmem : ((param r 0, 0, 0) : ℝ × ℝ × ℝ) ∈ tubeDomain := param_mem r (by simp)
        have hd := det3_fderiv_cupTube_pos hmem
        rw [fderiv_cupTube_two] at hd
        generalize fderiv ℝ along (1 / 2, level t) (1, 0) = α
        have hlin : fderiv ℝ cupTube (param r 0, 0, 0) (α, 0, -(1 / 6) * 1) =
            α • fderiv ℝ cupTube (param r 0, 0, 0) (1, 0, 0) +
              (-(1 / 6) : ℝ) • fderiv ℝ cupTube (param r 0, 0, 0) (0, 0, 1) := by
          rw [← map_smul, ← map_smul, ← map_add]
          simp
        rw [hlin]
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at hd ⊢
        linarith
    cases top
    · exact List.Forall₂.cons (key 0 false (by simp [ribbonSign])) List.Forall₂.nil
    · exact List.Forall₂.cons (key 1 true (by simp [ribbonSign])) List.Forall₂.nil
  strand_mem_openCube r s hs h := by
    have h1 : s ≠ 1 := h true ((isFree_arcGraph (r, true)).2 rfl)
    exact band_mem_openCube r ⟨hs.1, lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube _ q hq := square_mem_openCube hq
  free_end b hb := by
    obtain ⟨r, e'⟩ := b
    obtain rfl : e' = true := (isFree_arcGraph _).1 hb
    refine ⟨true, topPoint c r, mem_range_self (f := topPoint c) r, rfl, rfl, band_one r, rfl, ?_⟩
    have h1 : Ioi (4 / 5 : ℝ) ∈ 𝓝[Icc 0 1] (1 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hs'
    rw [band_of_ge r (le_of_lt hs) hs'.2]
    exact ⟨rfl, rfl, rfl⟩

end DefectTQFT.ArcBall

end
