import Canon.CobordismGeneral.Generation.Proofs.Exports.ExchangeModels
import Canon.CobordismGeneral.Values.Proofs.LowerUnits.PlanarConfigurations

/-!
# The row of a birth in the exchange without critical points

At an end `ε` of the exchange and in the sheared first time `a`, the planar function below the
middle row and on the side of the birth is `ε` times the positive factor `a` times the height over
a parabola.  The factor moves to one and then the shear away, always without critical points, so
with the function these give regular models on every plane grid whose strips are those of the row.

## Main definitions

* `CobordismGeneral.Values.birthProfile ε u s`: the function.
* `CobordismGeneral.Values.IsBirthPlane ε D`: the strips of the row of a birth.

## Main results

* `CobordismGeneral.Values.birthProfile_exchange`: the start is the function of the exchange.
* `CobordismGeneral.Values.isRegularModel_birthProfile`: the models.
-/

open Set Canon Canon.Bordism CobordismLow
open CobordismGeneral.Generation CobordismGeneral.Sites.ExchangePlane
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Values

/-- The height over the parabola of the birth. -/
def birthHeight (a b : ℝ) : ℝ := b + a - a ^ 2

/-- The positive factor of the height, moving to one. -/
def birthFactor (u a : ℝ) : ℝ := (1 - u) * a + u

variable {P : Type} [TopologicalSpace P]

/-- **The function of the row of a birth**, with the factor and the shear as parameters. -/
def birthProfile (ε : ℝ) (u s : C(P, ℝ)) (z : Coord 2 × P) : ℝ :=
  ε * (birthFactor (u z.2) (ε * z.1 0 - s z.2 * z.1 1) *
    birthHeight (ε * z.1 0 - s z.2 * z.1 1) (z.1 1))

variable {ε : ℝ} {u s : C(P, ℝ)}

/-- The start is the planar function of the exchange. -/
theorem birthProfile_exchange (hε : ε = 1 ∨ ε = -1) {σ : C(P, ℝ)} (z : Coord 2 × P)
    (hu : u z.2 = 0) (hs : s z.2 = 3 / 16) (hσ : σ z.2 = ε) :
    birthProfile ε u s z = exchangeProfile σ z := by
  rcases hε with rfl | rfl <;>
    simp only [birthProfile, birthFactor, birthHeight, exchangeProfile, sheared, time, hu, hs,
      hσ] <;> ring

/-- The function is smooth along fibres. -/
theorem isSmoothAlongFibres_birthProfile (ε : ℝ) (u s : C(P, ℝ)) :
    IsSmoothAlongFibres (birthProfile ε u s) univ :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : Coord 2 × (ℝ × ℝ) ↦ ε * (birthFactor x.2.1 (ε * x.1 0 - x.2.2 * x.1 1) *
      birthHeight (ε * x.1 0 - x.2.2 * x.1 1) (x.1 1)))
    (by unfold birthFactor birthHeight; fun_prop) (φ := fun p ↦ (u p, s p))
    (u.continuous.prodMk s.continuous) univ

/-- Its partial derivatives. -/
theorem fibreDeriv_birthProfile (p : P) (z w : Coord 2) :
    fibreDeriv (birthProfile ε u s) (z, p) w =
      ε * ((1 - u p) * birthHeight (ε * z 0 - s p * z 1) (z 1) +
          birthFactor (u p) (ε * z 0 - s p * z 1) * (1 - 2 * (ε * z 0 - s p * z 1))) *
          (ε * w 0 - s p * w 1) +
        ε * birthFactor (u p) (ε * z 0 - s p * z 1) * w 1 := by
  let π : Fin 2 → Coord 2 →L[ℝ] ℝ := ContinuousLinearMap.proj
  have ha : HasFDerivAt (fun v : Coord 2 ↦ ε * v 0 - s p * v 1) (ε • π 0 - s p • π 1) z :=
    ((π 0).hasFDerivAt.const_mul ε).sub ((π 1).hasFDerivAt.const_mul (s p))
  have hF : HasFDerivAt (fun v : Coord 2 ↦ birthFactor (u p) (ε * v 0 - s p * v 1))
      ((1 - u p) • (ε • π 0 - s p • π 1)) z :=
    (ha.const_mul (1 - u p)).add_const (u p)
  have hG : HasFDerivAt (fun v : Coord 2 ↦ birthHeight (ε * v 0 - s p * v 1) (v 1))
      (π 1 + (ε • π 0 - s p • π 1) - (2 * (ε * z 0 - s p * z 1)) • (ε • π 0 - s p • π 1)) z := by
    refine (((π 1).hasFDerivAt.add ha).sub (ha.pow 2)).congr_fderiv ?_
    simp
  have h := (hF.mul hG).const_mul ε
  rw [fibreDeriv, show fderiv ℝ (fun v ↦ birthProfile ε u s (v, p)) z = _ from h.fderiv]
  simp [π]
  ring

/-- The strips of a plane grid over the row of a birth at the end `ε`: the cut at the origin and the
outer end on the side `ε`, the cut between them only over the row next to the middle, and the two
rows below. -/
structure IsBirthPlane (ε : ℝ) {m : Fin 2 → ℕ} (D : MovingGrid P m) : Prop where
  /-- The span lies below the middle on the side of the birth. -/
  span : ∀ p t, t ∈ D.span p →
    ε * t 0 ∈ Icc (-(1 / 1024)) (9 / 2) ∧ t 1 ∈ Icc (-2) (-(1 / 32))
  /-- The strips across the first direction. -/
  first : ∀ y p t, t ∈ D.span p → t 0 ∈ Icc (D.lo 0 y p) (D.hi 0 y p) →
    ε * t 0 ≤ 1 / 1024 ∨ 7 / 2 ≤ ε * t 0 ∨
      ε * t 0 ∈ Icc (13 / 32 : ℝ) (7 / 16) ∧ -(1 / 16) ≤ t 1
  /-- The strips across the second. -/
  second : ∀ y p t, t ∈ D.span p → t 1 ∈ Icc (D.lo 1 y p) (D.hi 1 y p) →
    t 1 ≤ -1 ∨ -(1 / 16) ≤ t 1

/-- Beside the cut at the origin the height is negative and the factor bounded below. -/
theorem birth_cut_bounds {x b σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 16))
    (hx : x ∈ Icc (-(1 / 1024)) (1 / 1024)) (hb : b ≤ -(1 / 32)) :
    birthHeight (x - σ * b) b ≤ -(25 / 1024) := by
  obtain ⟨h₀, h₁⟩ := hσ
  unfold birthHeight
  nlinarith [sq_nonneg (x - σ * b), hx.2]

/-- On the cut between, over the row next to the middle, it is positive. -/
theorem birth_middle_bounds {a b : ℝ} (ha : a ∈ Icc (13 / 32 : ℝ) (1 / 2))
    (hb : -(1 / 16) ≤ b) : 17 / 100 ≤ birthHeight a b := by
  unfold birthHeight
  nlinarith [mul_nonneg (sub_nonneg.2 ha.1) (sub_nonneg.2 ha.2)]

/-- At the outer end it is negative. -/
theorem birth_end_bounds {a b : ℝ} (ha : 7 / 2 ≤ a) (hb : b ≤ 0) :
    birthHeight a b ≤ -8 := by
  unfold birthHeight
  nlinarith [mul_le_mul ha (show (5 : ℝ) / 2 ≤ a - 1 by linarith) (by norm_num) (by linarith)]

/-- With the shear, values critical in the first direction on the two rows are away from zero. -/
theorem birth_critical_bounds {u a b : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : 5 / 1024 ≤ a)
    (hrow : b ≤ -1 ∧ 3 / 16 - 1 / 1024 ≤ a ∨ -(1 / 16) ≤ b ∧ b ≤ -(1 / 32))
    (hd : (1 - u) * birthHeight a b + birthFactor u a * (1 - 2 * a) = 0) :
    1 / 10000 < |birthFactor u a * birthHeight a b| := by
  obtain ⟨h₀, h₁⟩ := hu
  rw [abs_mul]
  have hφ : 0 ≤ birthFactor u a := by
    unfold birthFactor
    nlinarith
  have hφu : u ≤ birthFactor u a := by
    unfold birthFactor
    nlinarith
  have hφa : min a 1 ≤ birthFactor u a := by
    unfold birthFactor
    rcases le_total a 1 with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  rw [abs_of_nonneg hφ]
  have hG := abs_nonneg (birthHeight a b)
  rcases hrow with ⟨hb, ha'⟩ | ⟨hb, hb'⟩
  · have hneg : birthHeight a b ≤ -(3 / 4) := by
      unfold birthHeight
      nlinarith [sq_nonneg (2 * a - 1)]
    rw [abs_of_nonpos (by linarith)]
    have : 1 / 8 ≤ birthFactor u a := le_trans (le_min (by linarith) (by norm_num)) hφa
    nlinarith
  · by_contra hle
    rw [not_lt] at hle
    have hsmall : |birthHeight a b| ≤ 21 / 1024 := by
      have hmin : 5 / 1024 ≤ birthFactor u a := le_trans (le_min ha (by norm_num)) hφa
      nlinarith
    obtain ⟨hG₁, hG₂⟩ := abs_le.1 hsmall
    have hend : a ≤ 1 / 10 ∨ 9 / 10 ≤ a := by
      by_contra h
      rw [not_or, not_le, not_le] at h
      unfold birthHeight at hG₂
      nlinarith [mul_pos (sub_pos.2 h.1) (sub_pos.2 h.2)]
    rcases hend with hl | hr
    · rw [min_eq_left (by linarith : a ≤ 1)] at hφa
      have hneg : birthHeight a b ≤ 0 := by
        by_contra h
        rw [not_le] at h
        nlinarith [mul_nonneg (sub_nonneg.2 h₁) h.le]
      rw [abs_of_nonpos hneg] at hle hsmall
      have hkey : 4 / 5 * birthFactor u a ≤ -birthHeight a b := by nlinarith
      have ha₂ : 1 / 32 - a ≤ -birthHeight a b := by
        unfold birthHeight
        nlinarith
      have hbig : 1 / 80 ≤ -birthHeight a b := by nlinarith
      have hφs : birthFactor u a ≤ 1 / 125 := by nlinarith
      have : 23 / 1000 ≤ -birthHeight a b := by linarith
      linarith
    · have hφ9 : 9 / 10 ≤ birthFactor u a := le_trans (le_min hr (by norm_num)) hφa
      have habs : |birthHeight a b| ≤ 1 / 8000 := by nlinarith
      obtain ⟨hl', hu'⟩ := abs_le.1 habs
      nlinarith [mul_le_mul_of_nonneg_left hu' (sub_nonneg.2 h₁)]

/-- Without the factor and with any shear they are away from the larger window. -/
theorem birth_critical_bounds_one {a b : ℝ} (hrow : b ≤ -1 ∨ -(1 / 16) ≤ b)
    (hd : 1 - 2 * a = 0) : 1 / 100 < |birthHeight a b| := by
  obtain rfl : a = 1 / 2 := by linarith
  unfold birthHeight
  rcases hrow with h | h
  · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · exact lt_of_lt_of_le (by norm_num; linarith) (le_abs_self _)

/-- Far out in a lower direction the square exceeds the function by more than the window. -/
theorem birthProfile_add_le_sq (hεa : |ε| = 1) {p : P} {z : Coord 2}
    (hz : ε * z 0 ∈ Icc (-(1 / 1024)) (9 / 2) ∧ z 1 ∈ Icc (-2) (-(1 / 32))) {w R x : ℝ}
    (h : s p = 3 / 16 ∧ u p ∈ Icc (0 : ℝ) 1 ∧ w = 1 / 10000 ∧ R = 20 ∨
      u p = 1 ∧ s p ∈ Icc (0 : ℝ) (3 / 16) ∧ w = 1 / 100 ∧ R = 7)
    (hR : R ≤ |x|) : birthProfile ε u s (z, p) + w ≤ x ^ 2 := by
  obtain ⟨⟨hx₁, hx₂⟩, hb₁, hb₂⟩ := hz
  have hq : birthProfile ε u s (z, p) ≤ |birthFactor (u p) (ε * z 0 - s p * z 1)| *
      |birthHeight (ε * z 0 - s p * z 1) (z 1)| := by
    refine (le_abs_self _).trans ?_
    rw [birthProfile, abs_mul, abs_mul, hεa, one_mul]
  have hsx : ∀ σ ∈ Icc (0 : ℝ) (3 / 16),
      ε * z 0 - σ * z 1 ∈ Icc (-(1 / 1024)) 5 := fun σ hσ ↦ by
    constructor <;> nlinarith [hσ.1, hσ.2]
  have hh : ∀ a ∈ Icc (-(1 / 1024) : ℝ) 5, |birthHeight a (z 1)| ≤ 33 := fun a ha ↦ by
    unfold birthHeight
    rw [abs_le]
    constructor <;> nlinarith [ha.1, ha.2]
  have hsq : R * R ≤ x ^ 2 := by
    rw [← sq_abs x, sq]
    rcases h with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;>
      exact mul_self_le_mul_self (by norm_num) hR
  rcases h with ⟨hs, hu, rfl, rfl⟩ | ⟨hu, hs, rfl, rfl⟩
  · have ha := hsx (s p) (by rw [hs]; norm_num)
    have hf : |birthFactor (u p) (ε * z 0 - s p * z 1)| ≤ 5 := by
      unfold birthFactor
      rw [abs_le]
      constructor <;> nlinarith [hu.1, hu.2, ha.1, ha.2]
    nlinarith [mul_le_mul hf (hh _ ha) (abs_nonneg _) (by norm_num)]
  · rw [show birthFactor (u p) (ε * z 0 - s p * z 1) = 1 by simp [birthFactor, hu], abs_one,
      one_mul] at hq
    linarith [hh _ (hsx (s p) hs)]

/-- On the strips across the first direction the values avoid the window. -/
theorem window_lt_abs_of_first {p : P} {z : Coord 2}
    (hz : ε * z 0 ∈ Icc (-(1 / 1024)) (9 / 2) ∧ z 1 ∈ Icc (-2) (-(1 / 32)))
    (hfirst : ε * z 0 ≤ 1 / 1024 ∨ 7 / 2 ≤ ε * z 0 ∨
      ε * z 0 ∈ Icc (13 / 32 : ℝ) (7 / 16) ∧ -(1 / 16) ≤ z 1) {w R : ℝ}
    (h : s p = 3 / 16 ∧ u p ∈ Icc (0 : ℝ) 1 ∧ w = 1 / 10000 ∧ R = 20 ∨
      u p = 1 ∧ s p ∈ Icc (0 : ℝ) (3 / 16) ∧ w = 1 / 100 ∧ R = 7) :
    w < |birthFactor (u p) (ε * z 0 - s p * z 1) *
      birthHeight (ε * z 0 - s p * z 1) (z 1)| := by
  obtain ⟨⟨hx₁, hx₂⟩, hb₁, hb₂⟩ := hz
  have hσ : s p ∈ Icc (0 : ℝ) (3 / 16) := by
    rcases h with ⟨e, -⟩ | ⟨-, e, -⟩
    · rw [e]; norm_num
    · exact e
  have hG : 1 / 100 < |birthHeight (ε * z 0 - s p * z 1) (z 1)| := by
    rcases hfirst with h' | h' | ⟨h', hb⟩
    · exact lt_of_lt_of_le (by linarith [birth_cut_bounds hσ ⟨hx₁, h'⟩ hb₂]) (neg_le_abs _)
    · exact lt_of_lt_of_le (by
        linarith [birth_end_bounds (a := ε * z 0 - s p * z 1) (b := z 1)
          (by nlinarith [hσ.1]) (by linarith)]) (neg_le_abs _)
    · exact lt_of_lt_of_le (by
        linarith [birth_middle_bounds (a := ε * z 0 - s p * z 1) (b := z 1)
          ⟨by nlinarith [hσ.1, h'.1], by nlinarith [hσ.2, h'.2]⟩ hb]) (le_abs_self _)
  rcases h with ⟨hs, hu, rfl, rfl⟩ | ⟨hu, -, rfl, rfl⟩
  · rw [abs_mul]
    have ha : 5 / 1024 ≤ ε * z 0 - s p * z 1 := by rw [hs]; linarith
    have hf : 5 / 1024 ≤ |birthFactor (u p) (ε * z 0 - s p * z 1)| := by
      refine le_trans ?_ (le_abs_self _)
      unfold birthFactor
      nlinarith [hu.1, hu.2]
    rcases hfirst with h' | h' | ⟨h', hb⟩
    · have h25 := birth_cut_bounds hσ ⟨hx₁, h'⟩ hb₂
      nlinarith [mul_le_mul hf ((show (25 : ℝ) / 1024 ≤
        -birthHeight (ε * z 0 - s p * z 1) (z 1) by linarith).trans (neg_le_abs _))
        (by norm_num) (abs_nonneg _)]
    · have h8 := birth_end_bounds (a := ε * z 0 - s p * z 1) (b := z 1)
        (by nlinarith [hσ.1]) (by linarith)
      nlinarith [mul_le_mul hf ((show (8 : ℝ) ≤
        -birthHeight (ε * z 0 - s p * z 1) (z 1) by linarith).trans (neg_le_abs _))
        (by norm_num) (abs_nonneg _)]
    · have h17 := birth_middle_bounds (a := ε * z 0 - s p * z 1) (b := z 1)
        ⟨by nlinarith [hσ.1, h'.1], by nlinarith [hσ.2, h'.2]⟩ hb
      nlinarith [mul_le_mul hf (h17.trans (le_abs_self _))
        (by norm_num) (abs_nonneg _)]
  · simpa [birthFactor, hu] using hG

variable {j c : ℕ} {B : C(P, FramingSpace (c + 2) (j + 3))} {m : Fin (j + 3) → ℕ}
  {m' : Fin 2 → ℕ} {D : MovingGrid P m} {D₀ : MovingGrid P m'}

/-- **The models of the row of a birth.**  The window of the last time is small while the factor
moves, and then the lower directions far out enough. -/
theorem isRegularModel_birthProfile (hε : ε = 1 ∨ ε = -1) (hc : c ≤ j + 1)
    (hplane : ∀ (i : Fin (j + 3)) (r : Fin 2), (i : ℕ) = j + r →
      (∀ p, D.lo i 0 p = D₀.lo r 0 p ∧ D.hi i (Fin.last _) p = D₀.hi r (Fin.last _) p) ∧
        ∀ y, ∃ x, ∀ p, D.lo i y p = D₀.lo r x p ∧ D.hi i y p = D₀.hi r x p)
    (hD₀ : IsBirthPlane ε D₀)
    (hstage : ∀ p, ∃ w R : ℝ,
      (s p = 3 / 16 ∧ u p ∈ Icc (0 : ℝ) 1 ∧ w = 1 / 10000 ∧ R = 20 ∨
        u p = 1 ∧ s p ∈ Icc (0 : ℝ) (3 / 16) ∧ w = 1 / 100 ∧ R = 7) ∧
      (-w ≤ D.lo (Fin.last (j + 2)) 0 p ∧ D.hi (Fin.last (j + 2)) (Fin.last _) p ≤ w) ∧
      ∀ i : Fin (j + 3), (i : ℕ) < j → ∀ y, ∀ x ∈ Icc (D.lo i y p) (D.hi i y p), R ≤ |x|) :
    IsRegularModel D (birthProfile ε u s) B := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hspan : ∀ p, ∀ z ∈ planeSpan D p, z ∈ D₀.span p := fun p z hz r ↦ by
    obtain ⟨h₁, h₂⟩ := (hplane (planeDir j r).castSucc r rfl).1 p
    exact ⟨h₁ ▸ (hz r).1, h₂ ▸ (hz r).2⟩
  -- the sheared first time is positive and the factor with it
  have hpos : ∀ p, ∀ z ∈ planeSpan D p, 0 < birthFactor (u p) (ε * z 0 - s p * z 1) := by
    intro p z hz
    obtain ⟨⟨hx, -⟩, -, hb⟩ := hD₀.span p z (hspan p z hz)
    obtain ⟨w, R, ⟨hs, hu, -, -⟩ | ⟨hu, -, -, -⟩, -⟩ := hstage p
    · have ha : 0 < ε * z 0 - s p * z 1 := by rw [hs]; linarith
      unfold birthFactor
      rcases hu.1.eq_or_lt with e | e
      · rw [← e]; linarith
      · nlinarith [hu.2]
    · simp [birthFactor, hu]
  have hout : ∀ p, ∀ z, ∀ w, -w ≤ D.lo (Fin.last (j + 2)) 0 p →
      D.hi (Fin.last (j + 2)) (Fin.last _) p ≤ w →
      w < |birthFactor (u p) (ε * z 0 - s p * z 1) *
          birthHeight (ε * z 0 - s p * z 1) (z 1)| →
      birthProfile ε u s (z, p) ∉ lastSpan D p := fun p z w hlo hhi h hI ↦ by
    have hq : |birthProfile ε u s (z, p)| < w :=
      abs_lt.2 ⟨hlo.trans_lt hI.1, hI.2.trans_le hhi⟩
    rw [birthProfile, abs_mul, hεa, one_mul] at hq
    linarith
  refine
    { smooth := isSmoothAlongFibres_birthProfile ε u s
      le := hc
      untimed := fun i hi y p h0 ↦ ?_
      timed := fun i hi _ y p z hz x hx ↦ ?_
      first_plane := fun y p z hz hy ↦ ?_
      second_plane := fun y p z hz hy hd ↦ ?_
      critical := fun y p z hz hd ↦ ?_
      ne_zero := fun p z hz hd ↦ ?_ }
  · obtain ⟨w, R, h, -, hfar⟩ := hstage p
    have := hfar i.castSucc (by simp; omega) y 0 h0
    rcases h with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> norm_num at this
  · obtain ⟨w, R, h, ⟨hlo, -⟩, hfar⟩ := hstage p
    linarith [birthProfile_add_le_sq hεa (hD₀.span p z (hspan p z hz)) h
      (hfar i.castSucc (by simpa using hi) y x hx)]
  · obtain ⟨x, hx⟩ := (hplane (planeDir j 0).castSucc 0 rfl).2 y
    rw [(hx p).1, (hx p).2] at hy
    obtain ⟨w, R, h, ⟨hlo, hhi⟩, -⟩ := hstage p
    exact hout p z w hlo hhi (window_lt_abs_of_first (hD₀.span p z (hspan p z hz))
      (hD₀.first x p z (hspan p z hz) hy) h)
  · obtain ⟨x, hx⟩ := (hplane (planeDir j 1).castSucc 1 rfl).2 y
    rw [(hx p).1, (hx p).2] at hy
    have hrow := hD₀.second x p z (hspan p z hz) hy
    obtain ⟨⟨hx₁, -⟩, -, hb₂⟩ := hD₀.span p z (hspan p z hz)
    rw [fibreDeriv_birthProfile] at hd
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0), mul_zero,
      mul_one, sub_zero, add_zero] at hd
    rw [mul_right_comm, hε2, one_mul] at hd
    obtain ⟨w, R, h, ⟨hlo, hhi⟩, -⟩ := hstage p
    refine hout p z w hlo hhi ?_
    rcases h with ⟨hs, hu, rfl, -⟩ | ⟨hu, -, rfl, -⟩
    · refine birth_critical_bounds hu (by rw [hs]; linarith)
        (hrow.imp (fun h ↦ ⟨h, by rw [hs]; linarith⟩) fun h ↦ ⟨h, hb₂⟩) hd
    · simp only [birthFactor, hu, sub_self, zero_mul, zero_add, one_mul] at hd ⊢
      exact birth_critical_bounds_one hrow hd
  all_goals
    have h := congrArg (fun L : Coord 2 →L[ℝ] ℝ ↦ L ![ε * s p, 1]) hd
    simp only [fibreDeriv_birthProfile, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_apply, mul_one, ← mul_assoc, hε2, one_mul, sub_self, mul_zero,
      zero_add, mul_eq_zero] at h
    rcases h with h | h
    · simp [h] at hε2
    · exact absurd h (hpos p z hz).ne'

end CobordismGeneral.Values

end
