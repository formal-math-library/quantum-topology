import Canon.CobordismGeneral.Generation.Proofs.Exports.StripGrid
import Canon.CobordismGeneral.Generation.Proofs.Exports.SaddleFamily
import Canon.Lemmas.CobordismGeneral.Sites.ExchangePlane

/-!
# Planar models of the exchange

The sheared planar function of the exchange of two cancellations, with a parameter in `[-1, 1]`,
lives on one grid: two ends and two cuts across the first direction, the cuts moving with the
parameter, and four strips across the second, three rows.  A choice of vertices of this grid gives
a planar model as soon as inner strips are used only at the ends `±1` of the parameter and each cut
only over rows where the function avoids the window.  On the box around the saddle the function
deforms to a difference of squares, with no other critical point.

## Main definitions

* `CobordismGeneral.Generation.exchangeProfile σ`, `bentProfile ε τ`: the planar functions.
* `CobordismGeneral.Generation.exchangeGrid σ`: the grid.
* `CobordismGeneral.Generation.IsCutAt`: the rows over which a cut may be used.

## Main results

* `CobordismGeneral.Generation.isPlanarModel_exchangeFace`: the models on choices of vertices.
* `CobordismGeneral.Generation.bentProfile_eq_zero_of_critical`: the deformation has no critical
  point over a box but the origin.
-/

open Set Function Canon Canon.Bordism CobordismLow CobordismGeneral.Sites
  CobordismGeneral.Sites.ExchangePlane
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Generation

/-- Four intervals, the last repeated at all later vertices. -/
def Strips.four (a b : Fin 4 → ℝ) (h : ∀ y, a y < b y) (ha : Monotone a) (hb : Monotone b) :
    Strips where
  lo y := a ⟨min y 3, by omega⟩
  hi y := b ⟨min y 3, by omega⟩
  lo_lt_hi y := h _
  monotone_lo _ _ e := ha (Fin.le_def.2 (min_le_min_right 3 e))
  monotone_hi _ _ e := hb (Fin.le_def.2 (min_le_min_right 3 e))

/-- The ends and the cuts at the parameter `-1`. -/
def leftCuts : Strips :=
  .four ![-(9 / 2), -(7 / 16), -(1 / 1024), 7 / 2] ![-(7 / 2), -(13 / 32), 1 / 1024, 9 / 2]
    (fun y ↦ by fin_cases y <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)

/-- The ends and the cuts at the parameter `1`. -/
def rightCuts : Strips :=
  .four ![-(9 / 2), -(1 / 1024), 13 / 32, 7 / 2] ![-(7 / 2), 1 / 1024, 7 / 16, 9 / 2]
    (fun y ↦ by fin_cases y <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)

/-- The strips of the three rows. -/
def exchangeRows : Strips :=
  .four ![-2, -(1 / 16), 1 / 32, 1] ![-1, -(1 / 32), 1 / 16, 2]
    (fun y ↦ by fin_cases y <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)

variable {j c : ℕ} {P : Type} [TopologicalSpace P] (k : Fin (j + 3) → ℕ) {σ τ : C(P, ℝ)}

/-- **The grid of the exchange.** -/
def exchangeGrid (σ : C(P, ℝ)) (hσ : ∀ p, |σ p| ≤ 1) : MovingGrid P k :=
  stripGrid k leftCuts rightCuts exchangeRows σ hσ

variable {k} {hσ : ∀ p, |σ p| ≤ 1} {p : P}

/-- A point of a strip across the first direction: an end or one of the two moving cuts. -/
theorem mem_exchangeGrid_first {y : Fin (k (planeDir j 0).castSucc + 1)} {x : ℝ}
    (hx : x ∈ Icc ((exchangeGrid k σ hσ).lo _ y p) ((exchangeGrid k σ hσ).hi _ y p)) :
    7 / 2 ≤ |x| ∨
      (y : ℕ) = 1 ∧ x ∈ Icc ((1 - σ p) / 2 * (-(7 / 16)) + (1 + σ p) / 2 * (-(1 / 1024)))
          ((1 - σ p) / 2 * (-(13 / 32)) + (1 + σ p) / 2 * (1 / 1024)) ∨
      (y : ℕ) = 2 ∧ x ∈ Icc ((1 - σ p) / 2 * (-(1 / 1024)) + (1 + σ p) / 2 * (13 / 32))
          ((1 - σ p) / 2 * (1 / 1024) + (1 + σ p) / 2 * (7 / 16)) := by
  simp only [exchangeGrid, stripGrid, ContinuousMap.coe_mk, directionStrips_planeDir_zero,
    leftCuts, rightCuts, Strips.four, mem_Icc] at hx
  obtain ⟨y, hy⟩ := y
  match y with
  | 0 =>
    simp only [min_eq_left (Nat.zero_le 3)] at hx
    norm_num at hx
    exact Or.inl (le_abs.2 (Or.inr (by linarith [hx.2])))
  | 1 =>
    simp only [min_eq_left (show 1 ≤ 3 by omega)] at hx
    norm_num at hx
    exact Or.inr (Or.inl ⟨rfl, by constructor <;> linarith [hx.1, hx.2]⟩)
  | 2 =>
    simp only [min_eq_left (show 2 ≤ 3 by omega)] at hx
    norm_num at hx
    exact Or.inr (Or.inr ⟨rfl, by constructor <;> linarith [hx.1, hx.2]⟩)
  | y + 3 =>
    simp only [min_eq_right (show 3 ≤ y + 3 by omega)] at hx
    norm_num at hx
    exact Or.inl (le_abs.2 (Or.inl (by linarith [hx.1])))

/-- The strips across the first direction lie within `9 / 2` of zero. -/
theorem exchangeGrid_first_bounds (y : Fin (k (planeDir j 0).castSucc + 1)) (p : P) :
    -(9 / 2) ≤ (exchangeGrid k σ hσ).lo _ y p ∧ (exchangeGrid k σ hσ).hi _ y p ≤ 9 / 2 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 (hσ p)
  have hl : ∀ S ∈ ({leftCuts, rightCuts} : Set Strips),
      -(9 / 2) ≤ S.lo y ∧ S.hi y ≤ 9 / 2 := by
    rintro S (rfl | rfl) <;> refine ⟨?_, ?_⟩
    all_goals simp only [leftCuts, rightCuts, Strips.four]
    all_goals generalize (⟨min (y : ℕ) 3, _⟩ : Fin 4) = v
    all_goals fin_cases v <;> norm_num
  obtain ⟨a₁, a₂⟩ := hl leftCuts (Or.inl rfl)
  obtain ⟨b₁, b₂⟩ := hl rightCuts (Or.inr rfl)
  simp only [exchangeGrid, stripGrid, ContinuousMap.coe_mk, directionStrips_planeDir_zero]
  constructor <;> nlinarith

/-- The strips across the second direction do not move. -/
theorem exchangeGrid_second (y : Fin (k (planeDir j 1).castSucc + 1)) (p : P) :
    (exchangeGrid k σ hσ).lo _ y p = exchangeRows.lo y ∧
      (exchangeGrid k σ hσ).hi _ y p = exchangeRows.hi y := by
  simpa [exchangeGrid] using stripGrid_eq_of_ne (A := leftCuts) (A' := rightCuts)
    (Bs := exchangeRows) (σ := σ) (hσ := hσ)
    (show (((planeDir j 1).castSucc : Fin (j + 3)) : ℕ) ≠ j by simp) y p

/-- A point of a strip of the rows: outer, or inner at one of the vertices one and two. -/
theorem mem_exchangeRows {y : ℕ} {x : ℝ} (hx : x ∈ Icc (exchangeRows.lo y) (exchangeRows.hi y)) :
    1 ≤ |x| ∨ (y = 1 ∨ y = 2) ∧ 1 / 32 ≤ |x| ∧ |x| ≤ 1 / 16 := by
  simp only [exchangeRows, Strips.four, mem_Icc] at hx
  match y with
  | 0 =>
    norm_num at hx
    exact Or.inl (le_abs.2 (Or.inr (by linarith [hx.2])))
  | 1 =>
    norm_num at hx
    refine Or.inr ⟨Or.inl rfl, ?_⟩
    rw [abs_of_nonpos (by linarith [hx.2])]
    constructor <;> linarith [hx.1, hx.2]
  | 2 =>
    norm_num at hx
    refine Or.inr ⟨Or.inr rfl, ?_⟩
    rw [abs_of_nonneg (by linarith [hx.1])]
    constructor <;> linarith [hx.1, hx.2]
  | y + 3 =>
    simp only [min_eq_right (show 3 ≤ y + 3 by omega)] at hx
    norm_num at hx
    exact Or.inl (le_abs.2 (Or.inl hx.1))

/-- The bounds of the rows. -/
theorem exchangeRows_bounds (y : ℕ) :
    -2 ≤ exchangeRows.lo y ∧ exchangeRows.hi y ≤ 2 ∧
      (y ≤ 1 → exchangeRows.hi y ≤ -(1 / 32)) ∧ (1 ≤ y → -(1 / 16) ≤ exchangeRows.lo y) ∧
      (y ≤ 2 → exchangeRows.hi y ≤ 1 / 16) ∧ (2 ≤ y → 1 / 32 ≤ exchangeRows.lo y) ∧
      (3 ≤ y → 1 ≤ exchangeRows.lo y) := by
  match y with
  | 0 => simp [exchangeRows, Strips.four]; norm_num
  | 1 => simp [exchangeRows, Strips.four]; norm_num
  | 2 => simp [exchangeRows, Strips.four]; norm_num
  | y + 3 =>
    simp only [exchangeRows, Strips.four, min_eq_right (show 3 ≤ y + 3 by omega)]
    simp; norm_num

/-- The intervals of the last time avoid zero and lie next to it, on one side for a choice of
vertices. -/
theorem lastStrips_bounds (y : ℕ) :
    -(1 / 10000) ≤ lastStrips.lo y ∧ lastStrips.hi y ≤ 1 / 10000 ∧
      (0 : ℝ) ∉ Icc (lastStrips.lo y) (lastStrips.hi y) ∧
      (1 ≤ y → 1 / 20000 ≤ lastStrips.lo y) ∧ (y = 0 → lastStrips.hi y ≤ -(1 / 20000)) := by
  simp only [lastStrips, Strips.two]
  split_ifs with h <;> norm_num [h]

/-- The sheared planar function of the exchange with a moving parameter. -/
def exchangeProfile (σ : C(P, ℝ)) (z : Coord 2 × P) : ℝ :=
  sheared (σ z.2) (z.1 0) (z.1 1)

/-- Its deformation in the box on the side `ε` of the parameter, losing the shear. -/
def bentProfile (ε : ℝ) (τ : C(P, ℝ)) (z : Coord 2 × P) : ℝ :=
  ε * bent (τ z.2) (ε * z.1 0 - 3 / 16 * (1 - τ z.2) * z.1 1) (z.1 1)

/-- The planar function is smooth along fibres. -/
theorem isSmoothAlongFibres_exchangeProfile (σ : C(P, ℝ)) :
    IsSmoothAlongFibres (exchangeProfile σ) univ :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : Coord 2 × ℝ ↦ sheared x.2 (x.1 0) (x.1 1))
    (by unfold sheared time; fun_prop) σ.continuous univ

/-- The deformation is smooth along fibres. -/
theorem isSmoothAlongFibres_bentProfile (ε : ℝ) (τ : C(P, ℝ)) :
    IsSmoothAlongFibres (bentProfile ε τ) univ :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : Coord 2 × ℝ ↦ ε * bent x.2 (ε * x.1 0 - 3 / 16 * (1 - x.2) * x.1 1) (x.1 1))
    (by unfold bent; fun_prop) τ.continuous univ

/-- The deformation starts at the function of the end. -/
theorem bentProfile_of_zero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (z : Coord 2 × P) (hτ : τ z.2 = 0)
    (hs : σ z.2 = ε) : bentProfile ε τ z = exchangeProfile σ z := by
  rcases hε with rfl | rfl <;> simp only [bentProfile, exchangeProfile, hτ, hs, bent_zero, sheared,
    time] <;> ring

/-- The partial derivatives of the planar function. -/
theorem fibreDeriv_exchangeProfile (σ : C(P, ℝ)) (p : P) (z : Coord 2) :
    fibreDeriv (exchangeProfile σ) (z, p) =
      slope (σ p) (z 0 - 3 / 16 * σ p * z 1) (z 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (z 0 - 3 / 16 * σ p * z 1 -
            3 / 16 * σ p * slope (σ p) (z 0 - 3 / 16 * σ p * z 1) (z 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
  set s := σ p
  refine fibreDeriv_eq_partials (isSmoothAlongFibres_exchangeProfile σ) ?_ ?_
  · have h := (hasDerivAt_time_left s (z 0 - 3 / 16 * s * z 1) (z 1)).comp (z 0)
      ((hasDerivAt_id (z 0)).sub_const (3 / 16 * s * z 1))
    exact (h.congr_deriv (mul_one _)).congr_of_eventuallyEq
      (.of_forall fun t ↦ by simp [exchangeProfile, sheared, s])
  · have hx := ((hasDerivAt_id (z 1)).const_mul (3 / 16 * s)).const_sub (z 0)
    have hF : HasFDerivAt (fun x : ℝ × ℝ ↦ time s x.1 x.2)
        (slope s (z 0 - 3 / 16 * s * z 1) (z 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (z 0 - 3 / 16 * s * z 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (z 0 - 3 / 16 * s * z 1, z 1) := by
      unfold time
      refine (((((hasFDerivAt_fst (𝕜 := ℝ)).pow 3).neg).add
        (((hasFDerivAt_fst (𝕜 := ℝ)).pow 2).const_mul s)).add
        ((hasFDerivAt_fst (𝕜 := ℝ)).mul hasFDerivAt_snd)).congr_fderiv ?_
      ext
      · simp [ExchangePlane.slope]
        ring
      · simp
    refine ((hF.comp_hasDerivAt_of_eq (z 1) (hx.prodMk (hasDerivAt_id (z 1))) rfl).congr_deriv
      ?_).congr_of_eventuallyEq (.of_forall fun t ↦ by simp [exchangeProfile, sheared, s])
    simp [-mul_eq_mul_left_iff]
    ring

/-- The partial derivatives of the deformation. -/
theorem fibreDeriv_bentProfile {ε : ℝ} (hε : ε * ε = 1) (τ : C(P, ℝ)) (p : P) (z : Coord 2) :
    fibreDeriv (bentProfile ε τ) (z, p) =
      bentSlope (τ p) (ε * z 0 - 3 / 16 * (1 - τ p) * z 1) (z 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (ε * (bentSlopeRight (τ p) (ε * z 0 - 3 / 16 * (1 - τ p) * z 1) (z 1) -
            3 / 16 * (1 - τ p) * bentSlope (τ p) (ε * z 0 - 3 / 16 * (1 - τ p) * z 1) (z 1))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
  set t := τ p
  refine fibreDeriv_eq_partials (isSmoothAlongFibres_bentProfile ε τ) ?_ ?_
  · have h := ((hasDerivAt_bent_left t (ε * z 0 - 3 / 16 * (1 - t) * z 1) (z 1)).comp (z 0)
      (((hasDerivAt_id (z 0)).const_mul ε).sub_const (3 / 16 * (1 - t) * z 1))).const_mul ε
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun u ↦ by simp [bentProfile, t])
    rw [mul_one, mul_left_comm, hε, mul_one]
  · have hx := ((hasDerivAt_id (z 1)).const_mul (3 / 16 * (1 - t))).const_sub (ε * z 0)
    have hF : HasFDerivAt (fun x : ℝ × ℝ ↦ bent t x.1 x.2)
        (bentSlope t (ε * z 0 - 3 / 16 * (1 - t) * z 1) (z 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          bentSlopeRight t (ε * z 0 - 3 / 16 * (1 - t) * z 1) (z 1) •
            ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ε * z 0 - 3 / 16 * (1 - t) * z 1, z 1) := by
      unfold bent
      refine ((((((hasFDerivAt_fst (𝕜 := ℝ)).pow 3).const_mul (-(1 - t))).add
        ((hasFDerivAt_fst (𝕜 := ℝ)).pow 2)).add
        (((hasFDerivAt_fst (𝕜 := ℝ)).const_mul (1 - t)).mul hasFDerivAt_snd)).sub
        (((hasFDerivAt_snd (𝕜 := ℝ)).pow 2).const_mul t)).congr_fderiv ?_
      ext <;> simp [bentSlope, bentSlopeRight] <;> ring
    refine (((hF.comp_hasDerivAt_of_eq (z 1) (hx.prodMk (hasDerivAt_id (z 1))) rfl).const_mul
      ε).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun u ↦ by simp [bentProfile, t])
    simp [-mul_eq_mul_left_iff]
    ring

/-- The critical points of the planar function are at the origin. -/
theorem exchangeProfile_eq_zero_of_critical {z : Coord 2}
    (h : fibreDeriv (exchangeProfile σ) (z, p) = 0) : z = 0 := by
  rw [fibreDeriv_exchangeProfile] at h
  have h₀ : slope (σ p) (z 0 - 3 / 16 * σ p * z 1) (z 1) = 0 := by
    simpa using congrArg (fun L : Coord 2 →L[ℝ] ℝ ↦ L (Pi.single 0 1)) h
  have h₁ : z 0 - 3 / 16 * σ p * z 1 = 0 := by
    simpa [h₀] using congrArg (fun L : Coord 2 →L[ℝ] ℝ ↦ L (Pi.single 1 1)) h
  have hb := eq_zero_of_critical h₀ h₁
  exact funext (Fin.forall_fin_two.2 ⟨by simpa [hb] using h₁, hb⟩)

/-- The critical points of the deformation over a box are at the origin. -/
theorem bentProfile_eq_zero_of_critical {ε : ℝ} (hε : ε * ε = 1) (hτ : τ p ∈ Icc (0 : ℝ) 1)
    {z : Coord 2} (hz : ε * z 0 - 3 / 16 * (1 - τ p) * z 1 ≤ 1 / 2)
    (h : fibreDeriv (bentProfile ε τ) (z, p) = 0) : z = 0 := by
  rw [fibreDeriv_bentProfile hε] at h
  have hne : ε ≠ 0 := fun e ↦ by simp [e] at hε
  have h₀ : bentSlope (τ p) (ε * z 0 - 3 / 16 * (1 - τ p) * z 1) (z 1) = 0 := by
    simpa using congrArg (fun L : Coord 2 →L[ℝ] ℝ ↦ L (Pi.single 0 1)) h
  have h₁ : bentSlopeRight (τ p) (ε * z 0 - 3 / 16 * (1 - τ p) * z 1) (z 1) = 0 := by
    simpa [h₀, hne] using congrArg (fun L : Coord 2 →L[ℝ] ℝ ↦ L (Pi.single 1 1)) h
  obtain ⟨ha, hb⟩ := bent_eq_zero_of_critical hτ hz h₀ h₁
  rw [hb, mul_zero, sub_zero, mul_eq_zero] at ha
  exact funext (Fin.forall_fin_two.2 ⟨ha.resolve_left hne, hb⟩)

variable {B : C(P, FramingSpace (c + 2) (j + 3))}

/-- **The criterion for the exchange.** On intervals within the bounds the sheared function gives a
planar model as soon as it avoids the window on the cuts, and so do the critical values on the
strips of the rows. -/
theorem isPlanarModel_exchangeProfile {D : MovingGrid P k} (hc : c ≤ j + 1)
    (hσ : ∀ p, |σ p| ≤ 1)
    (hfar : ∀ i : Fin (j + 2), (i : ℕ) < j → ∀ y p,
      D.hi i.castSucc y p ≤ -20 ∨ 20 ≤ D.lo i.castSucc y p)
    (hwindow : ∀ p, -(1 / 10000) ≤ D.lo (Fin.last (j + 2)) 0 p ∧
      D.hi (Fin.last (j + 2)) (Fin.last _) p ≤ 1 / 10000)
    (hzero : ∀ y p, (0 : ℝ) ∉ Icc (D.lo (Fin.last (j + 2)) y p) (D.hi (Fin.last (j + 2)) y p))
    (hspan : ∀ p, ∀ z ∈ planeSpan D p, |z 0| ≤ 9 / 2 ∧ |z 1| ≤ 2)
    (hfirst : ∀ y p, ∀ z ∈ planeSpan D p,
      z 0 ∈ Icc (D.lo (planeDir j 0).castSucc y p) (D.hi (planeDir j 0).castSucc y p) →
      7 / 2 ≤ |z 0| ∨ sheared (σ p) (z 0) (z 1) ∉ lastSpan D p)
    (hsecond : ∀ y p b, b ∈ Icc (D.lo (planeDir j 1).castSucc y p)
        (D.hi (planeDir j 1).castSucc y p) →
      ∀ a, slope (σ p) a b = 0 → time (σ p) a b ∉ lastSpan D p) :
    IsPlanarModel D (exchangeProfile σ) B := by
  refine isPlanarModel_of_far (isSmoothAlongFibres_exchangeProfile σ) hc hfar
    (fun p ↦ by linarith [(hwindow p).1]) hzero
    (fun p z h ↦ le_trans (le_abs_self _)
      ((abs_sheared_le (hσ p) (hspan p z h).1 (hspan p z h).2).trans (by norm_num)))
    (fun y p z h hy hq ↦ ?_) (fun y p z h hy hd ↦ ?_)
    fun p z _ hd ↦ by simp [exchangeProfile_eq_zero_of_critical hd, exchangeProfile, sheared, time]
  · change sheared (σ p) (z 0) (z 1) ∈ lastSpan D p at hq
    obtain h3 | h3 := hfirst y p z h hy
    · obtain ⟨hw₁, hw₂⟩ := hwindow p
      rcases le_abs.1 h3 with h3 | h3
      · linarith [sheared_le_neg_one_of_le (hσ p) (hspan p z h).2 h3, hq.1]
      · linarith [one_le_sheared_of_le (hσ p) (hspan p z h).2 (show z 0 ≤ -(7 / 2) by linarith),
          hq.2]
    · exact h3 hq
  · rw [fibreDeriv_exchangeProfile] at hd
    exact hsecond y p _ hy (z 0 - 3 / 16 * σ p * z 1) (by simpa using hd)

variable {k' : Fin (j + 3) → ℕ}

/-- The rows and the window of a choice of vertices over which a cut may be used at a value of the
parameter. -/
def IsCutAt (s : ℝ) (cut : ℕ) (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1)) : Prop :=
  (∀ y, 3 ≤ (θ (planeDir j 1).castSucc y : ℕ)) ∨
    (s = 1 ∧ cut = 2 ∨ s = -1 ∧ cut = 1) ∧ (∀ y, 1 ≤ (θ (planeDir j 1).castSucc y : ℕ)) ∨
    (s = 1 ∧ cut = 1 ∨ s = -1 ∧ cut = 2) ∧
      ((∀ y, (θ (planeDir j 1).castSucc y : ℕ) ≤ 1) ∨
        (∀ y, 2 ≤ (θ (planeDir j 1).castSucc y : ℕ)) ∨
        (∀ y, (θ (planeDir j 1).castSucc y : ℕ) ∈ Icc 1 2) ∧
          ((s = 1 ∧ ∀ y, 1 ≤ (θ (Fin.last (j + 2)) y : ℕ)) ∨
            s = -1 ∧ ∀ y, (θ (Fin.last (j + 2)) y : ℕ) = 0))

variable (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1))

/-- The bounds of a choice of vertices. -/
theorem exchangeFace_bounds :
    (∀ i : Fin (j + 2), (i : ℕ) < j → ∀ y p,
      ((exchangeGrid k σ hσ).reindex θ).hi i.castSucc y p ≤ -20 ∨
        20 ≤ ((exchangeGrid k σ hσ).reindex θ).lo i.castSucc y p) ∧
    (∀ p, -(1 / 10000) ≤ ((exchangeGrid k σ hσ).reindex θ).lo (Fin.last (j + 2)) 0 p ∧
      ((exchangeGrid k σ hσ).reindex θ).hi (Fin.last (j + 2)) (Fin.last _) p ≤ 1 / 10000) ∧
    (∀ y p, (0 : ℝ) ∉ Icc (((exchangeGrid k σ hσ).reindex θ).lo (Fin.last (j + 2)) y p)
      (((exchangeGrid k σ hσ).reindex θ).hi (Fin.last (j + 2)) y p)) ∧
    ∀ p, ∀ z ∈ planeSpan ((exchangeGrid k σ hσ).reindex θ) p, |z 0| ≤ 9 / 2 ∧ |z 1| ≤ 2 := by
  refine ⟨fun i hi y p ↦ stripGrid_far (hσ := hσ) hi _ p, fun p ↦ ?_, fun y p ↦ ?_, fun p z hz ↦ ?_⟩
  · simp only [MovingGrid.reindex, exchangeGrid, (stripGrid_last _ p).1, (stripGrid_last _ p).2]
    exact ⟨(lastStrips_bounds _).1, (lastStrips_bounds _).2.1⟩
  · simp only [MovingGrid.reindex, exchangeGrid, (stripGrid_last _ p).1, (stripGrid_last _ p).2]
    exact (lastStrips_bounds _).2.2.1
  · have h₀ := hz 0
    have h₁ := hz 1
    simp only [MovingGrid.reindex] at h₀ h₁
    rw [(exchangeGrid_second _ p).1, (exchangeGrid_second _ p).2] at h₁
    exact ⟨abs_le.2 ⟨(exchangeGrid_first_bounds _ p).1.trans h₀.1.le,
      h₀.2.le.trans (exchangeGrid_first_bounds _ p).2⟩,
      abs_le.2 ⟨(exchangeRows_bounds _).1.trans h₁.1.le,
        h₁.2.le.trans (exchangeRows_bounds _).2.1⟩⟩

/-- A value avoids the window when it is far from zero. -/
theorem notMem_lastSpan_of_lt {D : MovingGrid P k} {x : ℝ}
    (hw : -(1 / 10000) ≤ D.lo (Fin.last (j + 2)) 0 p ∧
      D.hi (Fin.last (j + 2)) (Fin.last _) p ≤ 1 / 10000) (hx : 1 / 10000 < |x|) :
    x ∉ lastSpan D p := fun h ↦ by
  obtain ⟨h₁, h₂⟩ := h
  rcases lt_abs.1 hx with e | e <;> linarith [hw.1, hw.2]

/-- The rows of a choice of vertices. -/
theorem exchangeFace_second {z : Coord 2}
    (hz : z ∈ planeSpan ((exchangeGrid k σ hσ).reindex θ) p) :
    ((∀ y, (θ (planeDir j 1).castSucc y : ℕ) ≤ 1) → z 1 ≤ -(1 / 32)) ∧
    ((∀ y, 1 ≤ (θ (planeDir j 1).castSucc y : ℕ)) → -(1 / 16) ≤ z 1) ∧
    ((∀ y, (θ (planeDir j 1).castSucc y : ℕ) ≤ 2) → z 1 ≤ 1 / 16) ∧
    ((∀ y, 2 ≤ (θ (planeDir j 1).castSucc y : ℕ)) → 1 / 32 ≤ z 1) ∧
    ((∀ y, 3 ≤ (θ (planeDir j 1).castSucc y : ℕ)) → 1 ≤ z 1) := by
  have h₁ := hz 1
  simp only [MovingGrid.reindex] at h₁
  rw [(exchangeGrid_second _ p).1, (exchangeGrid_second _ p).2] at h₁
  exact ⟨fun h ↦ h₁.2.le.trans ((exchangeRows_bounds _).2.2.1 (h _)),
    fun h ↦ ((exchangeRows_bounds _).2.2.2.1 (h 0)).trans h₁.1.le,
    fun h ↦ h₁.2.le.trans ((exchangeRows_bounds _).2.2.2.2.1 (h _)),
    fun h ↦ ((exchangeRows_bounds _).2.2.2.2.2.1 (h 0)).trans h₁.1.le,
    fun h ↦ ((exchangeRows_bounds _).2.2.2.2.2.2 (h 0)).trans h₁.1.le⟩

/-- A cut at the origin avoids the window outside the middle row, and on one side of it inside. -/
theorem sheared_centre_notMem {x b : ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1) (hx : |x| ≤ 1 / 1024)
    {D : MovingGrid P k} (hw : -(1 / 10000) ≤ D.lo (Fin.last (j + 2)) 0 p ∧
      D.hi (Fin.last (j + 2)) (Fin.last _) p ≤ 1 / 10000) (hb : |b| ≤ 2)
    (h : 1 / 32 ≤ |b| ∨ |b| ≤ 1 / 16 ∧ (s = 1 ∧ 1 / 20000 ≤ D.lo (Fin.last (j + 2)) 0 p ∨
      s = -1 ∧ D.hi (Fin.last (j + 2)) (Fin.last _) p ≤ -(1 / 20000))) :
    sheared s x b ∉ lastSpan D p := by
  have hneg : sheared (-1) x b = -sheared 1 (-x) b := by simpa using sheared_neg_neg 1 (-x) b
  rcases h with h | ⟨hb', ⟨rfl, hF⟩ | ⟨rfl, hF⟩⟩
  · refine notMem_lastSpan_of_lt hw ?_
    rcases hs with rfl | rfl
    · exact lt_of_lt_of_le (by linarith [sheared_centre_lt hx h hb]) (neg_le_abs _)
    · rw [hneg, abs_neg]
      exact lt_of_lt_of_le (by linarith [sheared_centre_lt (a := -x) (by rwa [abs_neg]) h hb])
        (neg_le_abs _)
  · exact fun h ↦ by linarith [h.1, sheared_centre_le hx hb']
  · intro h
    rw [hneg] at h
    linarith [h.2, sheared_centre_le (a := -x) (by rwa [abs_neg]) hb']

/-- **Choices of vertices of the grid.** With inner strips only at the ends `±1` and each cut only
over rows where it may be used, the function is a planar model. -/
theorem isPlanarModel_exchangeFace (hc : c ≤ j + 1)
    (hrows : ∀ y, (θ (planeDir j 1).castSucc y : ℕ) ∈ Icc 1 2 → ∀ p, σ p = 1 ∨ σ p = -1)
    (hcuts : ∀ y, (θ (planeDir j 0).castSucc y : ℕ) ∈ Icc 1 2 →
      ∀ p, IsCutAt (σ p) (θ (planeDir j 0).castSucc y) θ) :
    IsPlanarModel ((exchangeGrid k σ hσ).reindex θ) (exchangeProfile σ) B := by
  obtain ⟨hfar, hwindow, hzero, hspan⟩ := exchangeFace_bounds (σ := σ) (hσ := hσ) θ
  refine isPlanarModel_exchangeProfile hc hσ hfar hwindow hzero hspan (fun y p z hz hy ↦ ?_)
    fun y p b hb a ha ↦ ?_
  · obtain ⟨hle1, hge1, hle2, hge2, hge3⟩ := exchangeFace_second θ hz
    obtain ⟨hz₀, hz₁⟩ := hspan p z hz
    simp only [MovingGrid.reindex] at hy
    rcases mem_exchangeGrid_first hy with h | h
    · exact Or.inl h
    have hmem : (θ (planeDir j 0).castSucc y : ℕ) ∈ Icc 1 2 := by
      rcases h with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> simp
    refine Or.inr ?_
    rcases hcuts y hmem p with h3 | ⟨hs, h1⟩ | ⟨hs, hrest⟩
    · refine notMem_lastSpan_of_lt (hwindow p) ?_
      have hb := (abs_le.1 hz₁).2
      rcases h with ⟨-, hx⟩ | ⟨-, hx⟩
      · exact lt_of_lt_of_le (by linarith [(sheared_moving (hσ p) ⟨hge3 h3, hb⟩).1 hx])
          (neg_le_abs _)
      · exact lt_of_lt_of_le ((sheared_moving (hσ p) ⟨hge3 h3, hb⟩).2 hx) (le_abs_self _)
    · refine notMem_lastSpan_of_lt (hwindow p) ?_
      have hb := (abs_le.1 hz₁).2
      have hneg : sheared (-1) (z 0) (z 1) = -sheared 1 (-z 0) (z 1) := by
        simpa using sheared_neg_neg 1 (-z 0) (z 1)
      rcases hs with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases h with ⟨e'', hx⟩ | ⟨e'', hx⟩ <;>
        (try omega) <;> rw [e] at hx ⊢
      · refine lt_of_lt_of_le (lt_sheared_right ⟨?_, ?_⟩ (by linarith [hge1 h1]) hb) (le_abs_self _)
        all_goals linarith [hx.1, hx.2]
      · rw [hneg, abs_neg]
        refine lt_of_lt_of_le (lt_sheared_right ⟨?_, ?_⟩ (by linarith [hge1 h1]) hb) (le_abs_self _)
        all_goals linarith [hx.1, hx.2]
    · have hx : |z 0| ≤ 1 / 1024 := by
        rw [abs_le]
        rcases hs with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases h with ⟨e'', hx⟩ | ⟨e'', hx⟩ <;>
          (try omega) <;> rw [e] at hx <;> constructor <;> linarith [hx.1, hx.2]
      refine sheared_centre_notMem ?_ hx (hwindow p) hz₁ ?_
      · exact hs.imp And.left And.left
      rcases hrest with h' | h' | ⟨hmid, hF⟩
      · exact Or.inl (le_abs.2 (Or.inr (by linarith [hle1 h'])))
      · exact Or.inl (le_abs.2 (Or.inl (hge2 h')))
      · refine Or.inr ⟨abs_le.2 ⟨hge1 fun y ↦ (hmid y).1, hle2 fun y ↦ (hmid y).2⟩, ?_⟩
        simp only [MovingGrid.reindex, exchangeGrid, (stripGrid_last _ p).1,
          (stripGrid_last _ p).2]
        exact hF.imp (fun h ↦ ⟨h.1, (lastStrips_bounds _).2.2.2.1 (h.2 0)⟩)
          fun h ↦ ⟨h.1, (lastStrips_bounds _).2.2.2.2 (h.2 _)⟩
  · simp only [MovingGrid.reindex] at hb
    rw [(exchangeGrid_second _ p).1, (exchangeGrid_second _ p).2] at hb
    refine notMem_lastSpan_of_lt (hwindow p) ?_
    rcases mem_exchangeRows hb with h | ⟨hy, h₁, h₂⟩
    · rcases le_abs.1 h with h | h
      · exact lt_abs_time_outer (hσ p) h ha
      · exact absurd ha (slope_neg_of_le (hσ p) (by linarith)).ne
    · exact lt_abs_time_inner (hrows y (by rcases hy with e | e <;> rw [e] <;> simp) p) h₁ h₂ ha

end CobordismGeneral.Generation
