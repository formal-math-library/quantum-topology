/-
Subdivided polygons have the roundings of the old ones.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.RefinedPlaces
import Canon.Diagram.MoveBound.Proofs.Tower.Rounding
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Reparam

/-!
# Roundings of subdivided polygons

A vertex that is new in a subdivided polygon lies inside an old edge and needs no rounding, and at
an old vertex both new edges are the same fraction of the old ones.  So the rounded subdivided
polygon is the rounded old polygon, smaller rounded, run through at another speed.

## Main results

* `LowDimensionalTopology.Tower.IsSubdivision.roundedCurve_poly`: the change of speed.
* `LowDimensionalTopology.Tower.exists_refinement`: polygons in regular position may be given many more
  vertices without changing their roundings.
-/

open Set Reidemeister
open scoped ContDiff Manifold

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m M : ℕ} {δ : ℝ} {p : ℤ → ℝ}

/-- On half a step either way the ramp takes values up to a half and lags behind by at most a
half. -/
theorem cornerRamp_bounds {ε y : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hy : |y| ≤ 1 / 2) :
    cornerRamp ε y ∈ Icc (0 : ℝ) (1 / 2) ∧ y - cornerRamp ε y ∈ Icc (-(1 / 2) : ℝ) 0 := by
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
  have hmono : Monotone fun x => x - cornerRamp ε x :=
    monotone_of_deriv_nonneg (fun x => ((hasDerivAt_id x).sub
      (hasDerivAt_cornerRamp ε x)).differentiableAt) fun x => by
      have e : HasDerivAt (fun x => x - cornerRamp ε x) _ x :=
        (hasDerivAt_id x).sub (hasDerivAt_cornerRamp ε x)
      rw [e.deriv]
      linarith [(cornerRamp_slope_mem ε x).2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have h := monotone_cornerRamp ε hy₁
    rwa [cornerRamp_of_le hε (by linarith)] at h
  · have h := monotone_cornerRamp ε hy₂
    rwa [cornerRamp_of_ge hε (show ε ≤ 1 / 2 by linarith)] at h
  · have h := hmono hy₁
    simp only [cornerRamp_of_le hε (show -(1 / 2) ≤ -ε by linarith)] at h
    linarith
  · have h := hmono hy₂
    simp only [cornerRamp_of_ge hε (show ε ≤ 1 / 2 by linarith)] at h
    linarith

/-- **The rounded subdivided polygon is the rounded polygon at another speed.** -/
theorem IsSubdivision.roundedCurve_poly [NeZero M] (h : IsSubdivision m M δ p)
    (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (i : Fin k) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (x : ℝ) :
    roundedCurve ε (poly (m' := M) v fun _ => p) i x = roundedCurve (δ * ε) v i
      (cornerArc ε (p (round x)) (p (round x) - p (round x - 1))
        (p (round x + 1) - p (round x)) (x - round x)) := by
  obtain ⟨hδ0, hδ4⟩ := h.delta_mem
  set K := round x with hK
  set y := x - (K : ℝ) with hy
  have hyb : |y| ≤ 1 / 2 := abs_sub_round x
  obtain ⟨⟨hr₀, hr₁⟩, hq₀, hq₁⟩ := cornerRamp_bounds hε hε4 hyb
  have hlo := h.strictMono (sub_one_lt K)
  have hhi := h.strictMono (lt_add_one K)
  have hP : ∀ j : ℤ, poly (m' := M) v (fun _ => p) (i, (j : ZMod M)) = polyCurve v i (p j) :=
    fun j => poly_intCast (fun _ => h.toIsPlaces) i j
  rw [roundedCurve_eq_cornerArc hε hε4 (K := K) (by rw [← hy]; linarith), hP, hP, hP, ← hy]
  by_cases hn : Int.fract (p K) = 0
  · -- an old vertex
    obtain ⟨n, hn⟩ : ∃ n : ℤ, p K = n := ⟨⌊p K⌋, by rw [Int.fract] at hn; linarith⟩
    obtain ⟨e₁, e₂⟩ := h.neighbours hn
    have hval : cornerArc ε (p K) (p K - p (K - 1)) (p (K + 1) - p K) y = n + δ * y := by
      simp only [cornerArc, smul_eq_mul, e₁, e₂, hn]
      ring
    have hδy : |δ * y| < 3 / 4 := by
      rw [abs_mul, abs_of_pos hδ0]
      nlinarith
    have hramp : cornerRamp (δ * ε) (δ * y) = δ * cornerRamp ε y := by
      rw [cornerRamp_eq_mul (mul_pos hδ0 hε), cornerRamp_eq_mul hε y,
        show δ * y / (δ * ε) = y / ε by field_simp]
      ring
    rw [hval, roundedCurve_eq_cornerArc (mul_pos hδ0 hε) (by nlinarith) (K := n)
      (by simpa using hδy), e₁, e₂, hn,
      show polyCurve v i ((n : ℝ) + δ) = v (i, (n : ZMod m)) + δ • stepVec v i n by
        rw [polyCurve_eq_add_stepVec v i (n := n) ⟨by linarith, by linarith⟩, add_sub_cancel_left],
      show polyCurve v i ((n : ℝ) - δ) = v (i, ((n - 1 : ℤ) : ZMod m)) +
          (1 - δ) • stepVec v i (n - 1) by
        rw [polyCurve_eq_add_stepVec v i (n := n - 1) ⟨by push_cast; linarith,
          by push_cast; linarith⟩]
        push_cast
        ring_nf,
      show polyCurve v i (n : ℝ) = v (i, (n : ZMod m)) by
        rw [polyCurve_eq_add_stepVec v i (n := n) ⟨le_rfl, by linarith⟩, sub_self, zero_smul,
          add_zero],
      add_sub_cancel_left]
    simp only [cornerArc, add_sub_cancel_left, hramp, stepVec, sub_add_cancel]
    module
  · -- a new vertex, inside an old edge
    set n := ⌊p K⌋ with hn'
    have h0 := Int.floor_le (p K)
    have hne : (n : ℝ) ≠ p K := fun e => hn (by rw [Int.fract]; linarith)
    have hfr : δ ≤ Int.fract (p K) ∧ Int.fract (p K) ≤ 1 - δ := by
      rcases h.fract_mem K with e | e | e
      · exact absurd e hn
      · exact ⟨e.1, by linarith [e.2]⟩
      · exact ⟨by linarith, e.le⟩
    rw [Int.fract] at hfr
    have hbelow : (n : ℝ) ≤ p (K - 1) := by
      obtain ⟨a, ha⟩ := h.intCast_mem n
      rw [← ha]
      refine h.strictMono.monotone ?_
      have := h.strictMono.lt_iff_lt.1 (show p a < p K by rw [ha]; exact lt_of_le_of_ne h0 hne)
      omega
    have habove : p (K + 1) ≤ n + 1 := h.mem_Icc K
    set X := cornerArc ε (p K) (p K - p (K - 1)) (p (K + 1) - p K) y with hX
    have hXe : X = p K + (y - cornerRamp ε y) * (p K - p (K - 1)) +
        cornerRamp ε y * (p (K + 1) - p K) := by
      simp only [hX, cornerArc, smul_eq_mul]
      ring
    have hXlo : n + δ / 2 ≤ X := by rw [hXe]; nlinarith
    have hXhi : X ≤ n + 1 - δ / 2 := by rw [hXe]; nlinarith
    have hfar : δ * ε ≤ |X - round X| := by
      have hδε : δ * ε ≤ δ / 2 := by nlinarith
      have hr : (round X : ℤ) ≤ n ∨ n + 1 ≤ (round X : ℤ) := by omega
      rcases hr with hr | hr
      · have : ((round X : ℤ) : ℝ) ≤ n := by exact_mod_cast hr
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have : ((n : ℤ) : ℝ) + 1 ≤ (round X : ℤ) := by exact_mod_cast hr
        rw [abs_of_nonpos (by linarith)]
        linarith
    rw [roundedCurve_eq_polyCurve (mul_pos hδ0 hε) v i hfar,
      polyCurve_eq_add_stepVec v i (n := n) (x := X) ⟨by linarith, by linarith⟩,
      polyCurve_eq_add_stepVec v i (n := n) (x := p K) ⟨h0, by linarith⟩,
      polyCurve_eq_add_stepVec v i (n := n) (x := p (K - 1)) ⟨hbelow, by linarith⟩,
      polyCurve_eq_add_stepVec v i (n := n) (x := p (K + 1)) ⟨by linarith, habove⟩, hXe]
    simp only [cornerArc]
    module

/-- The change of speed is a change of parameter of the circles. -/
theorem IsSubdivision.exists_reparam [NeZero M] (h : IsSubdivision m M δ p)
    (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    [NeZero m] :
    ∃ φ : ℝ → ℝ, Diagram.IsCircleReparam φ ∧ ∀ i t,
      roundedCurve ε (poly (m' := M) v fun _ => p) i (t * (M / (2 * Real.pi))) =
        roundedCurve (δ * ε) v i (φ t * (m / (2 * Real.pi))) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  -- the periodic part of the change of speed is itself a rounded polygon, on the line
  let q : Unit × ZMod M → ℝ := fun a => p (a.2.val : ℤ) - (a.2.val : ℕ) * (m / M : ℝ)
  have hq : ∀ j : ℤ, q ((), (j : ZMod M)) = p j - j * (m / M : ℝ) := fun j => by
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (((j : ZMod M).val : ℕ) : ℤ) = j + z * M :=
      ⟨-(j / M), by rw [ZMod.val_intCast, Int.emod_def]; ring⟩
    have hz' : (((j : ZMod M).val : ℕ) : ℝ) = j + z * M := by exact_mod_cast hz
    simp only [q]
    rw [hz, h.toIsPlaces.add_mul, hz']
    field_simp
    ring
  let ψ : ℝ → ℝ := fun x => x * (m / M) + roundedCurve ε q () x
  have hψ : ∀ x, ψ x = cornerArc ε (p (round x)) (p (round x) - p (round x - 1))
      (p (round x + 1) - p (round x)) (x - round x) := fun x => by
    simp only [ψ, roundedCurve, cornerArc, hq, smul_eq_mul]
    push_cast
    ring
  have hd : ∀ x, ∃ d, 0 < d ∧ HasDerivAt ψ d x := fun x => by
    refine ⟨_, ?_, ((hasDerivAt_id x).mul_const (m / M : ℝ)).add
      (hasDerivAt_roundedCurve hε hε4 q () x)⟩
    simp only [hq, smul_eq_mul]
    obtain ⟨hs₀, hs₁⟩ := cornerRamp_slope_mem ε (x - round x)
    set s := (1 + HandleCalculus.softSign ε (x - round x)) / 2
    have h1 := h.strictMono (sub_one_lt (round x))
    have h2 := h.strictMono (lt_add_one (round x))
    push_cast
    rcases hs₀.eq_or_lt with e | e
    · rw [← e]; linarith
    · nlinarith [mul_pos e (sub_pos.2 h2)]
  let φ : ℝ → ℝ := fun t => ψ (t * (M / (2 * Real.pi))) * (2 * Real.pi / m)
  refine ⟨φ, ⟨?_, fun t => ?_, fun t => ?_⟩, fun i t => ?_⟩
  · exact (((contDiff_id.mul contDiff_const).add (contDiff_roundedCurve hε hε4 q ())).comp
      (contDiff_id.mul contDiff_const)).mul contDiff_const
  · simp only [φ, ψ]
    rw [show (t + 2 * Real.pi) * (M / (2 * Real.pi)) = t * (M / (2 * Real.pi)) + (M : ℝ) by
      field_simp, periodic_roundedCurve ε q ()]
    field_simp
    ring
  · obtain ⟨d, hd0, hd⟩ := hd (t * (M / (2 * Real.pi)))
    have e : HasDerivAt φ (d * (M / (2 * Real.pi)) * (2 * Real.pi / m)) t :=
      (hd.comp t (hasDerivAt_mul_const _)).mul_const _
    rw [e.deriv]
    positivity
  · rw [h.roundedCurve_poly v i hε hε4, ← hψ]
    congr 1
    simp only [φ]
    field_simp

/-- Subdivided polygons have the roundings of the old ones. -/
theorem IsSubdivision.isRoundingOf [NeZero m] [NeZero M] (h : IsSubdivision m M δ p)
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {D : Diagram.PlaneDiagram k}
    (hr : Regular (cyclicNext (Fin k) M) (poly v fun _ => p))
    (he : IsEmbedded (cyclicNext (Fin k) M) (poly v fun _ => p)) (hD : IsRoundingOf D v) :
    IsRoundingOf D (poly (m' := M) v fun _ => p) := by
  obtain ⟨ε₀, hε₀, hD⟩ := hD
  obtain ⟨ε₁, hε₁, hε14, hex⟩ := exists_link_roundedCurve hr he
  obtain ⟨hδ0, hδ4⟩ := h.delta_mem
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun ε hε => ?_⟩
  have hε₁' : ε ≤ ε₁ := hε.2.le.trans (min_le_right _ _)
  obtain ⟨L', E', hL', hE'⟩ := hex ε ⟨hε.1, hε₁'⟩
  obtain ⟨L, E, hL, hE, hDE⟩ := hD (δ * ε)
    ⟨mul_pos hδ0 hε.1, by nlinarith [hε.1, hε.2.trans_le (min_le_left _ _)]⟩
  obtain ⟨φ, hφ, hφe⟩ := h.exists_reparam v hε.1 (hε₁'.trans hε14)
  have hLL : ∀ i t, L' i t = L i (φ t) := fun i t => by rw [hL', hφe, hL]
  have hEE : ∀ i t, E' i t = E i (φ t) := fun i t => by rw [hE'.1, hLL, hE.1]
  refine ⟨L', E', hL', hE', hDE.trans (GridPicture.planeIsotopic_of_reparam (fun _ => hφ) hEE
    fun i j s t hst hne => ?_)⟩
  rw [hE'.2 i j s t hst hne, hE.2 i j (φ s) (φ t) (by rw [← hEE, ← hEE, hst])
    (fun e => hne ((Diagram.sameParam_reparam_iff (fun _ => hφ)).1 e)), hLL, hLL]

/-- **Polygons in regular position may be given many more vertices.**  They then run along the old
ones and keep their roundings. -/
theorem exists_refinement [NeZero m] [NeZero M]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} (hv : IsEmbedded (cyclicNext (Fin k) m) v)
    (hr : Regular (cyclicNext (Fin k) m) v) (hM : 3 * m ≤ M) {D : Diagram.PlaneDiagram k}
    (hD : IsRoundingOf D v) :
    ∃ v' : Fin k × ZMod M → EuclideanSpace ℝ (Fin 3), IsImage id v v' ∧
      IsEmbedded (cyclicNext (Fin k) M) v' ∧ Regular (cyclicNext (Fin k) M) v' ∧
        IsRoundingOf D v' := by
  have h2 : 2 ≤ M := by have := NeZero.pos m; omega
  obtain ⟨δ, hδ, havoid⟩ := exists_delta_avoid v
  obtain ⟨p, hp⟩ := exists_isSubdivision hM hδ
  have hC : HasCorners v fun _ : Fin k => p := fun i x ⟨n, hn, _⟩ => hn ▸ hp.intCast_mem n
  have he := isEmbedded_poly h2 hv (fun _ => hp.toIsPlaces) hC
  have hR := hp.regular h2 hv hr havoid
  exact ⟨_, hp.isImage, he, hR, hp.isRoundingOf hR he hD⟩

end LowDimensionalTopology.Tower
