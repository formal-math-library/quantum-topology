import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseReading

/-!
# The bound of the windows which are zoomed about a Morse centre

A family with a Morse centre has a bound, continuous in the parameter, of its spans and of its
window against the squared distances of the timed intervals from the centre.  At a small scale for
that bound, intervals with the timed ones zoomed about the centre by the square of the scale and
the window by its fifth power have spans inside the confined region and a window narrow against
the timed intervals: these are the windows which may be zoomed.

## Main definitions

* `CobordismGeneral.Generation.zoomBound`: the bound.
* `CobordismGeneral.Generation.IsZoomWindow`: intervals which may be zoomed.

## Main results

* `CobordismGeneral.Generation.HasMorseCentre.continuous_zoomBound`, `zoomBound_nonneg`.
* `CobordismGeneral.Generation.HasMorseCentre.isZoomWindow_of_eq`: the zoomed intervals.
-/

open CategoryTheory Set Canon Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.Generation

variable {n : ℕ} {m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a)
  (c : Canon.TopologicalSimplex a.len → Ambient (n + 1)) (k : ℕ)

/-- The bound of the spans and of the window against the squared distances of the timed intervals
from the centre. -/
def zoomBound (s : Canon.TopologicalSimplex a.len) : ℝ :=
  (∑ r, ((σ.family.intervals r).hi (Fin.last _) s - (σ.family.intervals r).lo 0 s)) +
    ((σ.family.intervals (Fin.last n)).hi (Fin.last _) s -
        (σ.family.intervals (Fin.last n)).lo 0 s) *
      ∑ i : TimedDir n k, ∑ j,
        ((((σ.family.intervals i.1.castSucc).lo j s - (c s).2 i.1.castSucc) ^ 2)⁻¹ +
          (((σ.family.intervals i.1.castSucc).hi j s - (c s).2 i.1.castSucc) ^ 2)⁻¹)

/-- Intervals about the centres which may be zoomed: inside the confined region at an allowed
scale, with a window narrow against the timed intervals, untimed ones as given. -/
structure IsZoomWindow (ρ S : Canon.TopologicalSimplex a.len → ℝ)
    (D : MovingGrid (Canon.TopologicalSimplex a.len) k₀) : Prop where
  /-- The scale is allowed. -/
  scale : ∀ s, AllowsRowScale (kernelSign n k) (heightAt σ c) (timedAt σ c k) (coordDomain σ c) S s
    (ρ s)
  /-- The bound is not negative. -/
  nonneg : ∀ s, 0 ≤ S s
  /-- The centre is over the span. -/
  centre_mem : ∀ s, (c s).2 ∈ D.span s
  /-- It is between the intervals. -/
  centre_notMem : ∀ s r j, (c s).2 r ∉ Icc (D.lo r j s) (D.hi r j s)
  /-- The untimed intervals are those of the family. -/
  untimed : ∀ s (r : Fin (n + 1)) j, (r : ℕ) < morseStart n k →
    D.lo r j s = (σ.family.intervals r).lo j s ∧ D.hi r j s = (σ.family.intervals r).hi j s
  /-- The timed spans are confined. -/
  rows_le : ∀ s, ∀ x ∈ D.span s, ∀ i : TimedDir n k,
    |x i.1.castSucc - (c s).2 i.1.castSucc| ≤ ρ s ^ 2 * S s
  /-- So is the window. -/
  window_le : ∀ s, ∀ x ∈ D.span s, |x (Fin.last n) - (c s).2 (Fin.last n)| ≤ ρ s ^ 3 * S s
  /-- The window is narrow against the timed intervals. -/
  narrow : ∀ s, ∀ x ∈ D.span s, ∀ (i : TimedDir n k) j,
    ∀ y ∈ Icc (D.lo i.1.castSucc j s) (D.hi i.1.castSucc j s),
      |x (Fin.last n) - (c s).2 (Fin.last n)| ≤ ρ s * S s * (y - (c s).2 i.1.castSucc) ^ 2

variable {σ c k}

/-- A width is positive. -/
theorem width_pos (r : Fin (n + 1)) (s : Canon.TopologicalSimplex a.len) :
    0 < (σ.family.intervals r).hi (Fin.last _) s - (σ.family.intervals r).lo 0 s :=
  sub_pos.2 (((σ.family.intervals r).lo_lt_hi 0 s).trans_le
    ((σ.family.intervals r).monotone_hi s (Fin.zero_le _)))

/-- The bound is not negative. -/
theorem zoomBound_nonneg (s : Canon.TopologicalSimplex a.len) : 0 ≤ zoomBound σ c k s :=
  add_nonneg (Finset.sum_nonneg fun r _ ↦ (width_pos r s).le) (mul_nonneg (width_pos _ s).le
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))

/-- Each span is within the bound. -/
theorem width_le_zoomBound (r : Fin (n + 1)) (s : Canon.TopologicalSimplex a.len) :
    (σ.family.intervals r).hi (Fin.last _) s - (σ.family.intervals r).lo 0 s ≤
      zoomBound σ c k s :=
  le_add_of_le_of_nonneg
    (Finset.single_le_sum (fun r _ ↦ (width_pos (σ := σ) r s).le) (Finset.mem_univ r))
    (mul_nonneg (width_pos _ s).le
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))

/-- The bound is continuous at a Morse centre. -/
theorem HasMorseCentre.continuous_zoomBound (h : HasMorseCentre σ c k) :
    Continuous (zoomBound σ c k) := by
  have hI : ∀ r j, Continuous (fun s ↦ (σ.family.intervals r).lo j s) ∧
      Continuous fun s ↦ (σ.family.intervals r).hi j s := fun r j ↦
    ⟨(σ.family.intervals r).continuous_lo j, (σ.family.intervals r).continuous_hi j⟩
  have hc : ∀ r, Continuous fun s ↦ (c s).2 r := fun r ↦
    (continuous_apply r).comp (continuous_snd.comp h.continuous)
  have hW : ∀ r, Continuous fun s ↦
      (σ.family.intervals r).hi (Fin.last _) s - (σ.family.intervals r).lo 0 s := fun r ↦
    (hI r _).2.sub (hI r 0).1
  refine (continuous_finsetSum _ fun r _ ↦ hW r).add ((hW _).mul
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_))
  have hne := fun s ↦ (h.isCentre s).isBetween i.1.castSucc j
  refine ((((hI _ j).1.sub (hc _)).pow 2).inv₀ fun s ↦ pow_ne_zero 2 (sub_ne_zero.2 fun e ↦ ?_)).add
    ((((hI _ j).2.sub (hc _)).pow 2).inv₀ fun s ↦ pow_ne_zero 2 (sub_ne_zero.2 fun e ↦ ?_))
  · exact hne s ⟨e.le, e.symm.le.trans ((σ.family.intervals _).lo_lt_hi j s).le⟩
  · exact hne s ⟨((σ.family.intervals _).lo_lt_hi j s).le.trans e.le, e.ge⟩

/-- The window is narrow against each timed interval by the bound. -/
theorem HasMorseCentre.width_le_zoomBound_mul_sq (h : HasMorseCentre σ c k)
    (s : Canon.TopologicalSimplex a.len) (i : TimedDir n k) (j) {y : ℝ}
    (hy : y ∈ Icc ((σ.family.intervals i.1.castSucc).lo j s)
      ((σ.family.intervals i.1.castSucc).hi j s)) :
    (σ.family.intervals (Fin.last n)).hi (Fin.last _) s -
        (σ.family.intervals (Fin.last n)).lo 0 s ≤
      zoomBound σ c k s * (y - (c s).2 i.1.castSucc) ^ 2 := by
  set x := (c s).2 i.1.castSucc
  set L := (σ.family.intervals i.1.castSucc).lo j s
  set R := (σ.family.intervals i.1.castSucc).hi j s
  set W := (σ.family.intervals (Fin.last n)).hi (Fin.last _) s -
    (σ.family.intervals (Fin.last n)).lo 0 s
  have hW : 0 < W := width_pos _ s
  have hle : W * (((L - x) ^ 2)⁻¹ + ((R - x) ^ 2)⁻¹) ≤ zoomBound σ c k s := by
    refine (mul_le_mul_of_nonneg_left ?_ hW.le).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun r _ ↦ (width_pos r s).le))
    exact (Finset.single_le_sum (f := fun j' ↦
      (((σ.family.intervals i.1.castSucc).lo j' s - x) ^ 2)⁻¹ +
        (((σ.family.intervals i.1.castSucc).hi j' s - x) ^ 2)⁻¹)
      (fun j' _ ↦ by positivity) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' : TimedDir n k ↦ ∑ j',
          ((((σ.family.intervals i'.1.castSucc).lo j' s - (c s).2 i'.1.castSucc) ^ 2)⁻¹ +
            (((σ.family.intervals i'.1.castSucc).hi j' s - (c s).2 i'.1.castSucc) ^ 2)⁻¹))
          (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ by positivity) (Finset.mem_univ i))
  have key : ∀ d : ℝ, d ≠ 0 → d ^ 2 ≤ (y - x) ^ 2 → W ≤ W * (d ^ 2)⁻¹ * (y - x) ^ 2 :=
    fun d hd hdy ↦ by
      rw [mul_assoc]
      refine le_mul_of_one_le_right hW.le ?_
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      exact hdy
  have hsq : 0 ≤ (y - x) ^ 2 := sq_nonneg _
  rcases lt_or_ge x L with hx | hx
  · refine (key (L - x) (sub_pos.2 hx).ne' (by nlinarith [hy.1])).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ?_ hW.le).trans hle) hsq)
    exact le_add_of_nonneg_right (by positivity)
  · have hxR : R < x := not_le.1 fun e ↦ (h.isCentre s).isBetween i.1.castSucc j ⟨hx, e⟩
    refine (key (R - x) (sub_neg.2 hxR).ne (by nlinarith [hy.2])).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ?_ hW.le).trans hle) hsq)
    exact le_add_of_nonneg_left (by positivity)

/-- Intervals scaled about the centre by positive factors have the centre over their span and
between them. -/
theorem HasMorseCentre.centre_of_scaled (h : HasMorseCentre σ c k)
    {D : MovingGrid (Canon.TopologicalSimplex a.len) k₀} {s : Canon.TopologicalSimplex a.len}
    {e : Fin (n + 1) → ℝ} (he : ∀ r, 0 < e r)
    (hD : ∀ r j, D.lo r j s = (c s).2 r + e r * ((σ.family.intervals r).lo j s - (c s).2 r) ∧
      D.hi r j s = (c s).2 r + e r * ((σ.family.intervals r).hi j s - (c s).2 r)) :
    (c s).2 ∈ D.span s ∧ ∀ r j, (c s).2 r ∉ Icc (D.lo r j s) (D.hi r j s) := by
  refine ⟨fun r ↦ ?_, fun r j hj ↦ ?_⟩
  · obtain ⟨h₃, h₄⟩ := σ.family.isBordismFamily_total.mem_box _ (h.isCentre s).1 r
    simp only [timeParam] at h₃ h₄
    rw [(hD r 0).1, (hD r _).2]
    constructor <;> nlinarith [he r]
  · rw [(hD r j).1, (hD r j).2] at hj
    exact (h.isCentre s).isBetween r j
      ⟨by nlinarith [hj.1, he r], by nlinarith [hj.2, he r]⟩

/-- The span of intervals scaled about the centre is within the scaled widths of it. -/
theorem HasMorseCentre.abs_sub_le_of_scaled (h : HasMorseCentre σ c k)
    {D : MovingGrid (Canon.TopologicalSimplex a.len) k₀} {s : Canon.TopologicalSimplex a.len}
    {e : Fin (n + 1) → ℝ} (he : ∀ r, 0 < e r)
    (hD : ∀ r j, D.lo r j s = (c s).2 r + e r * ((σ.family.intervals r).lo j s - (c s).2 r) ∧
      D.hi r j s = (c s).2 r + e r * ((σ.family.intervals r).hi j s - (c s).2 r))
    {x : Fin (n + 1) → ℝ} (hx : x ∈ D.span s) (r : Fin (n + 1)) :
    |x r - (c s).2 r| ≤
      e r * ((σ.family.intervals r).hi (Fin.last _) s - (σ.family.intervals r).lo 0 s) := by
  obtain ⟨h₃, h₄⟩ := σ.family.isBordismFamily_total.mem_box _ (h.isCentre s).1 r
  simp only [timeParam] at h₃ h₄
  have hxr := hx r
  rw [(hD r 0).1, (hD r _).2] at hxr
  obtain ⟨h₁, h₂⟩ := hxr
  rw [abs_le]
  constructor <;> nlinarith [he r]

/-- **The zoomed intervals.** At a scale allowed for the bound, the timed intervals zoomed by its
square and the window by its fifth power about the centre may be zoomed. -/
theorem HasMorseCentre.isZoomWindow_of_eq (h : HasMorseCentre σ c k)
    {ρ : Canon.TopologicalSimplex a.len → ℝ}
    (hρ : ∀ s, AllowsRowScale (kernelSign n k) (heightAt σ c) (timedAt σ c k) (coordDomain σ c)
      (zoomBound σ c k) s (ρ s))
    {D : MovingGrid (Canon.TopologicalSimplex a.len) k₀}
    (huntimed : ∀ s (r : Fin (n + 1)) j, (r : ℕ) < morseStart n k →
      D.lo r j s = (σ.family.intervals r).lo j s ∧ D.hi r j s = (σ.family.intervals r).hi j s)
    (htimed : ∀ s (i : TimedDir n k) j,
      let r := i.1.castSucc
      D.lo r j s = (c s).2 r + ρ s ^ 2 * ((σ.family.intervals r).lo j s - (c s).2 r) ∧
        D.hi r j s = (c s).2 r + ρ s ^ 2 * ((σ.family.intervals r).hi j s - (c s).2 r))
    (hlast : ∀ s j,
      let r := Fin.last n
      D.lo r j s = (c s).2 r + ρ s ^ 5 * ((σ.family.intervals r).lo j s - (c s).2 r) ∧
        D.hi r j s = (c s).2 r + ρ s ^ 5 * ((σ.family.intervals r).hi j s - (c s).2 r)) :
    IsZoomWindow σ c k ρ (zoomBound σ c k) D := by
  let e : Fin (n + 1) → Canon.TopologicalSimplex a.len → ℝ := fun r s ↦
    if (r : ℕ) < morseStart n k then 1 else if r = Fin.last n then ρ s ^ 5 else ρ s ^ 2
  have he : ∀ r s, e r s = if (r : ℕ) < morseStart n k then 1
      else if r = Fin.last n then ρ s ^ 5 else ρ s ^ 2 := fun _ _ ↦ rfl
  have hD : ∀ s r j,
      D.lo r j s = (c s).2 r + e r s * ((σ.family.intervals r).lo j s - (c s).2 r) ∧
        D.hi r j s = (c s).2 r + e r s * ((σ.family.intervals r).hi j s - (c s).2 r) := by
    intro s r j
    rw [he]
    split_ifs with h₁ h₂
    · rw [(huntimed s r j h₁).1, (huntimed s r j h₁).2]
      exact ⟨by ring, by ring⟩
    · subst h₂
      exact hlast s j
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 h₂
      exact htimed s ⟨i, not_lt.1 h₁⟩ j
  clear_value e
  have hpos : ∀ r s, 0 < e r s := fun r s ↦ by
    have := (hρ s).1
    rw [he]
    split_ifs <;> positivity
  refine
    { scale := hρ
      nonneg := zoomBound_nonneg
      centre_mem := fun s ↦ (h.centre_of_scaled (fun r ↦ hpos r s) (hD s)).1
      centre_notMem := fun s ↦ (h.centre_of_scaled (fun r ↦ hpos r s) (hD s)).2
      untimed := fun s r j hr ↦ ?_
      rows_le := fun s x hx i ↦ ?_
      window_le := fun s x hx ↦ ?_
      narrow := fun s x hx i j y hy ↦ ?_ }
  · exact huntimed s r j hr
  · have hi : ¬ ((i.1.castSucc : Fin (n + 1)) : ℕ) < morseStart n k := by simpa using i.2
    refine (h.abs_sub_le_of_scaled (fun r ↦ hpos r s) (hD s) hx _).trans ?_
    rw [he, if_neg hi, if_neg (Fin.castSucc_lt_last i.1).ne]
    exact mul_le_mul_of_nonneg_left (width_le_zoomBound _ s) (by have := (hρ s).1; positivity)
  all_goals
    have hlast : e (Fin.last n) s = ρ s ^ 5 := by
      have : ¬ ((Fin.last n : Fin (n + 1)) : ℕ) < morseStart n k := by
        unfold morseStart
        split_ifs <;> simp
      rw [he, if_neg this, if_pos rfl]
    have hp := (hρ s).1
    have hx' := h.abs_sub_le_of_scaled (fun r ↦ hpos r s) (hD s) hx (Fin.last n)
    rw [hlast] at hx'
  · refine hx'.trans ?_
    calc _ ≤ ρ s ^ 5 * zoomBound σ c k s :=
          mul_le_mul_of_nonneg_left (width_le_zoomBound _ s) (by positivity)
      _ ≤ ρ s ^ 3 * zoomBound σ c k s := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hp.le (hρ s).2.1.le (by norm_num)) (zoomBound_nonneg s)
  · have hi : ¬ ((i.1.castSucc : Fin (n + 1)) : ℕ) < morseStart n k := by simpa using i.2
    have hei : e i.1.castSucc s = ρ s ^ 2 := by
      rw [he, if_neg hi, if_neg (Fin.castSucc_lt_last i.1).ne]
    rw [(hD s _ j).1, (hD s _ j).2, hei] at hy
    set x₀ := (c s).2 i.1.castSucc
    set y' := x₀ + (y - x₀) / ρ s ^ 2
    have hy' : y' ∈ Icc ((σ.family.intervals i.1.castSucc).lo j s)
        ((σ.family.intervals i.1.castSucc).hi j s) := by
      have hq : 0 < ρ s ^ 2 := by positivity
      constructor <;> simp only [y'] <;>
        first
          | (rw [← le_sub_iff_add_le', div_le_iff₀ hq]; linarith [hy.2])
          | (rw [← sub_le_iff_le_add', le_div_iff₀ hq]; linarith [hy.1])
    have hle := h.width_le_zoomBound_mul_sq s i j hy'
    have e₀ : y - x₀ = ρ s ^ 2 * (y' - x₀) := by simp only [y']; field_simp; ring
    refine hx'.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_)
    rw [e₀]
    ring

end CobordismGeneral.Generation
