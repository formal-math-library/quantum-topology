/-
Lemmas only: the thin circles as graphs over the cores in positive bands.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ShiftZeros
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTranslates
import Canon.Lemmas.FloerAnalysis.HS.OrientedBand
import Canon.Lemmas.FloerAnalysis.HS.Proofs.RoundTriangle
import Canon.Lemmas.FloerAnalysis.HS.SlideBaseExists

/-!
# Where the thin circles rise over the cores

In positive bands about the circles before a slide the thin family runs along graphs with the
signs of `c - cos (s - φ)`: the turned round bands have `φ = -π` and `c` the cosine at the common
points of the round circles, the oriented bands off the pants `φ = -π / 2` and `c = 0`.  The
slid circle is on its graph left of the junction.

## Main results

* `FarFloer.Signs.thinTop`, `FarFloer.Signs.thinBottom`: the rising and the falling zeros.
* `FarFloer.Signs.posHeight_sign`, `deriv_posHeight_pos`: the signs and the slope.
* `FarFloer.Signs.mem_range_thinCurve_iff_of_le`: the slid circle left of the junction.
* `FarFloer.Signs.tendsto_topCos`: the limits of the zeros.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {K : Set S} (B : SlideFrame S d K)

/-- The radii of the circles before the slide on the pants. -/
def coreRadius (l : Fin d) : ℝ :=
  if l = B.slid then (B.shape.oldRight - B.shape.oldLeft) / 2
  else (B.shape.keptRight - B.shape.keptLeft) / 2

/-- The positive bands about the circles before the slide. -/
def posBand (l : Fin d) : ℝ × ℝ → S :=
  if l = B.slid ∨ l = B.kept then flipBand (B.shell l) else orientedBand (B.shell l)

/-- The phases of the heights in them. -/
def topPhase (l : Fin d) : ℝ :=
  if l = B.slid ∨ l = B.kept then -π else -(π / 2)

/-- The cosines at the zeros of the heights. -/
def topCos (ν η : ℝ) (l : Fin d) : ℝ :=
  if l = B.slid then crossCos (coreRadius B l) ((1 + ν) / 2) (-((1 - ν) / 2)) η
  else if l = B.kept then crossCos (coreRadius B l) (1 / 2) 0 η else 0

/-- The heights of the thin circles in the positive bands. -/
def posHeight (ν η : ℝ) (l : Fin d) (s : ℝ) : ℝ :=
  if l = B.slid ∨ l = B.kept then -translateHeight B ν (1 / 2) 0 l (η, s + π) else η * Real.sin s

/-- The point where a thin circle rises over its core. -/
def thinTop (ν η : ℝ) (l : Fin d) : S :=
  posBand B l (topPhase B l + Real.arccos (topCos B ν η l), 0)

/-- The point where it falls below. -/
def thinBottom (ν η : ℝ) (l : Fin d) : S :=
  posBand B l (topPhase B l - Real.arccos (topCos B ν η l), 0)

/-- The radii are positive. -/
theorem coreRadius_pos (l : Fin d) : 0 < coreRadius B l := by
  unfold coreRadius
  split_ifs
  · linarith [B.shape.old_lt]
  · linarith [B.shape.kept_lt]

/-- The positive bands are bands. -/
theorem isBand_posBand (l : Fin d) : IsBand (posBand B l) := by
  unfold posBand
  split_ifs
  exacts [(B.isBandFamily_shell.isBand l).flipBand,
    isBand_orientedBand (B.isBandFamily_shell.isBand l)]

/-- The points of the round bands lie in the window. -/
theorem roundPoint_mem_window {l : Fin d} (hl : l = B.slid ∨ l = B.kept) (θ : ℝ) {y : ℝ}
    (hy : |y| ≤ 2) :
    roundPoint (if l = B.slid then (B.shape.oldLeft + B.shape.oldRight) / 2
      else (B.shape.keptLeft + B.shape.keptRight) / 2) (coreRadius B l) B.δ (θ, y) ∈ B.window := by
  obtain ⟨-, s1, s2, s3, s4, s5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_roundRadius_sub_le (coreRadius_pos B l) B.δ_pos hy)
  refine roundPoint_mem ?_
  simp only [coreRadius] at h1 h2 ⊢
  rcases hl with rfl | rfl
  · simp only [↓reduceIte] at h1 h2 ⊢
    exact B.range_roundCurve_subset_window (by linarith)
      (Or.inl (Or.inl ⟨by linarith, by linarith⟩)) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  · simp only [B.kept_ne, if_false] at h1 h2 ⊢
    exact B.range_roundCurve_subset_window (by linarith)
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)

/-- The bands of the pants are round. -/
theorem shell_eq_roundBand {l : Fin d} (hl : l = B.slid ∨ l = B.kept) :
    B.shell l = roundBand B.chart (if l = B.slid then (B.shape.oldLeft + B.shape.oldRight) / 2
      else (B.shape.keptLeft + B.shape.keptRight) / 2) (coreRadius B l) B.δ := by
  rcases hl with rfl | rfl
  · simp [coreRadius, B.shell_slid]
  · simp [coreRadius, B.kept_ne, B.shell_kept]

/-- The positive bands are positive. -/
theorem isPositive_posBand (l : Fin d) : IsPositiveAt (posBand B l) 0 := by
  unfold posBand
  split_ifs with h
  · rw [shell_eq_roundBand B h]
    exact isPositive_flip_roundBand B.isDisc (coreRadius_pos B l) B.δ_pos fun θ y hy =>
      B.window_subset (roundPoint_mem_window B h θ hy)
  · exact isPositive_orientedBand (B.isBandFamily_shell.isBand l)

/-- A point of a positive band is one of the band, at the same distance from the core. -/
theorem exists_shell_eq_posBand (l : Fin d) (p : ℝ × ℝ) :
    ∃ q : ℝ × ℝ, |q.2| = |p.2| ∧ B.shell l q = posBand B l p := by
  unfold posBand
  split_ifs
  · exact ⟨(p.1 + π, -p.2), abs_neg _, rfl⟩
  · obtain ⟨α, e, hcase, hval⟩ := exists_orientedBand_eq (B.shell l)
    refine ⟨(p.1 + α, e * p.2), ?_, (hval p).symm⟩
    rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp

/-- The middle lines of the positive bands are the circles before the slide. -/
theorem range_posBand_zero (l : Fin d) :
    (range fun s => posBand B l (s, 0)) = range (B.coreCurve l) := by
  rw [B.range_coreCurve]
  unfold posBand
  split_ifs
  · exact Subset.antisymm (range_subset_iff.2 fun s => ⟨s + π, by simp [flipBand]⟩)
      (range_subset_iff.2 fun s => ⟨s - π, by simp [flipBand]⟩)
  · obtain ⟨α, e, -, hval⟩ := exists_orientedBand_eq (B.shell l)
    simp only [hval, mul_zero]
    exact Subset.antisymm (range_subset_iff.2 fun s => ⟨s + α, rfl⟩)
      (range_subset_iff.2 fun s => ⟨s - α, by simp⟩)

/-- The graphs of the heights in the positive bands are those in the bands. -/
theorem range_posHeight (ν η : ℝ) (l : Fin d) :
    (range fun s => posBand B l (s, posHeight B ν η l s)) =
      range fun s => B.shell l (s, translateHeight B ν (1 / 2) 0 l (η, s)) := by
  unfold posBand posHeight
  split_ifs with h
  · exact Subset.antisymm (range_subset_iff.2 fun s => ⟨s + π, by simp [flipBand]⟩)
      (range_subset_iff.2 fun s => ⟨s - π, by simp [flipBand]⟩)
  · have hw : ∀ s, translateHeight B ν (1 / 2) 0 l (η, s) = η * Real.sin s := fun s => by
      simp [translateHeight, not_or.1 h, wave]
    obtain ⟨α, e, hcase, hval⟩ := exists_orientedBand_eq (B.shell l)
    have hsin : ∀ s, Real.sin (s + α) = e * Real.sin s := fun s => by
      rcases hcase with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp [Real.sin_add_pi]
    simp only [hw, hval]
    refine Subset.antisymm (range_subset_iff.2 fun s => ⟨s + α, ?_⟩)
      (range_subset_iff.2 fun s => ⟨s - α, ?_⟩)
    · simp [hsin, mul_left_comm]
    · have := hsin (s - α)
      rw [sub_add_cancel] at this
      simp [this, mul_left_comm]

/-- The limit of the cosines as the displacement tends to zero. -/
theorem tendsto_topCos {ν : ℝ} (hν : 0 < ν) (l : Fin d) :
    Tendsto (fun η => topCos B ν η l) (𝓝 0)
      (𝓝 (if l = B.slid then (1 - ν) / (1 + ν) else 0)) := by
  unfold topCos
  split_ifs with hs hk
  · convert tendsto_crossCos (coreRadius_pos B l).ne' (q := -((1 - ν) / 2))
      (show (1 + ν) / 2 ≠ 0 by positivity) using 2
    field_simp
  · convert tendsto_crossCos (coreRadius_pos B l).ne' (q := (0 : ℝ))
      (show (1 / 2 : ℝ) ≠ 0 by norm_num) using 2
    simp
  · exact tendsto_const_nhds

variable {B}

/-- The parameters of the moved circles for small displacements. -/
theorem eventually_abs_lt {ν : ℝ} (hν : 0 < ν) (l : Fin d) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧
      |(1 + ν) / 2 * η| < coreRadius B l + -((1 - ν) / 2) * η ∧
      |1 / 2 * η| < coreRadius B l + 0 * η := by
  have hR := coreRadius_pos B l
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < coreRadius B l / (2 * (1 + ν)) by positivity)]
    with η hη
  obtain ⟨h0, h1⟩ := hη
  rw [lt_div_iff₀ (by positivity)] at h1
  refine ⟨h0, ?_, ?_⟩ <;> rw [abs_of_pos (by positivity)] <;> nlinarith

/-- **The signs of the heights.** -/
theorem posHeight_sign {ν η : ℝ} (hν : 0 < ν) {l : Fin d} (hη : 0 < η)
    (h₁ : |(1 + ν) / 2 * η| < coreRadius B l + -((1 - ν) / 2) * η)
    (h₂ : |1 / 2 * η| < coreRadius B l + 0 * η) (s : ℝ) :
    (0 < posHeight B ν η l s ↔ Real.cos (s - topPhase B l) < topCos B ν η l) ∧
      (posHeight B ν η l s < 0 ↔ topCos B ν η l < Real.cos (s - topPhase B l)) := by
  have hR := coreRadius_pos B l
  have hδ := B.δ_pos
  by_cases h : l = B.slid ∨ l = B.kept
  · simp only [posHeight, topPhase, if_pos h, sub_neg_eq_add, neg_pos, neg_lt_zero]
    rcases h with rfl | rfl
    · simp only [translateHeight, topCos, coreRadius, ↓reduceIte] at hR h₁ ⊢
      exact ⟨shiftHeight_neg_iff hR hδ (by positivity) hη h₁ _,
        shiftHeight_pos_iff hR hδ (by positivity) hη h₁ _⟩
    · simp only [translateHeight, topCos, coreRadius, B.kept_ne, ↓reduceIte] at hR h₂ ⊢
      exact ⟨shiftHeight_neg_iff hR hδ one_half_pos hη h₂ _,
        shiftHeight_pos_iff hR hδ one_half_pos hη h₂ _⟩
  · simp only [posHeight, topPhase, topCos, (not_or.1 h).1, (not_or.1 h).2, or_self, if_false,
      sub_neg_eq_add, Real.cos_add_pi_div_two, neg_lt_zero, neg_pos]
    exact ⟨mul_pos_iff_of_pos_left hη, ⟨fun h' => by nlinarith, fun h' => by nlinarith⟩⟩

/-- **The heights rise at their top zeros.** -/
theorem deriv_posHeight_pos {ν η : ℝ} (hν : 0 < ν) {l : Fin d} (hη : 0 < η)
    (h₁ : |(1 + ν) / 2 * η| < coreRadius B l + -((1 - ν) / 2) * η)
    (h₂ : |1 / 2 * η| < coreRadius B l + 0 * η) (hc : -1 < topCos B ν η l)
    (hc' : topCos B ν η l < 1) :
    0 < deriv (posHeight B ν η l) (topPhase B l + Real.arccos (topCos B ν η l)) := by
  have hR := coreRadius_pos B l
  have hδ := B.δ_pos
  have ht : Real.arccos (topCos B ν η l) ∈ Ioo 0 π := by
    refine ⟨Real.arccos_pos.2 hc', lt_of_le_of_ne (Real.arccos_le_pi _) fun e => ?_⟩
    have := Real.cos_arccos hc.le hc'.le
    rw [e, Real.cos_pi] at this
    linarith
  by_cases h : l = B.slid ∨ l = B.kept
  · have e : posHeight B ν η l = fun s => -translateHeight B ν (1 / 2) 0 l (η, s + π) :=
      funext fun s => if_pos h
    rw [e, deriv.fun_neg, deriv_comp_add_const (fun u => translateHeight B ν (1 / 2) 0 l (η, u)),
      neg_pos]
    simp only [topPhase, if_pos h]
    rw [show ∀ x : ℝ, -π + x + π = x from fun x => by ring]
    rcases h with rfl | rfl
    · simp only [translateHeight, coreRadius, ↓reduceIte] at hR h₁ ht ⊢
      exact deriv_shiftHeight_neg hR hδ (by positivity) hη h₁ ht
    · simp only [translateHeight, coreRadius, B.kept_ne, ↓reduceIte] at hR h₂ ht ⊢
      exact deriv_shiftHeight_neg hR hδ one_half_pos hη h₂ ht
  · have e : posHeight B ν η l = fun s => η * Real.sin s := funext fun s => if_neg h
    simp [e, topPhase, topCos, (not_or.1 h).1, (not_or.1 h).2, hη]

variable [CompactSpace S] in
/-- **Left of the junction the slid circle is round.** -/
theorem mem_range_thinCurve_iff_of_le {ν η : ℝ} (P : IsThinParam B ν η) {z : ℂ}
    (hz : z.re ≤ B.shape.oldRight + ν * η - 2 * thinSigma B ν) :
    z ∈ range (thinCurve B ν η) ↔
      z ∈ roundCircle (B.shape.oldLeft + η) (B.shape.oldRight + ν * η) := by
  have H := P.isThinShape
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_pos; have := P.η_le
  have hνη : ν * η ≤ η := by nlinarith [P.ν_le]
  have : 0 ≤ ν * η := mul_nonneg P.ν_pos.le P.η_pos.le
  rw [thinCurve, mem_range_profileCurve_iff (by linarith) fun x _ => P.slidProfile_pos x]
  have hp := H.mul_thinProfile_of_le (h := √ν * outWidth B) hz
  show _ ↔ roundForm _ _ z = 0
  rw [roundForm_eq]
  unfold slidProfile
  constructor
  · rintro ⟨-, h⟩
    rw [h]
    linarith
  · intro h
    have hx := mem_Icc_of_form_nonpos (x := z.re) (y := z.im) (p := B.shape.oldLeft + η)
      (q := B.shape.oldRight + ν * η) (by linarith) h.le
    exact ⟨⟨hx.1, by linarith [hx.2]⟩, by linarith⟩

end FarFloer.Signs

end
