/-
The window round a circle to cut along in its band.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandLine
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Window

/-!
# The window round the circle

The window without the centre of the loop lies in the band `|a| < 1/4`, its vertical through the
centre on the two lines of the band, and the figure round the circle is what the set with the
figure has there.  Off this narrow band that set is the old one.

## Main definitions

* `DefectTQFT.FRS.sideAngle b`: the angle of the arc on the side `b` of the band.

## Main results

* `DefectTQFT.FRS.IsCircleCollar.ringFrame_mem_ringNet_iff`: the figure in the window.
* `DefectTQFT.FRS.IsCircleCollar.ringFrame_eq_bandLine_iff`: the lines in the window.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

/-- The angle of the arc on the side `b` of the band. -/
def sideAngle (b : Bool) : ℝ :=
  if b then 0 else π

theorem crossingAngle_eq_sideAngle {b : Bool} {a : ℝ} (h : 1 / 16 ≤ side b * a) :
    crossingAngle a = sideAngle b := by
  cases b <;> simp [side] at h
  · exact crossingAngle_of_le (by linarith)
  · exact crossingAngle_of_ge (by linarith)

/-- On the vertical through the centre of the window. -/
theorem ringPolar_sideAngle (b : Bool) (ρ : ℝ) :
    ringPolar (sideAngle b, ρ) = !₂[0, 3 + side b * ρ] := by
  cases b <;> ext i <;> fin_cases i <;> simp [ringPolar, sideAngle, side]

theorem ringFrame_vertical {α : Type*} (g : ℝ × ℝ × ℝ → α) (r l : ℝ) (b : Bool) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ringFrame g r l !₂[0, 3 + side b * ρ] = bandLine g r (sideAngle b) (ringHeight (l * ρ)) := by
  rw [← ringPolar_sideAngle]
  exact IsCircleCollar.ringFrame_polar g r l hρ

/-- The points of the window have small positive height. -/
theorem exists_ringPolar_of_mem_box {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 32) {z : Plane}
    (hz : z ∈ CapPiece.box \ {!₂[0, 3]}) : ∃ φ ρ, 0 < ρ ∧ z = ringPolar (φ, ρ) ∧
      ringHeight (l * ρ) ∈ Ioo 0 (1 / 4) := by
  obtain ⟨φ, hφ⟩ := exists_ringPolar_eq z
  have hρ : 0 < ‖z - !₂[0, 3]‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hz.2 h)
  have hle : ‖z - !₂[0, 3]‖ ≤ 8 := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz.1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by norm_num)]
    simp [Real.norm_eq_abs, sq_abs]
    nlinarith
  refine ⟨φ, _, hρ, hφ.symm, ringHeight_pos (mul_pos hl hρ), ?_⟩
  have h := (le_abs_self _).trans (ringHeight_le_half_abs (l * ‖z - !₂[0, 3]‖))
  rw [abs_of_pos (mul_pos hl hρ)] at h
  nlinarith [mul_le_mul hl' hle hρ.le (by norm_num : (0 : ℝ) ≤ 1 / 32)]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε r l : ℝ}

namespace IsCircleCollar

/-- The window lies in the narrow band. -/
theorem ringFrame_mem_bandSet (hl : 0 < l) (hl' : l ≤ 1 / 32) {z : Plane}
    (hz : z ∈ CapPiece.box \ {!₂[0, 3]}) : ringFrame f r l z ∈ bandSet f r (1 / 4) := by
  obtain ⟨φ, ρ, hρ, rfl, h0, h1⟩ := exists_ringPolar_of_mem_box hl hl' hz
  rw [ringFrame_polar f r l hρ]
  exact bandMap_mem_bandSet f r (q := (φ, ringHeight (l * ρ))) (abs_le.2 ⟨by linarith, h1.le⟩)

/-- **The lines in the window** are on its vertical. -/
theorem ringFrame_eq_bandLine_iff (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    {z : Plane} (hz : z ≠ !₂[0, 3]) (b : Bool) {a : ℝ} (ha : |a| ≤ 3) :
    ringFrame f r l z = bandLine f r (sideAngle b) a ↔
      ∃ ρ > 0, z = !₂[0, 3 + side b * ρ] ∧ a = ringHeight (l * ρ) := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_ringPolar_eq z
    have hρ : 0 < ‖z - !₂[0, 3]‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    rw [← hφ, ringFrame_polar f r l hρ] at h
    obtain ⟨h1, h2, h3⟩ := (hf.bandMap_eq_iff hr (q' := (sideAngle b, a))
      (mul_abs_lt hr hr3 ((abs_ringHeight_lt _).le.trans (by norm_num)))
      (mul_abs_lt hr hr3 ha)).1 h
    simp only at h1 h2 h3
    refine ⟨_, hρ, hφ.symm.trans ?_, h1.symm⟩
    rw [← ringPolar_sideAngle]
    simp only [ringPolar, h2, h3]
  · rintro ⟨ρ, hρ, rfl, rfl⟩
    exact ringFrame_vertical f r l b hρ

/-- **The figure in the window.** -/
theorem ringFrame_mem_ringNet_iff (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hl : 0 < l) (hl' : l ≤ 1 / 32) (G : Set X.carrier) {z : Plane}
    (hz : z ∈ CapPiece.box \ {!₂[0, 3]}) :
    ringFrame f r l z ∈ ringNet f r l G ↔
      z ∈ CapPiece.net ∪ {z | z 0 = 0 ∧ 1 ≤ z 1 ∧ z 1 < 3} := by
  have h2l : 0 < ringHeight (2 * l) := ringHeight_pos (by linarith)
  have hzc : z ≠ !₂[0, 3] := fun h => hz.2 h
  obtain ⟨φ, ρ, hρ, hzp, h0, h1⟩ := exists_ringPolar_of_mem_box hl hl' hz
  have hband : ringFrame f r l z ∈ bandMap f r '' {q | |q.2| < 1} := by
    rw [hzp, ringFrame_polar f r l hρ]
    exact mem_image_of_mem _ (show |ringHeight (l * ρ)| < 1 from abs_lt.2
      ⟨by linarith, by linarith⟩)
  have hline : ∀ b a, ringFrame f r l z = bandLine f r (sideAngle b) a → |a| ≤ 3 →
      ∃ ρ > 0, z = !₂[0, 3 + side b * ρ] ∧ a = ringHeight (l * ρ) := fun b a h ha =>
    (hf.ringFrame_eq_bandLine_iff hr hr3 hzc b ha).1 h
  have hh : ∀ {x y : ℝ}, 0 < x → 0 < y → (ringHeight (l * x) ≤ ringHeight (y * l) ↔ x ≤ y) :=
    fun {x y} _ _ => by
      rw [strictMono_ringHeight.le_iff_le, mul_comm y l]
      exact mul_le_mul_iff_right₀ hl
  constructor
  · rintro (((⟨-, hn⟩ | ⟨a, ha, e⟩) | ⟨a, ha, e⟩) | ⟨w, ⟨t, rfl⟩, e⟩)
    · exact absurd hband hn
    · obtain ⟨x, hx, rfl, rfl⟩ := hline false a e.symm (abs_le.2 ⟨by linarith [ha.1],
        by linarith [ha.2, (le_abs_self _).trans (abs_ringHeight_lt (2 * l)).le]⟩)
      have := (hh hx two_pos).1 ha.2
      exact Or.inr ⟨by simp, by simp [side]; linarith, by simp [side]; linarith⟩
    · obtain ⟨x, hx, rfl, rfl⟩ := hline true a e.symm (abs_le.2 ⟨by linarith [ha.1],
        by linarith [ha.2]⟩)
      have := (hh two_pos hx).1 (by simpa [mul_comm] using ha.1)
      exact Or.inl (Or.inr ⟨by simp, by simp [side]; linarith⟩)
    · have hw : CapPiece.loop t ≠ !₂[0, 3] := fun h =>
        (CapPiece.loop_mem_window true t).2 h
      rw [← hf.injOn_ringFrame hr hr3 hl hw hzc e]
      exact Or.inl (CapPiece.loop_mem_net t)
  · rintro (h | ⟨h0', h1', h3⟩)
    · rcases CapPiece.mem_net_iff.1 h with ⟨t, rfl⟩ | ⟨h0', h5⟩
      · exact Or.inr (mem_image_of_mem _ (mem_range_self t))
      · have e : z = !₂[0, 3 + side true * (z 1 - 3)] := by
          ext i; fin_cases i <;> simp [side, h0']
        have hρ' : 0 < z 1 - 3 := by linarith
        refine Or.inl (Or.inr ⟨ringHeight (l * (z 1 - 3)), ⟨?_, ?_⟩, ?_⟩)
        · simpa [mul_comm] using (hh two_pos hρ').2 (by linarith)
        · linarith [(le_abs_self _).trans (abs_ringHeight_lt (l * (z 1 - 3))).le]
        · exact (ringFrame_vertical f r l true hρ').symm.trans
            (congrArg (ringFrame f r l) e.symm)
    · have e : z = !₂[0, 3 + side false * (3 - z 1)] := by
        ext i; fin_cases i <;> simp [side, h0']
      have hρ' : 0 < 3 - z 1 := by linarith
      refine Or.inl (Or.inl (Or.inr ⟨ringHeight (l * (3 - z 1)), ⟨?_, ?_⟩, ?_⟩))
      · linarith [ringHeight_pos (mul_pos hl hρ')]
      · exact (hh hρ' two_pos).2 (by linarith)
      · exact (ringFrame_vertical f r l false hρ').symm.trans
          (congrArg (ringFrame f r l) e.symm)

/-- Off the narrow band the set with the figure is the old one. -/
theorem mem_ringNet_iff_of_notMem (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hl : 0 < l) (hl' : l ≤ 1 / 32) {G : Set X.carrier}
    (hband : ∀ q : ℝ × ℝ, |q.2| ≤ 1 →
      (bandMap f r q ∈ G ↔ |q.2| = 1 ∨ bandMap f r q ∈ bandArc f r))
    {x : X.carrier} (hx : x ∉ bandSet f r (1 / 4)) : x ∈ ringNet f r l G ↔ x ∈ G := by
  have h2 : ringHeight (2 * l) ∈ Ioo (0 : ℝ) (1 / 4) := by
    refine ⟨ringHeight_pos (by linarith), ?_⟩
    have h := (le_abs_self _).trans (ringHeight_le_half_abs (2 * l))
    rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * l)] at h
    linarith
  have harc : ∀ b a, 1 / 4 < side b * a → |a| ≤ 1 → bandLine f r (sideAngle b) a ∈ G :=
    fun b a ha ha' => (hband (sideAngle b, a) ha').2 (Or.inr ⟨a, abs_le.1 ha',
      show bandMap f r (crossingAngle a, a) = _ by
        rw [crossingAngle_eq_sideAngle (b := b) (by linarith)]⟩)
  constructor
  · rintro (((⟨h, -⟩ | ⟨a, ha, e⟩) | ⟨a, ha, e⟩) | ⟨w, ⟨t, rfl⟩, e⟩)
    · exact h
    · have ha' : |a| ≤ 1 := abs_le.2 ⟨ha.1, by linarith [ha.2, h2.2]⟩
      have hlt : a < -1 / 4 := by
        by_contra hge
        exact hx (e ▸ bandMap_mem_bandSet f r (q := (π, a))
          (abs_le.2 ⟨by linarith, by linarith [ha.2, h2.2]⟩))
      exact e ▸ harc false a (by simp [side]; linarith) ha'
    · have ha' : |a| ≤ 1 := abs_le.2 ⟨by linarith [ha.1, h2.1], ha.2⟩
      have hlt : 1 / 4 < a := by
        by_contra hge
        exact hx (e ▸ bandMap_mem_bandSet f r (q := ((0 : ℝ), a))
          (abs_le.2 ⟨by linarith [ha.1, h2.1], by linarith⟩))
      exact e ▸ harc true a (by simp [side]; linarith) ha'
    · exact absurd (e ▸ ringFrame_mem_bandSet hl hl' (CapPiece.loop_mem_window true t)) hx
  · intro hG
    by_cases h : x ∈ bandMap f r '' {q | |q.2| < 1}
    · obtain ⟨q, hq, rfl⟩ := h
      obtain ⟨h1, h2', h3⟩ := (hf.bandMap_mem_bandArc_iff hr hr3 (hq.le.trans (by norm_num))).1
        (((hband q hq.le).1 hG).resolve_left (ne_of_lt hq))
      have habs : 1 / 4 < |q.2| := not_le.1 fun hle => hx (bandMap_mem_bandSet f r hle)
      have hqe : ∀ b, 1 / 4 < side b * q.2 →
          bandLine f r (sideAngle b) q.2 = bandMap f r q := fun b hb => by
        have hcr := crossingAngle_eq_sideAngle (b := b) (a := q.2) (by linarith)
        exact (hf.bandMap_eq_iff hr (q := (sideAngle b, q.2)) (mul_abs_lt hr hr3
          (h1.trans (by norm_num))) (mul_abs_lt hr hr3 (h1.trans (by norm_num)))).2
          ⟨rfl, by rw [h2', hcr], by rw [h3, hcr]⟩
      rcases lt_abs.1 habs with hp | hn
      · exact Or.inl (Or.inr ⟨q.2, ⟨by linarith [h2.2], (abs_le.1 h1).2⟩,
          (hqe true (by simpa [side] using hp)).trans rfl⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨q.2, ⟨(abs_le.1 h1).1, by linarith [h2.1]⟩,
          (hqe false (by simp [side]; linarith)).trans rfl⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hG, h⟩))

end IsCircleCollar

end DefectTQFT.FRS

end
