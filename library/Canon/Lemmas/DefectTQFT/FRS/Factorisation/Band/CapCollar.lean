/-
Collars of a cut sheet which are the bent bands in the half-discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Collar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Model
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PoleDisc

/-!
# Collars bent in the half-discs of a cut sheet

Such a collar has in each half-disc the lines of the bent band, but for the shallow part near the
pole, where its lines become parallel to the diameter through the pole.  The points of the
half-disc beyond the diameter outside a small central part are those of its lines over the angles
of the half turn, and their depths are read off the radii.

## Main definitions

* `DefectTQFT.FRS.IntervalCut.CapCollar Y r δ κ`: the collars.

## Main results

* `DefectTQFT.FRS.IntervalCut.CapCollar.exists_point_eq_polar`: the points of the half-disc.
* `DefectTQFT.FRS.IntervalCut.CapCollar.exists_push_eq`: the moved points among them.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

namespace CapBand

variable {b : Bool} {r : ℝ → ℝ} {δ κ : ℝ} (B : CapBand b r δ κ)

theorem radius_zero (φ : ℝ) : B.radius 0 φ = 1 := by
  rw [B.radius_band 0 (left_mem_Icc.2 zero_le_one), zero_mul, sub_zero]

theorem angle_of_le_zero {t φ : ℝ} (h : φ ≤ 0) : B.angle t φ = φ :=
  B.angle_eq t φ fun h' => by linarith [h'.1]

theorem angle_of_pi_le {t φ : ℝ} (h : π ≤ φ) : B.angle t φ = φ :=
  B.angle_eq t φ fun h' => by linarith [h'.2]

/-- The angles of the half turn stay there. -/
theorem angle_mem {t φ : ℝ} (h : φ ∈ Icc 0 π) : B.angle t φ ∈ Icc 0 π :=
  ⟨(B.angle_of_le_zero le_rfl).symm.le.trans ((B.angle_mono t).monotone h.1),
    ((B.angle_mono t).monotone h.2).trans (B.angle_of_pi_le le_rfl).le⟩

theorem continuous_angle (t : ℝ) : Continuous (B.angle t) :=
  B.angle_smooth.continuous.comp (continuous_const.prodMk continuous_id)

/-- A radius between that of the depth `5` and `1`, at an angle of the half turn, is reached by
the band. -/
theorem exists_param {ψ ρ : ℝ} (hψ : ψ ∈ Icc 0 π) (hρ : ρ ∈ Icc (B.radius 5 ψ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 5, ∃ φ ∈ Icc 0 π, B.angle t φ = ψ ∧ B.radius t ψ = ρ := by
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' (f := (B.radius · ψ))
    (show (0 : ℝ) ≤ 5 by norm_num)
    (B.radius_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (show ρ ∈ Icc (B.radius 5 ψ) (B.radius 0 ψ) by rwa [B.radius_zero])
  obtain ⟨φ, hφ, hφeq⟩ := intermediate_value_Icc (f := B.angle t) Real.pi_pos.le
    (B.continuous_angle t).continuousOn (show ψ ∈ Icc (B.angle t 0) (B.angle t π) by
      rwa [B.angle_of_le_zero le_rfl, B.angle_of_pi_le le_rfl])
  exact ⟨t, ht, φ, hφ, hφeq, hteq⟩

/-- Depths below `1/10` give radii above `9/10`. -/
theorem lt_radius_of_lt (hr : IsLineRadius r) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 10)) (φ : ℝ) :
    9 / 10 < B.radius t φ := by
  rw [B.radius_band t ⟨ht.1, by linarith [ht.2]⟩]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 - r φ ≤ 3 / 5 by linarith [(hr.mem φ).1]) ht.1,
    ht.2]

end CapBand

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

/-- A collar of a cut sheet which is the bent band in the two half-discs; in the shallow part near
a pole its lines are parallel to the diameter through the pole. -/
structure IntervalCut.CapCollar (Y : IntervalCut X f ε M N U U' ψ ψ') (r : ℝ → ℝ) (δ κ : ℝ) where
  /-- The collar. -/
  collar : BoundaryCollar Y.sheet.carrier
  /-- The bands. -/
  band : ∀ b, CapBand b r δ κ
  /-- The bottom of the band at an angle. -/
  bottom : Bool → ℝ → collar.base.carrier
  point_zero : ∀ b, ∀ φ ∈ Icc (-δ / 4) (π + δ / 4),
    collar.point 0 (bottom b φ) = Y.cap b (capPolar b 1 φ)
  point_eq : ∀ b, ∀ t ∈ Icc (0 : ℝ) 5, ∀ φ ∈ Icc (-δ / 4) (π + δ / 4),
    (1 / 10 ≤ t ∨ φ ∉ Ioo (π / 2 - 1 / 10) (π / 2 + 1 / 10) ∨ φ = π / 2) →
      collar.point t (bottom b φ) = Y.cap b
        (capPolar b ((band b).radius t ((band b).angle t φ)) ((band b).angle t φ))
  point_pole : ∀ b, ∀ t ∈ Icc (0 : ℝ) (1 / 10), ∀ φ ∈ Icc (π / 2 - 1 / 10) (π / 2 + 1 / 10),
    ∃ ρ ∈ Icc (4 / 5 : ℝ) 1, ∃ χ ∈ Icc (π / 2 - 1 / 5) (π / 2 + 1 / 5),
      collar.point t (bottom b φ) = Y.cap b (capPolar b ρ χ)
  vertical : ∀ b, ∃ u₀ > (0 : ℝ), ∀ x ∈ Ioo (-u₀) u₀, ∀ u ∈ Ico 0 u₀,
    collar.depth (Y.cap b (x, side b * (√(1 - x ^ 2) - u))) < 1 ∧
      collar.proj (Y.cap b (x, side b * (√(1 - x ^ 2) - u))) =
        Y.cap b (x, side b * √(1 - x ^ 2))
  outside : ∀ t ∈ Icc (0 : ℝ) 5, ∀ m, (∀ b, ∀ φ ∈ Icc (-δ / 4) (π + δ / 4), bottom b φ ≠ m) →
    ∀ b, ∀ p ∈ discCap ε b, collar.point t m = Y.cap b p → side b * p.2 ≤ -δ / 50

namespace IntervalCut.CapCollar

variable {Y : IntervalCut X f ε M N U U' ψ ψ'} {r : ℝ → ℝ} {δ κ : ℝ} (K : Y.CapCollar r δ κ)
  (hr : IsLineRadius r) (hδ : 0 < δ) (b : Bool)

include hδ in
omit [BraidedCategory C] [MonObj A] in
theorem half_turn_subset : Icc 0 π ⊆ Icc (-δ / 4) (π + δ / 4) :=
  Icc_subset_Icc (by linarith) (by linarith)

include hδ in
/-- The lines over the half turn are in the half-disc beyond the diameter. -/
theorem point_mem_capRegion {t φ : ℝ} (ht : t ∈ Icc (0 : ℝ) 5) (hφ : φ ∈ Icc 0 π) :
    K.collar.point t (K.bottom b φ) ∈ Y.capRegion 0 b := by
  by_cases h : 1 / 10 ≤ t ∨ φ ∉ Ioo (π / 2 - 1 / 10) (π / 2 + 1 / 10) ∨ φ = π / 2
  · rw [K.point_eq b t ht φ (half_turn_subset hδ hφ) h]
    have hle : (K.band b).radius t ((K.band b).angle t φ) ≤ 1 := by
      rw [← (K.band b).radius_zero ((K.band b).angle t φ)]
      exact ((K.band b).radius_anti _).antitoneOn (left_mem_Icc.2 (by norm_num)) ht ht.1
    have hmem := Y.capPolarMap_mem_capRegion b
      (p := (1 - (K.band b).radius t ((K.band b).angle t φ), (K.band b).angle t φ))
      ⟨by linarith, by linarith [(K.band b).radius_pos t ((K.band b).angle t φ)]⟩
      ((K.band b).angle_mem hφ)
    simpa [IntervalCut.capPolarMap] using hmem
  · simp only [not_or, not_le, not_not] at h
    obtain ⟨ρ, hρ, χ, hχ, he⟩ := K.point_pole b t ⟨ht.1, h.1.le⟩ φ (Ioo_subset_Icc_self h.2.1)
    rw [he]
    have hmem := Y.capPolarMap_mem_capRegion b (p := (1 - ρ, χ))
      ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
      ⟨by linarith [hχ.1, Real.two_le_pi], by linarith [hχ.2, Real.two_le_pi]⟩
    simpa [IntervalCut.capPolarMap] using hmem

include hr hδ in
/-- Off the centre and the circle the polar points of the half turn are points of the lines, deep
enough that the bent band gives them. -/
theorem exists_point_eq_polar {ρ χ : ℝ} (hχ : χ ∈ Icc 0 π)
    (hρ : ρ ∈ Icc ((K.band b).radius 5 χ) (9 / 10)) :
    ∃ t ∈ Icc (1 / 10 : ℝ) 5, ∃ φ ∈ Icc 0 π, (K.band b).angle t φ = χ ∧
      (K.band b).radius t χ = ρ ∧
      K.collar.point t (K.bottom b φ) = Y.cap b (capPolar b ρ χ) := by
  obtain ⟨t, ht, φ, hφ, ha, hρt⟩ := (K.band b).exists_param hχ ⟨hρ.1, by linarith [hρ.2]⟩
  have ht' : 1 / 10 ≤ t := not_lt.1 fun h => by
    linarith [(K.band b).lt_radius_of_lt hr ⟨ht.1, h⟩ χ, hρ.2]
  refine ⟨t, ⟨ht', ht.2⟩, φ, hφ, ha, hρt, ?_⟩
  rw [K.point_eq b t ht φ (half_turn_subset hδ hφ) (Or.inl ht'), ha, hρt]

/-- A point of depth in `[1, 5]` over the half turn is the moved one of a point of its line. -/
theorem exists_push_eq {t φ : ℝ} (ht : t ∈ Icc (1 : ℝ) 5) :
    ∃ s ∈ Icc (0 : ℝ) 5, K.collar.push (K.collar.point s (K.bottom b φ)) =
      K.collar.point t (K.bottom b φ) ∧ (t = 1 → s = 0) := by
  set s := BoundaryCollar.shift.symm t with hs
  have hst : BoundaryCollar.shift s = t := BoundaryCollar.shift.apply_symm_apply t
  have h0 : BoundaryCollar.shift 0 = 1 := by rw [BoundaryCollar.shift_of_le zero_le_one, zero_add]
  have h5 : BoundaryCollar.shift 5 = 5 := BoundaryCollar.shift_of_ge (by norm_num)
  have hm := BoundaryCollar.strictMono_shift
  have hs0 : 0 ≤ s := hm.le_iff_le.1 (by rw [h0, hst]; exact ht.1)
  refine ⟨s, ⟨hs0, hm.le_iff_le.1 (by rw [h5, hst]; exact ht.2)⟩, ?_, fun h => hm.injective ?_⟩
  · rw [K.collar.push_point hs0, hst]
  · rw [hst, h0, h]

end IntervalCut.CapCollar

end DefectTQFT.FRS

end
