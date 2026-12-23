/-
Arcs of the new core of a band surgery as ribbons.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.StartColumn

/-!
# Arcs of the new core

The new core of a band surgery is read by angles; an arc is the part of its ribbon over a set of
angles, and depends on that set modulo full turns only.

## Main definitions

* `DGGPR.Spanning.BandSurgery.coreSet`, `DGGPR.Spanning.BandSurgery.coreArc`.

## Main results

* `DGGPR.Spanning.BandSurgery.coreSet_compl_Ioo`: an arc and the complementary one.
-/

open scoped Manifold ContDiff Real
open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB

noncomputable section

universe v u

namespace DGGPR.Spanning.BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- The points of the new core at the angles in `T`. -/
def coreSet (T : Set ℝ) : Set B.manifold.carrier :=
  (fun θ => B.coreMap (θ, 0, 0)) '' T

/-- Two angles give one point of the core exactly when they differ by full turns. -/
theorem coreMap_axis_eq_iff {θ φ : ℝ} :
    B.coreMap (θ, 0, 0) = B.coreMap (φ, 0, 0) ↔ (θ : Real.Angle) = φ := by
  rw [B.coreMap_eq_iff, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  simp only [and_true]
  have hs := B.sense_mul_self
  rcases Int.units_eq_one_or B.sign with h | h <;> simp only [sense, h] at hs ⊢ <;> push_cast
  · exact exists_congr fun m => ⟨fun e => by linarith, fun e => by linarith⟩
  · exact ⟨fun ⟨m, e⟩ => ⟨-m, by push_cast; linarith⟩,
      fun ⟨m, e⟩ => ⟨-m, by push_cast; linarith⟩⟩

theorem mem_coreSet_iff {θ : ℝ} {T : Set ℝ} :
    B.coreMap (θ, 0, 0) ∈ B.coreSet T ↔ ∃ φ ∈ T, (θ : Real.Angle) = φ :=
  exists_congr fun _ => and_congr_right fun _ => eq_comm.trans B.coreMap_axis_eq_iff

theorem coreSet_union (T T' : Set ℝ) : B.coreSet (T ∪ T') = B.coreSet T ∪ B.coreSet T' :=
  image_union ..

/-- A full turn does not change the points. -/
theorem coreSet_add_two_pi (T : Set ℝ) :
    B.coreSet ((fun θ => θ + 2 * π) '' T) = B.coreSet T := by
  rw [coreSet, image_image]
  exact image_congr fun θ _ => B.coreMap_axis_eq_iff.2 (by simp [Real.Angle.coe_two_pi])

/-- A full turn covers the core. -/
theorem coreSet_Ico (a : ℝ) : B.coreSet (Ico a (a + 2 * π)) = B.coreSet univ := by
  refine (image_mono (subset_univ _)).antisymm ?_
  rintro _ ⟨θ, -, rfl⟩
  refine B.mem_coreSet_iff.2 ⟨toIcoMod Real.two_pi_pos a θ, toIcoMod_mem_Ico ..,
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨toIcoDiv Real.two_pi_pos a θ, ?_⟩⟩
  have := self_sub_toIcoMod Real.two_pi_pos a θ
  simp only [zsmul_eq_mul] at this
  linarith

/-- The core without an open arc is the complementary closed arc. -/
theorem coreSet_compl_Ioo {a b : ℝ} (hab : a ≤ b) (hb : b < a + 2 * π) :
    B.coreSet univ \ B.coreSet (Ioo a b) = B.coreSet (Icc b (a + 2 * π)) := by
  have hpi := Real.two_pi_pos
  apply Subset.antisymm
  · rintro x ⟨hx, hx'⟩
    rw [← B.coreSet_Ico b] at hx
    obtain ⟨θ, hθ, rfl⟩ := hx
    refine mem_image_of_mem _ ⟨hθ.1, ?_⟩
    by_contra hlt
    refine hx' (B.mem_coreSet_iff.2 ⟨θ - 2 * π, ⟨by linarith [not_le.1 hlt], by linarith [hθ.2]⟩,
      by simp [Real.Angle.coe_two_pi]⟩)
  · rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨mem_image_of_mem _ trivial, fun h => ?_⟩
    obtain ⟨φ, hφ, e⟩ := B.mem_coreSet_iff.1 h
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 e
    obtain ⟨h1, h2⟩ := hθ
    obtain ⟨h3, h4⟩ := hφ
    have hn0 : (0 : ℝ) < n := by
      by_contra h0
      nlinarith [not_lt.1 h0]
    have hn1 : (n : ℝ) < 1 := by
      by_contra h0
      nlinarith [not_lt.1 h0]
    norm_cast at hn0 hn1
    omega

/-- The part of the ribbon of the core over the angles in `T`. -/
def coreArc (c : C) (T : Set ℝ) :
    Set (Σ x : B.manifold.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z ∈ B.coreRibbon c | z.1 ∈ B.coreSet T}

theorem coreArc_union (c : C) (T T' : Set ℝ) :
    B.coreArc c (T ∪ T') = B.coreArc c T ∪ B.coreArc c T' := by
  simp only [coreArc, B.coreSet_union]
  exact Set.ext fun z => and_or_left

theorem coreArc_congr (c : C) {T T' : Set ℝ} (h : B.coreSet T = B.coreSet T') :
    B.coreArc c T = B.coreArc c T' := by
  rw [coreArc, h, coreArc]

theorem coreArc_univ (c : C) : B.coreArc c univ = B.coreRibbon c :=
  Subset.antisymm (fun _ h => h.1) fun z hz =>
    ⟨hz, by obtain ⟨θ, a, -, b, -, w, rfl⟩ := hz; exact mem_image_of_mem _ trivial⟩

/-- The points of an arc by angles. -/
theorem mem_coreArc_iff {c : C} {T : Set ℝ} {z} :
    z ∈ B.coreArc c T ↔ ∃ θ ∈ T, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ,
      z = ⟨B.coreMap (θ, 0, 0), a • B.coreTangent θ,
        b • B.coreNormal θ + w • B.coreTangent θ, c⟩ := by
  constructor
  · rintro ⟨⟨θ, a, ha, b, hb, w, rfl⟩, hT⟩
    obtain ⟨φ, hφ, e⟩ := B.mem_coreSet_iff.1 hT
    obtain ⟨hT', hN⟩ := B.coreTangent_congr e
    refine ⟨φ, hφ, a, ha, b, hb, w, figurePoint_ext (B.coreMap_axis_eq_iff.2 e) ?_ ?_ _⟩
    · rw [hT']
    · rw [hT', hN]
  · rintro ⟨θ, hθ, a, ha, b, hb, w, rfl⟩
    exact ⟨⟨θ, a, ha, b, hb, w, rfl⟩, mem_image_of_mem _ hθ⟩

end DGGPR.Spanning.BandSurgery

end
