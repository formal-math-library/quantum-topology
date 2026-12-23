/-
The graph of the surgered cylinder on the middle level.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Marks
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Sides
import Canon.DGGPR.Proofs.Spanning.Compression.StartColumn

/-!
# The start graph on the middle level

Near the marked points of the surface the bicollar of the level is the product with time, and it
carries the marked points of the middle surface to the points of the start graph at the level.

## Main definitions

* `DGGPR.Spanning.BandSurgery.LevelCut.flatSet`: the points off the closed quarter discs.

## Main results

* `DGGPR.Spanning.BandSurgery.LevelCut.image_startFigure_level`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter BordismB CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DGGPR.Spanning.BandSurgery.LevelCut

open Canon.DecoratedSurface.BandSurgery (capTurn)
open Canon.SimpleClosedCurve.CutAndCap (capMap injective_capMap isLocalDiffeomorph_capMap)

variable {C : Type u} {S : DecoratedSurface C}
  {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier} {B : BandSurgery S}
  {c : γ.CutAndCap}

variable (c) in
/-- The points off the closed discs of radius `1 / 4` about the centres of the caps. -/
def flatSet : Set (cutSurface c).carrier :=
  (⋃ b : Bool, (fun v => capMap c (b, v)) '' Metric.closedBall 0 (1 / 4))ᶜ

theorem isOpen_flatSet : IsOpen (flatSet c) :=
  (isClosed_iUnion_of_finite fun b => ((isCompact_closedBall _ _).image
    (isLocalDiffeomorph_capMap (c := c) b).contMDiff.continuous).isClosed).isOpen_compl

theorem capMap_ne_of_mem_flatSet {y : (cutSurface c).carrier} (hy : y ∈ flatSet c) (b : Bool)
    (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ < 1 / 4) : capMap c (b, v) ≠ y := fun h =>
  hy (mem_iUnion.2 ⟨b, v, mem_closedBall_zero_iff.2 hv.le, h⟩)

/-- The moved marked points lie off the quarter discs. -/
theorem toFun_mark_mem_flatSet (hc : c.band = B.band) {p : MarkedPoint C S.surface}
    (hp : p ∈ S.marks) : c.toFun p.pt ∈ flatSet c := by
  intro h
  obtain ⟨b, v, hv, h⟩ := mem_iUnion.1 h
  rw [mem_closedBall_zero_iff] at hv
  have hpγ := B.mark_notMem_curve hc hp
  have hv0 : v ≠ 0 := fun e => toFun_ne_centre hpγ b (by rw [← h, e])
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set a := (Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * π)
  obtain ⟨w, hw, hwn, hwv⟩ : ∃ w : ℝ × ℝ, c.toFun p.pt = c.toFun (c.band w) ∧ w.2 ≠ 0 ∧
      |w.2| = ‖v‖ := by
    cases b
    · refine ⟨(a, -‖v‖), ?_, (neg_neg_iff_pos.2 hn).ne, by rw [abs_neg, abs_norm]⟩
      rw [c.toFun_band_neg (a, -‖v‖) (neg_neg_iff_pos.2 hn)]
      simp only [neg_neg, a, Canon.turnPolar_arg]
      exact h.symm
    · refine ⟨(a, ‖v‖), ?_, hn.ne', abs_norm _⟩
      rw [c.toFun_band_pos (a, ‖v‖) hn]
      simp only [a, Canon.turnPolar_arg]
      exact h.symm
  have e : p.pt = B.band w := by
    rw [← hc]
    refine c.leftInvOn.injOn hpγ ?_ hw
    rintro ⟨t, ht⟩
    exact hwn ((c.isAnnularBand_band.injective_mod (t, 0) w ((c.band_core t).trans ht)).1).symm
  by_cases hpm : p = B.mark
  · have h2 : (1 / 2 : ℝ) = w.2 := (B.isAnnularBand.injective_mod (0, 1 / 2) w
      (B.band_mark.trans ((congrArg MarkedPoint.pt hpm).symm.trans e))).1
    rw [← h2] at hwv
    norm_num at hwv
    linarith
  · exact B.notMem_range p hp hpm ⟨w, e.symm⟩

variable (K : LevelCut B c)

/-- Off the quarter discs the bicollar is the carried cylinder at the shifted time. -/
theorem bicollar_eq_carriedPoint {y : (cutSurface c).carrier} (hy : y ∈ flatSet c) {s : ℝ}
    (hs : |s| < K.width) : K.bicollar (s, y) = B.carriedPoint (1 / 2 + s, c.invFun y) := by
  have hs' : s + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
    have := K.width_le
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    constructor <;> linarith
  have h := K.bicollar_flat y (capMap_ne_of_mem_flatSet hy) ⟨s + 1 / 2, hs'⟩ (by simpa using hs)
  simp only [add_sub_cancel_right] at h
  refine h.trans (congrArg B.carry (congrArg (cylinderSwap _) (Prod.ext rfl (Subtype.ext ?_))))
  have e : 1 / 2 + s ∈ Icc (0 : ℝ) 1 := add_comm s _ ▸ hs'
  simp only [projIcc_of_mem _ e]
  ring

/-- The level passes through a moved marked point at the carried one. -/
theorem lowerMap_outEnd_toFun (hc : c.band = B.band) {p : MarkedPoint C S.surface}
    (hp : p ∈ S.marks) :
    K.lowerMap (K.lower.outEnd (c.toFun p.pt)) = B.carriedPoint (1 / 2, p.pt) := by
  rw [K.lowerMap_outEnd_eq_bicollar, K.bicollar_eq_carriedPoint (toFun_mark_mem_flatSet hc hp)
    (by simpa using K.width_pos), add_zero, c.leftInvOn (B.mark_notMem_curve hc hp)]

theorem sense_mul_capTurn (b : Bool) :
    (Circle.exp (capTurn b) : Circle) = Circle.exp (B.sense * capTurn b) := by
  have hπ : Circle.exp π = (Circle.exp π)⁻¹ := by
    rw [← Circle.exp_neg, Circle.exp_eq_exp]
    exact ⟨1, by push_cast; ring⟩
  rcases Int.units_eq_one_or B.sign with h | h <;> cases b <;>
    simp [capTurn, sense, h, Circle.exp_neg, ← hπ]

/-- The level passes through the centres of the caps at the points of the core. -/
theorem lowerMap_outEnd_centre (b : Bool) :
    K.lowerMap (K.lower.outEnd (capMap c (b, 0))) = B.coreMap (capTurn b, 0, 0) := by
  rw [K.lowerMap_outEnd_eq_bicollar, K.bicollar_cap b 0 (by norm_num) 0
      (by simpa using K.width_pos),
    B.coreMap_apply, Real.arcsin_zero, mul_zero, add_zero, map_zero, sense_mul_capTurn]
  congr 2
  exact Complex.ext rfl (by simp)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The start graph meets the level at the marked points of the middle surface.** -/
theorem image_startFigure_level (hc : c.band = B.band) (G : C) :
    Sigma.fst '' {z ∈ (B.verticals ⊔ Spanning.coreFigure B.upTube G).1 |
        z.1 ∈ range K.lowerMap ∩ range K.upperMap} =
      (K.lowerMap ∘ K.lower.outEnd) '' (MarkedPoint.pt '' (K.middle hc G).marks) := by
  rw [B.coreFigure_upTube]
  ext x
  constructor
  · rintro ⟨z, ⟨hz, hlo, hup⟩, rfl⟩
    rcases hz with hz | hz
    · obtain ⟨p, hp, t, ht, a, -, b, -, e, rfl⟩ := hz
      have hext := B.mark_mem_exterior hp (projIcc 0 1 zero_le_one t)
      have h1 := (K.carry_mem_range_lowerMap_iff _ hext).1 hlo
      have h2 := (K.carry_mem_range_upperMap_iff _ hext).1 hup
      simp only [projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at h1 h2
      obtain rfl : t = 1 / 2 := le_antisymm h1 h2
      exact ⟨_, ⟨_, Or.inl ⟨⟨p, hp⟩, rfl⟩, rfl⟩, K.lowerMap_outEnd_toFun hc hp⟩
    · obtain ⟨θ, a, -, b, -, e, rfl⟩ := hz
      have h1 := (K.coreMap_mem_range_lowerMap_iff _).1 hlo
      have h2 := (K.coreMap_mem_range_upperMap_iff _).1 hup
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (le_antisymm h1 h2)
      obtain ⟨d, hd⟩ : ∃ d : Bool, (θ : Real.Angle) = capTurn d := by
        change (n : ℝ) * π = θ at hn
        rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
        · refine ⟨true, Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, ?_⟩⟩
          rw [← hn, hm]
          simp [capTurn]
          ring
        · refine ⟨false, Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, ?_⟩⟩
          rw [← hn, hm]
          simp [capTurn]
          ring
      exact ⟨_, ⟨_, Or.inr ⟨d, rfl⟩, rfl⟩,
        (K.lowerMap_outEnd_centre d).trans (B.coreMap_congr_angle hd (0, 0)).symm⟩
  · rintro ⟨_, ⟨_, hm, rfl⟩, rfl⟩
    rcases hm with ⟨⟨p, hp⟩, rfl⟩ | ⟨d, rfl⟩
    · refine ⟨⟨B.carriedPoint (1 / 2, p.pt),
        ((1 : ℝ) * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => B.carriedPoint (s, p.pt)) (1 / 2) 1,
        (1 : ℝ) • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => B.carriedPoint (1 / 2, x)) p.pt p.vec +
          (0 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => B.carriedPoint (s, p.pt)) (1 / 2) 1,
        p.colour⟩, ⟨Or.inl ⟨p, hp, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩,
        (K.lowerMap_outEnd_toFun hc hp).symm⟩
      show B.carriedPoint (1 / 2, p.pt) ∈ _
      rw [K.mem_range_inter_iff]
      exact ⟨_, K.lowerMap_outEnd_toFun hc hp⟩
    · refine ⟨⟨B.coreMap (capTurn d, 0, 0), (1 : ℝ) • B.coreTangent (capTurn d),
        (1 : ℝ) • B.coreNormal (capTurn d) + (0 : ℝ) • B.coreTangent (capTurn d), G⟩,
        ⟨Or.inr ⟨capTurn d, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩,
        (K.lowerMap_outEnd_centre d).symm⟩
      rw [K.mem_range_inter_iff]
      exact ⟨_, K.lowerMap_outEnd_centre d⟩

end DGGPR.Spanning.BandSurgery.LevelCut

end
