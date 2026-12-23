/-
Slope geodesics are the closed geodesics of the Euclidean metric of a horospherical torus.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.SlopeGeodesic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
# Slope geodesics are geodesics

The horospherical torus of a cusp carries the Euclidean metric of the horosphere that covers it.
A closed geodesic of the torus is a closed curve of constant positive speed which is a shortest
curve between any two of its points that are close enough.  The class of a closed curve in the
fundamental group of the torus, the group of the cusp, is the element which moves a lift of the
curve forward by one turn.

`Hyperbolic.CompleteStructure.IsSlopeGeodesic` asks instead for a straight line of the horosphere
over the curve.  The two agree.

## Main results

* `Checks.SlopeGeodesics.exists_sInf_dist_eq`: close points of the horosphere are at their distance
  on the torus.
* `Checks.SlopeGeodesics.eq_line_of_locally_dist_eq`: a curve of the plane which is locally of
  constant speed and shortest is a straight line.
* `Checks.SlopeGeodesics.isSlopeGeodesic_iff`: slope geodesics are the closed geodesics of the
  class.
-/

open Set Metric Hyperbolic Hyperbolic.CompleteStructure

noncomputable section

namespace Checks.SlopeGeodesics

variable {X : Type*} [TopologicalSpace X]

/-- A curve of the plane which is locally of constant speed and shortest is a straight line. -/
theorem eq_line_of_locally_dist_eq {z : ℝ → ℂ} {v : ℝ}
    (h : ∀ s : ℝ, ∃ ε > 0, ∀ s' ∈ ball s ε, ∀ s'' ∈ ball s ε, dist (z s') (z s'') = v * dist s' s'')
    (s : ℝ) : z s = z 0 + s * (z 1 - z 0) := by
  have key : ∀ s : ℝ, ∃ u : ℂ, ∃ a : ℂ, ∀ᶠ t in nhds s, z t = a + t • u := by
    intro s
    obtain ⟨ε, hε, H⟩ := h s
    have hp : s - ε / 2 ∈ ball s ε := by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have hr : s + ε / 2 ∈ ball s ε := by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    refine ⟨ε⁻¹ • (z (s + ε / 2) - z (s - ε / 2)),
      z (s - ε / 2) - ((s - ε / 2) / ε) • (z (s + ε / 2) - z (s - ε / 2)), ?_⟩
    filter_upwards [Ioo_mem_nhds (by linarith : s - ε / 2 < s) (by linarith : s < s + ε / 2)]
      with t ht
    have htb : t ∈ ball s ε := by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have h1 := H _ hp _ htb
    have h2 := H _ htb _ hr
    have h3 := H _ hp _ hr
    rw [Real.dist_eq, abs_of_neg (by linarith [ht.1])] at h1
    rw [Real.dist_eq, abs_of_neg (by linarith [ht.2])] at h2
    rw [Real.dist_eq, abs_of_neg (by linarith)] at h3
    have h4 := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (r := (t - (s - ε / 2)) / ε)
      (x := z (s - ε / 2)) (y := z t) (z := z (s + ε / 2))
      (by rw [h1, h3]; field_simp; ring) (by rw [h2, h3]; field_simp; ring)
    rw [h4, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_smul]
    rw [show (t - (s - ε / 2)) / ε = t * ε⁻¹ - (s - ε / 2) / ε by ring, sub_smul]
    abel
  have hd : ∀ s, ∃ u : ℂ, HasDerivAt z u s ∧ ∀ᶠ t in nhds s, HasDerivAt z u t := by
    intro s
    obtain ⟨u, a, hu⟩ := key s
    have : ∀ᶠ t in nhds s, HasDerivAt z u t := by
      filter_upwards [hu.eventually_nhds] with t ht
      have := ((hasDerivAt_id t).smul_const u).const_add a
      simp only [id, one_smul] at this
      exact this.congr_of_eventuallyEq ht
    exact ⟨u, this.self_of_nhds, this⟩
  have hloc : IsLocallyConstant (deriv z) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    obtain ⟨u, h1, h2⟩ := hd s
    filter_upwards [h2] with t ht
    rw [ht.deriv, h1.deriv]
  have hder : ∀ s, HasDerivAt z (deriv z 0) s := fun s => by
    obtain ⟨u, h1, -⟩ := hd s
    rw [← hloc.apply_eq_of_preconnectedSpace s 0, h1.deriv]
    exact h1
  have hline : ∀ s : ℝ, z s = z 0 + s • deriv z 0 := by
    intro s
    have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z t - t • deriv z 0) 0 t := fun t => by
      have := (hder t).sub ((hasDerivAt_id t).smul_const (deriv z 0))
      rwa [one_smul, sub_self] at this
    have := is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt) (fun t => (hc t).deriv) s 0
    simp only [zero_smul, sub_zero] at this
    rw [← this]
    abel
  have h1 : z 1 - z 0 = deriv z 0 := by rw [hline 1, one_smul]; abel
  rw [h1, hline s, Complex.real_smul]

variable {S : CompleteStructure X} {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
  {m l : UpperHalfSpace ≃ᵢ UpperHalfSpace} {a b : ℂ}

/-- The nonzero elements of a lattice of the plane are bounded below. -/
theorem exists_le_norm_lattice (h : LinearIndependent ℝ ![a, b]) :
    ∃ δ > 0, ∀ x y : ℤ, (x * a + y * b : ℂ) ≠ 0 → δ ≤ ‖(x * a + y * b : ℂ)‖ := by
  obtain ⟨K, hK, H⟩ := LinearMap.exists_antilipschitzWith
    (Fintype.linearCombination ℝ ![a, b]) (LinearMap.ker_eq_bot.2
      (linearIndependent_iff_injective_fintypeLinearCombination.1 h))
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 (NNReal.coe_pos.2 hK), fun x y hxy => ?_⟩
  have h1 := H.le_mul_dist ![(x : ℝ), (y : ℝ)] 0
  rw [map_zero, dist_zero_right, dist_zero_right, Fintype.linearCombination_apply,
    Fin.sum_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul,
    Complex.ofReal_intCast] at h1
  have h2 : (1 : ℝ) ≤ ‖![(x : ℝ), (y : ℝ)]‖ := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => hxy (by simp [hx, hy])
      refine le_trans ?_ (norm_le_pi_norm _ 1)
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hy
    · refine le_trans ?_ (norm_le_pi_norm _ 0)
      rw [Matrix.cons_val_zero, Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
  rw [inv_le_iff_one_le_mul₀ (NNReal.coe_pos.2 hK), mul_comm]
  exact h2.trans h1

/-- Close points of the horosphere are at their distance on the torus of a cusp, which is the least
distance of the points of the horosphere over the two points of the torus. -/
theorem exists_sInf_dist_eq (hli : LinearIndependent ℝ ![a, b])
    (hm : ∀ p, m (g • p) = g • UpperHalfSpace.shift a p)
    (hl : ∀ p, l (g • p) = g • UpperHalfSpace.shift b p)
    (hstab : ∀ γ ∈ S.Γ, (γ '' closedHoroball g ∩ closedHoroball g).Nonempty →
      γ ∈ Subgroup.closure {m, l}) :
    ∃ δ > 0, ∀ z z' : ℂ, dist z z' ≤ δ →
      sInf {r | ∃ w w' : ℂ, S.proj (g • UpperHalfSpace.mk w 1 one_pos) =
        S.proj (g • UpperHalfSpace.mk z 1 one_pos) ∧
        S.proj (g • UpperHalfSpace.mk w' 1 one_pos) = S.proj (g • UpperHalfSpace.mk z' 1 one_pos) ∧
        dist w w' = r} = dist z z' := by
  obtain ⟨δ, hδ, H⟩ := exists_le_norm_lattice hli
  refine ⟨δ / 2, by positivity, fun z z' hz => IsLeast.csInf_eq ⟨⟨z, z', rfl, rfl, rfl⟩, ?_⟩⟩
  rintro r ⟨w, w', hw, hw', rfl⟩
  obtain ⟨x, y, h1⟩ := SlopeGeodesic.exists_shift_of_proj_eq hm hl hstab
    (UpperHalfSpace.mk_t _ _ _).ge (UpperHalfSpace.mk_t _ _ _).ge hw
  obtain ⟨x', y', h2⟩ := SlopeGeodesic.exists_shift_of_proj_eq hm hl hstab
    (UpperHalfSpace.mk_t _ _ _).ge (UpperHalfSpace.mk_t _ _ _).ge hw'
  have e1 : z = w + (x * a + y * b) := congrArg UpperHalfSpace.z h1
  have e2 : z' = w' + (x' * a + y' * b) := congrArg UpperHalfSpace.z h2
  have e : w - w' = z - z' - (((x - x' : ℤ) : ℂ) * a + ((y - y' : ℤ) : ℂ) * b) := by
    rw [e1, e2]; push_cast; ring
  rw [dist_eq_norm w, e]
  by_cases h0 : (((x - x' : ℤ) : ℂ) * a + ((y - y' : ℤ) : ℂ) * b) = 0
  · rw [h0, sub_zero, dist_eq_norm]
  · have h3 := H _ _ h0
    have h4 := norm_sub_norm_le (((x - x' : ℤ) : ℂ) * a + ((y - y' : ℤ) : ℂ) * b) (z - z')
    rw [dist_eq_norm] at hz ⊢
    rw [norm_sub_rev (z - z')]
    linarith

/-- **Slope geodesics are geodesics.**  For a horoball system the slope geodesics of a cusp in the
class of `γ` are the closed geodesics, in the class of `γ`, of the Euclidean metric of its
horospherical torus: the closed curves `c` with a continuous lift `z` to the horosphere which `γ`
moves forward by one turn, and with a speed `v > 0` such that close points `c s'` and `c s''` are at
the distance `v |s' - s''|`, the greatest lower bound of the distances of the points of the
horosphere over them. -/
theorem isSlopeGeodesic_iff {k : ℕ} {B : S.CuspBasis k}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : B.IsHoroballSystem g) (i : Fin k)
    {γ : S.Γ} {c : Circle → X} :
    S.IsSlopeGeodesic (g i) γ c ↔ (∃ z : ℝ → ℂ, Continuous z ∧
      (∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
        S.proj (g i • UpperHalfSpace.mk (z s) 1 one_pos)) ∧
      ∀ s : ℝ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • UpperHalfSpace.mk (z s) 1 one_pos) =
        g i • UpperHalfSpace.mk (z (s + 1)) 1 one_pos) ∧
      ∃ v : ℝ, 0 < v ∧ ∀ s : ℝ, ∃ ε > 0, ∀ s' ∈ ball s ε, ∀ s'' ∈ ball s ε,
        sInf {r | ∃ z z' : ℂ,
          S.proj (g i • UpperHalfSpace.mk z 1 one_pos) = c (Circle.exp (2 * Real.pi * s')) ∧
          S.proj (g i • UpperHalfSpace.mk z' 1 one_pos) = c (Circle.exp (2 * Real.pi * s'')) ∧
          dist z z' = r} = v * dist s' s'' := by
  obtain ⟨a, b, hli, hm, hl⟩ := hg.1 i
  have hstab : ∀ γ ∈ S.Γ, (γ '' closedHoroball (g i) ∩ closedHoroball (g i)).Nonempty →
      γ ∈ Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} :=
    fun γ hγ h => (hg.2.1 i i γ hγ h).2
  obtain ⟨δ, hδ, H⟩ := exists_sInf_dist_eq hli hm hl hstab
  constructor
  · rintro ⟨z₀, w, hw, hγ, hc⟩
    refine ⟨⟨fun s => z₀ + s * w, by fun_prop, hc, fun s => ?_⟩, ‖w‖, norm_pos_iff.2 hw,
      fun s => ⟨δ / (2 * ‖w‖), div_pos hδ (by positivity), fun s' hs' s'' hs'' => ?_⟩⟩
    · rw [hγ]
      congr 1
      refine UpperHalfSpace.ext ?_ rfl
      show z₀ + s * w + w = z₀ + ((s + 1 : ℝ) : ℂ) * w
      push_cast
      ring
    · have e : dist (z₀ + s' * w) (z₀ + s'' * w) = ‖w‖ * dist s' s'' := by
        rw [dist_add_left, dist_eq_norm, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
          Complex.norm_real, ← dist_eq_norm, mul_comm]
      rw [hc, hc, ← e]
      refine H _ _ ?_
      rw [e]
      have h1 : dist s' s'' ≤ δ / (2 * ‖w‖) + δ / (2 * ‖w‖) :=
        (dist_triangle_right s' s'' s).trans
          (add_le_add (mem_ball.1 hs').le (mem_ball.1 hs'').le)
      have hw' := norm_pos_iff.2 hw
      calc ‖w‖ * dist s' s'' ≤ ‖w‖ * (δ / (2 * ‖w‖) + δ / (2 * ‖w‖)) := by gcongr
        _ = δ := by field_simp; ring
  · rintro ⟨⟨z, hz, hc, hγ⟩, v, hv, hs⟩
    have hmem : ∀ z : ℂ, g i • UpperHalfSpace.mk z 1 one_pos ∈ closedHoroball (g i) :=
      fun z => ⟨_, (UpperHalfSpace.mk_t _ _ _).ge, rfl⟩
    obtain ⟨x, y, hxy⟩ := (mem_closure_pair_iff_of_translation hm hl).1
      (hstab γ γ.2 ⟨_, ⟨_, hmem (z 0), hγ 0⟩, hmem _⟩)
    have h1 : z 1 - z 0 = x * a + y * b := by
      have := (hxy _).symm.trans (hγ 0)
      have := congrArg UpperHalfSpace.z (MulAction.injective (g i) this)
      rw [zero_add] at this
      exact sub_eq_iff_eq_add'.2 this.symm
    have hline := eq_line_of_locally_dist_eq (z := z) (v := v) fun s => by
      obtain ⟨ε, hε, h⟩ := hs s
      obtain ⟨ε', hε', h'⟩ := Metric.continuousAt_iff.1 (hz.continuousAt (x := s)) (δ / 2)
        (half_pos hδ)
      refine ⟨min ε ε', lt_min hε hε', fun s' hs' s'' hs'' => ?_⟩
      rw [← h s' (ball_subset_ball (min_le_left _ _) hs') s''
        (ball_subset_ball (min_le_left _ _) hs''), hc, hc]
      refine (H _ _ ((dist_triangle_right _ _ (z s)).trans ?_)).symm
      linarith [h' (ball_subset_ball (min_le_right _ _) hs'),
        h' (ball_subset_ball (min_le_right _ _) hs'')]
    refine ⟨z 0, x * a + y * b, fun h0 => ?_, hxy, fun s => by rw [hc, hline s, h1]⟩
    obtain ⟨ε, hε, h⟩ := hs 0
    have h2 := h 0 (mem_ball_self hε) (ε / 2) (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    rw [hc, hc, hline (ε / 2), h1, h0, mul_zero, add_zero, H _ _ (by rw [dist_self]; exact hδ.le),
      dist_self, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)] at h2
    exact absurd h2 (by positivity)

end Checks.SlopeGeodesics
