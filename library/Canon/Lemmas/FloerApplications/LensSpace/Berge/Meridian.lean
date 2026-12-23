/-
The meridian at the top of the arc, in the coordinates of the solid torus.
-/
import Canon.GroupTheory.PrimitiveElement
import Canon.Lemmas.FloerApplications.LensSpace.Berge.SideChart
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# The meridian at the top of the arc

Over the middle of the arc the tube of the simple knot is, in the coordinates of the solid torus,
the disc across the arc: the real part moves the radius and the imaginary part the circle factor.
Meridians of all radii inside the tube are freely homotopic in the upper open side, so their
classes agree up to conjugation and change of base point.

## Main results

* `FarFloer.LensBerge.Datum.proj_chart_pi_div_two`: the tube over the middle of the arc.
* `FundamentalGroup.isPrimitiveElement_of_homotopy`: primitivity is a property of free homotopy
  classes of loops.
-/

open Set Metric Real Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

/-- Of two freely homotopic loops in a space, run as paths, one is primitive if the other is. -/
theorem FundamentalGroup.isPrimitiveElement_of_homotopy {X : Type} [TopologicalSpace X]
    {ℓ ℓ' : C(Circle, X)} (hℓ : ℓ.Homotopic ℓ') {x x' : X} (γ : Path x x) (γ' : Path x' x')
    (hγ : ∀ s : I, ℓ (Circle.exp (2 * π * s)) = γ s)
    (hγ' : ∀ s : I, ℓ' (Circle.exp (2 * π * s)) = γ' s)
    (h : IsFreeGroup.IsPrimitiveElement
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) :
    IsFreeGroup.IsPrimitiveElement
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) := by
  have h1 : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk γ)) ℓ' :=
    (representsLoop_fromPath γ ℓ hγ).of_homotopic hℓ
  have h2 := representsLoop_fromPath γ' ℓ' hγ'
  obtain ⟨q⟩ : Joined x x' := h1.joined.trans h2.joined.symm
  set e := fundamentalGroupMulEquivOfPath q with he
  obtain ⟨c, hc⟩ := isConj_iff.1 (((representsLoop_mulEquivOfPath_iff q).2 h1).isConj h2)
  obtain ⟨ι, b, i, hb⟩ := h
  refine ⟨ι, b.map (e.trans (MulAut.conj c)), i, ?_⟩
  rw [← hc, ← hb]
  simp [he]

namespace FarFloer.LensBerge

variable {p : ℕ} {q : ℤ} {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
  {oL : Manifold.Orientation (𝓡 3) L}

/-- A point given by height and angles, in the coordinates of the solid torus. -/
theorem Projection.proj_point_eq_solidCoords (π' : Projection p q oL) (hp : 0 < p) {v : ℝ}
    (hv : v ∈ Ioc (-1) 1) (A B : ℝ) :
    π' (point v A B) = π'.solidCoords
      ((Datum.radius v : ℂ) * Complex.exp (((B - q * A : ℝ) : ℂ) * Complex.I),
        Circle.exp (p * A)) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  rw [π'.solidCoords_exp hp, Projection.solidLift, Datum.point_eq_sidePoint hv]
  dsimp only
  rw [mul_left_comm, ← Complex.exp_add, mul_div_cancel_left₀ _ hp']
  congr 5
  have hc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp
  ring

namespace Datum

/-- The ratio of the radii falls as the height rises. -/
theorem radius_lt_radius {v v' : ℝ} (hv : -1 < v) (h : v < v') (hv' : v' ≤ 1) :
    radius v' < radius v := by
  have h1 : 0 < radiusZ v := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < radiusZ v' := Real.sqrt_pos.2 (by linarith)
  rw [radius, radius, div_lt_div_iff₀ h2 h1]
  exact mul_lt_mul' (Real.sqrt_le_sqrt (by linarith))
    (Real.sqrt_lt_sqrt (by linarith) (by linarith)) (Real.sqrt_nonneg _)
    (Real.sqrt_pos.2 (by linarith))

variable (d : Datum)

/-- The rise at the middle of the arc lies strictly between `0` and `1`. -/
theorem turn_pi_div_two_mem : turn (π / 2) ∈ Ioo (0 : ℝ) 1 := by
  have hπ := pi_pos
  refine ⟨?_, ?_⟩
  · rw [← turn_zero]
    exact strictMonoOn_turn ⟨le_rfl, hπ.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  · rw [← turn_eq_one le_rfl (by linarith : π ≤ 2 * π)]
    exact strictMonoOn_turn ⟨by linarith, by linarith⟩ ⟨hπ.le, le_rfl⟩ (by linarith)

/-- The middle of the arc has the radius of height `1/2`. -/
theorem arcRadius_turn_pi_div_two : arcRadius (turn (π / 2)) = radius (1 / 2) := by
  rw [arcRadius, turnInv_turn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_pi_div_two]

variable (π' : Projection d.p d.q oL)

/-- The tube over the middle of the arc. -/
theorem proj_chart_pi_div_two {w : ℂ} (hw : ‖w‖ < 1 / 2) :
    π' (d.chart (π / 2, w)) = π'.solidCoords
      ((radius (1 / 2 + w.re) : ℂ) *
          Complex.exp (((d.riseB * turn (π / 2) - d.q * w.im : ℝ) : ℂ) * Complex.I),
        Circle.exp (d.p * w.im)) := by
  have ht : turn (π / 2 - π) = 0 := turn_eq_zero (by linarith [pi_pos]) (by linarith [pi_pos])
  have hv : height (π / 2) w = 1 / 2 + w.re := by simp [height]
  have hA : d.angleA (π / 2) w = w.im := by simp [angleA, ht, normalA, normalB]
  have hB : d.angleB (π / 2) w = d.riseB * turn (π / 2) := by simp [angleB, normalA, normalB]
  rw [chart, π'.proj_point_eq_solidCoords d.p_pos (Ioo_subset_Ioc_self (height_mem _ hw)),
    hv, hA, hB]

/-- The punctured tube over the middle of the arc lies in the upper open side. -/
theorem proj_chart_mem_upperSide {w : ℂ} (hw : ‖w‖ < 1 / 2)
    (hk : π' (d.chart (π / 2, w)) ∉ d.knotSet π'.toFun) :
    π' (d.chart (π / 2, w)) ∈ d.upperSide π' := by
  refine ⟨?_, hk⟩
  change 0 < π'.height (π' (d.chart (π / 2, w)))
  rw [π'.height_apply, chart, hgt_point (Ioo_subset_Icc_self (height_mem _ hw))]
  have := abs_le.1 (Complex.abs_re_le_norm w)
  simp only [height, sin_pi_div_two, one_mul]
  linarith [this.1]

/-- The meridians over the middle of the arc, of all radii inside the tube, are primitive
together. -/
theorem isPrimitiveElement_meridian_of_radius {r ε : ℝ} (hr : 0 < r) (hr' : r < 1 / 2)
    (hε : 0 < ε) (hεr : ε ≤ r)
    (hinj : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ r → π' (d.chart (π / 2, w)) ∉ d.knotSet π'.toFun)
    (φ : ℝ) (h : ∀ (x : d.upperSide π') (γ : Path x x),
      (∀ s : I, (γ s : L) = π' (d.chart (π / 2,
        (ε : ℂ) * Complex.exp (((φ - 2 * π * s : ℝ) : ℂ) * Complex.I)))) →
      IsFreeGroup.IsPrimitiveElement (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    {x : d.upperSide π'} (γ : Path x x)
    (hγ : ∀ s : I, (γ s : L) = π' (d.chart (π / 2,
      (r : ℂ) * Complex.exp (((φ - 2 * π * s : ℝ) : ℂ) * Complex.I)))) :
    IsFreeGroup.IsPrimitiveElement
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  let W : I × Circle → ℂ := fun z =>
    ((ε + z.1 * (r - ε) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * (z.2⁻¹ : Circle)
  have hW : ∀ z, 0 < ‖W z‖ ∧ ‖W z‖ ≤ r := fun z => by
    have : ‖W z‖ = ε + z.1 * (r - ε) := by
      simp only [W, norm_mul, Complex.norm_exp_ofReal_mul_I, Circle.norm_coe, mul_one,
        Complex.norm_real]
      exact Real.norm_of_nonneg (by nlinarith [z.1.2.1])
    rw [this]
    constructor <;> nlinarith [z.1.2.1, z.1.2.2]
  have hWc : Continuous fun z => π' (d.chart (π / 2, W z)) :=
    π'.continuous.comp <| continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (g := d.chart) (f := fun z => (π / 2, W z))
        (d.contMDiffAt_chart ((hW z).2.trans_lt hr')).continuousAt (by fun_prop)
  have hmem : ∀ z, π' (d.chart (π / 2, W z)) ∈ d.upperSide π' := fun z =>
    d.proj_chart_mem_upperSide π' ((hW z).2.trans_lt hr') (hinj _ (hW z).1 (hW z).2)
  let F : C(I × Circle, d.upperSide π') := ⟨fun z => ⟨_, hmem z⟩, hWc.subtype_mk _⟩
  let ℓ : I → C(Circle, d.upperSide π') := fun t => F.curry t
  have hℓ : ∀ (t : I) (s : I), (ℓ t (Circle.exp (2 * π * s)) : L) = π' (d.chart (π / 2,
      ((ε + t * (r - ε) : ℝ) : ℂ) *
        Complex.exp (((φ - 2 * π * s : ℝ) : ℂ) * Complex.I))) := fun t s => by
    change π' (d.chart (π / 2, W (t, _))) = _
    simp only [W, ← Circle.exp_neg, Circle.coe_exp, mul_assoc, ← Complex.exp_add]
    congr 5
    push_cast
    ring
  have hloop : ∀ t : I, ℓ t (Circle.exp (2 * π * ((1 : I) : ℝ))) = ℓ t 1 := fun t => by simp
  let γ₀ : Path (ℓ 0 1) (ℓ 0 1) :=
    { toFun := fun s => ℓ 0 (Circle.exp (2 * π * s))
      continuous_toFun := (ℓ 0).continuous.comp (by fun_prop)
      source' := by simp
      target' := hloop 0 }
  refine FundamentalGroup.isPrimitiveElement_of_homotopy
    (ℓ := ℓ 0) (ℓ' := ℓ 1) ?_ γ₀ γ (fun _ => rfl) (fun s => ?_)
    (h _ γ₀ fun s => ?_)
  · exact ⟨{ toContinuousMap := F, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩
  · apply Subtype.ext
    rw [hℓ, hγ]
    simp
  · exact (hℓ 0 s).trans (by simp)

end Datum

end FarFloer.LensBerge

end
