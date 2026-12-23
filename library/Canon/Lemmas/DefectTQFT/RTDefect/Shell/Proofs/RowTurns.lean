/-
Turns of the sphere at a row of punctures.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.ShellMap
import Canon.Lemmas.Lasagna.SphereSquare.Position.Implant
import Canon.Lemmas.Manifold.GermExtension

/-!
# Turns at a row of punctures

In the chart of a row of punctures the sphere can be turned and stretched near the punctures by
given complex numbers, with the punctures at rest.

## Main results

* `DefectTQFT.RTDefect.rowChart_eq_spherePoint`: the chart near a puncture.
* `DefectTQFT.RTDefect.exists_rowTurns`: the turns.
-/

open BordismB BordismPresentation.ModularFunctor Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-- The position of the row of punctures on the sphere near a puncture: an affine map. -/
def rowStretch (j : Fin N) : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
  affineDiffeo ⟨wordPos j - 2 * (wordPlacement N).slope j * j, 0⟩
    (stretch (2 * (wordPlacement N).slope j) 4
      (mul_pos two_pos ((wordPlacement N).slope_mem j j.2).1).ne' four_ne_zero)

theorem rowChart_eq_spherePoint (j : Fin N) {z : ℂ} (hz : ‖z - j‖ ≤ 1 / 4) :
    rowChart N (z : OnePoint ℂ) = spherePoint (rowStretch j z) := by
  have h := (wordPlacement N).planeHomeo_disc j.2 (w := 4 * (z - j)) (by
    rw [norm_mul]
    norm_num
    linarith)
  change spherePoint ((wordPlacement N).planeHomeo (2 * z)) = _
  rw [show (2 * z : ℂ) = 2 * (j : ℕ) + 4 * (z - j) / 2 by ring, h, Placement.discMap_apply]
  congr 1
  have hp : (wordPlacement N).pos j = wordPos j := rfl
  rw [hp, rowStretch, affineDiffeo_apply, stretch_apply]
  generalize (wordPlacement N).slope j = a
  apply Complex.ext <;> simp
  ring

/-- The discs around the punctures of a row. -/
def rowDiscs (N : ℕ) : Set ℂ :=
  ⋃ j : Fin N, Metric.ball (j : ℂ) (1 / 4)

theorem isLocalDiffeomorphAt_rowChart {z : ℂ} (hz : z ∈ rowDiscs N) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z : ℂ => rowChart N (z : OnePoint ℂ)) z := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hz
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
    (((rowStretch j).isLocalDiffeomorph z).comp _ _ (isLocalDiffeomorph_spherePoint _)) ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hj] with w hw
  exact rowChart_eq_spherePoint j (mem_ball_iff_norm.1 hw).le

theorem isOpen_rowDiscs : IsOpen (rowDiscs N) :=
  isOpen_iUnion fun _ => Metric.isOpen_ball

/-- Different places of a row are not near each other. -/
theorem half_le_norm_sub {i j : Fin N} (hij : i ≠ j) {z : ℂ} (hz : ‖z - j‖ ≤ 1 / 4) :
    1 / 2 ≤ ‖z - i‖ := by
  have h1 : (1 : ℝ) ≤ ‖(i : ℂ) - j‖ := by
    have : (i : ℂ) - j = ((i : ℤ) - (j : ℤ) : ℤ) := by push_cast; rfl
    have hne : (i : ℤ) - (j : ℤ) ≠ 0 := fun h => hij (Fin.ext (by omega))
    rw [this, Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have h2 := norm_sub_le (z - (j : ℂ)) (z - i)
  rw [sub_sub_sub_cancel_left] at h2
  linarith

/-- The plane can be turned and stretched near the places of a row. -/
theorem exists_planeTurns (μ : Fin N → ℂ) :
    ∃ (Θ : ℝ → ℂ → ℂ) (τ : ℝ → ℝ), Manifold.IsSupportedFamily (rowDiscs N) Θ ∧ ContDiff ℝ ∞ τ ∧
      τ 0 = 0 ∧ τ 1 = 1 ∧ ∀ j : Fin N, ∀ᶠ z in 𝓝 (j : ℂ), ∀ t,
        Θ t z = j + Complex.exp (τ t * μ j) * (z - j) := by
  let χ (j : Fin N) : ContDiffBump (j : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : ℝ → ℂ → ℂ := fun s z => z + ∑ j, (χ j z : ℂ) * ((Complex.exp (s * μ j) - 1) * (z - j))
  have hnear (j : Fin N) {z : ℂ} (hz : ‖z - j‖ ≤ 1 / 4) (s : ℝ) :
      f s z = j + Complex.exp (s * μ j) * (z - j) := by
    have h : ∑ i, (χ i z : ℂ) * ((Complex.exp (s * μ i) - 1) * (z - i)) =
        (Complex.exp (s * μ j) - 1) * (z - j) := by
      rw [Finset.sum_eq_single j (fun i _ hi => ?_) (by simp),
        (χ j).one_of_mem_closedBall (mem_closedBall_iff_norm.2 hz), Complex.ofReal_one, one_mul]
      rw [(χ i).zero_of_le_dist ((half_le_norm_sub hi hz).trans_eq (dist_eq_norm _ _).symm),
        Complex.ofReal_zero, zero_mul]
    simp only [f, h]
    ring
  have hnhds (j : Fin N) (s : ℝ) :
      f s =ᶠ[𝓝 (j : ℂ)] fun z => j + Complex.exp (s * μ j) * (z - j) := by
    filter_upwards [Metric.ball_mem_nhds (j : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)] with z hz
    exact hnear j (mem_ball_iff_norm.1 hz).le s
  have hself (j : Fin N) (s : ℝ) : f s j = j := by
    rw [hnear j (by norm_num) s, sub_self, mul_zero, add_zero]
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := by
    refine contDiff_snd.add (ContDiff.sum fun j _ => ?_)
    refine (Complex.ofRealCLM.contDiff.comp ((χ j).contDiff.comp contDiff_snd)).mul ?_
    refine ContDiff.mul (ContDiff.sub ?_ contDiff_const) (contDiff_snd.sub contDiff_const)
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  have hd (s : ℝ) (j : Fin N) : Function.Bijective (fderiv ℝ (f s) j) := by
    have h : HasFDerivAt (fun z => j + Complex.exp (s * μ j) * (z - j))
        (Complex.exp (s * μ j) • ContinuousLinearMap.id ℝ ℂ) (j : ℂ) :=
      (((hasFDerivAt_id _).sub_const _).const_mul _).const_add _
    rw [(hnhds j s).fderiv_eq, h.fderiv]
    exact ⟨fun x y hxy => mul_left_cancel₀ (Complex.exp_ne_zero _) hxy, fun y =>
      ⟨(Complex.exp (s * μ j))⁻¹ * y, mul_inv_cancel_left₀ (Complex.exp_ne_zero _) y⟩⟩
  obtain ⟨Θ, τ, h1, -, h2, h3, h4, -, h5⟩ := Manifold.exists_supportedFamily_extending
    (K := range fun j : Fin N => (j : ℂ)) (finite_range _).isCompact isOpen_univ (subset_univ _)
    hf.contDiffOn (fun z _ => by simp [f]) isOpen_rowDiscs isOpen_empty
    (fun s y hy => hy.1.elim) (fun s _ => by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      simpa only [hself] using h)
    (fun s _ => by
      rintro _ ⟨j, rfl⟩
      exact hd s j)
    fun s _ => by
      rintro _ ⟨j, rfl⟩
      rw [hself]
      exact .inl (mem_iUnion.2 ⟨j, Metric.mem_ball_self (by norm_num)⟩)
  refine ⟨Θ, τ, h1, h2, h3, h4, fun j => ?_⟩
  have hj := (eventually_nhdsSet_iff_forall.1 h5 _ (mem_range_self j)).and
    (Metric.ball_mem_nhds (j : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [hj] with z hz t
  rw [hz.1 t, hnear j (mem_ball_iff_norm.1 hz.2).le]

/-- The sphere can be turned and stretched near the punctures of a row. -/
theorem exists_rowTurns (μ : Fin N → ℂ) :
    ∃ (ψ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier) (τ : ℝ → ℝ),
      Lasagna.IsFixingIsotopy ψ ∧ Continuous τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
        ∀ j : Fin N, ∀ᶠ z : ℂ in 𝓝 (j : ℂ), ∀ t, ψ t (rowChart N z) =
          rowChart N ((j + Complex.exp (τ t * μ j) * (z - j) : ℂ) : OnePoint ℂ) := by
  obtain ⟨Θ, τ, h, hτ, h0, h1, hΘ⟩ := exists_planeTurns μ
  obtain ⟨ψ, hψ, -, hψΘ⟩ := h.exists_isFixingIsotopy isOpen_rowDiscs
    (fun z hz => isLocalDiffeomorphAt_rowChart hz)
    ((rowChart N).injective.comp OnePoint.coe_injective).injOn
    fun _ _ => BoundarylessManifold.isInteriorPoint
  refine ⟨ψ, τ, hψ, hτ.continuous, h0, h1, fun j => ?_⟩
  filter_upwards [hΘ j, isOpen_rowDiscs.mem_nhds
    (mem_iUnion.2 ⟨j, Metric.mem_ball_self (by norm_num)⟩)] with z hz hz' t
  rw [hψΘ t z hz', hz]

end DefectTQFT.RTDefect

end
