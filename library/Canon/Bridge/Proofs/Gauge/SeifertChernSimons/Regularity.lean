import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.FlatPlanar
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.TorusModel

/-!
# Regularity of the local models

The twisted pants connection and the torus model are smooth forms with linear values in `su(2)`
and periodic in the circle coordinates; their densities are continuous and periodic.

## Main results

* `Gauge.contDiffOn_gaugeTransformed`, `Gauge.gaugeTransformed_mem_su`.
* `Gauge.continuousOn_chernSimonsDensity`, `Gauge.chernSimonsDensity_add`.
-/

noncomputable section

open Matrix Filter Set
open scoped ContDiff Topology

namespace Gauge

variable {g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ}
  {a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ}

theorem isLinearMap_pureGauge {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V → Matrix (Fin 2) (Fin 2) ℂ) (y : V) : IsLinearMap ℝ (Canon.pureGauge g y) := by
  have hm : ∀ v w, Canon.matrixDeriv g y (v + w) =
      Canon.matrixDeriv g y v + Canon.matrixDeriv g y w := fun v w => by
    ext i j
    simp [Canon.matrixDeriv]
  have hs : ∀ (c : ℝ) v, Canon.matrixDeriv g y (c • v) = c • Canon.matrixDeriv g y v := fun c v => by
    ext i j
    simp [Canon.matrixDeriv]
  exact ⟨fun v w => by simp [Canon.pureGauge, hm, mul_add],
    fun c v => by simp [Canon.pureGauge, hs]⟩

theorem isLinearMap_gaugeTransformed {t : Fin 3 → ℝ} (ha : IsLinearMap ℝ (a t)) :
    IsLinearMap ℝ (Canon.gaugeTransformed g a t) := by
  have h := isLinearMap_pureGauge g t
  constructor
  · intro v w
    simp only [Canon.gaugeTransformed, ha.map_add, h.map_add, mul_add, add_mul]
    abel
  · intro c v
    simp [Canon.gaugeTransformed, ha.map_smul, h.map_smul]

theorem contDiffOn_gaugeTransformed {U : Set (Fin 3 → ℝ)}
    (hg : ∀ i j, ContDiff ℝ ∞ fun t => g t i j)
    (ha : ∀ v i j, ContDiffOn ℝ ∞ (fun t => a t v i j) U) (v : Fin 3 → ℝ) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun t => Canon.gaugeTransformed g a t v i j) U := by
  have hs : ∀ p q, ContDiff ℝ ∞ fun t => (g t)ᴴ p q := fun p q =>
    Complex.conjCLE.contDiff.comp (hg q p)
  have hd : ∀ p q, ContDiff ℝ ∞ fun t => Canon.matrixDeriv g t v p q := fun p q =>
    ((hg p q).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  simp only [Canon.gaugeTransformed, Canon.pureGauge, Matrix.add_apply, Matrix.mul_apply]
  exact (ContDiffOn.sum fun l _ => (ContDiffOn.sum fun p _ =>
    (hs i p).contDiffOn.mul (ha v p l)).mul (hg l j).contDiffOn).add
    (ContDiffOn.sum fun p _ => (hs i p).contDiffOn.mul (hd p j).contDiffOn)

theorem gaugeTransformed_mem_su (hg : ∀ i j, ContDiff ℝ ∞ fun t => g t i j)
    (hS : ∀ t, g t ∈ specialUnitaryGroup (Fin 2) ℂ) {t v : Fin 3 → ℝ}
    (ha : (a t v)ᴴ = -a t v ∧ (a t v).trace = 0) :
    (Canon.gaugeTransformed g a t v)ᴴ = -Canon.gaugeTransformed g a t v ∧
      (Canon.gaugeTransformed g a t v).trace = 0 := by
  have hu : ∀ z, (g z)ᴴ * g z = 1 := fun z =>
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hS z)).1
  have hd : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) t := fun i j =>
    (hg i j).differentiable (by simp) t
  constructor
  · simp only [Canon.gaugeTransformed, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, Canon.pureGauge_conjTranspose hd (.of_forall hu), ha.1]
    rw [neg_mul, mul_neg, ← mul_assoc, neg_add]
  · rw [Canon.gaugeTransformed, trace_add, trace_mul_comm, ← mul_assoc, mul_eq_one_comm.1 (hu t),
      one_mul, ha.2, zero_add, Canon.trace_pureGauge_eq_zero hd (hu t)
        (.of_forall fun z => (mem_specialUnitaryGroup_iff.1 (hS z)).2)]

theorem continuousOn_chernSimonsDensity {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    (ha : ∀ v i j, ContDiffOn ℝ ∞ (fun t => a t v i j) U) :
    ContinuousOn (Canon.chernSimonsDensity a) U := by
  have hv : ∀ v, ContinuousOn (fun t => a t v) U := fun v =>
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (ha v i j).continuousOn
  have hd : ∀ u v, ContinuousOn (fun t => Canon.directionalDerivative a t u v) U := fun u v =>
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      ((ha v i j).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  refine continuousOn_finsetSum _ fun π _ => continuousOn_const.mul ?_
  exact Complex.continuous_re.comp_continuousOn
    ((continuous_id.matrix_trace).comp_continuousOn
      (((hv _).mul (hd _ _)).add ((((hv _).mul (hv _)).mul (hv _)).const_smul (2 / 3 : ℂ))))

/-- The density of a periodic form is periodic. -/
theorem chernSimonsDensity_add {e : Fin 3 → ℝ} (h : ∀ t v, a (t + e) v = a t v) (t : Fin 3 → ℝ) :
    Canon.chernSimonsDensity a (t + e) = Canon.chernSimonsDensity a t := by
  have hd : ∀ u v, Canon.directionalDerivative a (t + e) u v =
      Canon.directionalDerivative a t u v := fun u v => by
    ext i j
    have := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L u)
      (fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => a z v i j) (x := t) e)
    simp only [h] at this
    exact this.symm
  simp only [Canon.chernSimonsDensity, hd, h]

variable {k : ℤ} {γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {u₁ u₂ : Matrix (Fin 2) (Fin 2) ℂ}
  {α₁ α₂ : ℝ} {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}

theorem isLinearMap_planarLift (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (t : Fin 3 → ℝ) :
    IsLinearMap ℝ (planarLift (planarConnection u₁ u₂ α₁ α₂ G) t) := by
  have h := isLinearMap_pureGauge G (planeProj t)
  have hs : ∀ y, IsLinearMap ℝ (sectorForm y) := fun y =>
    ⟨fun v w => by simp only [sectorForm, map_add, add_div, Complex.add_im]; ring,
      fun c v => by
        simp only [sectorForm, map_smul, smul_div_assoc, Complex.smul_im, smul_eq_mul]; ring⟩
  constructor
  · intro v w
    simp only [planarLift, planarConnection, sectorConnection, map_add, h.map_add, neg_add,
      (hs _).map_add, mul_add, add_smul, add_mul]
    abel
  · intro c v
    simp only [planarLift, planarConnection, sectorConnection, map_smul, h.map_smul,
      ← smul_neg, (hs _).map_smul, smul_eq_mul, smul_add, mul_left_comm _ c, mul_smul,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

theorem axisTwist_mem (hγ : ∀ s, γ s ∈ specialUnitaryGroup (Fin 2) ℂ) (σ : ℂ → ℝ)
    (t : Fin 3 → ℝ) : axisTwist k γ σ t ∈ specialUnitaryGroup (Fin 2) ℂ :=
  mul_mem (mul_mem (hγ _) (diagonalRotation_mem _))
    (star (⟨γ (σ (planeProj t)), hγ _⟩ : specialUnitaryGroup (Fin 2) ℂ)).2

theorem torusWinding_mem (m : ℤ) {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ specialUnitaryGroup (Fin 2) ℂ) (t : Fin 3 → ℝ) :
    torusWinding m u t ∈ specialUnitaryGroup (Fin 2) ℂ :=
  mul_mem (Canon.suTwoOfVector_mem (windingVector_mem m t))
    (star (⟨u, hu⟩ : specialUnitaryGroup (Fin 2) ℂ)).2

theorem torusWinding_add_single (m : ℤ) (u : Matrix (Fin 2) (Fin 2) ℂ) (n : ℤ) (t : Fin 3 → ℝ) :
    torusWinding m u (t + Pi.single 1 (n : ℝ)) = torusWinding m u t := by
  have hc : 2 * Real.pi * m * (t 1 + n) = 2 * Real.pi * m * t 1 + ((m * n : ℤ) : ℝ) *
      (2 * Real.pi) := by push_cast; ring
  simp only [torusWinding, windingVector, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide), add_zero, hc,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The torus model is periodic in both angles. -/
theorem torusModel_add (m : ℤ) (l : ℝ) (u : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 3) (hi : i ≠ 0)
    (n : ℤ) (t v : Fin 3 → ℝ) :
    torusModel m l u (t + Pi.single i (n : ℝ)) v = torusModel m l u t v := by
  have he : ∀ z, torusWinding m u (z + Pi.single i (n : ℝ)) = torusWinding m u z := by
    intro z
    fin_cases i
    · exact absurd rfl hi
    · exact torusWinding_add_single m u n z
    · simp [torusWinding, windingVector]
  have hd : Canon.matrixDeriv (torusWinding m u) (t + Pi.single i (n : ℝ)) v =
      Canon.matrixDeriv (torusWinding m u) t v := by
    ext p q
    have h := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L v)
      (fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => torusWinding m u z p q) (x := t)
        (Pi.single i (n : ℝ)))
    simp only [he] at h
    exact h.symm
  simp only [torusModel, Canon.gaugeTransformed, Canon.pureGauge, he, hd, longitudeForm]

theorem longitudeForm_mem_su (l : ℝ) (t v : Fin 3 → ℝ) :
    (longitudeForm l t v)ᴴ = -longitudeForm l t v ∧ (longitudeForm l t v).trace = 0 := by
  simp [longitudeForm, conjTranspose_suAxis, trace_suAxis]

theorem isLinearMap_longitudeForm (l : ℝ) (t : Fin 3 → ℝ) : IsLinearMap ℝ (longitudeForm l t) :=
  ⟨fun v w => by simp only [longitudeForm, Pi.add_apply, mul_add, add_smul],
    fun c v => by simp only [longitudeForm, Pi.smul_apply, smul_eq_mul, smul_smul]; ring_nf⟩

end Gauge

end
