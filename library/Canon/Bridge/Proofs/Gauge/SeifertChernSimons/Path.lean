import Canon.Other.Proofs.Lemmas.Manifold.ChernSimonsWinding.Degree
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Paths of special unitary matrices

A unit vector of four-space avoiding every multiple of the values of a smooth map of a space of
dimension at most two lets one interpolate in `SU(2)` by normalised linear combinations.

## Main results

* `Gauge.exists_unit_forall_ne_smul`, `Gauge.exists_path_specialUnitary`.
-/

noncomputable section

open Matrix Set Module
open scoped ContDiff Topology

namespace Gauge

/-- The special unitary matrix in the direction of a vector of four-space. -/
def directionMatrix (w : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Canon.suTwoOfVector (‖w‖⁻¹ • w)

theorem directionMatrix_mem {w : EuclideanSpace ℝ (Fin 4)} (hw : w ≠ 0) :
    directionMatrix w ∈ specialUnitaryGroup (Fin 2) ℂ :=
  Canon.suTwoOfVector_mem (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)])

theorem directionMatrix_firstColumnVector {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) :
    directionMatrix (Canon.firstColumnVector A) = A := by
  rw [directionMatrix, mem_sphere_zero_iff_norm.1 (Canon.firstColumnVector_mem hA), inv_one,
    one_smul, Canon.suTwoOfVector_firstColumnVector hA]

theorem contDiffAt_directionMatrix {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → EuclideanSpace ℝ (Fin 4)} {x : V} (hf : ContDiffAt ℝ ∞ f x) (h : f x ≠ 0)
    (i j : Fin 2) : ContDiffAt ℝ ∞ (fun y => directionMatrix (f y) i j) x :=
  ((Canon.contDiff_suTwoOfVector i j).contDiffAt).comp x
    ((((contDiffAt_norm ℝ h).comp x hf).inv (norm_ne_zero_iff.2 h)).smul hf)

theorem contDiffAt_firstColumnVector {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V → Matrix (Fin 2) (Fin 2) ℂ} {x : V}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) :
    ContDiffAt ℝ ∞ (fun y => Canon.firstColumnVector (A y)) x := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.2 fun i => ?_)
  have hr := fun i j => Complex.reCLM.contDiff.contDiffAt.comp x (hA i j)
  have hi := fun i j => Complex.imCLM.contDiff.contDiffAt.comp x (hA i j)
  fin_cases i
  exacts [hr 0 0, hi 0 0, hr 1 0, hi 1 0]

/-- A unit vector off the multiples of a smooth surface in four-space. -/
theorem exists_unit_forall_ne_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V ≤ 2) {f : V → EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiff ℝ 1 f) : ∃ p, ‖p‖ = 1 ∧ ∀ (x : V) (r : ℝ), p ≠ r • f x := by
  have hF : ContDiff ℝ 1 fun q : V × ℝ => q.2 • f q.1 := contDiff_snd.smul (hf.comp contDiff_fst)
  have hd := hF.dense_compl_range_of_finrank_lt_finrank
    (by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega)
  obtain ⟨p, hp0, hp⟩ := hd.inter_open_nonempty {0}ᶜ isOpen_compl_singleton
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp0
  refine ⟨‖p‖⁻¹ • p, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn],
    fun x r h => hp ⟨(x, ‖p‖ * r), ?_⟩⟩
  simp only
  rw [mul_smul, ← h, smul_inv_smul₀ hn]

/-- A smooth path of special unitary matrices through three given ones. -/
theorem exists_path_specialUnitary {u₁ u₂ u₃ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : u₁ ∈ specialUnitaryGroup (Fin 2) ℂ) (h₂ : u₂ ∈ specialUnitaryGroup (Fin 2) ℂ)
    (h₃ : u₃ ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, ContDiff ℝ ∞ fun s => γ s i j) ∧
      (∀ s, γ s ∈ specialUnitaryGroup (Fin 2) ℂ) ∧ γ 0 = u₁ ∧ γ 1 = u₂ ∧ γ 2 = u₃ := by
  set v₁ := Canon.firstColumnVector u₁
  set v₂ := Canon.firstColumnVector u₂
  set v₃ := Canon.firstColumnVector u₃
  set f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q => v₁ + q.1 • (v₂ - v₁) + q.2 • (v₃ - v₁)
  have hf : ContDiff ℝ ∞ f :=
    ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add
      (contDiff_snd.smul contDiff_const))
  obtain ⟨p, -, hp⟩ := exists_unit_forall_ne_smul (by simp [finrank_prod])
    (hf.of_le (by simp))
  set w : ℝ → EuclideanSpace ℝ (Fin 4) := fun s =>
    f (-(s * (s - 2)), s * (s - 1) / 2) + (s * (s - 1) * (s - 2)) • p
  have hne : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, v ≠ 0 := fun v hv =>
    ne_zero_of_mem_unit_sphere ⟨v, hv⟩
  have w₀ : w 0 = v₁ := by simp [w, f]
  have w₁ : w 1 = v₂ := by simp [w, f]; norm_num
  have w₂ : w 2 = v₃ := by simp [w, f]; norm_num
  have hw : ∀ s, w s ≠ 0 := by
    intro s h
    rcases eq_or_ne (s * (s - 1) * (s - 2)) 0 with hc | hc
    · rcases mul_eq_zero.1 hc with h' | h'
      · rcases mul_eq_zero.1 h' with rfl | h''
        · exact hne _ (Canon.firstColumnVector_mem h₁) (w₀.symm.trans h)
        · rw [sub_eq_zero.1 h''] at h
          exact hne _ (Canon.firstColumnVector_mem h₂) (w₁.symm.trans h)
      · rw [sub_eq_zero.1 h'] at h
        exact hne _ (Canon.firstColumnVector_mem h₃) (w₂.symm.trans h)
    · refine hp (-(s * (s - 2)), s * (s - 1) / 2) (-(s * (s - 1) * (s - 2))⁻¹) ?_
      rw [neg_smul, ← smul_neg, eq_neg_of_add_eq_zero_left h, neg_neg, inv_smul_smul₀ hc]
  refine ⟨fun s => directionMatrix (w s), fun i j => contDiff_iff_contDiffAt.2 fun s =>
    contDiffAt_directionMatrix ?_ (hw s) i j, fun s => directionMatrix_mem (hw s),
    (congrArg directionMatrix w₀).trans (directionMatrix_firstColumnVector h₁),
    (congrArg directionMatrix w₁).trans (directionMatrix_firstColumnVector h₂),
    (congrArg directionMatrix w₂).trans (directionMatrix_firstColumnVector h₃)⟩
  exact ((hf.comp (((contDiff_id.mul (contDiff_id.sub contDiff_const)).neg).prodMk
    ((contDiff_id.mul (contDiff_id.sub contDiff_const)).div_const 2))).add
    (((contDiff_id.mul (contDiff_id.sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const)).smul contDiff_const)).contDiffAt

end Gauge

end
