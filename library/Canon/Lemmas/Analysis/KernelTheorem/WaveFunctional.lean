/-
Functionals given by integrals against waves.
-/
import Canon.Lemmas.Analysis.KernelTheorem.Frames
import Canon.Lemmas.Analysis.KernelTheorem.Waves

/-!
# Functionals given by integrals against waves

## Main results

* `KernelTheorem.exists_waveFunctional`: a family of continuous functionals on a barrelled space
  that depends smoothly on a point of the unit cube has continuous integrals against waves.
-/

open MeasureTheory Set Filter EllipticTorus
open scoped Topology ContDiff

noncomputable section

namespace KernelTheorem

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {H : Type*} [AddCommGroup H] [Module ℝ H]
  [TopologicalSpace H] [IsTopologicalAddGroup H] [BarrelledSpace ℝ H]

/-- **Continuous functionals** that depend smoothly on a point of the unit cube and vanish near its
boundary have continuous integrals against products of waves. -/
theorem exists_waveFunctional {g : (κ × ι → ℝ) → H →ₗ[ℝ] ℝ} (hc : ∀ z, Continuous (g z))
    (hs : ∀ x, tsupport (fun z => g z x) ⊆ openCube (κ × ι))
    (hd : ∀ x, ContDiff ℝ ∞ fun z => g z x) :
    ∃ C : (κ → (ι → ℤ) × Bool) → H →ₗ[ℝ] ℝ, (∀ l, Continuous (C l)) ∧
      ∀ l x, C l x = ∫ z, g z x * ∏ i, wave (l i) fun j => z (i, j) := by
  have hw : ∀ l : κ → (ι → ℤ) × Bool, Continuous fun z : κ × ι → ℝ =>
      ∏ i, wave (l i) fun j => z (i, j) := fun l => continuous_finsetProd _ fun i _ =>
    (contDiff_wave (l i) (r := 0)).continuous.comp
      (continuous_pi fun j => continuous_apply (i, j))
  have hi : ∀ (l : κ → (ι → ℤ) × Bool) x,
      Integrable fun z => g z x * ∏ i, wave (l i) fun j => z (i, j) := fun l x =>
    ((hd x).continuous.mul (hw l)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_openCube (hs x)).mul_right
  let C : (κ → (ι → ℤ) × Bool) → H →ₗ[ℝ] ℝ := fun l =>
    { toFun := fun x => ∫ z, g z x * ∏ i, wave (l i) fun j => z (i, j)
      map_add' := fun x y => by
        simp only [map_add, add_mul]
        exact integral_add (hi l x) (hi l y)
      map_smul' := fun a x => by
        simp only [map_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul a _ }
  refine ⟨C, fun l => ?_, fun l x => rfl⟩
  obtain ⟨p, hp, hgp⟩ := exists_seminorm_bound g hc fun x =>
    (hd x).continuous.bounded_above_of_compact_support (hasCompactSupport_of_openCube (hs x))
  refine continuous_of_norm_le (C l) hp (c := volume.real (Icc (0 : κ × ι → ℝ) 1)) fun x => ?_
  have h1 : C l x = ∫ z in Icc (0 : κ × ι → ℝ) 1, g z x * ∏ i, wave (l i) fun j => z (i, j) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    have h2 : z ∉ tsupport fun z => g z x := fun h => hz
      ⟨fun p => (hs x h p (mem_univ p)).1.le, fun p => (hs x h p (mem_univ p)).2.le⟩
    rw [image_eq_zero_of_notMem_tsupport h2, zero_mul]
  rw [h1, mul_comm]
  refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun z _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hgp z x)
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => abs_wave_le _ _

end KernelTheorem
