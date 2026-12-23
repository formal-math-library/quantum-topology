/-
The sum of the generators of a Heisenberg pair.
-/
import Canon.Analysis.UnitaryGroup.HeisenbergPair
import Canon.Lemmas.Analysis.UnitaryGroup.GeneratorGraph
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger

/-!
# The sum of a Heisenberg pair

For a Heisenberg pair `P`, `X` the products `exp (i c² / 4π) exp (i c X) exp (i c P)` form a unitary
group by the relation of Weyl, and its generator is the closure of the sum of the two generators.

## Main results

* `Published3.weylProduct_eq`: the product in the other order has the opposite phase.
* `Published3.unitaryGroup_weylProduct`: the products form a unitary group.
* `Published3.unitaryGroup_weylProduct_iff`: for no other two unitary groups do they form one.
* `Published3.isHeisenbergPair_momentum_position`: momentum and position are a Heisenberg pair.
* `Published3.closure_add_generator`: its generator is the closure of the sum.
-/

open Complex Filter MeasureTheory
open scoped Real Topology

namespace Published3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {P X : ℝ → H →L[ℂ] H}

/-- The relation of Weyl on a vector. -/
theorem weyl_apply (h : IsHeisenbergPair P X) (s t : ℝ) (v : H) :
    P s (X t v) = exp (((s * t / (2 * π) : ℝ) : ℂ) * I) • X t (P s v) :=
  DFunLike.congr_fun (h.weyl s t) v

/-- The product in the other order has the opposite phase. -/
theorem weylProduct_eq (h : IsHeisenbergPair P X) (c : ℝ) :
    exp (((c ^ 2 / (4 * π) : ℝ) : ℂ) * I) • (X c * P c) =
      exp (((-(c ^ 2 / (4 * π)) : ℝ) : ℂ) * I) • (P c * X c) := by
  rw [h.weyl, smul_smul, ← exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- The products of the members of a Heisenberg pair, with a phase, form a unitary group. -/
theorem unitaryGroup_weylProduct (h : IsHeisenbergPair P X) :
    UnitaryGroup fun c : ℝ => exp (((c ^ 2 / (4 * π) : ℝ) : ℂ) * I) • (X c * P c) where
  map_zero := by simp [h.fst.map_zero, h.snd.map_zero]
  map_add s t := by
    ext v
    simp only [h.fst.map_add, h.snd.map_add, smul_apply, mul_apply_eq_comp, map_smul,
      weyl_apply h s t, smul_smul, ← exp_add]
    congr 2
    push_cast
    field_simp
    ring
  norm_map t x := by
    rw [smul_apply, mul_apply_eq_comp, norm_smul, norm_exp_ofReal_mul_I, one_mul,
      h.snd.norm_map, h.fst.norm_map]
  continuous x := by
    simp only [smul_apply, mul_apply_eq_comp]
    refine (by fun_prop : Continuous fun t : ℝ => exp (((t ^ 2 / (4 * π) : ℝ) : ℂ) * I)).smul
      (continuous_iff_continuousAt.2 fun t => ?_)
    have h1 : Tendsto (fun s => ‖P s x - P t x‖ + ‖X s (P t x) - X t (P t x)‖) (𝓝 t) (𝓝 0) := by
      have hP := ((h.fst.continuous x).tendsto t).sub_const (P t x)
      have hX := ((h.snd.continuous (P t x)).tendsto t).sub_const (X t (P t x))
      simpa using hP.norm.add hX.norm
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h1)
    calc ‖X s (P s x) - X t (P t x)‖
        = ‖X s (P s x - P t x) + (X s (P t x) - X t (P t x))‖ := by rw [map_sub]; abel_nf
      _ ≤ _ := by
        rw [← h.snd.norm_map s (P s x - P t x)]
        exact norm_add_le _ _

/-- The products of the members of two unitary groups, with the phase, form a unitary group only if
the two groups are a Heisenberg pair. -/
theorem unitaryGroup_weylProduct_iff (hP : UnitaryGroup P) (hX : UnitaryGroup X) :
    (UnitaryGroup fun c : ℝ => exp (((c ^ 2 / (4 * π) : ℝ) : ℂ) * I) • (X c * P c)) ↔
      IsHeisenbergPair P X := by
  refine ⟨fun h => ⟨hP, hX, fun s t => ?_⟩, unitaryGroup_weylProduct⟩
  have hs : ∀ T, X (-s) * (X s * T) = T := fun T => by
    rw [← mul_assoc, ← hX.map_add, neg_add_cancel, hX.map_zero, one_mul]
  have ht : P t * P (-t) = 1 := by rw [← hP.map_add, add_neg_cancel, hP.map_zero]
  have h1 := congrArg (fun T => X (-s) * (T * P (-t))) (h.map_add s t)
  simp only [hP.map_add s t, hX.map_add s t, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
    ht, hs, mul_one, ← exp_add] at h1
  refine smul_right_injective _ (exp_ne_zero _) (h1.symm.trans ?_)
  beta_reduce
  rw [smul_smul, ← exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- Momentum and position of the same variable are a Heisenberg pair: the products of their groups
are the maps `f ↦ exp (i (c x + c² / 4π)) f (x + c / 2π)`, which form a group. -/
theorem isHeisenbergPair_momentum_position {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsHeisenbergPair (Schrodinger.momentumGroup i) (Schrodinger.positionGroup i) := by
  rw [← unitaryGroup_weylProduct_iff (Schrodinger.unitaryGroup_momentumGroup i)
    (Schrodinger.unitaryGroup_positionGroup i)]
  convert Schrodinger.unitaryGroup_phase_translation (ContinuousLinearMap.proj i)
    (Pi.single i (1 / (2 * π))) (1 / (4 * π)) (by simp; ring) using 2 with c
  rw [← smul_mul_assoc, Schrodinger.momentumGroup, ← Pi.single_smul, smul_eq_mul,
    mul_one_div c (2 * π)]
  congr 1
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (exp (((c ^ 2 / (4 * π) : ℝ) : ℂ) * I))
      (Schrodinger.positionGroup i c f),
    Schrodinger.coeFn_phase ⟨fun x => c * x i, by fun_prop⟩ f,
    Schrodinger.coeFn_phase ⟨fun x => c * x i + c ^ 2 * (1 / (4 * π)), by fun_prop⟩ f]
    with x h1 h2 h3
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [Pi.smul_apply, smul_eq_mul, Schrodinger.positionGroup, h2, ← mul_assoc, ← exp_add]
  congr 2
  simp only [ContinuousMap.coe_mk]
  push_cast
  ring

/-- The sum of the two generators, on the intersection of their domains, has as closure the
generator of the group of the products. -/
theorem closure_add_generator [CompleteSpace H] (h : IsHeisenbergPair P X) :
    (UnitaryGroup.generator P + UnitaryGroup.generator X).IsClosable ∧
      (UnitaryGroup.generator P + UnitaryGroup.generator X).closure = UnitaryGroup.generator
        fun c : ℝ => exp (((c ^ 2 / (4 * π) : ℝ) : ℂ) * I) • (X c * P c) := by
  refine h.fst.closure_add_generator h.snd (1 / (2 * π)) (fun s t v => ?_)
    (unitaryGroup_weylProduct h) fun t v => ?_
  · rw [weyl_apply h]
    congr 4
    ring
  · rw [weylProduct_eq h, smul_apply, mul_apply_eq_comp]
    congr 4
    field_simp
    ring

end Published3
