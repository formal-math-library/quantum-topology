import Canon.Lemmas.ComplementaryLemmas.TateSen.CyclotomicData
import Canon.Lemmas.ComplementaryLemmas.TateSen.NormValuation
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.UniformMulAction

open Filter Topology UniformSpace

namespace ComplementaryLemmas.TateSen

variable (p : ℕ) [hp : Fact p.Prime]

/-- The completion of `ℚ_p(μ_{p^∞})`. -/
abbrev CompletedTower : Type := Completion (CyclotomicTower p)

/-- The completion of `ℚ_p(μ_{p^∞})` is ultrametric. -/
instance : IsUltrametricDist (CompletedTower p) := IsUltrametricDist.of_normedAlgebra ℚ_[p]

/-- The Galois group acts uniformly continuously on `ℚ_p(μ_{p^∞})`. -/
instance : UniformContinuousConstSMul Gal(CyclotomicTower p/ℚ_[p]) (CyclotomicTower p) :=
  ⟨fun g => (AddMonoidHomClass.isometry_of_norm g (norm_apply p g)).uniformContinuous⟩

/-- The action of the Galois group on the completion extends the action on `ℚ_p(μ_{p^∞})`. -/
theorem smul_coe (g : Gal(CyclotomicTower p/ℚ_[p])) (x : CyclotomicTower p) :
    g • (x : CompletedTower p) = ((g x : CyclotomicTower p) : CompletedTower p) :=
  (Completion.coe_smul g x).symm

/-- The Galois group acts on the completion of `ℚ_p(μ_{p^∞})` by continuity. -/
noncomputable instance :
    MulSemiringAction Gal(CyclotomicTower p/ℚ_[p]) (CompletedTower p) where
  smul_zero g := by rw [← Completion.coe_zero, smul_coe, map_zero]
  smul_add g x y := by
    refine Completion.induction_on₂ x y (isClosed_eq
      ((continuous_const_smul g).comp continuous_add)
      (((continuous_const_smul g).comp continuous_fst).add
        ((continuous_const_smul g).comp continuous_snd))) fun a b => ?_
    rw [← Completion.coe_add, smul_coe, smul_coe, smul_coe, map_add, Completion.coe_add]
  smul_one g := by rw [← Completion.coe_one, smul_coe, map_one]
  smul_mul g x y := by
    refine Completion.induction_on₂ x y (isClosed_eq
      ((continuous_const_smul g).comp continuous_mul)
      (((continuous_const_smul g).comp continuous_fst).mul
        ((continuous_const_smul g).comp continuous_snd))) fun a b => ?_
    rw [← Completion.coe_mul, smul_coe, smul_coe, smul_coe, map_mul, Completion.coe_mul]

/-- The Galois group acts by isometries on the completion of `ℚ_p(μ_{p^∞})`. -/
theorem norm_smul_eq (g : Gal(CyclotomicTower p/ℚ_[p])) (x : CompletedTower p) : ‖g • x‖ = ‖x‖ := by
  refine Completion.induction_on x
    (isClosed_eq (continuous_norm.comp (continuous_const_smul g)) continuous_norm) fun a => ?_
  rw [smul_coe, Completion.norm_coe, Completion.norm_coe, norm_apply]

/-- The completion of `ℚ_p(μ_{p^∞})` as a `ℤ_p`-algebra. -/
noncomputable instance : Algebra ℤ_[p] (CompletedTower p) :=
  ((algebraMap ℚ_[p] (CompletedTower p)).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

/-- The structure map of the `ℤ_p`-algebra. -/
theorem algebraMap_eq_coe (a : ℤ_[p]) : algebraMap ℤ_[p] (CompletedTower p) a =
    ((algebraMap ℚ_[p] (CyclotomicTower p) a : CyclotomicTower p) : CompletedTower p) := rfl

/-- The Galois group acts by `ℤ_p`-linear maps. -/
instance : SMulCommClass Gal(CyclotomicTower p/ℚ_[p]) ℤ_[p] (CompletedTower p) where
  smul_comm g a x := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', algebraMap_eq_coe, smul_coe,
      AlgEquiv.commutes]

/-- The second input of the Tate–Sen formalism: the completion of `ℚ_p(μ_{p^∞})` with the valuation
`-log_p ‖x‖` and the action of `Gal(ℚ_p(μ_{p^∞})/ℚ_p)`. -/
noncomputable def cyclotomicValuedAlgebra :
    _root_.TateSen.ValuedAlgebra p Gal(CyclotomicTower p/ℚ_[p]) ℤ_[p] (CompletedTower p) :=
  valuedAlgebraOfNorm p _ _
    (by
      rw [norm_natCast_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
    (norm_smul_eq p) fun x ε hε => by
      obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x hε
      rw [dist_eq_norm] at hy
      have := IntermediateField.adjoin.finiteDimensional
        (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y)
      refine Filter.mem_of_superset ((IntermediateField.fixingSubgroup_isOpen
        (IntermediateField.adjoin ℚ_[p] {y})).mem_nhds (one_mem _)) fun g hg => ?_
      have hgy : g y = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg y
        (IntermediateField.mem_adjoin_simple_self _ y)
      have e : g • x - x = g • (x - y) - (x - y) := by
        rw [smul_sub, smul_coe, hgy, sub_sub_sub_cancel_right]
      rw [Set.mem_ofPred_eq, e, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg, norm_smul_eq, max_self]
      exact hy.le

end ComplementaryLemmas.TateSen
