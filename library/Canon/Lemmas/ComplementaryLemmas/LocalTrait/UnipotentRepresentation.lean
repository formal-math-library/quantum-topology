import Canon.NumberTheory.GaloisRepresentation.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# A discontinuous action of the 2-adic integers

An additive map `f : ℤ_2 → ℚ_3` gives the unipotent action `x (a, b) = (a + f(x) b, b)` of `ℤ_2` on
`ℚ_3²`. It is continuous only for `f = 0`, but there are non-zero `f`.

## Main results

* `ComplementaryLemmas.LocalTrait.unipotentRep`: the action.
* `ComplementaryLemmas.LocalTrait.eq_zero_of_isContinuousLinear`: if it is continuous then `f = 0`.
* `ComplementaryLemmas.LocalTrait.exists_addMonoidHom_ne_zero`: there is a non-zero `f`.
-/

open Module

noncomputable section

namespace ComplementaryLemmas.LocalTrait

/-- For an additive map `f : ℤ_2 → ℚ_3`, the unipotent action `x (a, b) = (a + f(x) b, b)`. -/
def unipotentRep (f : ℤ_[2] →+ ℚ_[3]) :
    Representation ℚ_[3] (Multiplicative ℤ_[2]) (ℚ_[3] × ℚ_[3]) where
  toFun x := (LinearMap.fst _ _ _ + f x.toAdd • LinearMap.snd _ _ _).prod (LinearMap.snd _ _ _)
  map_one' := LinearMap.ext fun v => Prod.ext (by simp) rfl
  map_mul' x y := LinearMap.ext fun v => Prod.ext (by simp [add_mul]; ring) rfl

/-- There are non-zero additive maps `ℤ_2 → ℚ_3`. -/
theorem exists_addMonoidHom_ne_zero : ∃ f : ℤ_[2] →+ ℚ_[3], f ≠ 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual ℚ ℚ_[2], φ 1 ≠ 0 := by
    by_contra! h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℚ (1 : ℚ_[2])).1 h)
  refine ⟨((algebraMap ℚ ℚ_[3]).toAddMonoidHom.comp φ.toAddMonoidHom).comp
    (algebraMap ℤ_[2] ℚ_[2]).toAddMonoidHom, fun h => hφ ?_⟩
  have h' : algebraMap ℚ ℚ_[3] (φ (algebraMap ℤ_[2] ℚ_[2] 1)) = 0 := DFunLike.congr_fun h 1
  rw [map_one] at h'
  exact (map_eq_zero _).1 h'

/-- A continuous unipotent action of `ℤ_2` on `ℚ_3²` is trivial. -/
theorem eq_zero_of_isContinuousLinear (f : ℤ_[2] →+ ℚ_[3])
    (h : (unipotentRep f).IsContinuousLinear) : f = 0 := by
  rw [Representation.IsContinuousLinear, ← eq_moduleTopology ℚ_[3] (ℚ_[3] × ℚ_[3])] at h
  have hf : Continuous f := by
    refine (continuous_fst.comp (h.comp (Continuous.prodMk continuous_ofAdd
      (continuous_const (y := ((0 : ℚ_[3]), (1 : ℚ_[3]))))))).congr fun x => ?_
    simp [unipotentRep]
  refine AddMonoidHom.ext fun a => ?_
  have h2 : Filter.Tendsto (fun n : ℕ => (2 : ℤ_[2]) ^ n * a) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := ((2 : ℕ) : ℤ_[2]))
      (PadicInt.norm_natCast_lt_one_iff.2 dvd_rfl)).mul_const a
  have h3 := ((hf.tendsto 0).comp h2).norm
  rw [map_zero, norm_zero] at h3
  have h4 : ‖((2 : ℕ) : ℚ_[3])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (by decide)
  refine norm_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h3)
  have h5 : f (2 ^ n * a) = ((2 : ℕ) : ℚ_[3]) ^ n * f a := by
    have := map_nsmul f (2 ^ n) a
    simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  rw [Function.comp_apply, h5, norm_mul, norm_pow, h4, one_pow, one_mul]

end ComplementaryLemmas.LocalTrait
