import Canon.NumberTheory.Automorphic.ArthurClassification.Parameter
import Canon.NumberTheory.Automorphic.ArthurClassification.SmoothFunction
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The characters `|det|^{iy}` of `GL(n, ℝ)`

They are smooth functions. With `n = 1` they are the simplest blocks of parameters over `ℝ`.
-/

open Matrix Matrix.GeneralLinearGroup
open scoped Topology ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- A smooth function of a continuous homomorphism to `ℝ` is smooth. -/
theorem isSmoothFunction_comp {G : Type*} [Group G] [TopologicalSpace G] {L : G →* Multiplicative ℝ}
    (hL : Continuous L) {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    IsSmoothFunction fun g => F (L g).toAdd := by
  refine ⟨fun n X g l => ?_, ?_⟩
  · let a : Fin n → ℝ →L[ℝ] ℝ := fun i => AddMonoidHom.toRealLinearMap
      (AddMonoidHom.toMultiplicative.symm (L.comp (X i : Multiplicative ℝ →* G)))
      (hL.comp (X i).continuous_toFun)
    have e : ∀ t : Fin n → ℝ,
        (L (g * (List.ofFn fun i => X i (Multiplicative.ofAdd (t i))).prod)).toAdd =
          (L g).toAdd + ∑ i, a i (t i) := fun t => by
      rw [map_mul, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_mul, toAdd_prod]
      rfl
    simp only [e]
    refine (l.restrictScalars ℝ).contDiff.comp (hF.comp (contDiff_const.add ?_))
    exact ContDiff.sum fun i _ => (a i).contDiff.comp (contDiff_apply ℝ ℝ i)
  · refine ⟨{g | |(L g).toAdd| < 1}, ?_, fun K hK g k hk => ?_⟩
    · refine IsOpen.mem_nhds
        (isOpen_lt (continuous_abs.comp (continuous_toAdd.comp hL)) continuous_const) ?_
      change |(L 1).toAdd| < 1
      rw [map_one, toAdd_one, abs_zero]
      exact one_pos
    · have h0 : (L k).toAdd = 0 := by
        by_contra h
        obtain ⟨n, hn⟩ := exists_nat_gt (|(L k).toAdd|⁻¹)
        have h1 : |(L (k ^ n)).toAdd| < 1 := hK (K.pow_mem hk n)
        rw [map_pow, toAdd_pow, nsmul_eq_mul, abs_mul, Nat.abs_cast] at h1
        rw [inv_lt_iff_one_lt_mul₀ (abs_pos.2 h)] at hn
        exact lt_asymm h1 hn
      beta_reduce
      rw [map_mul, toAdd_mul, h0, add_zero]

/-- The representation on `ℂ` given by a character. -/
def charRep {G : Type*} [Group G] (c : G →* ℂ) : Representation ℂ G ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp c

/-- `log |x|`, a continuous homomorphism from `ℝˣ` to `ℝ`. -/
def logAbs : ℝˣ →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (Real.log |(x : ℝ)|)
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, abs_mul, Real.log_mul (abs_ne_zero.2 x.ne_zero) (abs_ne_zero.2 y.ne_zero),
      ofAdd_add]

/-- `log |x|` is continuous on `ℝˣ`. -/
theorem continuous_logAbs : Continuous logAbs :=
  continuous_ofAdd.comp ((continuous_abs.comp Units.continuous_val).log fun x =>
    abs_ne_zero.2 x.ne_zero)

/-- The character `|x|^{iy}` of `ℝˣ`. -/
def absPow (y : ℝ) : ℝˣ →* ℂ where
  toFun x := Complex.exp ((logAbs x).toAdd * y * Complex.I)
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul, toAdd_mul, ← Complex.exp_add]
    push_cast
    ring_nf

/-- The exponential function on the imaginary axis is smooth. -/
theorem contDiff_exp_mul_I (y : ℝ) : ContDiff ℝ ∞ fun x : ℝ => Complex.exp (x * y * Complex.I) :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.mul contDiff_const).mul contDiff_const)

/-- `|x|^{iy}` is continuous on `ℝˣ`. -/
theorem continuous_absPow (y : ℝ) : Continuous (absPow y) :=
  (contDiff_exp_mul_I y).continuous.comp (continuous_toAdd.comp continuous_logAbs)

/-- `|x|^{iy}` is a smooth function on `ℝˣ`. -/
theorem isSmoothFunction_absPow (y : ℝ) : IsSmoothFunction (absPow y) :=
  isSmoothFunction_comp continuous_logAbs (contDiff_exp_mul_I y)

/-- `g ↦ |det g|^{iy}` is a continuous smooth function on `GL(n, ℝ)`. -/
theorem absPow_det {n : Type*} [Fintype n] [DecidableEq n] (y : ℝ) :
    Continuous (fun g : GL n ℝ => absPow y (det g)) ∧
      IsSmoothFunction fun g : GL n ℝ => absPow y (det g) :=
  ⟨(continuous_absPow y).comp GeneralLinearGroup.continuous_det,
    isSmoothFunction_comp (L := logAbs.comp (det (n := n)))
      (continuous_logAbs.comp GeneralLinearGroup.continuous_det) (contDiff_exp_mul_I y)⟩

/-- The characters `|x|^{iy}` of `ℝˣ` as blocks. -/
abbrev absData : ArthurGLData.{0} :=
  ⟨ℝ, fun _ => 1, fun _ => one_pos, Neg.neg, neg_neg, fun _ => rfl⟩

/-- The representation `|det|^{iy}` of `GL(1, ℝ)`. -/
abbrev absBlock (y : absData.Block) : Representation ℂ (GL (Fin (absData.rank y)) ℝ) ℂ :=
  charRep ((absPow y).comp det)

end ComplementaryLemmas
