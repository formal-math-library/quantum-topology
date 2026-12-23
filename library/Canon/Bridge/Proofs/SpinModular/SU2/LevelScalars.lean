/-
The dimensions and Gauss sums of quantum `sl₂` at a level in the normalisation of Kirby and Melvin.
-/
import Canon.Bridge.Proofs.SpinModular.SU2.LevelCategory
import Canon.Bridge.Proofs.WRT.StarSurgery.LevelColour
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Canon.WRT.SpinRefinement

/-!
# The scalars of a level

With `r = k + 2` the dimension of the weight `a` is `[a + 1] = sin (π (a + 1) / r) / sin (π / r)`,
so the dimension of the category is `D²` for the positive number `D = levelNorm r`, and the two
Gauss sums are `D ζ` and `D ζ⁻¹` for `ζ = levelPhase r`, of modulus one.

## Main results

* `Canon.Sl2Level.globalDim_eq_levelNorm_sq`
* `Canon.Sl2Level.gaussSum_eq`, `Canon.Sl2Level.gaussSumInv_div_levelNorm`
* `WRT.norm_levelPhase`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset
open scoped ComplexConjugate

namespace Canon.Sl2Level

variable {k : ℕ}

/-- The representatives of the simple classes have scalar endomorphisms. -/
theorem hasScalarEnd_rep (s : SimpleClass (Sl2Level k)) : HasScalarEnd_o ℂ s.rep := by
  obtain ⟨a, rfl⟩ := (classEquiv k).surjective s
  obtain ⟨e⟩ := rep_classEquiv_iso a
  exact HasScalarEnd_o.of_finrank ℂ
    ((HomFinrank.finrank_hom_congr e e).trans ((isSplittingFamily k).finrank_end_eq_one a))

/-- At the root of a level the quantum integers are quotients of sines. -/
theorem qNat_param_eq_levelInteger (k i : ℕ) :
    qNat (param k) (i + 1) = ((WRT.levelInteger (k + 2) (i + 1) : ℝ) : ℂ) := by
  have h : param k = CartanDatum.suLevelRoot 2 k ^ 2 := Units.ext (by
    rw [val_param, Units.val_pow_eq_pow_val, CartanDatum.coe_suLevelRoot_two, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp)
  rw [h, CartanDatum.qNat_suLevelRoot_two, WRT.levelInteger, mul_comm ((i + 1 : ℕ) : ℝ) Real.pi]

variable [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep]

/-- The number `D` is positive. -/
theorem levelNorm_pos (k : ℕ) : 0 < WRT.levelNorm (k + 2) := by
  rw [WRT.levelNorm, Real.sqrt_pos]
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨1, by simp, ?_⟩
  have hs : Real.sin (Real.pi / (k + 2 : ℕ)) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < k + 2)))).ne'
  rw [WRT.levelInteger, Nat.cast_one, mul_one, div_self hs]
  norm_num

omit [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep] in
/-- A sum over the classes is a sum over `n = 1, …, r - 1`. -/
theorem sum_simpleClass [Fintype (SimpleClass (Sl2Level k))] (f : SimpleClass (Sl2Level k) → ℂ)
    (g : ℕ → ℂ) (h : ∀ a : Fin (k + 1), f (classEquiv k a) = g ((a : ℕ) + 1)) :
    ∑ s, f s = ∑ n ∈ Icc 1 (k + 2 - 1), g n := by
  rw [← (classEquiv k).sum_comp, show k + 2 - 1 = k + 1 from rfl]
  refine Finset.sum_nbij (fun a => (a : ℕ) + 1) (fun a _ => by simp; omega)
    (fun a _ b _ hab => Fin.ext (Nat.succ_injective hab)) (fun n hn => ?_) fun a _ => h a
  simp only [Finset.coe_Icc, Set.mem_Icc] at hn
  exact ⟨⟨n - 1, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _), Nat.sub_add_cancel hn.1⟩

omit [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep] in
/-- The twist of the weight `n - 1` is `q ^ ((n² - 1) / 4)`. -/
theorem twistValue_eq_exp (a : ℕ) :
    twistValue k a = Complex.exp ((((a + 1 : ℕ) : ℂ) ^ 2 - 1) * Real.pi * Complex.I /
      (2 * ((k + 2 : ℕ) : ℂ))) := by
  rw [twistValue]
  congr 1
  push_cast
  ring

omit [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep] in
/-- The dimension of a class, in the pivotal structure of the twist, is a quotient of sines. -/
theorem qdim_rep_eq_levelInteger (a : Fin (k + 1)) :
    letI : PivotalCategory (Sl2Level k) := RibbonCategory.pivotalCategory
    qdim ℂ (classEquiv k a).rep = ((WRT.levelInteger (k + 2) ((a : ℕ) + 1) : ℝ) : ℂ) := by
  rw [← qNat_param_eq_levelInteger]
  exact qdim_rep_classEquiv a

omit [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep] in
/-- The global dimension is `D²`. -/
theorem globalDim_eq_levelNorm_sq :
    globalDim ℂ (Sl2Level k) = ((WRT.levelNorm (k + 2) : ℝ) : ℂ) ^ 2 := by
  classical
  let _ : PivotalCategory (Sl2Level k) := RibbonCategory.pivotalCategory
  let _ := Fintype.ofFinite (SimpleClass (Sl2Level k))
  rw [← Complex.ofReal_pow, WRT.levelNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Complex.ofReal_sum, globalDim_eq_sum_qdim_sq]
  refine Eq.trans (Finset.sum_congr (by ext; simp) fun _ _ => rfl) (sum_simpleClass _ _ fun a => ?_)
  rw [qdim_rep_eq_levelInteger, Complex.ofReal_pow]

/-- The Gauss sum of the twists is `D ζ`. -/
theorem gaussSum_eq :
    gaussSum ℂ (Sl2Level k) = ((WRT.levelNorm (k + 2) : ℝ) : ℂ) * WRT.levelPhase (k + 2) := by
  rw [WRT.levelPhase, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (levelNorm_pos k).ne'),
    gaussSum]
  refine sum_simpleClass _ _ fun a => ?_
  rw [twistScalar_rep_classEquiv, qdim_rep_eq_levelInteger,
    twistValue_eq_exp, Complex.ofReal_pow, mul_comm]

/-- The Gauss sum of the inverse twists is the complex conjugate of that of the twists. -/
theorem gaussSumInv_eq_conj : gaussSumInv ℂ (Sl2Level k) = conj (gaussSum ℂ (Sl2Level k)) := by
  rw [gaussSum, gaussSumInv, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨a, rfl⟩ := (classEquiv k).surjective s
  rw [map_mul, map_pow, qdim_rep_eq_levelInteger, Complex.conj_ofReal,
    twistScalar_rep_classEquiv]
  refine congrArg (· * _) ?_
  rw [twistValue, ← Complex.exp_neg, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_add, map_natCast, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I]
  ring

end Canon.Sl2Level

namespace WRT

open Canon

/-- The phase of a level has modulus one. -/
theorem norm_levelPhase_add_two (k : ℕ) : ‖levelPhase (k + 2)‖ = 1 := by
  let _ : PivotalCategory (Sl2Level k) := RibbonCategory.pivotalCategory
  have := Sl2Level.hasScalarEnd_rep (k := k)
  have h := gaussSum_mul_gaussSumInv (k := ℂ) (C := Sl2Level k)
    (Sl2Level.isModularCategory_level k).isUnit_sMatrix
  rw [Sl2Level.gaussSumInv_eq_conj, Complex.mul_conj', Sl2Level.gaussSum_eq,
    sphericalDim_eq_globalDim, Sl2Level.globalDim_eq_levelNorm_sq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Sl2Level.levelNorm_pos k).le] at h
  have h' : (levelNorm (k + 2) * ‖levelPhase (k + 2)‖) ^ 2 = levelNorm (k + 2) ^ 2 := by
    exact_mod_cast h
  rw [pow_left_inj₀ (by positivity [Sl2Level.levelNorm_pos k]) (Sl2Level.levelNorm_pos k).le
    two_ne_zero] at h'
  exact (mul_eq_left₀ (Sl2Level.levelNorm_pos k).ne').1 h'

/-- The phase of a level at least two has modulus one. -/
theorem norm_levelPhase {r : ℕ} (hr : 2 ≤ r) : ‖levelPhase r‖ = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  exact norm_levelPhase_add_two k

end WRT

namespace Canon.Sl2Level

variable {k : ℕ} [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep]

/-- The Gauss sum of the inverse twists over `D` is `ζ⁻¹`. -/
theorem gaussSumInv_div_levelNorm :
    gaussSumInv ℂ (Sl2Level k) / ((WRT.levelNorm (k + 2) : ℝ) : ℂ) =
      (WRT.levelPhase (k + 2))⁻¹ := by
  rw [gaussSumInv_eq_conj, gaussSum_eq, map_mul, Complex.conj_ofReal,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (levelNorm_pos k).ne'),
    Complex.inv_def, Complex.normSq_eq_norm_sq, WRT.norm_levelPhase_add_two]
  simp

end Canon.Sl2Level

end
