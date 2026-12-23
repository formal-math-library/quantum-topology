import Canon.AlgebraicGeometry.FarguesFontaine.CoverFunctions.Witt
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Nonarchimedean.Completion
import Mathlib.Topology.Instances.Int

/-!
# Equations of legs on the Fargues–Fontaine curve

A pseudo-uniformizer `a` of a perfectoid space `S` gives the function `∑ pⁿ [a^(1/pⁿ)]` on the
covering space `Y_S` of the curve `X_S`, a sum over all integers `n`. Frobenius multiplies this
function by `p`, so it is a section of `𝒪(1)` on `X_S`, and it vanishes along a leg: a Cartier
divisor of degree one. Every leg has such an equation after a covering of `S`.

## Main definitions

* `ComplementaryLemmas.CurveFunctions.legEquation`: the equation of a leg.

## Main results

* `ComplementaryLemmas.CurveFunctions.frobeniusEquiv_legEquation`: Frobenius multiplies it by `p`.
-/

noncomputable section

universe u

open WittVector Filter Topology

namespace ComplementaryLemmas

variable {A : Type u} [CommRing A] {π t : A}

namespace CoverFractions

instance : NonarchimedeanRing (CoverFractions π t) := (ringSubgroupsBasis π t).nonarchimedean

variable (π t) in
/-- The unit `π` of `A[1/π, 1/t]`. -/
def unit : (CoverFractions π t)ˣ where
  val := algebraMap _ _ π
  inv := algebraMap _ _ t * inv π t
  val_inv := (mul_assoc _ _ _).symm.trans mul_inv
  inv_val := (mul_comm _ _).trans ((mul_assoc _ _ _).symm.trans mul_inv)

theorem exists_mul_add_le_pow {q : ℕ} (hq : 2 ≤ q) (c d : ℕ) :
    ∃ N, ∀ n ≥ N, c * (n + d) ≤ q ^ n := by
  have h (n : ℕ) (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; nlinarith
  refine ⟨max 4 (max (2 * c) d), fun n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  calc c * (n + d) ≤ c * (n + n) := by gcongr; exact hn.2.2
    _ = 2 * c * n := by ring
    _ ≤ n * n := by gcongr; exact hn.2.1
    _ ≤ 2 ^ n := h n hn.1
    _ ≤ q ^ n := by gcongr

/-- The terms of the series `∑ πⁿ xₙ` over all integers tend to zero if `x₋ₙ` is the power with
exponent `qⁿ` of an element that vanishes where `t` does. -/
theorem tendsto_unit_zpow_mul {x : ℤ → A} {a b : A} {N q : ℕ} (hq : 2 ≤ q) (hab : a ^ N = t * b)
    (hx : ∀ n : ℕ, x (-n) = a ^ q ^ n) :
    Tendsto (fun n : ℤ => ((unit π t ^ n : (CoverFractions π t)ˣ) : CoverFractions π t) *
      algebraMap _ _ (x n)) cofinite (𝓝 0) := by
  rw [Int.cofinite_eq, tendsto_sup]
  constructor <;>
    refine ((ringSubgroupsBasis π t).hasBasis_nhds_zero.tendsto_right_iff).2 fun i _ => ?_
  · obtain ⟨M, hM⟩ := exists_mul_add_le_pow hq (N * (i.2 + 1)) i.1
    filter_upwards [eventually_le_atBot (-M : ℤ)] with n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (hM m (by omega))
    refine mem_nhd.2 ⟨(algebraMap _ _ t ^ (i.2 + 1) * inv π t) ^ (m + i.1) * algebraMap _ _
        (t ^ (m + i.1) * b ^ ((i.2 + 1) * (m + i.1)) * a ^ l),
      mul_mem (pow_mem (pow_mul_inv_mem' _) _) (Subalgebra.algebraMap_mem _ _), ?_⟩
    have h : (algebraMap A (CoverFractions π t) π * algebraMap _ _ t * inv π t) ^ i.1 = 1 := by
      rw [mul_inv, one_pow]
    have h' : ((unit π t ^ (-m : ℤ) : (CoverFractions π t)ˣ) : CoverFractions π t) =
        (algebraMap _ _ t * inv π t) ^ m := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      rfl
    have h'' : a ^ q ^ m = (t * b) ^ ((i.2 + 1) * (m + i.1)) * a ^ l := by
      rw [hl, pow_add, mul_assoc, pow_mul, hab]
    rw [h', hx, h'']
    simp only [map_mul, map_pow]
    linear_combination (algebraMap A (CoverFractions π t) t * inv π t) ^ m *
      algebraMap A (CoverFractions π t) t ^ ((i.2 + 1) * (m + i.1)) *
      algebraMap A (CoverFractions π t) b ^ ((i.2 + 1) * (m + i.1)) *
      algebraMap A (CoverFractions π t) a ^ l * h
  · filter_upwards [eventually_ge_atTop (i.1 : ℤ)] with n hn
    obtain ⟨m, rfl⟩ := Int.le.dest hn
    refine mem_nhd.2 ⟨algebraMap _ _ π ^ m * algebraMap _ _ (x (i.1 + m)),
      mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) (Subalgebra.algebraMap_mem _ _), ?_⟩
    rw [← Nat.cast_add, zpow_natCast, Units.val_pow_eq_pow_val, pow_add, ← mul_assoc]
    rfl

end CoverFractions

namespace CoverFunctions

variable (π t) in
/-- The invertible function `π` on the locus `πt ≠ 0`. -/
def unit : (CoverFunctions π t)ˣ :=
  Units.map UniformSpace.Completion.coeRingHom.toMonoidHom (CoverFractions.unit π t)

theorem val_unit_zpow (n : ℤ) : ((unit π t ^ n : (CoverFunctions π t)ˣ) : CoverFunctions π t) =
    (((CoverFractions.unit π t ^ n : (CoverFractions π t)ˣ) : CoverFractions π t) :
      CoverFunctions π t) := by
  rw [unit, ← map_zpow]
  rfl

/-- The series `∑ πⁿ xₙ` over all integers converges if `x₋ₙ` is the power with exponent `qⁿ` of an
element that vanishes where `t` does. -/
theorem summable_unit_zpow_mul {x : ℤ → A} {a b : A} {N q : ℕ} (hq : 2 ≤ q) (hab : a ^ N = t * b)
    (hx : ∀ n : ℕ, x (-n) = a ^ q ^ n) : Summable fun n : ℤ =>
      ((unit π t ^ n : (CoverFunctions π t)ˣ) : CoverFunctions π t) * of π t (x n) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  have h := (UniformSpace.Completion.continuous_coe (CoverFractions π t)).tendsto 0
  rw [UniformSpace.Completion.coe_zero] at h
  refine (h.comp (CoverFractions.tendsto_unit_zpow_mul hq hab hx)).congr fun n => ?_
  rw [val_unit_zpow]
  exact UniformSpace.Completion.coe_mul _ _

end CoverFunctions

namespace CurveFunctions

variable (p : ℕ) [Fact p.Prime] {O O' : Type u} [CommRing O] [CommRing O'] (ϖ : O) {ϖ' : O'}

instance : T2Space (CurveFunctions p ϖ) :=
  inferInstanceAs (T2Space (CoverFunctions (p : WittVector p O) (teichmuller p ϖ)))

instance : IsTopologicalRing (CurveFunctions p ϖ) :=
  inferInstanceAs (IsTopologicalRing (CoverFunctions (p : WittVector p O) (teichmuller p ϖ)))

/-- The number `p` as an invertible function on `Y_S`. -/
def unit : (CurveFunctions p ϖ)ˣ := CoverFunctions.unit (p : WittVector p O) (teichmuller p ϖ)

theorem val_unit : ((unit p ϖ : (CurveFunctions p ϖ)ˣ) : CurveFunctions p ϖ) = p :=
  map_natCast (of p ϖ) p

variable {p ϖ}

theorem map_unit_zpow (f : O →+* O') (hf : SameZeros (f ϖ) ϖ') (n : ℤ) :
    map f hf ((unit p ϖ ^ n : (CurveFunctions p ϖ)ˣ) : CurveFunctions p ϖ) =
      ((unit p ϖ' ^ n : (CurveFunctions p ϖ')ˣ) : CurveFunctions p ϖ') := by
  have h : Units.map (map f hf).toMonoidHom (unit p ϖ) = unit p ϖ' :=
    Units.ext (by simp [val_unit])
  rw [← h, ← map_zpow]
  rfl

theorem continuous_map (f : O →+* O') (hf : SameZeros (f ϖ) ϖ') : Continuous (map (p := p) f hf) :=
  UniformSpace.Completion.continuous_map

variable (k : Type) [Field k] [CharP k p] [Algebra k O] [Algebra k O'] [PerfectRing O p]
  [PerfectRing O' p]

/-- The function `pⁿ [a^(1/pⁿ)]` on `Y_S`, for an integer `n`. -/
def legTerm (ϖ a : O) (n : ℤ) : CurveFunctions p ϖ :=
  ((unit p ϖ ^ n : (CurveFunctions p ϖ)ˣ) : CurveFunctions p ϖ) *
    of p ϖ (teichmuller p (((frobeniusEquivOfAlgebra p O k : RingAut O) ^ (-n)) a))

/-- The **equation of a leg**: the section `∑ pⁿ [a^(1/pⁿ)]` of `𝒪(1)` on the Fargues–Fontaine curve
of a perfectoid space `S`, for a pseudo-uniformizer `a`. It is a function on the covering space
`Y_S`, a sum over all integers `n`.

See more: fargues-scholze-geometrization p.60
Convention: the curve is the one for `ℚ_p`, so the uniformizer is `p`. -/
def legEquation (ϖ a : O) : CurveFunctions p ϖ := ∑' n, legTerm k ϖ a n

theorem frobeniusEquivOfAlgebra_pow (n : ℕ) (a : O) :
    ((frobeniusEquivOfAlgebra p O k : RingAut O) ^ n) a = a ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', RingAut.mul_apply, ih, pow_succ, pow_mul]
    rfl

theorem summable_legTerm {a : O} (ha : SameZeros a ϖ) : Summable (legTerm (p := p) k ϖ a) := by
  obtain ⟨N, b, hb⟩ := ha.exists_dvd_pow'
  refine CoverFunctions.summable_unit_zpow_mul (a := teichmuller p a) (b := teichmuller p b)
    (N := N) (Fact.out : p.Prime).two_le ?_ fun n => ?_
  · rw [← map_pow, hb, map_mul]
  · rw [neg_neg, zpow_natCast, frobeniusEquivOfAlgebra_pow, map_pow]

theorem frobeniusEquiv_legTerm (a : O) (n : ℤ) :
    frobeniusEquiv ϖ k (legTerm k ϖ a n) = p * legTerm k ϖ a (n - 1) := by
  let F : RingAut O := frobeniusEquivOfAlgebra p O k
  have h : frobeniusEquiv (p := p) ϖ k ((unit p ϖ ^ n : (CurveFunctions p ϖ)ˣ) : _) =
      p * ((unit p ϖ ^ (n - 1) : (CurveFunctions p ϖ)ˣ) : CurveFunctions p ϖ) := by
    rw [← val_unit, ← Units.val_mul, ← zpow_one_add, add_sub_cancel]
    exact map_unit_zpow _ (sameZeros_frobenius ϖ k) n
  have h' : F ((F ^ (-n)) a) = (F ^ (-(n - 1))) a := by
    rw [← RingAut.mul_apply, ← zpow_one_add, neg_sub, sub_eq_add_neg]
  rw [legTerm, map_mul, h, frobeniusEquiv_of, map_teichmuller, mul_assoc]
  exact congrArg (fun x => (p : CurveFunctions p ϖ) * (_ * of p ϖ (teichmuller p x))) h'

/-- Frobenius multiplies the equation of a leg by `p`. -/
theorem frobeniusEquiv_legEquation {a : O} (ha : SameZeros a ϖ) :
    frobeniusEquiv ϖ k (legEquation k ϖ a) = p * legEquation k ϖ a := by
  have h := (summable_legTerm k ha).hasSum
  have h' := ((Equiv.subRight (1 : ℤ)).hasSum_iff.2 h).mul_left (p : CurveFunctions p ϖ)
  have h'' := h.map (frobeniusEquiv (p := p) ϖ k) (continuous_map _ (sameZeros_frobenius ϖ k))
  exact h''.unique (h'.congr_fun (frobeniusEquiv_legTerm k a))

variable {k}

theorem map_frobenius_zpow (f : O →ₐ[k] O') (n : ℤ) (a : O) :
    f (((frobeniusEquivOfAlgebra p O k : RingAut O) ^ n) a) =
      ((frobeniusEquivOfAlgebra p O' k : RingAut O') ^ n) (f a) := by
  have h (n : ℕ) (a : O) : f (((frobeniusEquivOfAlgebra p O k : RingAut O) ^ n) a) =
      ((frobeniusEquivOfAlgebra p O' k : RingAut O') ^ n) (f a) := by
    rw [frobeniusEquivOfAlgebra_pow, frobeniusEquivOfAlgebra_pow, map_pow]
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast h n a
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    refine (RingEquiv.eq_symm_apply _).2 ((h n _).symm.trans (congrArg f ?_))
    exact RingEquiv.apply_symm_apply ((frobeniusEquivOfAlgebra p O k : RingAut O) ^ n) a

/-- A map of perfectoid spaces pulls the equation of a leg back to the equation of a leg. -/
theorem map_legEquation (f : O →ₐ[k] O') (hf : SameZeros (f ϖ) ϖ') {a : O} (ha : SameZeros a ϖ) :
    map (f : O →+* O') hf (legEquation k ϖ a) = legEquation k ϖ' (f a) := by
  let g : O →+* O' := f
  have hg : SameZeros (g ϖ) ϖ' := hf
  have h := (summable_legTerm k ha).hasSum.map (map g hg) (continuous_map g hg)
  have h' : map g hg ∘ legTerm k ϖ a = legTerm k ϖ' (f a) := funext fun n => by
    rw [Function.comp_apply, legTerm, map_mul, map_unit_zpow, map_of, map_teichmuller, legTerm,
      ← map_frobenius_zpow]
    rfl
  rw [h'] at h
  exact h.unique (summable_legTerm k ((ha.map g.toMonoidHom).trans hg)).hasSum

end CurveFunctions

end ComplementaryLemmas
