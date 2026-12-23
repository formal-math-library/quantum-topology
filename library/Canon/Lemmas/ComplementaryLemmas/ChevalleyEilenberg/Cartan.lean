import Canon.Algebra.Lie.ChevalleyEilenberg
import Canon.Lemmas.ComplementaryLemmas.ChevalleyEilenberg.PairShuffle
import Canon.Lemmas.FurtherNotions.LanglandsTests.CartanFormula

/-!
# The Chevalley–Eilenberg differential on tuples

The differential `LieModule.Cohomology.alternatingDifferential` of a Lie algebra with coefficients
in a module is given on tuples by the usual alternating sums. It is the de Rham differential of the
module, if the Lie algebra is read as a Lie–Rinehart ring with zero anchor. So it satisfies
Cartan's formula.

## Main results

* `ComplementaryLemmas.ChevalleyEilenberg.alternatingDifferential_succ_apply`: the alternating sums.
* `ComplementaryLemmas.ChevalleyEilenberg.alternatingDifferential_vecCons`: Cartan's formula.
-/

open LieModule.Cohomology
open scoped TensorProduct

namespace ComplementaryLemmas.ChevalleyEilenberg

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

/-- The differential of an element of the module. -/
theorem alternatingDifferential_zero_apply (c : L [⋀^Fin 0]→ₗ[R] M) (v : Fin 1 → L) :
    alternatingDifferential R L M 0 c v = ⁅v 0, c ![]⁆ := by
  simp only [alternatingDifferential, LinearMap.add_apply, AlternatingMap.add_apply,
    LinearMap.comp_apply, AlternatingMap.alternatizeUncurryFinLM_apply,
    AlternatingMap.alternatizeUncurryFin_apply]
  rw [Subsingleton.elim (![] : Fin 0 → L) (Fin.removeNth 0 v)]
  exact (add_zero _).trans ((Fin.sum_univ_one _).trans (one_smul ℤ _))

/-- **The Chevalley–Eilenberg differential** of a cochain of positive degree. The pair `(i, j)` of
the second sum stands for the arguments `i` and `j + 1`. -/
theorem alternatingDifferential_succ_apply {n : ℕ} (c : L [⋀^Fin (n + 1)]→ₗ[R] M)
    (v : Fin (n + 2) → L) : alternatingDifferential R L M (n + 1) c v =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ⁅v i, c (i.removeNth v)⁆ -
      ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j : ℕ) •
        c (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  let Φ : (⋀[R]^n L) ⊗[R] L →ₗ[R] M := TensorProduct.uncurry (RingHom.id R) L (⋀[R]^n L) M
    (exteriorPower.alternatingMapLinearEquiv.toLinearMap ∘ₗ c.curryLeft) ∘ₗ
      (TensorProduct.comm R _ _).toLinearMap
  have h := congrArg Φ (domCoprod_two_apply (exteriorPower.ιMulti R n) (bracketAlt R L) v)
  have hΦ : ∀ (w : Fin n → L) (x : L),
      Φ (exteriorPower.ιMulti R n w ⊗ₜ[R] x) = c (Matrix.vecCons x w) := fun w x =>
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (c.curryLeft x) w
  simp only [map_sum, map_zsmul, hΦ] at h
  simp only [alternatingDifferential, LinearMap.add_apply, AlternatingMap.add_apply,
    LinearMap.comp_apply, AlternatingMap.alternatizeUncurryFinLM_apply,
    AlternatingMap.alternatizeUncurryFin_apply]
  rw [sub_eq_add_neg]
  exact congrArg₂ (· + ·) rfl (congrArg Neg.neg h)

section

variable (R L)

/-- A Lie algebra acts on its scalars by zero. -/
abbrev trivialAnchor : LieRingModule L R where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

attribute [local instance] trivialAnchor

/-- A Lie algebra over a ring is a Lie–Rinehart ring with zero anchor. -/
theorem lieRinehartRing_of_lieAlgebra : LieRinehartRing R L where
  lie_smul_eq_mul' a _ _ := (mul_zero a).symm
  leibniz_mul_right' _ a b := by
    change (0 : R) = a • 0 + 0 * b
    simp
  leibniz_smul_right' x y a := by
    change ⁅x, a • y⁆ = a • ⁅x, y⁆ + (0 : R) • y
    simp

attribute [local instance] lieRinehartRing_of_lieAlgebra

variable (M)

/-- The modules over a Lie algebra are its flat connections. -/
theorem isFlatConnection_of_lieModule : ClassicalLanglands.IsFlatConnection R L M where
  smul_lie := smul_lie
  lie_smul x a n := by
    change ⁅x, a • n⁆ = (0 : R) • n + a • ⁅x, n⁆
    simp

attribute [local instance] isFlatConnection_of_lieModule

variable {R L M}

/-- The Chevalley–Eilenberg differential is the de Rham differential of the module. -/
theorem alternatingDifferential_eq_diff (n : ℕ) (c : L [⋀^Fin n]→ₗ[R] M) :
    alternatingDifferential R L M n c = ClassicalLanglands.DeRhamForm.diff n c := by
  ext v
  cases n with
  | zero =>
    rw [alternatingDifferential_zero_apply, FurtherNotions.LanglandsTests.diff_zero_apply]
  | succ n =>
    rw [alternatingDifferential_succ_apply, FurtherNotions.LanglandsTests.diff_apply]

/-- **Cartan's formula**: the differential of a cochain on a tuple that begins with `x` is the
derivative along `x`, less the differential of the contraction with `x`. -/
theorem alternatingDifferential_vecCons {n : ℕ} (x : L) (c : L [⋀^Fin (n + 1)]→ₗ[R] M)
    (v : Fin (n + 1) → L) : alternatingDifferential R L M (n + 1) c (Matrix.vecCons x v) =
      ⁅x, c v⁆ - ∑ i, c (Function.update v i ⁅x, v i⁆) -
        alternatingDifferential R L M n (c.curryLeft x) v := by
  rw [alternatingDifferential_eq_diff, alternatingDifferential_eq_diff,
    ← AlternatingMap.curryLeft_apply_apply, ClassicalLanglands.DeRhamForm.curryLeft_diff,
    AlternatingMap.sub_apply, FurtherNotions.LanglandsTests.lieDeriv_apply]

/-- Cartan's formula for a cochain that vanishes on the tuples with an entry `x`. -/
theorem alternatingDifferential_vecCons_of_contraction {x : L} : ∀ {n : ℕ} {c : L [⋀^Fin n]→ₗ[R] M}
    (_ : ∀ v i, v i = x → c v = 0) (v : Fin n → L),
      alternatingDifferential R L M n c (Matrix.vecCons x v) =
        ⁅x, c v⁆ - ∑ i, c (Function.update v i ⁅x, v i⁆)
  | 0, c, _, v => by
    rw [alternatingDifferential_zero_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      Subsingleton.elim v ![]]
    rfl
  | n + 1, c, h, v => by
    have h1 : c.curryLeft x = 0 := AlternatingMap.ext fun v => h (Matrix.vecCons x v) 0 rfl
    rw [alternatingDifferential_vecCons, h1, map_zero, AlternatingMap.zero_apply, sub_zero]

end

end ComplementaryLemmas.ChevalleyEilenberg
