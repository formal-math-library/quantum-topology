import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.SimpleMonodromy
import Canon.Lemmas.Gauge.Holonomy
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# An irreducible monodromy on a module that is not finitely generated

The fundamental group of the circle acts on the `p`-adic numbers by powers of `p`. Over the `p`-adic
integers this representation is irreducible, so its local system is simple
(`ComplementaryLemmas.simple_localSystemSheaf`), but the `p`-adic numbers are not finitely generated.

## Main results

* `ComplementaryLemmas.padicCircleRepresentation_eq_bot_or_top`
* `ComplementaryLemmas.not_finite_padic`
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace ComplementaryLemmas

variable (p : ℕ) [Fact p.Prime]

/-- The representation of the fundamental group of the circle on the `p`-adic numbers in which the
positive loop acts as multiplication by `p`. -/
def padicCircleRepresentation :
    Representation ℤ_[p] (FundamentalGroup (TopCat.of Circle) (1 : Circle)) ℚ_[p] :=
  ((Algebra.lsmul ℤ_[p] ℤ_[p] ℚ_[p]).toMonoidHom.comp (Units.coeHom ℚ_[p])).comp
    (Gauge.circleHolonomy 1 (Units.mk0 (p : ℚ_[p])
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))

/-- Every power of `p` occurs in the representation. -/
theorem exists_padicCircleRepresentation_apply (n : ℤ) :
    ∃ g, ∀ v, padicCircleRepresentation p g v = (p : ℚ_[p]) ^ n * v := by
  refine ⟨(Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd n), fun v ↦ ?_⟩
  change ((Gauge.circleHolonomy 1 _ _ : ℚ_[p]ˣ) : ℚ_[p]) • v = _
  rw [Gauge.circleHolonomy_apply, MulEquiv.apply_symm_apply, Units.val_zpow_eq_zpow_val]
  rfl

/-- The representation is irreducible. -/
theorem padicCircleRepresentation_eq_bot_or_top (N : Submodule ℤ_[p] ℚ_[p])
    (hN : ∀ g, ∀ v ∈ N, padicCircleRepresentation p g v ∈ N) : N = ⊥ ∨ N = ⊤ := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  obtain ⟨v, hv, hv₀⟩ := N.exists_mem_ne_zero_of_ne_bot h
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  refine (Submodule.eq_top_iff').2 fun w ↦ ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖w / v‖ hp
  have hp₀ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let a : ℤ_[p] := ⟨(p : ℚ_[p]) ^ n * (w / v), by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact inv_mul_le_one_of_le₀ hn.le (by positivity)⟩
  obtain ⟨g, hg⟩ := exists_padicCircleRepresentation_apply p (-n)
  have := hN g _ (N.smul_mem a hv)
  have e : a • v = (p : ℚ_[p]) ^ n * w := by
    change (p : ℚ_[p]) ^ n * (w / v) * v = _
    rw [mul_assoc, div_mul_cancel₀ _ hv₀]
  rwa [hg, e, ← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hp₀),
    one_mul] at this

/-- The `p`-adic numbers are not finitely generated over the `p`-adic integers. -/
theorem not_finite_padic : ¬ Module.Finite ℤ_[p] ℚ_[p] := by
  intro h
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) ((p : ℚ_[p])⁻¹))
  have h₁ : ‖((p : ℚ_[p])⁻¹)‖ ≤ 1 := ha ▸ a.2
  rw [norm_inv, Padic.norm_p, inv_inv] at h₁
  exact h₁.not_gt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

end ComplementaryLemmas
