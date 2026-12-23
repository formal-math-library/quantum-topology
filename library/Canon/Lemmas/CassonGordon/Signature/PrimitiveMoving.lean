/-
The moving part of the subgroup of prime order is the primitive part of a generator.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.PrimitivePart
import Canon.Lemmas.CassonGordon.Signature.FixedPart

/-!
# The primitive part as a moving part

If `g` has order `p ^ (a + 1)`, `p` prime, then in a rational representation the classes with
average zero over the subgroup of `g ^ (p ^ a)` are the kernel of the cyclotomic polynomial of
order `p ^ (a + 1)` in `g`, as this polynomial is `1 + X ^ (p ^ a) + ⋯ + X ^ ((p - 1) p ^ a)`.

## Main results

* `LinearMap.BilinForm.movingPart_zpowers_eq_primitivePart`.
-/

open Finset Polynomial

namespace LinearMap.BilinForm

variable {G : Type*} [CommGroup G] {H : Type*} [AddCommGroup H] [Module ℚ H]

/-- **The moving part of the subgroup of order `p` is the primitive part.** -/
theorem movingPart_zpowers_eq_primitivePart (ρ : Representation ℚ G H) {g : G} {p a : ℕ}
    (hp : p.Prime) (hg : orderOf g = p ^ (a + 1))
    [Fintype (Subgroup.zpowers (g ^ p ^ a))] :
    movingPart (Subgroup.zpowers (g ^ p ^ a)) ρ =
      CassonGordon.primitivePart (p ^ (a + 1)) (ρ g) := by
  have hk : orderOf (g ^ p ^ a) = p := by
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hg ▸ pow_dvd_pow p (Nat.le_succ a)), hg,
      pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]
  have hfin : IsOfFinOrder (g ^ p ^ a) := orderOf_pos_iff.1 (by rw [hk]; exact hp.pos)
  have hsum : ∀ x, ∑ h : Subgroup.zpowers (g ^ p ^ a), ρ (h : G) x =
      aeval (ρ g) (cyclotomic (p ^ (a + 1)) ℚ) x := fun x => by
    have : Fact p.Prime := ⟨hp⟩
    rw [cyclotomic_prime_pow_eq_geom_sum hp, map_sum, LinearMap.sum_apply,
      ← congrArg (fun m => ∑ i ∈ Finset.range m, aeval (ρ g) ((X ^ p ^ a) ^ i) x) hk,
      ← Fin.sum_univ_eq_sum_range (fun i => aeval (ρ g) ((X ^ p ^ a) ^ i) x)]
    refine (Fintype.sum_equiv (finEquivZPowers hfin) _ _ fun i => ?_).symm
    rw [finEquivZPowers_apply hfin, map_pow, map_pow, aeval_X, ← map_pow,
      ← map_pow]
  ext x
  show ρ.asAlgebraHom (MonoidAlgebra.subgroupAverage _) x = 0 ↔
    aeval (ρ g) (cyclotomic (p ^ (a + 1)) ℚ) x = 0
  rw [← hsum, MonoidAlgebra.subgroupAverage, map_smul, LinearMap.smul_apply, smul_eq_zero,
    or_iff_right (inv_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne')), map_sum, LinearMap.sum_apply]
  simp only [ρ.asAlgebraHom_single_one]

end LinearMap.BilinForm
