import Mathlib.RingTheory.Teichmuller
import Mathlib.RingTheory.WittVector.TeichmullerSeries

/-!
# Maps from the ring of Witt vectors of a perfect ring

Let `k` be a perfect ring of characteristic `p` and `r : A → k` a surjective homomorphism of
commutative rings with a nilpotent kernel. Then exactly one ring homomorphism from the Witt vectors
of `k` to `A` lifts the map to `k`.

## Main results

* `ComplementaryLemmas.EllipticDeformation.existsUnique_wittLift`
-/

namespace ComplementaryLemmas.EllipticDeformation

variable {p : ℕ} {k A : Type*} [CommRing k] [CharP k p] [CommRing A] {r : A →+* k}

theorem natCast_mem_ker : (p : A) ∈ RingHom.ker r := by
  rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

variable [Fact p.Prime]

/-- A late ghost component of a Witt vector vanishes if the vector vanishes modulo a nilpotent
ideal. -/
theorem ghostComponent_eq_zero {n : ℕ} (hn : RingHom.ker r ^ n = ⊥) {x : WittVector p A}
    (hx : WittVector.map r x = 0) : WittVector.ghostComponent n x = 0 := by
  have h (i : ℕ) : x.coeff i ∈ RingHom.ker r := by
    rw [RingHom.mem_ker, ← WittVector.map_coeff, hx, WittVector.zero_coeff]
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h1 := Ideal.mul_mem_mul (Ideal.pow_mem_pow (natCast_mem_ker (p := p) (r := r)) i)
    (Ideal.pow_mem_pow (h i) (p ^ (n - i)))
  rw [← pow_add] at h1
  have h2 : n - i < p ^ (n - i) := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have h3 := Ideal.pow_le_pow_right (by omega : n ≤ i + p ^ (n - i)) h1
  rwa [hn, Ideal.mem_bot] at h3

variable [PerfectRing k p]

/-- A map from the Witt vectors is determined modulo a nilpotent ideal. -/
theorem eq_of_comp_eq (hm : IsNilpotent (RingHom.ker r)) {φ ψ : WittVector p k →+* A}
    (h : r.comp φ = r.comp ψ) : φ = ψ := by
  obtain ⟨n, hn⟩ := hm
  have hp : (p : A) ∈ RingHom.ker r := natCast_mem_ker
  have hbot {x : A} {j : ℕ} (hj : n ≤ j) (hx : x ∈ RingHom.ker r ^ j) : x = 0 := by
    have h1 := Ideal.pow_le_pow_right hj hx
    rwa [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h1
  refine WittVector.eq_of_apply_teichmuller_eq φ ψ ⟨n, hbot le_rfl (Ideal.pow_mem_pow hp n)⟩
    fun a => ?_
  obtain ⟨b, rfl⟩ := (iterateFrobeniusEquiv k p n).surjective a
  rw [iterateFrobeniusEquiv_def, map_pow, map_pow, map_pow]
  have h1 : φ (WittVector.teichmuller p b) ≡ ψ (WittVector.teichmuller p b)
      [SMOD RingHom.ker r] := by
    rw [SModEq.sub_mem, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.2 (RingHom.congr_fun h _)
  exact sub_eq_zero.1 (hbot n.le_succ (SModEq.sub_mem.1 (h1.pow_pow_add_one hp n)))

/-- **Witt vectors lift uniquely along a nilpotent ideal.** -/
theorem existsUnique_wittLift (hr : Function.Surjective r) (hm : IsNilpotent (RingHom.ker r)) :
    ∃! ψ : WittVector p k →+* A, r.comp ψ = WittVector.constantCoeff := by
  obtain ⟨n, hn⟩ := id hm
  let ψ₀ : WittVector p k →+* A := RingHom.liftOfSurjective (WittVector.map r)
    (WittVector.map_surjective r hr) ⟨WittVector.ghostComponent n, fun x hx =>
      ghostComponent_eq_zero hn hx⟩
  have h0 (x : WittVector p A) : ψ₀ (WittVector.map r x) = WittVector.ghostComponent n x :=
    RingHom.liftOfSurjective_comp_apply ..
  have h1 (y : WittVector p k) : r (ψ₀ y) = y.coeff 0 ^ p ^ n := by
    obtain ⟨x, rfl⟩ := WittVector.map_surjective r hr y
    rw [h0, WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum,
      Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => ?_, zero_add, pow_zero, one_mul,
      map_pow, WittVector.map_coeff, Nat.sub_zero]
    rw [pow_succ', mul_assoc, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  have h2 : r.comp (ψ₀.comp (WittVector.map (iterateFrobeniusEquiv k p n).symm)) =
      WittVector.constantCoeff := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, h1, WittVector.map_coeff]
    exact (iterateFrobeniusEquiv k p n).apply_symm_apply (x.coeff 0)
  exact ⟨_, h2, fun φ hφ => eq_of_comp_eq hm (hφ.trans h2.symm)⟩

end ComplementaryLemmas.EllipticDeformation
