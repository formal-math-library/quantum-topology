import Canon.RingTheory.WittVector.Big.Supernatural

noncomputable section

namespace HT.Witnesses.RingTheory.WittVector.Big.Supernatural

/-- The prime `2` as an element of `Nat.Primes`. -/
def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The supernatural number `2^∞` = `∏_p p^{α_p}` with `α_2 = ∞` and `α_p = 0` for `p ≠ 2`
(Hazewinkel, Formal Groups and Applications, Definitions (17.4.1)). -/
def twoInf : Supernatural := Supernatural.primePowInfty primeTwo

/-- The exponent of `2` in `2^∞` is `∞`. -/
theorem twoInf_exponent_two : twoInf.exponent primeTwo = ⊤ := by
  simp [twoInf, Supernatural.primePowInfty]

/-- `2^∞` is not a positive integer: its exponent at `2` is infinite. -/
theorem twoInf_ne_ofPNat (m : ℕ+) : twoInf ≠ Supernatural.ofPNat m := by
  intro h
  have := congrArg (fun n : Supernatural ↦ n.exponent primeTwo) h
  simp [twoInf_exponent_two, Supernatural.ofPNat] at this

/-- `4 = 2^2` lies in `N(2^∞)`. -/
theorem four_mem_divisors : (4 : ℕ+) ∈ twoInf.divisors := fun p ↦ by
  simp only [twoInf, Supernatural.primePowInfty]
  split_ifs with hp
  · exact le_top
  · have h4 : ((4 : ℕ+) : ℕ) = 2 ^ 2 := rfl
    have hp2 : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
    rw [h4, Nat.Prime.factorization_pow Nat.prime_two]
    simp [Ne.symm hp2]

/-- The Teichmüller representative `τ(2) = (2, 0, 0, …)` in the ring `W_{2^∞}(ℤ)` of `2`-typical
Witt vectors of `ℤ`, on the coordinates `(a_d)_{d ∈ N(2^∞)}`, `N(2^∞) = {1, 2, 4, …}`
(Hazewinkel, Formal Groups and Applications, Definitions (17.4.4), Teichmuller mapping (17.4.8)).
-/
def tauTwo : BigWittVector.QuotientOn twoInf.divisors ℤ :=
  SupernaturalWittVector.teichmuller twoInf 2

/-- `1 ∈ N(2^∞)`. -/
theorem one_mem_divisors : (1 : ℕ+) ∈ twoInf.divisors := fun _ ↦ by simp

/-- The first coordinate of `τ(2)` is `2`. -/
theorem tauTwo_coeff_one : tauTwo.coeff ⟨1, one_mem_divisors⟩ = 2 := by
  simp [tauTwo, SupernaturalWittVector.teichmuller, BigWittVector.QuotientOn.project]

/-- The coordinate of `τ(2)` at `4` is `0`. -/
theorem tauTwo_coeff_four : tauTwo.coeff ⟨4, four_mem_divisors⟩ = 0 := by
  simp [tauTwo, SupernaturalWittVector.teichmuller, BigWittVector.QuotientOn.project]

end HT.Witnesses.RingTheory.WittVector.Big.Supernatural
