/-
The sign of a torus knot has mean zero against every quadratic phase.
-/
import Canon.Lemmas.EichlerIntegral.TorusValue
import Mathlib.Data.ZMod.Basic

/-!
# Mean zero of the torus sign

For coprime `p, q` and a multiple `K` of `2pq` there is `u` with `u² = 1` modulo `K` that is `-1`
at the primes of `p` and `1` at the others.  It changes the sign of `n ↦ torusSign p q n` and keeps
`n²` modulo `K`, so the sign has sum `0` over a period against every function of `n²` modulo `K`;
in particular the radial limits of its Eichler integral exist at every rational point.

* `EichlerIntegral.sum_torusSign_mul_eq_zero`.
-/

open Finset

namespace EichlerIntegral

/-- A positive number is the product of a part composed of primes of `p` and a part prime to
`p`. -/
theorem exists_coprime_split (p : ℕ) (hp : 1 ≤ p) {K : ℕ} (hK : 0 < K) :
    ∃ A B : ℕ, K = A * B ∧ Nat.Coprime A B ∧ Nat.Coprime B p ∧
      ∀ r, Nat.Coprime r p → Nat.Coprime A r := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    rcases Nat.lt_or_ge 1 (Nat.gcd K p) with h | h
    · obtain ⟨K', hK'⟩ := Nat.gcd_dvd_left K p
      have hK'0 : 0 < K' := Nat.pos_of_mul_pos_left (hK' ▸ hK)
      obtain ⟨A, B, hAB, hc, hB, hA⟩ := ih K' (by nlinarith) hK'0
      refine ⟨Nat.gcd K p * A, B, by rw [mul_assoc, ← hAB, ← hK'], ?_, hB, fun r hr => ?_⟩
      · exact Nat.Coprime.mul_left (hB.coprime_dvd_right (Nat.gcd_dvd_right K p)).symm hc
      · exact Nat.Coprime.mul_left (hr.coprime_dvd_right (Nat.gcd_dvd_right K p)).symm (hA r hr)
    · have h1 : Nat.gcd K p = 1 := le_antisymm h (Nat.gcd_pos_of_pos_right K hp)
      exact ⟨1, K, (one_mul K).symm, Nat.coprime_one_left K, h1, fun r _ => Nat.coprime_one_left r⟩

/-- The involution that is `-1` at the primes of `p` and `1` at the others. -/
theorem exists_flip {p q K : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) (hK : 0 < K)
    (hdvd : 2 * p * q ∣ K) :
    ∃ u : ℤ, (K : ℤ) ∣ u * u - 1 ∧
      ((2 * p * q : ℕ) : ℤ) ∣ u * (p * q - p - q : ℕ) - (p * q + q - p : ℕ) ∧
      ((2 * p * q : ℕ) : ℤ) ∣ u * (p * q + p + q : ℕ) - (p * q + p - q : ℕ) := by
  obtain ⟨A, B, rfl, hAB, hB, hA⟩ := exists_coprime_split p (by omega) hK
  obtain ⟨x, y, hxy⟩ := Nat.Coprime.isCoprime hAB
  -- `u = 1 - 2 y B` is `-1` modulo `A` and `1` modulo `B`
  refine ⟨1 - 2 * (y * B), ⟨-4 * x * y, ?_⟩, ?_⟩
  · push_cast
    linear_combination (4 * y * (B : ℤ)) * hxy
  set u : ℤ := 1 - 2 * (y * B)
  have hu1 : (A : ℤ) ∣ u + 1 := ⟨2 * x, by simp only [u]; linear_combination (-2 : ℤ) * hxy⟩
  have hu2 : (B : ℤ) ∣ u - 1 := ⟨-2 * y, by simp only [u]; ring⟩
  have hq' : Nat.Coprime A q := hA q hpq.symm
  have hpA : p ∣ A := hB.symm.dvd_of_dvd_mul_right ((Dvd.intro_left _ rfl).trans
    ((dvd_mul_right (2 * p) q).trans hdvd))
  have hqB : q ∣ B := hq'.symm.dvd_of_dvd_mul_left ((Dvd.intro_left _ rfl).trans hdvd)
  have key : ∀ m1 m2 : ℕ, Nat.Coprime m1 m2 → m1 * m2 = 2 * p * q → m1 ∣ A → m2 ∣ B →
      ∀ r s : ℕ, (m1 : ℤ) ∣ (r : ℤ) + s → (m2 : ℤ) ∣ (r : ℤ) - s →
        ((2 * p * q : ℕ) : ℤ) ∣ u * r - s := by
    intro m1 m2 hc hm h1 h2 r s d1 d2
    rw [← hm, Nat.cast_mul]
    refine (Nat.Coprime.isCoprime hc).mul_dvd ?_ ?_
    · rw [show u * r - s = (u + 1) * r - (r + s) by ring]
      exact dvd_sub (dvd_mul_of_dvd_left ((Int.natCast_dvd_natCast.2 h1).trans hu1) _) d1
    · rw [show u * r - s = (u - 1) * r + (r - s) by ring]
      exact dvd_add (dvd_mul_of_dvd_left ((Int.natCast_dvd_natCast.2 h2).trans hu2) _) d2
  have hlt := add_lt_mul_of_coprime hp hq hpq
  rcases Nat.even_or_odd p with ⟨a, ha⟩ | hodd
  · have hc : Nat.Coprime (2 * p) q :=
      Nat.Coprime.mul_left (hpq.coprime_dvd_left ⟨a, by omega⟩) hpq
    have h2p : 2 * p ∣ A := (Nat.Coprime.mul_left
      (hB.symm.coprime_dvd_left ⟨a, by omega⟩) hB.symm).dvd_of_dvd_mul_right
      ((dvd_mul_right (2 * p) q).trans hdvd)
    refine ⟨key _ _ hc rfl h2p hqB _ _ ⟨q - 1, ?_⟩ ⟨-2, ?_⟩,
      key _ _ hc rfl h2p hqB _ _ ⟨q + 1, ?_⟩ ⟨2, ?_⟩⟩
    all_goals
      push_cast [Nat.cast_sub (show p ≤ p * q + q by omega), Nat.cast_sub (show q ≤ p * q + p by omega),
        Nat.cast_sub (show q ≤ p * q - p by omega), Nat.cast_sub (show p ≤ p * q by omega)]
      ring
  · have hc : Nat.Coprime p (2 * q) := Nat.Coprime.mul_right (Nat.coprime_two_right.2 hodd) hpq
    have hA2 : Nat.Coprime A 2 := hA 2 (Nat.coprime_two_left.2 hodd)
    have h2q : 2 * q ∣ B := (Nat.Coprime.mul_left hA2.symm hq'.symm).dvd_of_dvd_mul_left
      ((Dvd.intro_left p (by ring)).trans hdvd)
    refine ⟨key _ _ hc (by ring) hpA h2q _ _ ⟨2 * q - 2, ?_⟩ ⟨-1, ?_⟩,
      key _ _ hc (by ring) hpA h2q _ _ ⟨2 * q + 2, ?_⟩ ⟨1, ?_⟩⟩
    all_goals
      push_cast [Nat.cast_sub (show p ≤ p * q + q by omega), Nat.cast_sub (show q ≤ p * q + p by omega),
        Nat.cast_sub (show q ≤ p * q - p by omega), Nat.cast_sub (show p ≤ p * q by omega)]
      ring

/-- **Mean zero.**  The torus sign against a function of `n²` modulo `K` sums to `0`. -/
theorem sum_torusSign_mul_eq_zero {p q K : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q)
    (hK : 0 < K) (hdvd : 2 * p * q ∣ K) {φ : ℕ → ℂ}
    (hφ : ∀ a b : ℕ, ((a * a : ℕ) : ZMod K) = ((b * b : ℕ) : ZMod K) → φ a = φ b) :
    ∑ n ∈ range K, (torusSign p q n : ℂ) * φ n = 0 := by
  obtain ⟨u, hu, h14, h23⟩ := exists_flip hp hq hpq hK hdvd
  have : NeZero K := ⟨hK.ne'⟩
  have huu : (u : ZMod K) * u = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).2 hu
    push_cast at this
    exact sub_eq_zero.1 this
  let σ : ℕ → ℕ := fun n => ((u : ZMod K) * n).val
  have hσK : ∀ n, σ n < K := fun n => ZMod.val_lt _
  have hσσ : ∀ n, n < K → σ (σ n) = n := fun n hn => by
    simp only [σ, ZMod.natCast_zmod_val, ← mul_assoc, huu, one_mul, ZMod.val_natCast_of_lt hn]
  have hP : (2 * p * q : ℕ) ≠ 0 := by positivity
  have : NeZero (2 * p * q) := ⟨hP⟩
  have huP : (u : ZMod (2 * p * q)) * u = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * p * q)).2
      ((Int.natCast_dvd_natCast.2 hdvd).trans hu)
    push_cast at this
    exact sub_eq_zero.1 this
  have hlt := add_lt_mul_of_coprime hp hq hpq
  have h2 : 2 * p * q = p * q + p * q := by ring
  have hflip : ∀ n, torusSign p q (σ n) = -torusSign p q n := by
    intro n
    have hc : ((σ n : ℕ) : ZMod (2 * p * q)) = (u : ZMod (2 * p * q)) * n := by
      have h1 : ((σ n : ℕ) : ZMod K) = (u : ZMod K) * n := ZMod.natCast_zmod_val _
      have := congrArg (ZMod.castHom hdvd (ZMod (2 * p * q))) h1
      simp only [map_natCast, map_mul, map_intCast] at this
      exact this
    have swap : ∀ r s : ℕ, r < 2 * p * q → s < 2 * p * q →
        ((2 * p * q : ℕ) : ℤ) ∣ u * r - s →
        (σ n % (2 * p * q) = s ↔ n % (2 * p * q) = r) := by
      intro r s hr hs hd
      have hrs : (u : ZMod (2 * p * q)) * r = s := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * p * q)).2 hd
        push_cast at this
        exact sub_eq_zero.1 this
      have e : ∀ m t : ℕ, t < 2 * p * q →
          (m % (2 * p * q) = t ↔ (m : ZMod (2 * p * q)) = t) := fun m t ht => by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ht]
      rw [e _ _ hs, e _ _ hr, hc, ← hrs]
      refine ⟨fun h => ?_, fun h => by rw [h]⟩
      simpa [← mul_assoc, huP] using congrArg ((u : ZMod (2 * p * q)) * ·) h
    have h41 : ((2 * p * q : ℕ) : ℤ) ∣ u * (p * q + q - p : ℕ) - (p * q - p - q : ℕ) := by
      have := dvd_sub (dvd_mul_of_dvd_left ((Int.natCast_dvd_natCast.2 hdvd).trans hu)
        ((p * q - p - q : ℕ) : ℤ)) (dvd_mul_of_dvd_right h14 u)
      refine (dvd_of_eq rfl).trans (this.trans (dvd_of_eq ?_))
      ring
    have h32 : ((2 * p * q : ℕ) : ℤ) ∣ u * (p * q + p - q : ℕ) - (p * q + p + q : ℕ) := by
      have := dvd_sub (dvd_mul_of_dvd_left ((Int.natCast_dvd_natCast.2 hdvd).trans hu)
        ((p * q + p + q : ℕ) : ℤ)) (dvd_mul_of_dvd_right h23 u)
      refine this.trans (dvd_of_eq ?_)
      ring
    simp only [torusSign, residueInd, swap _ _ (by omega) (by omega) h14,
      swap _ _ (by omega) (by omega) h23, swap _ _ (by omega) (by omega) h41,
      swap _ _ (by omega) (by omega) h32]
    ring
  have hsum : ∑ n ∈ range K, (torusSign p q n : ℂ) * φ n =
      ∑ n ∈ range K, -((torusSign p q n : ℂ) * φ n) := by
    refine sum_nbij' σ σ (fun n _ => mem_range.2 (hσK n)) (fun n _ => mem_range.2 (hσK n))
      (fun n hn => hσσ n (mem_range.1 hn)) (fun n hn => hσσ n (mem_range.1 hn)) fun n _ => ?_
    rw [hflip, hφ (σ n) n (by
      simp only [σ, Nat.cast_mul, ZMod.natCast_zmod_val]
      linear_combination ((n : ZMod K) * n) * huu)]
    push_cast
    ring
  rw [sum_neg_distrib] at hsum
  linear_combination hsum / 2

end EichlerIntegral
