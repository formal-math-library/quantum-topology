/-
Laws of the projections of stable Temperley–Lieb tangles.
-/
import Canon.Export.Skein.StableProjection
import Canon.Lemmas.Export.Skein.StableRecursion
import Canon.Lemmas.Export.Skein.StableTangleAlgebra
import Canon.Lemmas.TemperleyLieb.FusionStep

/-!
# Laws of the stable projections

The projections of stable tangles are the images of the Jones–Wenzl elements.  While the quantum
integers up to `n` are invertible, the `n`-th one therefore absorbs every tangle on `n` strands at
the price of its coefficient at the identity diagram: it is idempotent, killed by the turnbacks,
and absorbs the earlier projections.

## Main results

* `Export.stableProjection_eq_of_jonesWenzl`
* `Export.stableProjection_mul_of`, `Export.of_mul_stableProjection`: absorption.
* `Export.stableProjection_mul_stableProjection`: the later projections absorb the earlier ones.
-/

open TemperleyLiebB

noncomputable section

namespace Export

universe u

variable {k : Type u} [CommRing k] (q : kˣ)

/-- The projections of stable tangles are the images of the Jones–Wenzl elements. -/
theorem stableProjection_eq_of_jonesWenzl (n : ℕ) :
    stableProjection k q n =
      StableTangle.of k _ n (jonesWenzl k (-QuantumGroup.qInt q 2) n) := by
  have hstep : ∀ n, stableProjection k q (n + 2) = stableProjection k q (n + 1) +
      (QuantumGroup.qInt q (n + 1 : ℕ) * Ring.inverse (QuantumGroup.qInt q (n + 2 : ℕ))) •
        (stableProjection k q (n + 1) * StableTangle.of k (-QuantumGroup.qInt q 2) (n + 2)
          (TL.gen k (-QuantumGroup.qInt q 2) n (Nat.lt_succ_self (n + 1))) *
          stableProjection k q (n + 1)) := fun n => by
    rw [← shift_iterate_turnback n]
    rfl
  refine eq_map_jonesWenzl_of_recursion q rfl (fun n => StableTangle.of k _ n) _
    (stableProjection k q) stableTangle_of_one (fun _ => stableTangle_of_mul)
    (fun _ => stableTangle_of_addStrand) (fun _ => rfl) rfl ?_ hstep n
  simp only [stableProjection, Nat.cast_zero, QuantumGroup.qInt_zero, zero_mul, zero_smul,
    add_zero]

section Invertible

variable {q} {n : ℕ} (hq : ∀ j : ℕ, j < n → IsUnit (QuantumGroup.qInt q (j + 1 : ℕ)))

include hq

/-- The Chebyshev values are invertible with the quantum integers. -/
theorem isUnit_eval_S_neg_qInt_two :
    ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval (-QuantumGroup.qInt q 2)) := by
  intro j hj
  rw [QuantumGroup.qInt_two, neg_add', WRT.eval_S_neg_qInt_two]
  exact (isUnit_one.neg.pow j).mul (by exact_mod_cast hq j hj)

/-- A stable projection absorbs the tangles on its strands on the right. -/
theorem stableProjection_mul_of (x : TL k (-QuantumGroup.qInt q 2) n) :
    stableProjection k q n * StableTangle.of k _ n x = TL.eps k _ n x • stableProjection k q n := by
  rw [stableProjection_eq_of_jonesWenzl]
  refine (stableTangle_of_mul _ x).symm.trans ?_
  rw [jonesWenzl_mul (isUnit_eval_S_neg_qInt_two hq)]
  exact map_smul (StableTangle.of k _ n) _ _

/-- A stable projection absorbs the tangles on its strands on the left. -/
theorem of_mul_stableProjection (x : TL k (-QuantumGroup.qInt q 2) n) :
    StableTangle.of k _ n x * stableProjection k q n = TL.eps k _ n x • stableProjection k q n := by
  rw [stableProjection_eq_of_jonesWenzl]
  refine (stableTangle_of_mul x _).symm.trans ?_
  rw [mul_jonesWenzl (isUnit_eval_S_neg_qInt_two hq)]
  exact map_smul (StableTangle.of k _ n) _ _

/-- A stable projection absorbs the earlier ones on both sides; in particular it is idempotent. -/
theorem stableProjection_mul_stableProjection {m : ℕ} (hm : m ≤ n) :
    stableProjection k q n * stableProjection k q m = stableProjection k q n ∧
      stableProjection k q m * stableProjection k q n = stableProjection k q n := by
  obtain ⟨y, hy, he⟩ : ∃ y : TL k (-QuantumGroup.qInt q 2) n,
      StableTangle.of k _ n y = stableProjection k q m ∧ TL.eps k _ n y = 1 := by
    clear hq
    induction hm with
    | refl => exact ⟨_, (stableProjection_eq_of_jonesWenzl q m).symm, eps_jonesWenzl _ m⟩
    | step _ ih =>
      obtain ⟨y, hy, he⟩ := ih
      exact ⟨_, (stableTangle_of_addStrand y).trans hy, (TL.eps_addStrand y).trans he⟩
  have h1 := stableProjection_mul_of hq y
  have h2 := of_mul_stableProjection hq y
  rw [he, one_smul] at h1 h2
  exact ⟨(congrArg (stableProjection k q n * ·) hy).symm.trans h1,
    (congrArg (· * stableProjection k q n) hy).symm.trans h2⟩

/-- A stable projection is killed by the turnbacks on its strands, on both sides. -/
theorem stableProjection_mul_gen (i : ℕ) (hi : i + 1 < n) :
    stableProjection k q n * StableTangle.of k _ n (TL.gen k (-QuantumGroup.qInt q 2) i hi) = 0 ∧
      StableTangle.of k _ n (TL.gen k (-QuantumGroup.qInt q 2) i hi) * stableProjection k q n =
        0 := by
  have he : TL.eps k (-QuantumGroup.qInt q 2) n (TL.gen k _ i hi) = 0 := by
    rw [TL.gen_eq, TL.eps_basis, if_neg (Diagram.cupCap_ne_id i hi)]
  have h1 := stableProjection_mul_of hq (TL.gen k _ i hi)
  have h2 := of_mul_stableProjection hq (TL.gen k _ i hi)
  rw [he, zero_smul] at h1 h2
  exact ⟨h1, h2⟩

end Invertible

end Export
