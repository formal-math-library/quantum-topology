/-
Wenzl's recursion in an algebra receiving the Temperley–Lieb algebras of all sizes.
-/
import Canon.TemperleyLieb.JonesWenzl
import Canon.Lemmas.Export.Skein.StableTurns

/-!
# The Jones–Wenzl elements in a stable algebra

Let an algebra receive the Temperley–Lieb algebras of all sizes multiplicatively and compatibly
with a strand added on the right.  A sequence there that obeys Wenzl's recursion with quotients
of quantum integers, the `n`-th step inserting the image of the last generator, consists of the
images of the Jones–Wenzl elements.

## Main results

* `Export.eq_map_jonesWenzl_of_recursion`
-/

open TemperleyLiebB

namespace Export

/-- A sequence with Wenzl's recursion at the loop value `-[2]` consists of the images of the
Jones–Wenzl elements. -/
theorem eq_map_jonesWenzl_of_recursion {k : Type*} [CommRing k] {δ : k} {A : Type*} [Ring A]
    [Algebra k A] (q : kˣ) (hδ : δ = -QuantumGroup.qInt q 2)
    (ι : ∀ n, TL k δ n →ₗ[k] A) (e p : ℕ → A) (hone : ∀ n, ι n 1 = 1)
    (hmul : ∀ n x y, ι n (x * y) = ι n x * ι n y)
    (hadd : ∀ n x, ι (n + 1) (TL.addStrand k δ n x) = ι n x)
    (hgen : ∀ n, ι (n + 2) (TL.gen k δ n (Nat.lt_succ_self (n + 1))) = e n)
    (h0 : p 0 = 1) (h1 : p 1 = 1)
    (hstep : ∀ n, p (n + 2) = p (n + 1) + (QuantumGroup.qInt q (n + 1 : ℕ) *
      Ring.inverse (QuantumGroup.qInt q (n + 2 : ℕ))) • (p (n + 1) * e n * p (n + 1))) :
    ∀ n, p n = ι n (jonesWenzl k δ n)
  | 0 => h0.trans (hone 0).symm
  | 1 => h1.trans (hone 1).symm
  | n + 2 => by
    rw [jonesWenzl, map_sub, map_smul, hmul, hmul, hadd, hgen,
      ← eq_map_jonesWenzl_of_recursion q hδ ι e p hone hmul hadd hgen h0 h1 hstep (n + 1), hstep n,
      eval_S_div_eq_neg_qInt_div q hδ, neg_smul, sub_neg_eq_add]

end Export
