import Canon.Lemmas.BMW.MinusTower

/-!
# The Markov trace on the Birman–Wenzl–Murakami algebras

Tuba and Wenzl write `D_n(r, q)` for the Birman–Wenzl–Murakami algebra in which the generators
`T_i`, `E_i` satisfy `(q - q⁻¹) (1 - E_i) = T_i - T_i⁻¹`, `E_i T_i = r⁻¹ E_i` and
`E_i E_i = d E_i` with `d = (r - r⁻¹) / (q - q⁻¹) + 1`.  In the presentation of Goodman and
Hauschild this is the algebra `BWMAlgebra K r d (q⁻¹ - q) n`, with `T_i = g i` and `E_i = e i`.
The algebras form a tower, by the standard maps `BWMAlgebra.incl`, and the Markov trace is the
family of traces on them that is given by the values `1`, `r / d`, `1 / d` at `1`, `T_i`, `E_i`
and by a product rule along the tower.

## Main definitions

* `BWMAlgebra.loopValue r q`: the number `d`.
* `BWMAlgebra.IsMarkovTrace r q tr`: the family `tr` of linear forms on the algebras
  `D_n(r, q)` is the Markov trace.
-/

namespace BWMAlgebra

variable {K : Type*} [Field K]

/-- The number `d = (r - r⁻¹) / (q - q⁻¹) + 1` of Tuba and Wenzl, the value of a closed loop in
the algebras `D_n(r, q)`.

See more: tuba-wenzl-braided p.16
Convention: `r` and `q` are any elements of a field in place of the scalars attached to an object of a braided category; outside the case `q ≠ q⁻¹` of Lemma 6.3 (b) division by `q - q⁻¹ = 0` gives `0` and the value is `1`, and `0⁻¹ = 0` for `r = 0` or `q = 0`. -/
def loopValue (r q : K) : K :=
  (r - r⁻¹) / (q - q⁻¹) + 1

/-- The Markov trace on the Birman–Wenzl–Murakami algebras `D_n(r, q)`: a family `tr` of linear
forms, one on the algebra on `n` strands for every `n`, is the Markov trace when

* `tr n (a * b) = tr n (b * a)`;
* (i) `tr n 1 = 1`, (ii) `tr n (T_i) = r / d` and (iii) `tr n (E_i) = 1 / d` for every generator,
  where `d = (r - r⁻¹) / (q - q⁻¹) + 1`;
* (iv) `tr (A χ B) = tr (A B) * tr χ` for `A`, `B` in the algebra on one strand less, seen in the
  larger algebra by the standard map, and `χ` the last generator `T`, the last generator `E`,
  or `1`.

Here `D_n(r, q)` is `BWMAlgebra K r d (q⁻¹ - q) n`, with `T_i = g i` and `E_i = e i`.  That
there is such a family is a theorem of the source, for `q - q⁻¹` and `d` invertible.

See more: tuba-wenzl-braided p.21
Convention: `D_n(r, q)` is `BWMAlgebra K r d (q⁻¹ - q) n`: there `(q - q⁻¹) (1 - E_i) = T_i - T_i⁻¹`, `E_i T_i = r⁻¹ E_i`, `E_i E_i = d E_i`. Indices start at `0`; `tr 0` is the trace on the ground field, as `tr 1`. If `q - q⁻¹` or `d` is `0`, against the source, division by it gives `0`. -/
structure IsMarkovTrace (r q : Kˣ)
    (tr : ∀ n : ℕ, BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n →ₗ[K] K) : Prop where
  /-- The trace property. -/
  map_mul_comm : ∀ (n : ℕ) (a b : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n),
    tr n (a * b) = tr n (b * a)
  /-- Rule (i): the value at `1`. -/
  map_one : ∀ n : ℕ, tr n 1 = 1
  /-- Rule (ii): the value `r / d` at every generator `T_i`. -/
  map_g : ∀ (n : ℕ) (i : Fin (n - 1)),
    tr n (g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i :
      BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) = r / loopValue (r : K) q
  /-- Rule (iii): the value `1 / d` at every generator `E_i`. -/
  map_e : ∀ (n : ℕ) (i : Fin (n - 1)),
    tr n (e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i) = 1 / loopValue (r : K) q
  /-- Rule (iv): `tr (A χ B) = tr (A B) * tr χ` for `A`, `B` on `n + 1` strands and `χ` the last
  generator `T`, the last generator `E` or `1` on `n + 2` strands. -/
  map_mul_mul : ∀ (n : ℕ) (A B : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 1))
    (χ : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 2)),
    χ = (g (n := n + 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Fin.last n) :
        BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 2)) ∨
      χ = e (n := n + 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Fin.last n) ∨ χ = 1 →
    tr (n + 2) (incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) A * χ *
        incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) B) =
      tr (n + 1) (A * B) * tr (n + 2) χ

end BWMAlgebra
