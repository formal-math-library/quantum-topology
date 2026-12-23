/-
The categorified divided powers of the 2-category of Lauda for quantum `sl₂`.
-/
import Canon.KacMoody.DividedPower
import Canon.Lemmas.KacMoody.RankOne

/-!
# The categorified divided powers `E^(a) 1_n` and `F^(a) 1_n` for `sl₂`

In the 2-category `U` of Lauda for quantum `sl₂` the nil Hecke ring of `a` strands acts on the
`a`-th powers `E^a 1_n` and `F^a 1_n` of the generating 1-morphisms, and the idempotent
`x₁^{a-1} x₂^{a-2} ⋯ x_{a-1} ∂_{w₀}` of that ring acts by an idempotent 2-morphism of each. The
categorified divided powers `E^(a) 1_n` and `F^(a) 1_n` are the images of these idempotents with
the grading shift `a (1 - a) / 2`, objects of the categories of 1-morphisms completed by shifts,
finite direct sums and images of idempotents.

* `KacMoody.U.sl2DividedPowers`: the pair of `E^(a) 1_n` and `F^(a) 1_n`.

Here `U` is the 2-category `KacMoody.U` of Khovanov and Lauda for `sl₂`: one colour, the weight
lattice `ℤ` with the simple root `2` and the simple coroot the identity
(`KacMoody.RankOne.root`, `KacMoody.RankOne.coroot`), and the matrix `Q = 0`. The tests are in
`Canon/KacMoody/DividedPower/RankOne/Sanity.lean`: the pair is the pair of divided powers
`KacMoody.U.dividedPower` of the sequences with the single letters `(+, a)` and `(-, a)`, and
`E^a 1_n` and `F^a 1_n` are the sums of `[a]!` shifted copies of their divided powers.
-/

universe w

open PresentedBicategory CategoryTheory

namespace KacMoody

/-- The Cartan datum of `sl₂`: one index, the Cartan matrix `(2)` and the symmetrizer `1`. -/
def sl2CartanDatum : QuantumGroup.CartanDatum Unit where
  cartan := fun _ _ => 2
  d := fun _ => 1
  cartan_diag := fun _ => rfl
  cartan_nonpos := fun i j hij => absurd (Subsingleton.elim i j) hij
  d_pos := fun _ => Nat.one_pos
  symm := fun _ _ => rfl

/-- The grading shift `a (1 - a) / 2` of the divided powers `E^(a) 1_n` and `F^(a) 1_n`. -/
def sl2DivShift (a : ℕ) : ℤ :=
  (a : ℤ) * (1 - (a : ℤ)) / 2

/-- For `sl₂`, `a` letters `E` lead from the weight `n` to the weight `n + 2 a`. -/
theorem sl2_add_wtDiv_E (n : ℤ) (a : ℕ) :
    n + QuantumGroup.Udot.wtDiv RankOne.root [(1, (), a)] = n + 2 * a := by
  simp [QuantumGroup.Udot.wtDiv, RankOne.root, mul_comm]

/-- For `sl₂`, `a` letters `F` lead from the weight `n` to the weight `n - 2 a`. -/
theorem sl2_add_wtDiv_F (n : ℤ) (a : ℕ) :
    n + QuantumGroup.Udot.wtDiv RankOne.root [(-1, (), a)] = n - 2 * a := by
  simp [QuantumGroup.Udot.wtDiv, RankOne.root, mul_comm, sub_eq_add_neg]

namespace U

open Bicategory

variable (k : Type w) [CommRing k] (c : ℤ → Unit → kˣ)
  [Fact (IsBubbleCompatible RankOne.root RankOne.coroot (fun _ _ => 0) c)]

/-- The categorified divided powers `E^(a) 1_n` and `F^(a) 1_n` of the 2-category `U` of Lauda
for quantum `sl₂`, for an integer `n` and a natural number `a`: a pair of objects of the
categories of 1-morphisms of `U`, from `n` to `n + 2 a` and from `n` to `n - 2 a`, completed by
grading shifts, formal finite direct sums and images of idempotents. The first is the `a`-th
power `E^a 1_n` with the grading shift `a (1 - a) / 2` and with the idempotent `e_{w₀}` by which
the element `x₁^{a-1} x₂^{a-2} ⋯ x_{a-1} ∂_{w₀}` of the nil Hecke ring of `a` strands acts on
it. The second is the `a`-th power `F^a 1_n` with the same grading shift and with the
idempotent `e'_{w₀}` by which the same element acts on `F^a 1_n`.

See more: lauda-categorification-quantum-sl2 p.74
See more: lauda-categorification-quantum-sl2 p.75
See more: lauda-categorification-quantum-sl2 p.74
See more: lauda-categorification-quantum-sl2 p.75
Convention: `U` is `KacMoody.U` for `sl₂` (weights `ℤ`, simple root `2`, `Q = 0`), any compatible bubble parameters `c`. On `F^a 1_n` a dot generator acts by a dot and a divided difference by minus a crossing (Khovanov-Lauda III p.40), so that `F^a 1_n` is `[a]!` shifted copies of `F^(a) 1_n`. -/
noncomputable def sl2DividedPowers (n : ℤ) (a : ℕ) :
    letI := grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    Idempotents.Karoubi (Mat_
        ((Shifted.mk (obj k RankOne.root RankOne.coroot (fun _ _ => 0) c n) :
            Shifted (U k RankOne.root RankOne.coroot (fun _ _ => 0) c)) ⟶
          Shifted.mk (obj k RankOne.root RankOne.coroot (fun _ _ => 0) c (n + 2 * a)))) ×
      Idempotents.Karoubi (Mat_
        ((Shifted.mk (obj k RankOne.root RankOne.coroot (fun _ _ => 0) c n) :
            Shifted (U k RankOne.root RankOne.coroot (fun _ _ => 0) c)) ⟶
          Shifted.mk (obj k RankOne.root RankOne.coroot (fun _ _ => 0) c (n - 2 * a)))) :=
  letI := grading k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
    (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  (karOfIdem (Shifted.Hom.mk (word k RankOne.root RankOne.coroot (fun _ _ => 0) c [(1, (), a)]
        n (n + 2 * a) (sl2_add_wtDiv_E n a)) (sl2DivShift a) :
        Shifted.Hom (Shifted.mk (obj k RankOne.root RankOne.coroot (fun _ _ => 0) c n))
          (Shifted.mk (obj k RankOne.root RankOne.coroot (fun _ _ => 0) c (n + 2 * a))))
      ⟨divIdem k RankOne.root RankOne.coroot (fun _ _ => 0) c [(1, (), a)] n (n + 2 * a)
          (sl2_add_wtDiv_E n a),
        Grading.mem_of_eq (sub_self _).symm
          (divIdem_mem_deg k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
            (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
            [(1, (), a)] n (n + 2 * a) (sl2_add_wtDiv_E n a))⟩
      (Subtype.ext (divIdem_comp_self k RankOne.root RankOne.coroot (fun _ _ => 0) c
        (fun _ => rfl) [(1, (), a)] n (n + 2 * a) (sl2_add_wtDiv_E n a))),
    karOfIdem (Shifted.Hom.mk (word k RankOne.root RankOne.coroot (fun _ _ => 0) c [(-1, (), a)]
        n (n - 2 * a) (sl2_add_wtDiv_F n a)) (sl2DivShift a) :
        Shifted.Hom (Shifted.mk (obj k RankOne.root RankOne.coroot (fun _ _ => 0) c n))
          (Shifted.mk (obj k RankOne.root RankOne.coroot (fun _ _ => 0) c (n - 2 * a))))
      ⟨divIdem k RankOne.root RankOne.coroot (fun _ _ => 0) c [(-1, (), a)] n (n - 2 * a)
          (sl2_add_wtDiv_F n a),
        Grading.mem_of_eq (sub_self _).symm
          (divIdem_mem_deg k RankOne.root RankOne.coroot (fun _ _ => 0) c sl2CartanDatum
            (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
            [(-1, (), a)] n (n - 2 * a) (sl2_add_wtDiv_F n a))⟩
      (Subtype.ext (divIdem_comp_self k RankOne.root RankOne.coroot (fun _ _ => 0) c
        (fun _ => rfl) [(-1, (), a)] n (n - 2 * a) (sl2_add_wtDiv_F n a))))

end U

end KacMoody
