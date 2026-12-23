import Canon.BMW.MinusTrace
import Canon.KazhdanWenzl.BoxRule
import Mathlib.Data.Complex.Basic

/-!
# The Birman–Wenzl–Murakami tower at roots of unity of types B, C and D

Wenzl's subfactors come from the algebras `C_n(r, q)` at a root of unity `q = exp (π i / ℓ)`
with `r = q ^ (m - 1)`, for the orthogonal group `O(m)`, or `r = -q ^ (m + 1)`, for the symplectic
group `Sp(m)`.  This file has the involution of these algebras and the graph of the tensor
products with the vector representation in the fusion category of the group at `q`.

## Main definitions

* `BWMAlgebra.IsUnitaryAdjoint r q n st`: `st` is the conjugate-linear anti-involution with
  `g i ↦ (g i)⁻¹` and `e i ↦ e i`.
* `BWMAlgebra.ClassicalGroup`, `BWMAlgebra.ClassicalGroup.parameter`: the groups and their `r`.
* `BWMAlgebra.IsAlcoveDiagram t ℓ`: the diagrams with weights in the alcove of the root of unity.
* `Supplements.IsDetProduct m`: the diagrams of two representations of `O(m)` that are products of
  each other with the determinant.
* `BWMAlgebra.FusionAdj t ℓ`, `BWMAlgebra.fusionLevel t ℓ`: the edges of this graph, and the
  diagrams at each level.
-/

namespace BWMAlgebra

/-- The label of one of the groups of types B, C and D: the orthogonal group `O(m)` or the
symplectic group `Sp(m)`, given by its series and by the dimension `m` of the vector
representation.  That dimension is even for a symplectic group, as a nondegenerate alternating
form needs.  The labels are `ClassicalGroup.orthogonal m` and, for even `m`,
`ClassicalGroup.symplectic m`.  A series and a dimension `m` have exactly one label if the group
exists, that is, if `ℂ ^ m` has a nondegenerate form of this symmetry, and otherwise none:
`BWMAlgebra.ClassicalGroup.existsUnique_iff_exists_form`.

See more: tuba-wenzl-braided p.14 ; Wenzl, Quantum groups and subfactors of type B, C, and D (1990), main theorem
Convention: a label is the pair of the series, `isSymplectic` for `Sp(m)`, and the dimension `m` of the vector representation, and not the group as a set of matrices; so `Sp(2 k)` is the `Sp(k)` of Tuba and Wenzl, who count the rank; `m` is any natural number, even for `Sp(m)`, and the theorem takes `m ≥ 3`. -/
structure ClassicalGroup : Type where
  /-- Whether the group is of the symplectic series; otherwise it is of the orthogonal one. -/
  isSymplectic : Bool
  /-- The dimension `m` of the vector representation. -/
  dim : ℕ
  /-- A symplectic group has a vector representation of even dimension. -/
  even_dim : isSymplectic = true → Even dim
deriving DecidableEq

/-- Twice a number is even, as `ClassicalGroup.symplectic` asks of a dimension. -/
instance ClassicalGroup.fact_even_two_mul (k : ℕ) : Fact (Even (2 * k)) :=
  ⟨even_two_mul k⟩

/-- The orthogonal group `O(m)`. -/
@[match_pattern] def ClassicalGroup.orthogonal (m : ℕ) : ClassicalGroup :=
  ⟨false, m, Bool.noConfusion⟩

/-- The symplectic group `Sp(m)`, for even `m`. -/
@[match_pattern] def ClassicalGroup.symplectic (m : ℕ) [h : Fact (Even m)] : ClassicalGroup :=
  ⟨true, m, fun _ => by simp [h.out]⟩

/-- Orthogonal groups are equal when their dimensions are. -/
@[simp] theorem ClassicalGroup.orthogonal_inj {a b : ℕ} :
    ClassicalGroup.orthogonal a = .orthogonal b ↔ a = b := by
  simp [ClassicalGroup.orthogonal]

/-- A symplectic group is not an orthogonal one. -/
@[simp] theorem ClassicalGroup.symplectic_ne_orthogonal {a b : ℕ} [Fact (Even a)] :
    ClassicalGroup.symplectic a ≠ .orthogonal b := by
  simp [ClassicalGroup.orthogonal, ClassicalGroup.symplectic]

/-- The parameter `r` of a classical group at `q`: `q ^ (m - 1)` for `O(m)` and `-q ^ (m + 1)` for
`Sp(m)`. For `m ≥ 1` and `q² ≠ 1` it is the only `r` with which the braiding of the vector
representation of the quantum group satisfies the Kauffman relations
(`BWMAlgebra.ClassicalGroup.eq_parameter_iff`). At this `r` the semisimple quotient of the tangle
category by the Kauffman relations has the fusion graph of the group, whose edges are the tensor
products with the generating object: `BWMAlgebra.fusionAdj_iff_exists_hom`.

See more: Wenzl, Quantum groups and subfactors of type B, C, and D (1990), main theorem
Convention: `O(m)` has `r = q ^ (m - 1)` and `Sp(m)` has `r = -q ^ (m + 1)`; `m = 0`, outside the source, gives `r = 1` for `O(0)`. -/
def ClassicalGroup.parameter : ClassicalGroup → ℂˣ → ℂˣ
  | .orthogonal m, q => q ^ (m - 1)
  | ⟨true, m, _⟩, q => -q ^ (m + 1)

/-- The map `st` is the conjugate-linear anti-involution of the algebra `C_n(r, q)`, with
`g i ↦ (g i)⁻¹` and `e i ↦ e i`, for which the crossings are unitary. When `r` and `q` have absolute
value `1` and `q ^ 2 ≠ 1`, there is exactly one such map
(`Published2.Links.BMW.isUnitaryAdjoint_iff`).

See more: Wenzl, Quantum groups and subfactors of type B, C, and D (1990), main theorem
Convention: `C_n(r, q)` is `BWMAlgebra ℂ r d (q⁻¹ - q) n`, with `d = loopValue r q`, as in `IsMarkovTrace`. -/
structure IsUnitaryAdjoint (r q : ℂˣ) (n : ℕ)
    (st : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →
      BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) : Prop where
  map_add_smul : ∀ (c : ℂ) a b, st (a + c • b) = st a + (starRingEnd ℂ) c • st b
  map_mul : ∀ a b, st (a * b) = st b * st a
  involutive : ∀ a, st (st a) = a
  map_g : ∀ i : Fin (n - 1),
    st (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) =
      ((g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i)⁻¹ :
        (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)ˣ)
  map_e : ∀ i : Fin (n - 1),
    st (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) =
      e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i

/-- The row lengths of the highest weight of the restriction to `SO(m)` of the irreducible
representation of `O(m)` with diagram `lam`: when the first column has `c` boxes, the diagram is
kept down to the row `min c (m - c)` and the rows below are dropped. -/
def restrictedRow (m : ℕ) (lam : YoungDiagram) (i : ℕ) : ℕ :=
  if i < min (lam.colLen 0) (m - lam.colLen 0) then lam.rowLen i else 0

/-- The diagrams of the irreducible representations of the group `t` whose weights `μ` lie in the
open alcove of the root of unity `q = exp (π i / ℓ)`, which in rank at least two, and at least three
for `O(2 n)`, is the Weyl alcove of its Lie algebra: `BWMAlgebra.isAlcoveDiagram_iff_typeB`,
`BWMAlgebra.isAlcoveDiagram_iff_typeC` and `BWMAlgebra.isAlcoveDiagram_iff_typeD`.

* For `O(m)` the diagrams are those with at most `m` boxes in the first two columns, `μ` is the
  highest weight of the restriction to `SO(m)`, and the alcove is `μ₁ + μ₂ + m - 3 < ℓ`.
* For `Sp(m)` the diagrams are those with at most `m / 2` rows, and the alcove is `2 μ₁ + m < ℓ`
  for even `ℓ` and `μ₁ + μ₂ + m - 1 < ℓ` for odd `ℓ`.

See more: rowell-quantum-groups-unitary p.6 ; tuba-wenzl-braided p.14 ; Wenzl, Quantum groups and subfactors of type B, C, and D (1990), main theorem
Convention: `q = exp (π i / ℓ)` is the `q` of the algebras `C_n(r, q)`; for `O(m)` with odd `m` the quantum group of `so(m)` has a square root of it as parameter, so that the ℓ of its alcove is `2 ℓ`, always even; a representation of `O(m)` and its product with the determinant have the same weight. -/
def IsAlcoveDiagram : ClassicalGroup → ℕ → YoungDiagram → Prop
  | .orthogonal m, ℓ, lam => lam.colLen 0 + lam.colLen 1 ≤ m ∧
      restrictedRow m lam 0 + restrictedRow m lam 1 + m < ℓ + 3
  | ⟨true, m, _⟩, ℓ, lam => 2 * lam.colLen 0 ≤ m ∧
      if Even ℓ then 2 * lam.rowLen 0 + m < ℓ else lam.rowLen 0 + lam.rowLen 1 + m ≤ ℓ

end BWMAlgebra

namespace Supplements

/-- Both diagrams belong to the set `S` and one of them arises from the other by adding a box. -/
def IsOneBoxStep (S : Set YoungDiagram) (lam mu : YoungDiagram) : Prop :=
  lam ∈ S ∧ mu ∈ S ∧ TubaWenzl.Adjacent lam mu

/-- The irreducible representations of `O(m)` with the diagrams `lam` and `mu` are products of each
other with the determinant: the first columns have `m` boxes together and the other columns have
the same lengths. -/
def IsDetProduct (m : ℕ) (lam mu : YoungDiagram) : Prop :=
  lam.colLen 0 + mu.colLen 0 = m ∧ ∀ j, lam.colLen (j + 1) = mu.colLen (j + 1)

end Supplements

namespace BWMAlgebra

open Supplements

/-- The edges of the tensor product with the vector representation `X` in the fusion category of
the group `t` at `q = exp (π i / ℓ)`: the diagrams `lam` and `mu` are joined when the simple object
of `mu` is a summand of the product of `X` with the simple object of `lam`.  The theorem
`BWMAlgebra.fusionAdj_iff_exists_hom` proves this in that category.

* For `O(m)` the labels of the orthogonal fusion category with the bounds `m` and `ℓ + 2 - m` are
  joined when one of them arises from the other by adding a box, and products with the determinant
  keep the edges.  For `O(3)` the two diagrams of the largest spin `ℓ - 1` are not joined.
* For `Sp(m)` and even `ℓ` the labels have at most `m / 2` rows and `(ℓ - m) / 2 - 1` columns.  For
  odd `ℓ` they have at most `m / 2` rows and `ℓ - m` boxes in the first two rows.

For a group of dimension at least three and large `ℓ` the diagrams with an edge are those of
`IsAlcoveDiagram`.

See more: tuba-wenzl-braided p.15 ; tuba-wenzl-braided p.21 ; Wenzl, Quantum groups and subfactors of type B, C, and D (1990), main theorem
See more: tuba-wenzl-braided p.14 ; rowell-quantum-groups-unitary p.6
Convention: `O(m)`, m ≤ ℓ: list (a) of 6.2 is not closed under products with the determinant; its closure is taken. This adds the hook (M, 1^(m-2)), M = ℓ + 2 - m (Wenzl 1990, 6.4 (a)), joined to (M-1, 1^(m-2)) alone. `Sp(m)`: (c), for odd ℓ (b) transposed, as in 7.7 (b). No fusion category: no edges. -/
def FusionAdj (t : ClassicalGroup) (ℓ : ℕ) (lam mu : YoungDiagram) : Prop :=
  match t with
  | .orthogonal m =>
    IsOneBoxStep (TubaWenzl.orthogonalLabels m (ℓ + 2 - m)) lam mu ∨
      ∃ lam' mu', IsDetProduct m lam lam' ∧ IsDetProduct m mu mu' ∧
        IsOneBoxStep (TubaWenzl.orthogonalLabels m (ℓ + 2 - m)) lam' mu'
  | ⟨true, m, _⟩ =>
    if Even ℓ then IsOneBoxStep (TubaWenzl.symplecticLabels (m / 2) ((ℓ - m) / 2 - 1)) lam mu
    else IsOneBoxStep (TubaWenzl.orthoSymplecticLabels (ℓ - m) (m / 2)) lam.transpose mu.transpose

/-- The diagrams that occur in the `n`-th tensor power of the vector representation in this fusion
category: the ends of the walks of `n` steps that start at the empty diagram. So they label the
simple objects which occur in that power: `Supplements.FusionLabels.exists_fusionCategory`. They
have `n`, `n - 2`, `n - 4`, … boxes. For `O(m)` with `3 ≤ m < ℓ` they are those of these sizes with
at most `m` boxes in the first two columns and at most `ℓ + 2 - m` in the first two rows, and the
label of the product of the row of `ℓ + 2 - m` boxes with the determinant; for `Sp(2 k)` with
`2 k + 2 < ℓ` those with at most `k` rows and, for even `ℓ`, at most `ℓ / 2 - k - 1` columns, for
odd `ℓ`, at most `ℓ - 2 k` boxes in the first two rows.

See more: Wenzl, Quantum groups and subfactors of type B, C, and D (1990), main theorem
See more: tuba-wenzl-braided p.15 ; tuba-wenzl-braided p.21
Convention: level `0` is the empty diagram, for the algebra `C_0 = ℂ`; the edges are those of `FusionAdj`, so that for parameters of no fusion category the levels above `0` are empty. -/
def fusionLevel (t : ClassicalGroup) (ℓ : ℕ) : ℕ → Set YoungDiagram
  | 0 => {⊥}
  | n + 1 => {mu | ∃ lam ∈ fusionLevel t ℓ n, FusionAdj t ℓ lam mu}

end BWMAlgebra
