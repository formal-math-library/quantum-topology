import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Steenrod's cup-`i` products of cochains

For a simplicial set `S`, a commutative ring `R`, a `p`-cochain `u` and a `q`-cochain `v` with
values in `R`, and `i ≥ 0`, the cup-`i` product `u ⌣ᵢ v` is a cochain of degree `p + q - i`.  Its
value on a simplex with vertices `0 < 1 < ⋯ < n` is a signed sum over the sets
`J = {j₀ < j₁ < ⋯ < jᵢ}` of `i + 1` vertices.  The vertices of `J` cut `0, …, n` into the `i + 2`
intervals `[0, j₀], [j₀, j₁], …, [jᵢ, n]`, consecutive ones sharing a vertex of `J`; `u` is
evaluated on the face spanned by the intervals in even position (the first, the third, …) and `v`
on the face spanned by the intervals in odd position.  For `i = 0` this is the front face and
back face formula of the cup product.

The signs are the ones for which, `d` being the alternating sum over the faces,
`d (u ⌣ᵢ v) = d u ⌣ᵢ v + (-1)ᵖ u ⌣ᵢ d v + (-1)^(p+q-i) u ⌣ᵢ₋₁ v + (-1)^(pq+p+q) v ⌣ᵢ₋₁ u`;
over `ℤ/2` they are all `1`.

## Main definitions

* `AlgebraicTopology.cupIFront s J`, `AlgebraicTopology.cupIBack s J`: the two sets of vertices
  determined by a set `J` of cut vertices of a finite linearly ordered set `s`.
* `AlgebraicTopology.cupISignExponent s J`: the exponent of `-1` in the summand of `J`.
* `AlgebraicTopology.simplexFaceOn S s h`: the face of a simplex of `S` spanned by a set `s` of
  its vertices.
* `AlgebraicTopology.cochainCupI i p q n`: the cup-`i` product, as a bilinear map from
  `p`-cochains and `q`-cochains to `n`-cochains; it vanishes unless `n + i = p + q`.
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

section Vertices

variable {α : Type*} [LinearOrder α]

/-- The first of the two overlapping sets of vertices cut out of a finite linearly ordered set
`s` by a set `J` of cut vertices: the elements of `J` in `s`, and the elements of `s` that have
an even number of elements of `J` strictly before them.  For `J = {j₀ < ⋯ < jᵢ}` this is the part
of `s` in `(-∞, j₀] ∪ [j₁, j₂] ∪ [j₃, j₄] ∪ ⋯`. -/
def cupIFront (s J : Finset α) : Finset α :=
  s.filter fun x => x ∈ J ∨ Even (J.filter (· < x)).card

/-- The second of the two overlapping sets of vertices cut out of a finite linearly ordered set
`s` by a set `J` of cut vertices: the elements of `J` in `s`, and the elements of `s` that have
an odd number of elements of `J` strictly before them.  For `J = {j₀ < ⋯ < jᵢ}` this is the part
of `s` in `[j₀, j₁] ∪ [j₂, j₃] ∪ ⋯`. -/
def cupIBack (s J : Finset α) : Finset α :=
  s.filter fun x => x ∈ J ∨ Odd (J.filter (· < x)).card

/-- The exponent of `-1` that goes with the set `J` of cut vertices of `s` in Steenrod's cup-`i`
product: the sum, over the cut vertices `j`, of `r (l + 1)`, where `l` and `r` are the numbers of
elements of the first and of the second set that the cut vertices after `j` cut out of the
vertices after `j`. -/
def cupISignExponent (s J : Finset α) : ℕ :=
  ∑ j ∈ J, (cupIBack (s.filter (j < ·)) (J.filter (j < ·))).card *
    ((cupIFront (s.filter (j < ·)) (J.filter (j < ·))).card + 1)

end Vertices

variable {S : SSet.{u}}

/-- The face of an `n`-simplex `σ` of a simplicial set spanned by a set `s` of `p + 1` of its
vertices `0, …, n`: the `p`-simplex obtained from `σ` along the increasing map `⦋p⦌ ⟶ ⦋n⦌` with
image `s`. -/
def simplexFaceOn (S : SSet.{u}) {n p : ℕ} (s : Finset (Fin (n + 1))) (h : s.card = p + 1)
    (σ : S _⦋n⦌) : S _⦋p⦌ :=
  S.map (SimplexCategory.mkHom (s.orderEmbOfFin h).toOrderHom).op σ

/-- The value of a `p`-cochain `u` on the face of the `n`-simplex `σ` spanned by the set `s` of
vertices; it is `0` when `s` does not have `p + 1` elements, so that it does not span a
`p`-simplex. -/
def cochainOnFace {R : Type v} [Zero R] {n p : ℕ} (u : S _⦋p⦌ → R) (s : Finset (Fin (n + 1)))
    (σ : S _⦋n⦌) : R :=
  if h : s.card = p + 1 then u (simplexFaceOn S s h σ) else 0

/-- **Steenrod's cup-`i` product** of cochains with values in a commutative ring `R` on a
simplicial set: for a `p`-cochain `u`, a `q`-cochain `v` and an `n`-simplex `σ`,
`(u ⌣ᵢ v)(σ) = ∑ ± u(σ restricted to cupIFront J) · v(σ restricted to cupIBack J)`,
the sum over the sets `J = {j₀ < ⋯ < jᵢ}` of `i + 1` vertices of `σ`, with the sign
`(-1) ^ cupISignExponent J`, where `cupIFront J` is the set of vertices in
`[0, j₀] ∪ [j₁, j₂] ∪ ⋯` and `cupIBack J` the set of vertices in `[j₀, j₁] ∪ [j₂, j₃] ∪ ⋯`; a
summand is `0` unless the first set has `p + 1` and the second `q + 1` elements.  As the two sets
together have `n + 1 + (i + 1)` elements, the product vanishes unless `n + i = p + q`: it is the
cochain `u ⌣ᵢ v` of degree `p + q - i`, and it is stated for every `n` so that identities between
cochains of one degree need no casts.  For `i = 0` all signs are `+1`, for `i = 1` the sign of
`J = {a, a + q}` is `(-1) ^ ((p - a) (q + 1))`, and over `ℤ/2` no signs occur.  The singular
cochains of a space `X` are the case `S = TopCat.toSSet.obj (TopCat.of X)`.

See more: schwede-symmetric-spectra p.339
See more: schwede-symmetric-spectra p.340
Convention: all `i ≥ 0`, any commutative ring (the exercise: `i = 1`); Steenrod's signs: d(u⌣ᵢv) = du⌣ᵢv + (-1)ᵖu⌣ᵢdv + (-1)^(p+q-i)u⌣ᵢ₋₁v + (-1)^(pq+p+q)v⌣ᵢ₋₁u; front vertices 0..j₀ to `u`, so ⌣₀ is `AlgebraicTopology.cochainCup`; degree `n` an argument, value 0 unless n+i = p+q. -/
def cochainCupI {R : Type v} [CommRing R] (i p q n : ℕ) :
    (S _⦋p⦌ → R) →ₗ[R] (S _⦋q⦌ → R) →ₗ[R] (S _⦋n⦌ → R) :=
  LinearMap.mk₂ R
    (fun u v σ => ∑ J ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (i + 1),
      (-1 : R) ^ cupISignExponent Finset.univ J *
        (cochainOnFace u (cupIFront Finset.univ J) σ * cochainOnFace v (cupIBack Finset.univ J) σ))
    (fun u u' v => by
      funext σ
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← mul_add, ← add_mul]
      congr 2
      unfold cochainOnFace
      split_ifs <;> simp)
    (fun c u v => by
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_left_comm c, ← mul_assoc c]
      congr 2
      unfold cochainOnFace
      split_ifs <;> simp)
    (fun u v v' => by
      funext σ
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← mul_add, ← mul_add]
      congr 2
      unfold cochainOnFace
      split_ifs <;> simp)
    (fun c u v => by
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_left_comm c, mul_left_comm c]
      congr 2
      unfold cochainOnFace
      split_ifs <;> simp)

end AlgebraicTopology
