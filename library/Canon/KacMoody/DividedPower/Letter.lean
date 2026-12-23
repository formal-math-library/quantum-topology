/-
The idempotent of a divided power of a generating 1-morphism of the 2-category of Khovanov and
Lauda, and the divided powers as objects of the completed categories of 1-morphisms.
-/
import Canon.KacMoody.DividedPower

/-!
# The idempotents `e_{±i, m}` and the divided powers `E_{±i}^(m) 1_λ`

Khovanov and Lauda let the nil Hecke ring of `m` strands act on the `m`-th power of a generating
1-morphism `E_{±i} 1_λ` of their 2-category: a dot generator acts by a dot on a strand, a divided
difference by the crossing of two neighbouring strands, with the opposite sign on downward
strands. The idempotent `x₁^{m-1} x₂^{m-2} ⋯ x_{m-1} ∂_{w₀}` of the nil Hecke ring then acts by an
idempotent 2-morphism `e_{±i, m}`, and the divided power `E_{±i}^(m) 1_λ` is its image with a
grading shift, an object of the 2-category in which the categories of 1-morphisms are completed
by shifts, finite direct sums and images of idempotents.

* `KacMoody.U.letterIdem`: the 2-morphism `e_{±i, m}` of `E_{±i}^m 1_λ`.
* `KacMoody.U.dividedPower`: the divided power `E_s 1_λ` of a divided power sequence `s`; for a
  sequence with the single letter `(±, i, m)` it is `E_{±i}^(m) 1_λ`.

The diagram of `e_{±i, m}` is written out here once more for a single letter, in any 2-category
presented with the generators of Khovanov and Lauda (`KacMoody.letterIdem`); in `U` it is the
idempotent `KacMoody.U.divIdem` of the sequence with that single letter, which is proved with
the other tests in `Canon/KacMoody/DividedPower/Letter/Sanity.lean`.
-/

universe u v w w'

open PresentedBicategory CategoryTheory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Presented

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The 2-endomorphism `e_{ε i, m}` of the `m`-th power of the generating 1-morphism of sign `ε`
and colour `i` at the weight `lam`, in any 2-category presented with the generators
`KacMoody.Gen`: the class of the diagram with the crossing of all the `m` strands, in which every
two strands cross once, followed by the staircase of dots with `m - 1`, `m - 2`, …, `0` dots on
the strands from left to right, times the sign `(-1) ^ (m (m - 1) / 2)` on downward strands. -/
def letterIdem (ε : ℤˣ) (i : I) (m : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, m)] = mu) :
    (divHom [(ε, i, m)] lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶
      divHom [(ε, i, m)] lam mu hw :=
  cell _ _ ((if ε = 1 then (1 : k) else (-1) ^ (m * (m - 1) / 2)) •
      (longCross k α lam ε i m [] [] * stairDots k α lam ε i m [] []))
    (id (Submodule.smul_mem _ _ (mul_mem_cells (longCross_mem_cells lam ε i m [] [])
      (stairDots_mem_cells lam ε i m [] []))))

end Presented

namespace U

open Bicategory

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]

/-- The idempotent `e_{±i, m}` of Khovanov and Lauda: the 2-endomorphism of the `m`-th power
`E_{ε i}^m 1_λ` of the generating 1-morphism of sign `ε` and colour `i` of `U`, from the weight
`lam` to `mu = lam + m ε α_i`, by which the idempotent `x₁^{m-1} x₂^{m-2} ⋯ x_{m-1} ∂_{w₀}` of
the nil Hecke ring of `m` strands acts. A dot generator `x_r` acts by a dot on the strand number
`r` and a divided difference `∂_r` by the crossing of the strands number `r` and `r + 1`, on
downward strands by the opposite of that crossing. So `e_{+i, m}` is the crossing of all the `m`
upward strands, in which every two strands cross once, followed by the staircase of dots with
`m - 1`, `m - 2`, …, `0` dots on the strands from left to right, and `e_{-i, m}` is the same
diagram in the dots and crossings of downward strands, times the sign `(-1) ^ (m (m - 1) / 2)`.

See more: khovanov-lauda-iii p.40
See more: khovanov-lauda-iii p.40
Convention: for `m = 0`, outside the source's `m ≥ 1`, the value is the identity of `1_λ`; `U` is `KacMoody.U`, whose 2-morphisms have all degrees (the source's `U*`), with any compatible bubble parameters; dots and crossings of downward strands are those of upward strands turned around by units and counits. -/
def letterIdem (ε : ℤˣ) (i : I) (m : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, m)] = mu) :
    word k α h Q c [(ε, i, m)] lam mu hw ⟶ word k α h Q c [(ε, i, m)] lam mu hw :=
  KacMoody.letterIdem ε i m lam mu hw

/-- The divided power `E_s 1_λ` of Khovanov and Lauda attached to a divided power sequence
`s = [(ε₁, i₁, a₁), …, (εₙ, iₙ, aₙ)]` and a weight `lam`, as an object of the category of
1-morphisms of `U` from `lam` to `mu = lam + ∑ εᵣ aᵣ α_{iᵣ}` completed by grading shifts,
formal finite direct sums and images of idempotents: the pair of the 1-morphism of the plain
sequence, in which each letter `(ε, i)` is repeated `a` times, with the grading shift
`∑ d_i a (1 - a) / 2`, where `d_i = (i · i) / 2`, and of the idempotent `e_s`, the horizontal
product of the idempotents `e_{ε i, a}` of the letters. For the sequence with the single letter
`(ε, i, m)` it is the divided power `E_{ε i}^(m) 1_λ`, the pair of `E_{ε i}^m 1_λ` shifted by
`m (1 - m) / 2 * (i · i) / 2` and of the idempotent `e_{ε i, m}`.

See more: khovanov-lauda-iii p.40
See more: khovanov-lauda-iii p.41
See more: khovanov-lauda-iii p.40
See more: khovanov-lauda-iii p.41
Convention: `U` is `KacMoody.U` over any commutative ring, with any parameters for which `e_s` is an idempotent of degree zero (`hα`, `hQ0`, `hQ`); shifts and direct sums of 1-morphisms are formal; the composite `E_s 1_λ` is the pair of the composite 1-morphism and the product of the idempotents. -/
noncomputable def dividedPower (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (s : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α s = mu) :
    letI := grading k α h Q c C hα hQ0 hQ
    Idempotents.Karoubi (Mat_ ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (obj k α h Q c mu))) :=
  letI := grading k α h Q c C hα hQ0 hQ
  karOfIdem (Shifted.Hom.mk (word k α h Q c s lam mu hw)
      ((s.map fun t => (C.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum) :
      Shifted.Hom (Shifted.mk (obj k α h Q c lam)) (Shifted.mk (obj k α h Q c mu)))
    ⟨divIdem k α h Q c s lam mu hw, Grading.mem_of_eq (sub_self _).symm
      (divIdem_mem_deg k α h Q c C hα hQ0 hQ s lam mu hw)⟩
    (Subtype.ext (divIdem_comp_self k α h Q c hQ0 s lam mu hw))

end U

end KacMoody
