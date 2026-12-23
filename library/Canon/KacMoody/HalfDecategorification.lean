/-
The grading of Rouquier's monoidal category of quiver Hecke algebras, its split Grothendieck
rings and the classes of the divided powers.
-/
import Canon.KacMoody.Half
import Canon.KacMoody.HalfDividedPower
import Canon.Lemmas.KacMoody.Half
import Canon.Lemmas.KacMoody.HalfHomogeneous
import Canon.Bicategory.GradedDecategorification
import Canon.QuantumGroup.CartanDatum
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# Decategorification of the category `B`

Rouquier's category `B` of quiver Hecke algebras is the one-object 2-category `KacMoody.B k Q`.

* `KacMoody.B.K0 k Q`: the ring `B_i^{≤1}`, the split Grothendieck group of the completion of
  `B` under finite direct sums and images of idempotents, with the product induced by the
  tensor product, as a bundled ring.
* `KacMoody.B.divClass k Q s n`: the class `[E_s^{(n)}]` of the divided power
  `KacMoody.B.dividedPowerE`, the image of the idempotent `b_n` on `E_s^n`.
* `KacMoody.B.grading k Q C hQ`: for a symmetrizable Cartan matrix, the grading of `B` with
  `deg x_s = 2 d_s` and `deg τ_st = -d_s a_st`.
* `KacMoody.B.gradedK0 k Q C hQ`: the ring `B_{•i}^{≤1}` of the graded category, a bundled
  algebra over the Laurent polynomials in which the variable acts by the grading shift.
* `KacMoody.B.gradedDivClass k Q C hQ s n`: the class `[E_s^{(n)}]` of the graded divided
  power `b_n E_s^n (n (n - 1) / 2 · d_s)`.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody.B

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

instance locallyPreadditive : LocallyPreadditive (B k Q) :=
  PresentedBicategory.locallyPreadditive

/-- The ring `B_i^{≤1}` of Rouquier's category `B`: the split Grothendieck group of the
category obtained from `B` by adjoining formal finite direct sums and then images of
idempotents, with the product induced by the tensor product of `B`. Its elements are the
endomorphisms of the object of the one-object 2-category `B k Q` in its split Grothendieck
category, with their addition; the product of `x` and `y` is the composite `y ≫ x`, so that the
product of the classes of two objects `M` and `N` of `B` is the class of `M N`, and the unit is
the class of the unit object.

See more: rouquier-2-kac-moody p.46 -/
noncomputable def K0 : RingCat.{max 1 u w} :=
  @RingCat.of (End (SplitGrothendieck.mk (obj k Q)))
    { (Preadditive.homGroup _ _ : AddCommGroup (End (SplitGrothendieck.mk (obj k Q)))) with
      mul := fun x y => y ≫ x
      one := 𝟙 _
      mul_assoc := fun x y z => (Category.assoc z y x).symm
      one_mul := fun x => Category.comp_id x
      mul_one := fun x => Category.id_comp x
      left_distrib := fun x y z => Preadditive.add_comp _ _ _ y z x
      right_distrib := fun x y z => Preadditive.comp_add _ _ _ z x y
      zero_mul := fun _ => CategoryTheory.Limits.comp_zero
      mul_zero := fun _ => CategoryTheory.Limits.zero_comp }

/-- The class `[M]` in `B_i^{≤1}` of an object `M` of `B`. -/
noncomputable def K0.of (M : obj k Q ⟶ obj k Q) : K0 k Q :=
  SplitGrothendieck.classOf M

/-- The class `[E_s^{(n)}]` in the ring `B_i^{≤1}` of Rouquier's divided power `E_s^{(n)}`, the
object `KacMoody.B.dividedPowerE` of the idempotent completion of the category `B`: the class
of the direct summand of its underlying object of `B` that its idempotent cuts out. It is the
element that the source assigns to the generator `e_s^{(n)}` of the positive part of the
enveloping algebra.

See more: rouquier-2-kac-moody p.46 -/
noncomputable def divClass (s : I) (n : ℕ) : K0 k Q :=
  SplitGrothendieck.classOfIdem (dividedPowerE k Q s n).X (dividedPowerE k Q s n).p
    (dividedPowerE k Q s n).idem

/-- The grading of Rouquier's category `B` for a symmetrizable Cartan matrix with symmetrizers
`d_s`, given by the Cartan datum `C` with `s · s = 2 d_s` and `s · t = d_s a_st = b_st`: a dot
`x_s` has degree `2 d_s` and a crossing `τ_st` has degree `-b_st`. A 2-morphism has degree `n`
when it is the class of a combination of diagrams whose generators have degrees adding up to
`n`. The hypothesis says that each `Q i j` with `i ≠ j` is a combination of the monomials
`u^r v^p` with `d_i r + d_j p = -b_ij`, the scalars having degree zero, which makes the
relations homogeneous. The source obtains this by passing to `k•`, which §3.2.3 makes from its
ring `k = ℤ[t_ijrs, t_ij^{±1}]` by setting to zero every `t_ijrs` with
`d_i r + d_j s ≠ -b_ij`. So over `k•` each remaining indeterminate multiplies in `Q_ij` a
monomial that already has the degree `-2 b_ij` of `τ_ij τ_ji`, and is itself of degree zero:
`k•` carries no grading, and its `Q` satisfies the hypothesis.

See more: rouquier-2-kac-moody p.33
See more: rouquier-2-kac-moody p.28
Convention: k is any commutative ring and sits in degree zero, Q any family with each Q i j weighted homogeneous of degree -2 b_ij, u and v having degrees 2 d_i and 2 d_j; this holds over the source's k•, where only the t_ijrs with d_i r + d_j s = -b_ij are left, each the coefficient of a monomial of that degree, and its other conditions on Q are not needed for the grading. -/
@[instance_reducible]
def grading (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    Grading (B k Q) :=
  PresentedBicategory.grading (halfDeg C.pairing) fun _ x y _ hρ _ =>
    halfRel_homogeneous C.pairing C.symm (isHomogeneous_of_isWeightedHomogeneous C hQ) x y hρ

/-- The endomorphism `b_n` of `E_s^n` has degree zero in the grading of `B`. -/
theorem divIdem_mem_grading (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (n : ℕ) :
    divIdem k Q s n ∈ (grading k Q C hQ).deg (power k Q s n) (power k Q s n) 0 :=
  PresentedBicategory.mk_mem_grading_deg _ _ _ (halfStair_mul_halfLong_mem_homogeneousPart _ s n)

/-- The ring `B_{•i}^{≤1}` of Rouquier's graded category `B_•` for a symmetrizable Cartan
matrix: the split Grothendieck group of the category obtained from the graded category `B`
by adjoining grading shifts, formal finite direct sums and images of idempotents of degree
zero, with the product induced by the tensor product. It is the ring of endomorphisms of the
object of `B k Q` in the split Grothendieck category of its shifted 1-morphisms, as an
algebra over the Laurent polynomials with integer coefficients, whose variable acts by the
grading shift by one.

See more: rouquier-2-kac-moody p.46
Convention: the variable sends the class of `M(t)` to the class of `M(t + 1)`, a morphism from `M(t)` to `N(t')` being a morphism from `M` to `N` of degree `t - t'`; the opposite sign of the degree replaces the variable by its inverse, which twists the algebra by `v ↦ v⁻¹`. -/
noncomputable def gradedK0 (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) : AlgCat.{max 1 u w} (LaurentPolynomial ℤ) :=
  letI := grading k Q C hQ
  AlgCat.of (LaurentPolynomial ℤ) (End (SplitGrothendieck.mk (Shifted.mk (obj k Q))))

/-- The class `[M(t)]` in `B_{•i}^{≤1}` of an object `M` of `B` with the grading shift `t`. -/
noncomputable def gradedK0.of (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (M : obj k Q ⟶ obj k Q) (t : ℤ) : gradedK0 k Q C hQ :=
  letI := grading k Q C hQ
  SplitGrothendieck.classOfShiftedIdem M t (𝟙 M) (Category.id_comp _) (Grading.id_mem _)

/-- The grading shift `n (n - 1) / 2 · d_s` of the graded divided power `E_s^{(n)}`. -/
def divShift (C : QuantumGroup.CartanDatum I) (s : I) (n : ℕ) : ℤ :=
  (C.d s : ℤ) * (n.choose 2 : ℤ)

/-- The class `[E_s^{(n)}]` in `B_{•i}^{≤1}` of the graded divided power
`E_s^{(n)} = b_n E_s^n (n (n - 1) / 2 · d_s)` of Rouquier's graded category `B_•`: the class
of the product `E_s^n` of `n` copies of `E_s` with the grading shift `n (n - 1) / 2 · d_s`
(`KacMoody.B.divShift`) and the idempotent `b_n` (`KacMoody.B.divIdem`), which has degree zero.
With this shift the graded divided power is self-dual: its class is also the class of the image
of `b_n` turned upside down with the opposite shift. For every `n` the power `[E_s]^n` is
`[n]_s!` times `[E_s^{(n)}]`, with the quantum factorial in `v^{d_s}` that is invariant under
`v ↦ v⁻¹`, so that the relations `θ_s^n = [n]_s! θ_s^{(n)}` of the quantum divided powers hold
among these classes, as the morphism of p.46 requires. The factor `v^{n (n - 1) d_s}` that
p.33 prints in this relation is incompatible with that morphism: for one colour over `ℚ` no
other grading shift of the image of `b_2` satisfies `[E_s]^2 = [2]_s! [E_s^{(2)}]`.

See more: rouquier-2-kac-moody p.33
See more: rouquier-2-kac-moody p.46
Convention: a 2-morphism from `f{t}` to `g{t'}` has degree `t - t'`; the image of `b_n` on `E_s^n` is shifted by `d_s n (n - 1) / 2`, the sign for which `E_s^(n)` is self-dual, as p.33 notes, and `E_s E_s` is the sum of the shifts of `E_s^(2)` by `d_s` and `-d_s`, the exponents of the balanced `[2]_s`. -/
noncomputable def gradedDivClass (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (n : ℕ) : gradedK0 k Q C hQ :=
  letI := grading k Q C hQ
  SplitGrothendieck.classOfShiftedIdem (power k Q s n) (divShift C s n) (divIdem k Q s n)
    (divIdem_comp_divIdem k Q s n) (divIdem_mem_grading k Q C hQ s n)

end KacMoody.B
