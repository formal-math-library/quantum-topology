/-
Divided-power 1-morphisms in Kac–Moody 2-categories and their classes.
-/
import Canon.Bicategory.GradedDecategorification
import Canon.KacMoody.DividedPower.Idempotent
import Canon.KacMoody.Grading
import Canon.Lemmas.KacMoody.DivPowIdempotent

/-!
# Divided-power 1-morphisms and their classes

Let `w = [(ε₁, i₁, a₁), …, (εₘ, iₘ, aₘ)]` be a signed sequence with divided powers. Khovanov and
Lauda define the divided-power 1-morphism `E_w 1_λ` as the image of the idempotent `e_w`
(`KacMoody.divIdem`) on the 1-morphism `E_ŵ 1_λ` of the plain signed sequence `ŵ`
(`KacMoody.U.word`), with a grading shift. The 2-morphism `e_w` is an idempotent of degree zero
when the diagonal of the matrix `Q` is zero (`KacMoody.U.divIdem_comp_self`,
`KacMoody.U.divIdem_mem_deg`).

* `KacMoody.divShift`: the grading shift of `E_w 1_λ`.
* `KacMoody.A.divPowShift`: the grading shift of a product of Rouquier's graded divided
  powers, the image of his idempotents.
* `KacMoody.U.divClass`: the class `[E_w 1_λ]` in the split Grothendieck category of the
  shifted 1-morphisms of `U` with its grading.
* `KacMoody.A.divClass`, `KacMoody.A.gradedDivClass`: the classes of the products of divided
  powers in Rouquier's 2-category `A`, without and with the grading: the classes of the images
  of Rouquier's idempotents `KacMoody.A.divIdem`, which are idempotents of degree zero when the
  diagonal of `Q` is zero (`KacMoody.A.divIdem_comp_self`, `KacMoody.A.divIdem_mem_deg`).
-/

universe u v w w'

open PresentedBicategory CategoryTheory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The grading shift of the divided-power 1-morphism of a signed sequence with divided powers:
the letter `(ε, i, a)` contributes `d_i * a * (1 - a) / 2`. -/
def divShift (C : QuantumGroup.CartanDatum I) (w : List (ℤˣ × I × ℕ)) : ℤ :=
  (w.map fun s => -((C.d s.2.1 : ℤ) * (s.2.2.choose 2 : ℤ))).sum

namespace U

open Bicategory

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, the 2-endomorphism `e_w` of `E_ŵ 1_λ` is an idempotent when the diagonal of `Q` is
zero. -/
theorem divIdem_comp_self (hQ0 : ∀ i, Q i i = 0) (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    divIdem k α h Q c w lam mu hw ≫ divIdem k α h Q c w lam mu hw =
      divIdem k α h Q c w lam mu hw :=
  KacMoody.divIdem_comp_self Q (fun _ _ _ => Set.subset_union_left) hQ0 w lam mu hw

/-- In `U` with its grading, the 2-endomorphism `e_w` of `E_ŵ 1_λ` has degree zero. -/
theorem divIdem_mem_deg (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    divIdem k α h Q c w lam mu hw ∈
      (grading k α h Q c C hα hQ0 hQ).deg (word k α h Q c w lam mu hw)
        (word k α h Q c w lam mu hw) 0 :=
  divIdem_mem_grading_deg C (leftDeg C h) hα _ w lam mu hw

/-- The class `[E_w 1_λ]` of the divided-power 1-morphism of `U` attached to a signed sequence
with divided powers `w`, in the split Grothendieck category of the shifted 1-morphisms of `U`
with its grading `U.grading`: the class of the 1-morphism `E_ŵ 1_λ` with the grading shift
`divShift C w`, the sum of the `d_i a (1 - a) / 2` over the letters `(ε, i, a)` of `w`, and
with the idempotent `e_w`. It is a morphism from `lam` to `mu = lam + wtDiv α w`.

See more: khovanov-lauda-iii p.40
See more: khovanov-lauda-iii p.41
See more: khovanov-lauda-iii p.43
Convention: the shift of a sequence is the sum of the shifts (3.54), (3.55) of its letters, where the display of a general sequence prints none; a letter with exponent `0` contributes nothing. -/
noncomputable def divClass (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := grading k α h Q c C hα hQ0 hQ
    ((SplitGrothendieck.mk (Shifted.mk (obj k α h Q c lam)) :
      SplitGrothendieck (Shifted (U k α h Q c))) ⟶
        SplitGrothendieck.mk (Shifted.mk (obj k α h Q c mu))) :=
  letI := grading k α h Q c C hα hQ0 hQ
  SplitGrothendieck.classOfShiftedIdem (word k α h Q c w lam mu hw) (divShift C w)
    (divIdem k α h Q c w lam mu hw) (divIdem_comp_self k α h Q c hQ0 w lam mu hw)
    (divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)

end U

namespace A

open Bicategory

/-- The grading shift of a product of Rouquier's graded divided powers, the image of the
idempotents `A.divIdem` on the word: the letter `(ε, i, a)` contributes `d_i a (a - 1) / 2`. It
is opposite to the shift `KacMoody.divShift` of Khovanov and Lauda, whose idempotent has the
staircase of dots and the crossing in the other order. -/
def divPowShift (C : QuantumGroup.CartanDatum I) (w : List (ℤˣ × I × ℕ)) : ℤ :=
  (w.map fun s => (C.d s.2.1 : ℤ) * (s.2.2.choose 2 : ℤ)).sum

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- In `A`, the 2-endomorphism `A.divIdem w` of the 1-morphism `word w` is an idempotent when
the diagonal of `Q` is zero. -/
theorem divIdem_comp_self (hQ0 : ∀ i, Q i i = 0) (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    divIdem k α h Q w lam mu hw ≫ divIdem k α h Q w lam mu hw = divIdem k α h Q w lam mu hw :=
  KacMoody.divPowIdem_comp_self Q (fun _ _ _ => Set.subset_union_left) hQ0 w lam mu hw

/-- In `A` with its grading, the 2-endomorphism `A.divIdem w` of the 1-morphism `word w` has
degree zero. -/
theorem divIdem_mem_deg (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    divIdem k α h Q w lam mu hw ∈
      (grading k α h Q C hα hQ0 hQ).deg (word k α h Q w lam mu hw)
        (word k α h Q w lam mu hw) 0 :=
  divPowIdem_mem_grading_deg C (invDeg C h) hα _ w lam mu hw

/-- The class `[E_{ε₁ i₁}^(a₁) ⋯ E_{εₘ iₘ}^(aₘ) 1_λ]` of a product of divided powers, where
`E_{+i} = E_i` and `E_{-i} = F_i`, in the split Grothendieck category of Rouquier's 2-category
`A` for a matrix `Q` with zero diagonal: the class of the direct summand of the 1-morphism
`word w` that the idempotent `A.divIdem w` cuts out. The sequences of one letter `(1, s, r)`
and `(-1, s, r)` give the classes `[E_s^{(r)} 1_λ]` and `[F_s^{(r)} 1_λ]` of the images of
`b_r` on `E_s^r` and of the mate of `b'_r` on `F_s^r`, to which the source sends the divided
powers `e_s^{(r)} 1_λ` and `f_s^{(r)} 1_λ` of the enveloping algebra. It is a morphism from
`lam` to `mu = lam + wtDiv α w`.

See more: rouquier-2-kac-moody p.32
See more: rouquier-2-kac-moody p.46
Convention: a signed sequence with divided powers gives the product of the divided powers of its letters, the source's classes being those of one letter. -/
noncomputable def divClass (hQ0 : ∀ i, Q i i = 0) (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (SplitGrothendieck.mk (obj k α h Q lam) : SplitGrothendieck (A k α h Q)) ⟶
      SplitGrothendieck.mk (obj k α h Q mu) :=
  SplitGrothendieck.classOfIdem (word k α h Q w lam mu hw) (divIdem k α h Q w lam mu hw)
    (divIdem_comp_self k α h Q hQ0 w lam mu hw)

/-- The class `[E_{ε₁ i₁}^(a₁) ⋯ E_{εₘ iₘ}^(aₘ) 1_λ]` of a product of graded divided powers
in the split Grothendieck category of the shifted 1-morphisms of Rouquier's 2-category `A`
with its grading: the class of `word w` with the idempotent `A.divIdem w` and the grading
shift `divPowShift C w`, the sum of the `d_i a (a - 1) / 2` over the letters `(ε, i, a)`. For
one letter `(1, s, n)` it is the class of `E_s^{(n)} 1_λ`, the image of `b_n` with the grading
shift `c = d_s n (n - 1) / 2`, and for `(-1, s, n)` that of `F_s^{(n)} 1_λ`.

The sign of the shift is the one that makes the divided power self-dual: with `b_n` the
staircase of dots followed by the crossing, the 2-morphisms from the image of `b_n` to `E_s^n`
are the polynomials in the dots, a free module over the symmetric ones with a basis in the
degrees `0` to `2c`, so `E_s^n` is the sum of copies of the image with the shifts `0` to `2c`,
which are centred at `c`.
Hence `[E_s]^n = [n]_s! [E_s^{(n)}]` with the quantum factorial in `v^{d_s}` invariant under
`v ↦ v⁻¹`, the relation `e_s^n = [n]_s! e_s^{(n)}` that the functor of p.46 needs. The factor
`v^{n (n - 1) d_s}` that p.33 prints in this relation belongs to the opposite shift of the same
image, for which that functor would not exist. The image of the idempotent `e_w` of Khovanov
and Lauda, the same two factors in the other order, needs the opposite shift `divShift C w` and
gives the same class.

See more: rouquier-2-kac-moody p.33
See more: rouquier-2-kac-moody p.46
Convention: a sequence gives the product; `f{t} ⟶ g{t'}` has degree `t - t'`; the image of `b_n`, dots then crossing, takes the self-dual shift `+d_s n (n - 1) / 2`, so `E_s^n` is `[n]_s!` copies of it as the functor of p.46 needs, where p.33 prints the factor of the opposite shift. -/
noncomputable def gradedDivClass (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := grading k α h Q C hα hQ0 hQ
    ((SplitGrothendieck.mk (Shifted.mk (obj k α h Q lam)) :
      SplitGrothendieck (Shifted (A k α h Q))) ⟶
        SplitGrothendieck.mk (Shifted.mk (obj k α h Q mu))) :=
  letI := grading k α h Q C hα hQ0 hQ
  SplitGrothendieck.classOfShiftedIdem (word k α h Q w lam mu hw) (divPowShift C w)
    (divIdem k α h Q w lam mu hw) (divIdem_comp_self k α h Q hQ0 w lam mu hw)
    (divIdem_mem_deg k α h Q C hα hQ0 hQ w lam mu hw)

end A

end KacMoody
