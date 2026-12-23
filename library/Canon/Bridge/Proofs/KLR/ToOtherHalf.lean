/-
The arrows of Rouquier's category `B` in the KLR algebra of the other part of the library.
-/
import Canon.Bridge.Proofs.KLR.ToOther
import Canon.Lemmas.KacMoody.HalfHead

/-!
# The arrows of `B` in the KLR algebra of the other part of the library

The arrows of Rouquier's category `B` between words with the letters of `ν` are mapped to the KLR
algebra of the other part of the library: a dot or crossing of two words is the dot or crossing in the same
position times the idempotent of the source word.

## Main definitions

* `KacMoody.halfOther`: the linear map.

## Main statements

* `KacMoody.halfOther_injective`, `KacMoody.halfOther_comp`, `KacMoody.halfOther_one`.
* `KacMoody.halfOther_halfDot`, `KacMoody.halfOther_halfCross`: the values on dots and crossings.
* `KacMoody.halfOther_mem_degreePiece`: the degrees agree.
-/

noncomputable section

universe u v

open PresentedBicategory

namespace KacMoody

open KLRAlgebra

variable {I : Type u} {ν : Multiset I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
  {C : QuantumGroup.CartanDatum I} {k : Type v} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : KLR.IsParameterPolynomials C Q)

/-- The sequence of a word is the word. -/
theorem seqEquivOther_ofWord {w : List I} (hw : (w : Multiset I) = ν) {s : Canon.KLR.Seq μ}
    (hs : s.1 = w) : seqEquivOther hν (Seq.ofWord w hw) = s := by
  subst hs
  exact (seqEquivOther hν).apply_symm_apply s

/-- The comparison of the arrows of `B` between two words with the KLR algebra of the other
part of the library. -/
def halfOther (y z : List I) : HalfHom Q y z →ₗ[k] Canon.KLR.KLRAlgebra hQ.toOther μ :=
  (otherEquiv hν hQ).toLinearMap ∘ₗ homKLR Q ν y z

/-- The value of the comparison. -/
theorem halfOther_apply {y z : List I} (η : HalfHom Q y z) :
    halfOther hν hQ y z η = otherEquiv hν hQ (homKLR Q ν y z η) := rfl

/-- The comparison is injective on the arrows from a word with the letters of `ν`. -/
theorem halfOther_injective {y z : List I} (hy : (y : Multiset I) = ν) :
    Function.Injective (halfOther hν hQ y z) := by
  by_cases hz : (z : Multiset I) = ν
  · exact (otherEquiv hν hQ).injective.comp (homKLR_injective hy hz)
  · intro η θ _
    rw [halfHom_eq_zero_of_ne (fun h => hz (h.trans hy)) η,
      halfHom_eq_zero_of_ne (fun h => hz (h.trans hy)) θ]

/-- A composite goes to the product, the arrow applied last on the left. -/
theorem halfOther_comp {x y z : List I} (η : HalfHom Q x y) (θ : HalfHom Q y z) :
    halfOther hν hQ x z (Hom₂.comp η θ) = halfOther hν hQ y z θ * halfOther hν hQ x y η := by
  rw [halfOther_apply, homKLR_comp, map_mul]
  rfl

/-- An identity goes to the idempotent of the word. -/
theorem halfOther_one {y : List I} (s : Canon.KLR.Seq μ) (hs : s.1 = y) :
    halfOther hν hQ y y (Hom₂.one _ () y) = Canon.KLR.e hQ.toOther s := by
  have hy : (y : Multiset I) = ν := hs ▸ s.2.trans hν
  rw [halfOther_apply, Hom₂.one, homKLR_mk, diagKLR_one, mul_one, wordIdem_of_eq hy,
    otherEquiv_idem, seqEquivOther_ofWord hν hy hs]

/-- A dot goes to the dot in its position. -/
theorem halfOther_halfDot {u v : List I} {i : I} (s : Canon.KLR.Seq μ)
    (hs : s.1 = u ++ i :: v) :
    halfOther hν hQ _ _ (Hom₂.mk _ _ (halfDot_mem_halfCells (k := k) u i v)) =
      Canon.KLR.x hQ.toOther μ u.length * Canon.KLR.e hQ.toOther s := by
  have hw : ((u ++ i :: v : List I) : Multiset I) = ν := hs ▸ s.2.trans hν
  rw [halfOther_apply,
    homKLR_mk_halfDot hw ⟨u.length, by rw [card_of_word hw]; simp⟩ rfl, otherEquiv_dot,
    seqEquivOther_ofWord hν hw hs]

/-- A crossing goes to the crossing in its position. -/
theorem halfOther_halfCross {u v : List I} {i j : I} (s : Canon.KLR.Seq μ)
    (hs : s.1 = u ++ i :: j :: v) :
    halfOther hν hQ _ _ (Hom₂.mk _ _ (halfCross_mem_halfCells (k := k) u i j v)) =
      Canon.KLR.tau hQ.toOther μ u.length * Canon.KLR.e hQ.toOther s := by
  have hw : ((u ++ i :: j :: v : List I) : Multiset I) = ν := hs ▸ s.2.trans hν
  rw [halfOther_apply, homKLR_mk_halfCross hw ⟨u.length, length_lt_card_sub_one hw⟩ rfl,
    otherEquiv_cross, seqEquivOther_ofWord hν hw hs]

/-- An arrow of degree `n` goes to an element of degree `n`. -/
theorem halfOther_mem_degreePiece {y z : List I} {n : ℤ} {η : HalfHom Q y z}
    (hη : η ∈ halfDegree Q C.pairing y z n) :
    halfOther hν hQ y z η ∈ Canon.KLR.degreePiece hQ.toOther μ n :=
  otherEquiv_mem_degreePiece hν hQ (homKLR_mem_grading C.pairing hη)

end KacMoody
