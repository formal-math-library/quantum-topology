/-
The Kontsevich integral of the bead on a wire, and its part made of wheels.
-/
import Canon.Kontsevich.FinalFramedTangle
import Canon.Lemmas.Jacobi.MixedSites
import Canon.Lemmas.Jacobi.Wheeling.CircleBesideStrand
import Canon.Lemmas.Tangle.BeadOnWire

/-!
# The Kontsevich integral of the bead on a wire

The bead on a wire, or open Hopf link, is the tangle formed by an upward vertical wire and a closed
bead that goes once around it. Its Kontsevich integral, with the legs on the bead symmetrized, is
the series `H(z; x)` of Bar-Natan, Le and Thurston, in the diagrams on an interval `z` with free
legs of a colour `x` that carries link relations. Its part of mapping degree zero in `x` is
`exp (s) ⊔ Ω'`, where `s` is the strut from the wire to the bead; the factor `Ω'` is the part of
it that has no legs on the wire.

## Main definitions

* `Kontsevich.beadIntegral`: the series `H(z; x)`.
* `Jacobi.TangleSpace.mappingDegreeZero`: the part of mapping degree zero at a colour.
* `JacobiAlgebra.omegaPrime`: the series `Ω'` of open Jacobi diagrams.
-/

noncomputable section

namespace Jacobi.TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) (s : S)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)

/-- The part of mapping degree zero at the free colour `s`: the mapping degree of a diagram is
its degree minus its number of legs of the colour `s`, and a diagram is kept when the two are
equal and goes to zero otherwise. Every relation is between diagrams of one mapping degree. -/
def mappingDegreeZero : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun D => if D.numLegs s = D.degree then of k κ D else 0)
    (fun D E h => by
      rw [numLegs_eq_of_iso h s, degree_eq_of_iso h]
      split_ifs
      · exact of_iso h
      · rfl)
    (fun D v i j hij => by
      change (if D.numLegs s = D.degree then of k κ (D.swapSlots v i j) else 0)
        = -(if D.numLegs s = D.degree then of k κ D else 0)
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hD hvw => by
      change (if D.numLegs s = D.degree then of k κ D else 0)
        = (if D.numLegs s = D.degree then of k κ (D.ihxSwap v w 1 hD (by decide)) else 0)
          + (if D.numLegs s = D.degree then of k κ (D.ihxSwap v w 2 hD (by decide)) else 0)
      split_ifs
      · exact of_ihx D hD hvw
      · exact (add_zero 0).symm)
    (fun D t l₁ l₂ p q hpq ht hl => by
      have hts : t ≠ s := by
        rintro rfl
        rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs] at ht <;> cases ht
      have hq : q ∉ D.legs s := fun h => D.legs_disjoint t s hts (by rw [hl]; simp) h
      have h1 : (D.fuse p q hpq).numLegs s = D.numLegs s := numLegs_fuse_of_notMem D hpq hq
      have h2 : (D.permLegs (Equiv.swap p q)).numLegs s = D.numLegs s := List.length_map _
      rw [h1, h2, degree_fuse]
      change (if D.numLegs s = D.degree then of k κ (D.fuse p q hpq) else 0)
        = (if D.numLegs s = D.degree then of k κ D else 0)
          - (if D.numLegs s = D.degree then of k κ (D.permLegs (Equiv.swap p q)) else 0)
      split_ifs
      · exact of_stu D hpq ht hl
      · exact (sub_zero 0).symm)
    (fun D t ℓ ht hℓ => by
      have hconst : ∀ v : {v : D.L // v ≠ ℓ},
          (D.fuse v.1 ℓ v.2).numLegs s = if ℓ ∈ D.legs s then D.numLegs s - 1 else D.numLegs s :=
        fun v => by
          by_cases h : ℓ ∈ D.legs s
          · rw [if_pos h, ← numLegs_fuse_add_one D v.1 ℓ v.2 h, Nat.add_sub_cancel]
          · rw [if_neg h, numLegs_fuse_of_notMem D v.2 h]
      simp only [hconst, degree_fuse]
      by_cases h : (if ℓ ∈ D.legs s then D.numLegs s - 1 else D.numLegs s) = D.degree
      · simp only [if_pos h]
        exact of_link D ht hℓ
      · simp only [if_neg h, ite_self, Finset.sum_const_zero])

theorem mappingDegreeZero_of (D : TangleDiagram S) :
    mappingDegreeZero k κ s hs (of k κ D) = if D.numLegs s = D.degree then of k κ D else 0 :=
  lift_of _ _ _ _ _ _ D

end Jacobi.TangleSpace

namespace Kontsevich

namespace beadIntegral

open Jacobi

/-- The kinds of the two components once the legs on the bead are symmetrized: the wire, numbered
`0`, is an interval and the bead, numbered `1`, a colour with link relations. -/
def kind : Fin (1 + 1) → SiteKind :=
  Function.update (finalFramedTangleIntegral.kind 1 1) 1 SiteKind.circledAsterisk

theorem isCircleBeside :
    TangleSpace.IsCircleBeside (1 : Fin (1 + 1)) 0 kind
      (finalFramedTangleIntegral.kind 1 1) where
  colour := Function.update_self _ _ _
  circle := rfl
  component := Or.inl rfl
  only := by decide
  same := fun t ht => (Function.update_of_ne ht _ _).symm

/-- The symmetrization map at the bead, `χ_x`, as a linear equivalence. -/
def symmetrization :
    TangleSpace ℂ kind ≃ₗ[ℂ] TangleSpace ℂ (finalFramedTangleIntegral.kind 1 1) :=
  LinearEquiv.ofBijective _ (symmetrizationAt_bijective_beside (k := ℂ) isCircleBeside)

theorem symm_mem_degreePart {d : ℕ} {y : TangleSpace ℂ (finalFramedTangleIntegral.kind 1 1)}
    (hy : y ∈ TangleSpace.degreePart ℂ _ d) :
    symmetrization.symm y ∈ TangleSpace.degreePart ℂ kind d :=
  mem_degreePart_of_symmetrizationAt_mem_beside isCircleBeside
    ((symmetrization.apply_symm_apply y).symm ▸ hy)

end beadIntegral

open Jacobi in
/-- The Kontsevich integral `H(z; x) = Z(⌽)` of the bead on a wire: in each degree, the element
of the space of diagrams on the wire `z` with free legs of the colour `x`, modulo link relations
on `x`, whose symmetrization on the bead is the term of that degree of the final framed Kontsevich
integral of the bead on a wire `TangleB.beadOnWire` with both framing numbers zero. Such an element is
unique, the symmetrization being bijective.

See more: cdm-vassiliev-book p.333, bar-natan-le-thurston-wheels p.18
Convention: coefficients in `ℂ`; the wire is oriented upwards and the bead so that their linking number is `1`; the integral is the final framed integral, with the correction at the maximum of the bead. -/
def beadIntegral : GradedCompletion.space (TangleSpace.degreePart ℂ beadIntegral.kind) :=
  ⟨fun d => beadIntegral.symmetrization.symm
      ((finalFramedTangleIntegral TangleB.beadOnWire 0).1 d),
    fun d => beadIntegral.symm_mem_degreePart
      ((finalFramedTangleIntegral TangleB.beadOnWire 0).2 d)⟩

end Kontsevich

namespace JacobiAlgebra.omegaPrime

open Jacobi Kontsevich TangleSpace

/-- The diagrams of mapping degree zero at the bead that have no leg on the wire, read as open
diagrams; any other diagram goes to zero. -/
def wheelsPart : TangleSpace ℂ beadIntegral.kind →ₗ[ℂ] OpenSpace ℂ :=
  haveI : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  unlinkOpen ℂ ∘ₗ
    restrictSites ℂ (fun _ : Unit => SiteKind.circledAsterisk) beadIntegral.kind
      (e := fun _ => (1 : Fin (1 + 1))) (Function.injective_of_subsingleton _)
      (fun _ => beadIntegral.isCircleBeside.colour) ∘ₗ
    mappingDegreeZero ℂ beadIntegral.kind 1 (Or.inr beadIntegral.isCircleBeside.colour)

theorem wheelsPart_mem_degreePart {d : ℕ} {y : TangleSpace ℂ beadIntegral.kind}
    (hy : y ∈ degreePart ℂ beadIntegral.kind d) :
    wheelsPart y ∈ degreePart ℂ (fun _ : Unit => SiteKind.asterisk) d := by
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun r a _ ha => ?_) hy
  · rintro _ ⟨D, hD, rfl⟩
    simp only [wheelsPart, LinearMap.comp_apply, mappingDegreeZero_of]
    split_ifs
    · rw [restrictSites_of]
      split_ifs
      · rw [unlinkOpen_of]
        exact Submodule.subset_span ⟨_, hD, rfl⟩
      · simp
    · simp
  · simp
  · rw [map_add]
    exact Submodule.add_mem _ ha hb
  · rw [map_smul]
    exact Submodule.smul_mem _ r ha

end JacobiAlgebra.omegaPrime

open Jacobi in
/-- The wheels factor `Ω'` of the Kontsevich integral `H(z; x)` of the bead on a wire, a series of
open Jacobi diagrams with legs labelled `x`. Let `H₀` be the part of `H` of mapping degree zero in
`x`, the diagrams whose degree equals their number of `x`-legs. In the source grouplikeness
gives `H₀ = exp (s) ⊔ Ω'`, with `s` the strut from the wire to the bead and `Ω'` made of wheels
alone; as `exp (s)` has the constant term `1` and all its other terms have legs on the wire, `Ω'`
is then the part of `H₀` without legs on the wire, and it is defined as this part. When the wire has no legs, the link relations on `x` follow
from AS and IHX, so the part is read in the space of open diagrams.

Its coefficients are rational: it is `exp` of a combination of even wheels with the rational
coefficients `b₂ₙ`, the series `Jacobi.wheelsElement`, which exists over every field of
characteristic zero.

See more: cdm-vassiliev-book p.333
See more: cdm-vassiliev-book p.334
See more: cdm-vassiliev-book p.334
Convention: coefficients in `ℂ`, a field of characteristic zero, as the Kontsevich integral is defined by complex integrals (over any such field the series is `Jacobi.wheelsElement`); the factor is taken as the wire-free part of `H₀`, the only possible one in the source's factorisation. -/
def JacobiAlgebra.omegaPrime :
    GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) :=
  GradedCompletion.mk _ fun d =>
    ⟨omegaPrime.wheelsPart (Kontsevich.beadIntegral.1 d),
      omegaPrime.wheelsPart_mem_degreePart (Kontsevich.beadIntegral.2 d)⟩

end
