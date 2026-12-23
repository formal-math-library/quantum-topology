/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Hopf.FDRep.Statements
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.StateSum.Invariant.Proofs

/-!
# Involutory Hopf algebras give invariants of 3-manifolds: proof

The proof of `Hopf.FDRep.isPLInvariant_invariant_of_isInvolutory`. A finite-dimensional
involutory Hopf algebra whose dimension is not zero in the ground field has a two-sided integral
of counit `1`, so that Maschke's theorem holds for its representations; the resulting semisimple
spherical category has dimension `dim A`, and the theorem of Barrett and Westbury applies to it.
-/

open CategoryTheory MonoidalCategory

universe u v w

namespace Hopf.FDRep

/-- **Involutory Hopf algebras give 3-manifold invariants** (Barrett–Westbury,
Proposition 6.8): the finite-dimensional representations of a finite-dimensional involutory
Hopf algebra whose dimension is not zero in the ground field form a finite semisimple spherical
category of non-zero dimension, whose state sum is an invariant of oriented singular
3-manifolds.

Route: the source's proof. The modules of `A` are semisimple with finitely many simple ones, the
trivial module is simple, the dimension `K` of the category is `dim A`, and Theorem 5.1 of the
source applies. Semisimplicity is Larson and Radford's theorem, used in the form
`Hopf.exists_integral_of_involutive` (a two-sided integral of counit `1`), with Maschke's theorem
`Hopf.exists_rep_projection_of_integral_of_field`. That `1` is a pivotal element and gives a
spherical structure (Example 6.2 and Proposition 6.7 of the source) is
`Hopf.isPivotalElem_one_iff` and `Hopf.FDRep.isSpherical_of_isInvolutory`. The category is finite
and semisimple by `Hopf.FDRep.isFiniteSemisimpleSpherical_of_isInvolutory`, which rests on
`Hopf.FDRep.exists_sum_comp_eq_id` (complete reducibility), `Hopf.FDRep.isIso_of_simple` (Schur's
lemma), `Hopf.FDRep.isNonDegenerate` and `Hopf.FDRep.finite_of_isSplittingFamily`. The trivial
module is simple by `Hopf.FDRep.simple_unit`, `K = dim A` is
`Hopf.FDRep.categoryDim_eq_finrank_of_isInvolutory`, and Theorem 5.1 is
`StateSum.isPLInvariant_invariant_proved`.
Departures: the category is not replaced by a strict one, since Theorem 5.1 is proved here for
pivotal categories that need not be strict. The trace pairing, whose non-degeneracy the source
leaves implicit, is treated by averaging a linear map against the integral
(`Hopf.FDRep.exists_trace_comp_ne_zero`). The number of simple modules and the value of `K` come
from the regular representation (`Hopf.FDRep.homRegularEquiv`) and not from the Wedderburn
decomposition of `A`. -/
theorem isPLInvariant_invariant_of_isInvolutory_proved {k : Type u} [Field k] {A : Type v} [Ring A]
    [HopfAlgebra k A] [Module.Finite k A] (hinv : Hopf.IsInvolutory k A)
    (hdim : (Module.finrank k A : k) ≠ 0)
    (hsplit : ∀ M : Hopf.FDRep k A, Simple M → IsSimpleObject k M) :
    ∃ hg : Hopf.IsPivotalElem k (1 : A),
      letI := Hopf.FDRep.pivotalCategory hg
      ∃ _ : IsAdditiveSpherical k (Hopf.FDRep k A),
      IsFiniteSemisimpleSpherical k (Hopf.FDRep k A) ∧
      Simple (𝟙_ (Hopf.FDRep k A)) ∧
      (∀ M : Hopf.FDRep k A, Simple M ↔ IsSimpleObject k M) ∧
      IsAdditiveSpherical.categoryDim k (Hopf.FDRep k A) ≠ 0 ∧
      ∀ J J' : Set {X : Hopf.FDRep k A // IsSimpleObject k X},
        (∀ X : Hopf.FDRep k A, IsSimpleObject k X →
          ∃! a : {X : Hopf.FDRep k A // IsSimpleObject k X},
            a ∈ J ∧ Nonempty (X ≅ (a : Hopf.FDRep k A))) →
        (∀ X : Hopf.FDRep k A, IsSimpleObject k X →
          ∃! a : {X : Hopf.FDRep k A // IsSimpleObject k X},
            a ∈ J' ∧ Nonempty (X ≅ (a : Hopf.FDRep k A))) →
        PreAbstractSimplicialComplex.IsPLInvariant
            (fun (V : Type w) (_ : LinearOrder V) (M : PreAbstractSimplicialComplex V)
              (P : Set (Fin 4 → V)) => StateSum.invariant k J M P) ∧
          ∀ (V : Type w) [LinearOrder V] (M : PreAbstractSimplicialComplex V)
            (P : Set (Fin 4 → V)), M.IsSingularManifold → M.IsOrientation P →
            StateSum.invariant k J M P = StateSum.invariant k J' M P := by
  have hiff := simple_iff_isSimpleObject_of_isInvolutory hinv hdim hsplit
  have hC := isFiniteSemisimpleSpherical_of_isInvolutory hinv hdim hsplit
  have hK : letI := pivotalCategory (isPivotalElem_one_iff.2 hinv)
      letI : IsAdditiveSpherical k (FDRep k A) := hC.1.1
      IsAdditiveSpherical.categoryDim k (FDRep k A) ≠ 0 := by
    let _ := pivotalCategory (isPivotalElem_one_iff.2 hinv)
    have _ : IsAdditiveSpherical k (FDRep k A) := hC.1.1
    obtain ⟨J₀, hJ₀⟩ := hC.1.2.2
    rw [IsAdditiveSpherical.categoryDim_eq_of_complete (fun j => hJ₀.isSimpleObject j) hJ₀.2.1
        (fun X hX => hJ₀.exists_iso hX),
      categoryDim_eq_finrank_of_isInvolutory hinv hdim hsplit
        (fun j => (hiff _).2 (hJ₀.isSimpleObject j)) hJ₀.2.1
        (fun X hX => hJ₀.exists_iso ((hiff X).1 hX))]
    exact hdim
  refine ⟨isPivotalElem_one_iff.2 hinv, hC.1.1, hC, simple_unit, hiff, hK, ?_⟩
  intro J J' hJ hJ'
  let _ := pivotalCategory (isPivotalElem_one_iff.2 hinv)
  have _ : IsAdditiveSpherical k (FDRep k A) := hC.1.1
  exact StateSum.isPLInvariant_invariant_proved hC J J' hJ hJ' hK

end Hopf.FDRep
