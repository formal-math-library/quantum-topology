/-
The Casson–Gordon invariant `τ` of a slice knot vanishes: the proof.
-/
import Canon.Bridge.Proofs.CassonGordon.ObstructionClauses
import Canon.Bridge.Proofs.CassonGordon.RationalSphereLinking
import Canon.Bridge.Proofs.CassonGordon.SliceMetabolizer
import Canon.Lemmas.CassonGordon.BranchedCover.RootCoverSmooth
import Canon.Lemmas.FurtherTheory.CassonGordonTau.Independence
import Canon.Lemmas.FurtherTheory.CassonGordonTau.LinkingCharacter
import Canon.FurtherTheorems.CassonGordonTau.Statements

/-!
# The Casson–Gordon invariant `τ` of a slice knot vanishes: proof

The classes of the branched cover that die in the cover of the ball branched over a slice disc form
a metabolizer, and for a character that kills them all signature invariants are zero.  Over `ℂ(t)`
the signatures decide whether a nonsingular hermitian form is metabolic, so `τ` is zero.  Linking
with an element of the metabolizer is such a character.

## Main results

* `FurtherTheorems.CassonGordonTau.exists_isMetabolizer_hasZeroCassonGordonTau_of_isSlice_proved`.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory AlgebraicTopology
open SingularHomology (integralH1)

namespace FurtherTheorems.CassonGordonTau

open Knot

section

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {q : ℕ} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- For a slice knot the linking pairing of the cyclic cover of prime power degree has a metabolizer
such that `τ` is zero for every character of prime power order that kills it. -/
theorem exists_isMetabolizer_hasZero (hq : IsPrimePow q) (hc : IsSmoothCyclicBranchedCover q K o p)
    (hK : IsSlice K)
    {l : AddCommGroup.torsion (integralH1 M) →+ AddCommGroup.torsion (integralH1 M) →+
      AddCircle (1 : ℚ)} (hl : Manifold3.IsLinkingPairing o l) :
    ∃ L, AddMonoidHom.IsMetabolizer l L ∧ ∀ s : ℕ, IsPrimePow s → ∀ χ : integralH1 M →+ ZMod s,
      (∀ x ∈ L, χ x.1 = 0) → HasZeroCassonGordonTau K o p χ := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  obtain ⟨L, hL, h⟩ := hc.exists_isMetabolizer_of_isSlice hq hK hl
  exact ⟨L, hL, fun s hs χ hχ => FurtherTheory.CassonGordonTau.hasZero_of_forall_eq_zero hq hs hc
    (fun ζ => (hc.existsUnique_isCassonGordonSignature hq hs χ ζ).exists) (h s hs χ hχ)⟩

end

/-- **The Casson–Gordon invariant `τ` of a slice knot vanishes.**

Route: as in the published proof, the metabolizer consists of the classes that die in the cover of
the ball branched over a slice disc, and the cover of its complement is the bounding manifold
(`Knot.IsSmoothCyclicBranchedCover.exists_isMetabolizer_of_isSlice`).  Departures: for this manifold
the vanishing is shown for all signatures, and these decide whether the form over `ℂ(t)` is
metabolic (`FurtherTheory.CassonGordonTau.hasZero_of_forall_eq_zero`); the character given by
linking with an element is `FurtherTheory.CassonGordonTau.existsUnique_linkingCharacter`. -/
theorem exists_isMetabolizer_hasZeroCassonGordonTau_of_isSlice_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : IsSlice K)
    (q : ℕ) (hq : IsPrimePow q) :
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover q K o p) ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover q K o p →
      Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ∧
      ∃ l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+
          AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ),
        Manifold3.IsLinkingPairing o l ∧ (∀ x y, l x y = l y x) ∧ Function.Bijective l ∧
        ∃ L, AddMonoidHom.IsMetabolizer l L ∧
          ∀ s : ℕ, IsPrimePow s → ∀ x ∈ L, addOrderOf x = s →
            ∃ χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) →+ ZMod s,
              (∀ y, l x y = (((χ y.1).val / s : ℚ) : AddCircle (1 : ℚ))) ∧
                HasZeroCassonGordonTau K o p χ := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  refine ⟨K.exists_isSmoothCyclicBranchedCover q, fun M _ _ _ o p hc => ?_⟩
  have hfin : Finite (integralH1 M) := (hc.isRationalHomologySphere hq).2.2.2.2.2
  refine ⟨hfin, ?_⟩
  obtain ⟨l, hl, hsymm, hbij⟩ := hc.exists_isLinkingPairing hq
  obtain ⟨L, hL, h⟩ := exists_isMetabolizer_hasZero hq hc hK hl
  refine ⟨l, hl, hsymm, hbij, L, hL, fun s hs x hx hxs => ?_⟩
  have : NeZero s := ⟨hs.pos.ne'⟩
  obtain ⟨χ, hχ, -⟩ := FurtherTheory.CassonGordonTau.existsUnique_linkingCharacter
    (H := integralH1 M) (fun y => isOfFinAddOrder_of_finite y) l
    (s := s) (x := x) (hxs ▸ addOrderOf_nsmul_eq_zero x)
  refine ⟨χ, fun y => ?_, h s hs χ
    (FurtherTheory.CassonGordonTau.eq_zero_of_linkingCharacter l hχ fun y hy => hL.2.1 y hy x hx)⟩
  have h1 := FurtherTheory.CassonGordonTau.fraction_apply s ((χ y.1).val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h1
  exact (hsymm x y).trans ((hχ y).symm.trans h1)

end FurtherTheorems.CassonGordonTau
