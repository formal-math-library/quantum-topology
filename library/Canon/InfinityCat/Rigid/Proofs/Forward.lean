import Canon.InfinityCat.Rigid.Proofs.InternalHom
import Canon.InfinityCat.Rigid.Proofs.SplitIdempotents
import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.InfinityCat.Rigid.DualOfMultiplication
import Canon.Lemmas.InfinityCat.Rigid.TensorEvaluation

/-!
# Compact objects of rigid categories are dualisable

A compact object `x` of a rigid compactly generated category has an internal Hom out of it that
preserves small colimits.  Extending its evaluation to the tensor square and evaluating at the
image of the unit under the right adjoint of multiplication gives a dual of `x`.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, Lemma 9.1.5.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.isDualisable_of_isRigid`: compact objects are
  dualisable.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  Functor.LaxMonoidal
open scoped Cardinal

namespace InfinityCat

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

namespace SymmetricMonoidalInfinityCategory

open Operators

/-- Compact objects of a rigid compactly generated category are dualisable, given points. -/
theorem isDualisable_of_isRigid
    {A : SymmetricMonoidalInfinityCategory.{max u (w + 1)}}
    (hgen : IsCompactlyGenerated.{w} (underlying A.proj : SSet.{max u (w + 1)}))
    (hrig : A.IsRigid.{w}) {U : SSet.QCat.{max u (w + 1)}} {S : U.obj _⦋0⦌}
    {s : TwoCells.timesQCat U (underlyingQCat A) ⟶ underlyingQCat A}
    (hs : IsStableTensorProduct.{w} (C := U.obj) (D := (underlyingQCat A).obj) s.hom)
    (hS : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 (underlyingQCat A).obj) ≫ s.hom)
      (𝟙 (underlyingQCat A).obj))
    (hpoint : ∀ c : (underlyingQCat A).obj _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀ c →
      ∃ (F : U ⟶ underlyingQCat A) (G : underlyingQCat A ⟶ U),
        Nonempty (Adjunction F G) ∧ SSet.PreservesSmallColimits.{w} F.hom ∧
        SSet.PreservesSmallColimits.{w} G.hom ∧
        ∃ e : Edge (F.hom.app _ S) c, IsInvertibleEdge e)
    {x : (underlying A.proj : SSet.{max u (w + 1)}) _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} ℵ₀ x) : IsDualisable A.proj x := by
  obtain ⟨hA, -, B, i, h, m, hm, R, adj, hmul, hR, hproj⟩ := hrig
  obtain ⟨⟨hB, hi, TB, hTB, hP⟩, _, hmc, -⟩ := id hmul
  obtain ⟨uA, hu⟩ := exists_unitObject A
  obtain ⟨TA, hTA⟩ := exists_tensorProduct A
  obtain ⟨j⟩ := nonempty_iso_multiplication_inclusion hmul h hm.1 0 x
  let a' := (underlyingFunctor hm).hom.app _ ((underlyingMap (i 0) (h 0)).app _ x)
  have ha' : SSet.IsCardinalCompact.{w} ℵ₀ a' :=
    isCardinalCompact_of_retract ((underlyingToColours A).preimageIso j).retract hx
  obtain ⟨G, ⟨adjG⟩, hG⟩ :=
    exists_adjunction_tensor hA hgen hmul hm adj hR hs hS hpoint hTA ha'
  obtain ⟨v, e, hve⟩ := exists_evaluation_of_adjunction hTA a' adjG
  have he' : ∀ k, AreNaturallyEquivalent (underlyingMap (i k) (hi k).1 ≫
      (underlyingFunctor hm).hom) (𝟙 _) :=
    areNaturallyEquivalent_multiplication_inclusion hmul (fun k => (hi k).1) hm.1
  have := A.isIdempotentComplete_underlying hA
  have : IsIdempotentComplete (Colours (isOperatorCategory_homotopyIndex A)) :=
    (Idempotents.isIdempotentComplete_iff_of_equivalence
      (underlyingToColours A).asEquivalence).1 inferInstance
  obtain ⟨b, ⟨p⟩⟩ := exists_exactPairing_of_evaluation hA hTA hTB (hB.1.2 TB hTB) (hi 0)
    (underlyingMap (i 1) (hi 1).1) hm hmc (he' 0) (he' 1) hP adj hu x (hproj 0 x uA) G.hom hG
    v e hve
  obtain ⟨y, hy⟩ := exists_fibreObj_eq A b.1 b.2
  let _ : ExactPairing (objColour x) b :=
    @exactPairingCongrLeft _ _ _ _ _ _ p j.symm
  refine ⟨y, ?_⟩
  rw [show Truncated.HomotopyCategory.mk (V := (truncation 2).obj A.total) y.1 = b.1 from hy]
  exact isDualPair_of_exactPairing (isOperatorCategory_homotopyIndex A) (objColour x) b

end SymmetricMonoidalInfinityCategory

end InfinityCat
