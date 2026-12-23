import Canon.InfinityCat.LinearAdjunction.Statements
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.LinearAdjoint.ColimitMate
import Canon.Lemmas.InfinityCat.LinearAdjoint.ComparisonExistence
import Canon.Lemmas.InfinityCat.LinearAdjoint.RelativeOfMates
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects

/-!
# Adjoints over rigid infinity-categories are linear: the proof

The comparison maps are classes of mates on homotopy categories; these are invertible at the
dualisable objects, hence everywhere, and then the adjoint of the underlying functor extends to an
adjoint relative to the acting infinity-category that preserves coCartesian edges.

## Main results

* `InfinityCat.adjoints_linear_of_rigid_proved`
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- The proof of `InfinityCat.adjoints_linear_of_rigid`.

Route: Gaitsgory–Rozenblyum, Lemma 9.3.6 in the compactly generated case of Remark 9.3.7.  The
invertibility at dualisable objects from the proof of their Lemma 9.1.5 is
`IsLinearFunctor.isIso_rightMate_of_isDualisable` and `isIso_leftMate_of_isDualisable`; its
extension to all objects by colimits is `IsLinearFunctor.isIso_rightMate` and `isIso_leftMate`.
The adjoint functor theorem (Lurie, *Higher topos theory*, 5.5.2.9) is
`exists_isStronglyFinal_overObjects` with `exists_adjunction_of_overObjects`.  Departures: the
inverse is not built from the adjoint of the multiplication, so neither stability nor compactness
of the unit is used; the comparison maps exist by `IsLinearFunctor.exists_isRightAdjointComparison`
(from action spans) and are compared with mates on homotopy categories
(`IsLinearFunctor.isInvertibleEdge_rightComparison`); and no lax linear structure is chosen: the
linear adjoint is the adjoint relative to the acting category of Lurie, *Higher algebra*, 7.3.2.6
with 7.3.2.8 for right and 7.3.2.11 for left adjoints,
`IsLinearFunctor.exists_linear_rightAdjoint_of_mates` and
`IsLinearFunctor.exists_linear_leftAdjoint_of_mates`; the left analogues of the other lemmas have
the same names with `left`. -/
theorem adjoints_linear_of_rigid_proved
    (C : SymmetricMonoidalInfinityCategory.{max u (w + 1)})
    (hC : C.IsPresentablySymmetricMonoidal.{w})
    (hgen : IsCompactlyGenerated.{w} (underlying C.proj : SSet.{max u (w + 1)}))
    (hst : IsStableCategory (underlying C.proj : SSet.{max u (w + 1)}))
    (hunit : ∀ e : (underlying C.proj : SSet.{max u (w + 1)}) _⦋0⦌, C.IsUnitObject e →
      IsCardinalCompact.{w} Cardinal.aleph0 e)
    (hdual : ∀ x : (underlying C.proj : SSet.{max u (w + 1)}) _⦋0⦌,
      IsCardinalCompact.{w} Cardinal.aleph0 x → IsDualisable C.proj x)
    (M N : QCat.{max u (w + 1)}) (r : M.obj ⟶ associativeMonoidalTotal C.proj)
    (r' : N.obj ⟶ associativeMonoidalTotal C.proj)
    (hM : IsPresentablyLeftTensored.{w} (associativeMonoidal C.proj) r)
    (hN : IsPresentablyLeftTensored.{w} (associativeMonoidal C.proj) r')
    (hMs : IsStableCategory (tensoredUnderlying (associativeMonoidal C.proj) r : SSet.{max u (w + 1)}))
    (hNs : IsStableCategory (tensoredUnderlying (associativeMonoidal C.proj) r' : SSet.{max u (w + 1)}))
    [hM₀ : Quasicategory (tensoredUnderlying (associativeMonoidal C.proj) r : SSet.{max u (w + 1)})]
    [hN₀ : Quasicategory (tensoredUnderlying (associativeMonoidal C.proj) r' : SSet.{max u (w + 1)})]
    (F : M ⟶ N) (hF : IsLinearFunctor (associativeMonoidal C.proj) r r' F.hom)
    (hFc : PreservesSmallColimits.{w} hF.underlying) :
    (∃ G : (⟨_, hN₀⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hM₀⟩,
      Nonempty (Adjunction (ObjectProperty.homMk hF.underlying) G)) ∧
    (∀ (G : (⟨_, hN₀⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hM₀⟩)
      (adj : Adjunction (ObjectProperty.homMk hF.underlying) G),
      PreservesSmallColimits.{w} G.hom →
      (∀ (a : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{max u (w + 1)}) _⦋0⦌)
          (n : (tensoredUnderlying (associativeMonoidal C.proj) r' : SSet.{max u (w + 1)}) _⦋0⦌),
        (∃ ψ, IsRightAdjointComparison hF G.hom adj.counit a n ψ) ∧
          ∀ ψ, IsRightAdjointComparison hF G.hom adj.counit a n ψ →
            SSet.IsInvertibleEdge _ ψ) ∧
      ∃ (G' : N ⟶ M) (adj' : Adjunction F G'),
        IsLinearAdjunction (associativeMonoidal C.proj) r r' adj' ∧
          ∃ hG' : IsLinearFunctor (associativeMonoidal C.proj) r' r G'.hom,
            AreEquivalentFunctors hG'.underlying G.hom) ∧
    ∀ (L : (⟨_, hN₀⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hM₀⟩)
      (adj : Adjunction L (ObjectProperty.homMk hF.underlying)),
      (∀ (a : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{max u (w + 1)}) _⦋0⦌)
          (n : (tensoredUnderlying (associativeMonoidal C.proj) r' : SSet.{max u (w + 1)}) _⦋0⦌),
        (∃ ψ, IsLeftAdjointComparison hF L.hom adj.unit a n ψ) ∧
          ∀ ψ, IsLeftAdjointComparison hF L.hom adj.unit a n ψ →
            SSet.IsInvertibleEdge _ ψ) ∧
      ∃ (L' : N ⟶ M) (adj' : Adjunction L' F),
        IsLinearAdjunction (associativeMonoidal C.proj) r' r adj' ∧
          ∃ hL' : IsLinearFunctor (associativeMonoidal C.proj) r' r L'.hom,
            AreEquivalentFunctors hL'.underlying L.hom := by
  obtain ⟨_, hpM⟩ := hM.2.1
  obtain ⟨_, hpN⟩ := hN.2.1
  refine ⟨?_, fun G adj hG => ⟨fun a n => ⟨hF.exists_isRightAdjointComparison hM.1 hN.1 adj a n,
      fun ψ h => hF.isInvertibleEdge_rightComparison hM.1 hN.1 adj a
        (hF.isIso_rightMate hgen hdual hM hN adj hG a) n ψ h⟩, ?_⟩,
    fun L adj => ⟨fun a n => ⟨hF.exists_isLeftAdjointComparison hM.1 hN.1 adj a n,
      fun ψ h => hF.isInvertibleEdge_leftComparison hM.1 hN.1 adj a
        (hF.isIso_leftMate hgen hdual hM hN adj a) n ψ h⟩, ?_⟩⟩
  · exact exists_adjunction_of_overObjects _ fun d => exists_isStronglyFinal_overObjects hpM
      (hasSmallFillers_of_locallySmall hpN.2.1) hF.underlying
      ((preservesSmallColimits_iff _).1 hFc) d
  · exact IsLinearFunctor.exists_linear_rightAdjoint_of_mates hM.1 hN.1 hF adj
      (hF.isIso_rightMate hgen hdual hM hN adj hG)
  · exact IsLinearFunctor.exists_linear_leftAdjoint_of_mates hM.1 hN.1 hF adj
      (hF.isIso_leftMate hgen hdual hM hN adj)

end InfinityCat
