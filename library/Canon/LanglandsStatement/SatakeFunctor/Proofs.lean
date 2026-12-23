/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.SatakeFunctor.Statements
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.SatakeValues

/-!
# Existence and uniqueness of the naive Satake functor, proved

The Satake equivalence at a point gives a monoidal functor from the representations of the dual
group to half-twisted crystals on the local Hecke spaces over one label.  It extends to all labels,
and determines every other Satake functor up to a twist.

## Main results

* `LanglandsStatement.satakeFunctor_exists_proved`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

attribute [local instance 0] Algebra.IsFiniteSplit.instFree IsAffineAddMonoid.toFG

/-- **The naive Satake functor exists**, and is unique up to a twist.

Route: the source quotes the functor from the literature, where it comes from the Satake equivalence
on powers of the curve. The classifying stack exists by
`DerivedGeometry.exists_classifyingStack_point`. Here the equivalence at a point
(`SatakeTheory.exists_satakeEquivalence`) gives a monoidal functor to half-twisted crystals over one
label (`SatakeTheory.exists_oneLabelFunctor_satake`). Instead of comparing convolution with fusion,
the functor is made commutative by its rigidity
(`SatakeTheory.OneLabelFunctor.exists_isExchanged_of_mem`), where the half twist gives the sign of the
exchange (`SatakeTheory.OneLabelFunctor.IsExchangedBy.exists_apply_tmul_self`). It extends to all
labels by a universal property of the sheaves on the spectral side
(`SatakeTheory.exists_spectralMap`). The values of another Satake functor differ from its values by
line bundles with connection on the curve, which form a local system of the centre
(`SatakeTheory.exists_twist_of_isSatakeMap`). Maps with the values of a Satake functor are fully
faithful on representations (`SatakeTheory.isSatakeMap_of_hasSatakeValues`). -/
theorem satakeFunctor_exists_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : SatakeTheory.CanonicalSquareRoot X.hom)
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.Pinning k H Λ)
    (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) (hdual : P.IsDual Pd) :
    (∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      (∃ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
        IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S) ∧
      ∀ S S' : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
        HasSatakeValues (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
        HasSatakeValues (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S' →
        ∃ (Hz : Type u) (_ : CommRing Hz) (_ : HopfAlgebra k Hz) (i : Hd →ₐc[k] Hz)
          (hi : IsCentreInclusion i) (BZ : Prestack k)
          (ηZ : classifyingPoints k Hz ⟶ BZ.obj) (_ : IsClassifyingStack k Hz ηZ)
          (m : Over.mk (Limits.pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj)
          (_ : IsCentralAction η ηZ hi m) (τ : schemeDeRham X ⟶ BZ),
          AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S'
            (representationFamily.twist X m τ ≫ S) :=
  have ⟨BG, η, _, hη, _⟩ := exists_classifyingStack_point k Hd (isEquivalence_toAnimated k)
  ⟨⟨BG, η, hη⟩, fun _ _ hη =>
    have ⟨h, h'⟩ := SatakeTheory.exists_isSatakeMap_of_isDual hG hGd θ hdual hη
    ⟨h, fun S S' hS hS' => h' S S' (SatakeTheory.isSatakeMap_of_hasSatakeValues hS)
      (SatakeTheory.isSatakeMap_of_hasSatakeValues hS')⟩⟩

end LanglandsStatement

end
