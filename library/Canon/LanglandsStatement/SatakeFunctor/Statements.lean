import Canon.ClassicalLanglands.Curve
import Canon.InfinityCat.EquivalentOver
import Canon.LanglandsStatement.CentralTwist
import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.RingTheory.HopfAlgebra.Radical
import Canon.SatakeTheory.CanonicalSquareRoot

/-!
# Existence and uniqueness of the naive Satake functor

A Satake functor exists, and two of them differ by the twist by a local system of the centre of
the dual group.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

/-- Let `k` be an algebraically closed field of characteristic zero, `X` a smooth projective
connected curve over it with a chosen square root `θ` of its canonical bundle, `G = Spec H` a
pinned connected reductive group and `Ǧ = Spec Hd` a pinned connected reductive group dual to it.
A classifying stack `pt/Ǧ` exists. For any classifying stack there is a Satake functor from the
categories `Rep(Ǧ)_I` to the half-twisted crystals on the local Hecke spaces of `G`. Any two maps
`S` and `S'` with the values of a Satake functor, whether or not they are fully faithful on
representations, differ by a twist: for some inclusion of the centre `Z` of `Ǧ`, classifying stack
`pt/Z` with its action on `pt/Ǧ` and `Z`-local system `τ` on `X`, the functor `S'` is naturally
equivalent over the operators to pullback along the twist by `τ` followed by `S`.

Catalogue: qt-thm-w-gl-satake-functor-exists
First proved or stated (we believe): Mirković, Vilonen (2007), Geometric Langlands duality and representations of algebraic groups over commutative rings; Gaitsgory (2007), On de Jong's conjecture.
See more: glc-i-construction-functor p.10
Convention: the chosen square root θ of the canonical bundle is given with the setting and does not enter further, the twist being by the square roots of the relative determinant; infinity-categories are quasicategories, and a Satake functor, with all its compatibilities, is one map of families. -/
theorem satakeFunctor_exists (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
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
  sorry

end LanglandsStatement

end
