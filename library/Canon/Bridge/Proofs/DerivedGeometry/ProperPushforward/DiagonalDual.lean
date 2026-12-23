import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalCoherent
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalDualisable
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.SchemeFibreProduct
import Canon.Lemmas.DerivedGeometry.QuasiCompactScheme.Proofs.SeparatedDiagonal

/-!
# The pushforward of the unit along the diagonal is dualisable

For a proper map to a point out of a classical smooth scheme almost of finite type the pushforward
of the unit along the diagonal is coherent, when proper pushforward keeps coherence, and coherent
sheaves on the square of such a scheme are dualisable (Gaitsgory–Rozenblyum, *A study in derived
algebraic geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.Prestack.isDualisable_selfDiagonal_unit`: the statement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- **The pushforward of a unit along the diagonal is dualisable.** -/
theorem isDualisable_selfDiagonal_unit
    (hcoh : ∀ (X Y : Prestack k) (f : X ⟶ Y), IsSchemeAlmostFiniteType X →
      IsSchemeAlmostFiniteType Y → IsProperMap f.hom → ∀ hX hY
      (fqc : (⟨(QCoh X : SSet.{u + 1}), hX⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(QCoh Y : SSet.{u + 1}), hY⟩),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) fqc) →
        ∀ x ∈ coherentObjects X, fqc.hom.app _ x ∈ coherentObjects Y)
    {X Y : Prestack k} (f : X ⟶ Y) (hf : IsProperMap f.hom) (hX : IsSchemeAlmostFiniteType X)
    (hY : IsSchemeAlmostFiniteType Y) (hpt : InfinityCat.IsEquivalence Y.proj)
    (hcl : IsClassical X)
    (hsm : ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
      (e : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀),
        IsUnderlyingScheme X.obj X₀ e ∧ AlgebraicGeometry.Smooth X₀.hom)
    (G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq (fibreProduct f f)))
    (adj : Nonempty (InfinityCat.Adjunction (qcatPullback hq (selfDiagonal f)) G))
    (z : (QCoh X : SSet.{u + 1}) _⦋0⦌) (hz : (qcohMonoidal hq X).IsUnitObject z) :
    InfinityCat.IsDualisable (qcohProj (fibreProduct f f)) (G.hom.app _ z) :=
  isDualisable_of_mem_coherentObjects_fibreProduct hpt f hX ⟨hcl, hsm⟩ hX.hasAffineDiagonal
    (mem_coherentObjects_selfDiagonal_unit hq hcoh f hf hX hcl
      (isSchemeAlmostFiniteType_fibreProduct hX hY hX hf hf).1 adj.some hz)

end DerivedGeometry.Prestack

end
