import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalColours
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualPushforward
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Diagonal

/-!
# The pushforward of the unit along the diagonal is coherent

Let `f : X ⟶ Y` be a proper map of schemes almost of finite type with `X` classical and with
`fibreProduct f f` such a scheme.  The diagonal is then proper and the unit of `X` is perfect, so
coherent; hence, when proper pushforward keeps coherence, the pushforward of the unit along the
diagonal is coherent (Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.Prestack.mem_coherentObjects_of_isUnitObject`: units are coherent.
* `DerivedGeometry.Prestack.mem_coherentObjects_selfDiagonal_unit`: the pushforward.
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
/-- **On a classical scheme almost of finite type unit objects are coherent.** -/
theorem mem_coherentObjects_of_isUnitObject {X : Prestack k} (hX : IsSchemeAlmostFiniteType X)
    (hcl : IsClassical X)
    {z : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (hz : (qcohMonoidal hq X).IsUnitObject z) : z ∈ coherentObjects X := by
  obtain ⟨i⟩ := nonempty_objColour_iso_unit (C := qcohMonoidal hq X) hz
  refine mem_coherentObjects_of_isPerfectObject hX hcl (isPerfectObject_of_isDualisable X
    ((isDualisable_iff_exactPairing (C := qcohMonoidal hq X)).2 ⟨𝟙_ _, ⟨?_⟩⟩))
  exact exactPairingCongrLeft i

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- **The pushforward of a unit along the diagonal of a proper map is coherent**, when proper
pushforward keeps coherence. -/
theorem mem_coherentObjects_selfDiagonal_unit
    (hcoh : ∀ (X Y : Prestack k) (f : X ⟶ Y), IsSchemeAlmostFiniteType X →
      IsSchemeAlmostFiniteType Y → IsProperMap f.hom → ∀ hX hY
      (fqc : (⟨(QCoh X : SSet.{u + 1}), hX⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(QCoh Y : SSet.{u + 1}), hY⟩),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) fqc) →
        ∀ x ∈ coherentObjects X, fqc.hom.app _ x ∈ coherentObjects Y)
    {X Y : Prestack k} (f : X ⟶ Y) (hf : IsProperMap f.hom) (hX : IsSchemeAlmostFiniteType X)
    (hcl : IsClassical X)
    (hT : IsSchemeAlmostFiniteType (fibreProduct f f))
    {G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq (fibreProduct f f))}
    (adj : InfinityCat.Adjunction (qcatPullback hq (selfDiagonal f)) G)
    {z : (QCoh X : SSet.{u + 1}) _⦋0⦌} (hz : (qcohMonoidal hq X).IsUnitObject z) :
    G.hom.app _ z ∈ coherentObjects (fibreProduct f f) :=
  hcoh X _ (selfDiagonal f) hX hT (isProperMap_diagonal hf (selfDiagonal f)
    (fibreProduct.lift_fst _ _ _) (fibreProduct.lift_snd _ _ _)) _ _ G ⟨adj⟩ z
    (mem_coherentObjects_of_isUnitObject hq hX hcl hz)

end DerivedGeometry.Prestack

end
