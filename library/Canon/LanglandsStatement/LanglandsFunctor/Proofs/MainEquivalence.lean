import Canon.LanglandsStatement.LanglandsFunctor.Statements
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.LanglandsRetracts
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.NilpotentValues
import Canon.Lemmas.MainEquivalence.Top.Proofs.InvertibleUnits
import Canon.Lemmas.MainEquivalence.Top.Proofs.LanglandsEquivalence
import Canon.Lemmas.MainEquivalence.Top.Proofs.SatakeExistence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.Exists
import Canon.Lemmas.StatementNotions.RankOne

/-!
# The geometric Langlands equivalence, proved

The half-twisted crystals on the stack of bundles of a reductive group on a curve are equivalent to
the ind-coherent sheaves with nilpotent singular support on the stack of local systems of the dual
group.  The equivalence intertwines Hecke functors with evaluations and has the vacuum coefficient
as its global sections.

See more: Gaitsgory–Raskin and others, *Proof of the geometric Langlands conjecture I–V*.

## Main results

* `LanglandsStatement.mainEquivalence_proved`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  ClassicalLanglands HopfAlgebra DerivedGeometry InfinityCat

namespace LanglandsStatement

open SatakeTheory SatakeTheory.MainEquivalence SSet
open SatakeTheory.CoarseFunctor (IsVacuumCoefficient exists_hasLanglandsLaws)

attribute [local instance 2000] CommRing.Pic.instFreeOfSubsingleton
  AddMonoid.fg_of_addGroup_fg in
/-- **The geometric Langlands equivalence**, proved.

Route: Gaitsgory–Raskin and others, Proof of the geometric Langlands conjecture I–V.  The functor of
part I (1.4.6, 1.6.5) is given by `exists_hasLanglandsLaws` and lifted to ind-coherent sheaves by
`exists_langlandsEquivalence`; that compact crystals have bounded values (I, 1.6.2) is part of
`langlands_mem_supportedCoherent_univ`.  The last part takes from the others that the functor has a
left adjoint (III, 16.1.2), here `isRightAdjoint_map_of_hasLanglandsLaws`, and is conservative (IV,
1.5.5), in whose place stands here that it is bijective on maps to compact crystals
(`bijective_map_of_isCardinalCompact`), since what it kills has no Whittaker coefficients
(`killedAt_of_isZero_langlands`).  What remains is the unit of an algebra of sheaves on local
systems (III, 16.4.2): `isIso_unit_of_localSystemPoints`.  It is invertible at reducible local
systems (III, 17.1.2): `hasUnitAt_of_not_isIrreducible`.  At irreducible ones the algebra is a
vector bundle with a connection (IV, 3.1.8 and 4.2.5); here its invertibility is carried along
curves of irreducible local systems: `hasUnitAt_of_joinedByCurve`.  Part V reduces to simple, simply
connected groups (2.3.11): `hasInvertibleUnits_of_simple`.  It finds rank one from the topology of
the irreducible locus (4.3.2), of which `LocalSystemPoint.joinedByCurve` suffices here, and from the
codimension of the reducible one (5.3.5), replaced by `exists_isIrreducible_of_slice`.  For type A
it uses opers (IV, 4.5.5), here `hasUnitAt_of_isAnisotropic`; for curves of genus at most one see
`two_le_curveGenus`.

Departures: no localisation at the critical level, opers or Eisenstein series, and of chiral
algebras only the functions near finite subsets of the curve. Reducible local systems are reached by
a family of Whittaker coefficients that degenerates to a constant term, irreducible ones by
deformation, with first Chern classes on Hecke stacks for the constancy of the rank; in type A two
copies of a local system are exchanged inside a group of twice the rank. Nilpotent support and
essential surjectivity are proved directly (`langlands_mem_supportedCoherent`,
`exists_retract_langlands`). -/
theorem mainEquivalence_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : X.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.Pinning k H Λ)
    (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) (hdual : P.IsDual Pd) :
    (∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      let LS := localSystems X BG
      let C := Prestack.supportedCoherent LS (nilpotentSupport X Hd η)
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
        IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
          AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
      (∃ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
        IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S) ∧
      let B := bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      let T := ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      (∃ (L : StackLine B) (F : SchemeTorsor T X)
          (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
        IsDetLine L ∧ IsRhoTorsor P.toBorelTorus θ F ∧ IsExtensionCharacter P F χN ∧
          IsExponentialCrystal e ∧
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
            (F := F)).IsSmoothOfDimension d ∧
          ∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
            Nonempty (StackLine.Iso ((StackLine.constant _ V).tensor (StackLine.constant _ V))
              (StackLine.pullback (X := B) (bunUnipotentToBunGroup P.toBorelTorus X F) L))) ∧
      ∀ L : StackLine B,
        IsDetLine L →
        ∀ (F : SchemeTorsor T X)
          (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
          IsRhoTorsor P.toBorelTorus θ F → IsExtensionCharacter P F χN →
          IsExponentialCrystal e →
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
            (F := F)).IsSmoothOfDimension d →
          let N := bunUnipotentStack P.toBorelTorus X F
          let p : N.toBasedCategory ⥤ᵇ B.toBasedCategory :=
            bunUnipotentToBunGroup P.toBorelTorus X F
          ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
            (i : StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
              (L.pullback p)),
            let pStar : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh N.deRham :=
              (halfTwisted L).ι ≫
                Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootSection p i))
            let expChar := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χN)).app _ e
            (∃ coeff, IsTwistedCohomology pStar expChar (2 * d) coeff) ∧
            ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
              IsTwistedCohomology pStar expChar (2 * d) coeff →
              ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
                IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
                ∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
                  IsIndCompletion.{u} j → SSet.PreservesSmallColimits.{u} Ψ →
                  AreEquivalentFunctors (j ≫ Ψ) C.ι →
                  ∃ E : (halfTwisted L : SSet.{u + 1}) ⟶ I,
                    InfinityCat.IsEquivalence E ∧ IsLanglandsFunctor η S coeff (E ≫ Ψ :) := by
  refine LanglandsTheory.mainEquivalence_of_inputs k X θ hθ hθω H hG P Hd hGd Pd hdual
    (fun BG η hη => exists_isSatakeMap hG hGd
      ⟨⟨θ, StatementNotions.isInvertible_of_rank_one hθ⟩, hθω.some⟩ hdual hη) fun BG η hη => ?_
  dsimp only
  intro L hL F χ e d hF hχ he hd V _ i coeff hcoeff _ _ hcorep S hS
  obtain ⟨c, hc, hcL⟩ := exists_hasLanglandsLaws hG hGd hη hL hS hcorep
  have hv : IsVacuumCoefficient P θ coeff :=
    ⟨F, χ, e, d, V, inferInstance, i, hF, hχ, he, hd, hcoeff⟩
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  have : Algebra.Smooth k Hd := hGd.1
  have hunit := hasInvertibleUnits_all hG hGd hdual _ _ _ _ _ _ _ hθ hθω hη hL hS hv hc hcL
  have hff {y} (hy : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} y) :=
    bijective_map_of_isCardinalCompact hθω hG hGd hdual hη hL hS hv hcorep hc hcL hy hunit
  have h {x} (hx : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x) :=
    langlands_mem_supportedCoherent hθ hθω hG hGd hdual hη hL hS hv hc hcL hff hx
      (langlands_mem_supportedCoherent_univ hθω hG hGd hdual hη hL hS hv hcorep hc hcL hx hunit)
  exact exists_langlandsEquivalence hG hGd hη hL hc hcL (fun _ => h)
    (fun x _ _ hy => hff hy (hoObj x))
    fun _ => exists_retract_langlands hθω hG hGd hdual hη hL hv hcorep hS hc hcL hunit h

end LanglandsStatement

end
