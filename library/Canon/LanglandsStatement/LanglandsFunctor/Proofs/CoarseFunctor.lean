import Canon.LanglandsStatement.LanglandsFunctor.Statements
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Main
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.Exists
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Proofs.Assembly
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.LanglandsFunctors

/-!
# The coarse Langlands functor, proved

Half-twisted crystals on the stack of bundles are compactly generated.  A functor to the sheaves on
the stack of local systems of the dual group intertwines Hecke functors with evaluations and has the
vacuum coefficient as its global sections.  It is unique, and sends compact objects to sheaves
bounded below.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main results

* `LanglandsStatement.coarseFunctor_proved`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  ClassicalLanglands HopfAlgebra DerivedGeometry InfinityCat

namespace LanglandsStatement

open SatakeTheory.CoarseFunctor

attribute [local instance 2000] CommRing.Pic.instFreeOfSubsingleton
  AddMonoid.fg_of_addGroup_fg in
/-- **The coarse Langlands functor and its boundedness**, proved.

Route: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I.  They quote that sheaves on
local systems embed fully faithfully in those over the Ran space (1.2.2) and act on crystals
(Theorem 1.2.4, from Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL₂,
Corollary 4.5.5), define the functor as the right adjoint of the action on the vacuum Poincaré
object (1.4), which is compact and determines it (1.4.6), and quote compact generation
(Drinfeld–Gaitsgory, Theorem 0.1.2).  The embedding is
`SatakeTheory.isFullyFaithful_evaluationEmbedding`, the compact object
`SatakeTheory.CoarseFunctor.coefficient_clauses`, compact generation
`SatakeTheory.CoarseFunctor.Joint.isCompactlyGenerated_halfTwisted`, and uniqueness
`SatakeTheory.CoarseFunctor.areEquivalentFunctors_of_hasLanglandsLaws`.

Departures: no action is constructed.  The vacuum Poincaré object turns each half-twisted crystal
into a sheaf over the Ran space, whose sections over framed local systems come from the local
systems (`SatakeTheory.CoarseFunctor.exists_systems`, in place of Corollary 4.5.5), and this gives the
functor (`SatakeTheory.CoarseFunctor.exists_hasLanglandsLaws`).  The source proves the boundedness,
Theorem 1.6.2, by a bound for compact crystals (Proposition 2.1.1, from Raskin, Theorem 3.4.1) and
one for the functor (Theorem 2.1.2, from Proposition 2.3.2, AGKRRV, Proposition 14.5.3, and
Faergeman–Raskin).  Here the maps from a compact crystal to the values of a representation at a
point have one bound for all representations
(`SatakeTheory.CoarseFunctor.hasBoundedMaps_actionAtPoint`), and such sheaves on local systems are
bounded below (`SatakeTheory.CoarseFunctor.isEventuallyCoconnective_of_boundedMaps`).  The square root
of the line on `Bun_N` (Corollary 1.3.4) comes from an atlas by an affine space, over which every
line is trivial (`SatakeTheory.CoarseFunctor.exists_generators_of_atlas`). -/
theorem coarseFunctor_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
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
      let LS := localSystems X BG
      let B := bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      let T := ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      (∃ (L : StackLine B) (F : SchemeTorsor T X)
          (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
        IsDetLine L ∧ IsRhoTorsor P.toBorelTorus θ.lineBundle.obj F ∧
          IsExtensionCharacter P F χN ∧ IsExponentialCrystal e ∧
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
            (F := F)).IsSmoothOfDimension d ∧
          ∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
            Nonempty (StackLine.Iso ((StackLine.constant _ V).tensor (StackLine.constant _ V))
              (StackLine.pullback (X := B) (bunUnipotentToBunGroup P.toBorelTorus X F) L))) ∧
      ∀ L : StackLine B,
        IsDetLine L →
        InfinityCat.IsCompactlyGenerated.{u} (halfTwisted L : SSet.{u + 1}) ∧
        ∀ (F : SchemeTorsor T X)
          (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
          IsRhoTorsor P.toBorelTorus θ.lineBundle.obj F → IsExtensionCharacter P F χN →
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
                (∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  SSet.PreservesSmallColimits.{u} c ∧ IsLanglandsFunctor η S coeff c) ∧
                (∀ c c' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  SSet.PreservesSmallColimits.{u} c → IsLanglandsFunctor η S coeff c →
                  SSet.PreservesSmallColimits.{u} c' → IsLanglandsFunctor η S coeff c' →
                  AreEquivalentFunctors c c') ∧
                ∀ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  SSet.PreservesSmallColimits.{u} c → IsLanglandsFunctor η S coeff c →
                  ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x →
                    SatakeTheory.IsEventuallyCoconnective (Prestack.connectiveSheaves LS)
                      (c.app _ x) := by
  have : Algebra.Smooth k Hd := hGd.1
  exact coarseFunctor_of_parts k X θ H hG P Hd hGd Pd hdual
    (Joint.isCompactlyGenerated_halfTwisted hG)
    fun BG η hη L hL coeff _ _ _ hcoeff S hS => ⟨exists_hasLanglandsLaws hG hGd hη hL hS hcoeff,
      fun c c' _ hc _ hc' => areEquivalentFunctors_of_hasLanglandsLaws hG hGd hη hS hcoeff hc hc',
      fun c hc' hc x hx => isEventuallyCoconnective_of_hasLanglandsLaws hG hGd hη hL hS hcoeff hc'
        hc hx⟩

end LanglandsStatement
