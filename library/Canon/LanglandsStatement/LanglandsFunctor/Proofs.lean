import Canon.LanglandsStatement.LanglandsFunctor.Statements
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TorusCharacters
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.KeptActions
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.HeckeLineKernel
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ActsAtPoints
import Canon.Lemmas.SatakeTheory.Tori.Proofs.AutomorphicEmbedding
import Canon.Lemmas.SatakeTheory.Tori.Proofs.FamilyOfValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.SpectralEmbedding
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TransformCoefficient

/-!
# Geometric Langlands for a torus, proved

The half-twisted crystals on the stack of bundles of a torus are the sheaves on the local systems of
the dual torus, through the product of Poincaré bundles over dual coordinates.  With tuples of
points the same kernel turns evaluation at a character into a Hecke modification, so the family over
the sources of a Satake functor maps to the spectral family.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.5.

## Main results

* `LanglandsStatement.langlandsForTori_proved`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  ClassicalLanglands HopfAlgebra DerivedGeometry InfinityCat

namespace LanglandsStatement

open SatakeTheory SatakeTheory.Tori LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack
  LanglandsTheory.ModuleLabels

attribute [local instance 2000] CommRing.Pic.instFreeOfSubsingleton
  AddMonoid.fg_of_addGroup_fg in
/-- **Geometric Langlands for a torus**, proved.

Route: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, 1.5, quote the enhanced
Fourier–Mukai equivalence as known, identify it with the Langlands functor by unwinding the
definitions, and note that nilpotent support is the zero section.  The equivalence of rank one is
`SatakeTheory.Tori.exists_rankOneKernel`, and dual bases of the characters give that of the torus,
`SatakeTheory.Tori.exists_torusEquivalence`.  The support is treated in
`SatakeTheory.Tori.isIndCompletion_nilpotentSupport`.  With tuples of points the same kernel turns
the action of the colour of a character into the product with this character at a point
(`SatakeTheory.Tori.exists_actsAtPoints`).

Departures: no composites of functors are compared.  By
`SatakeTheory.Tori.langlandsForTori_of_familyMap` it is enough to map the family of half-twisted
crystals, with the sources of the Satake functor as colours, to the family of sheaves on local
systems, over one operad.  Both families map to the sections of colours, a module going to the
universal colours whose values have an arrow to it (`SatakeTheory.Tori.exists_automorphicEmbedding`,
`SatakeTheory.exists_spectralEmbedding`).  These maps keep the operations: it is enough to treat the
action of one colour (`SatakeTheory.Tori.isCoCartesianEdge_map_satakeFamily_of_actOn`,
`SatakeTheory.isCoCartesianEdge_map_spectralFamily_of_actOn`), on crystals twisted by characters,
which generate (`SatakeTheory.Tori.keeps_actOn_satakeFamily`,
`SatakeTheory.Tori.keeps_actOn_spectralFamily`).  The second map is fully faithful, and both have the
same values at characters, so the first one factors through it
(`SatakeTheory.Tori.exists_familyMap_of_values`).  The vacuum coefficient is read off at the trivial
bundle (`SatakeTheory.Tori.exists_coefficient_of_tupleTransform`). -/
theorem langlandsForTori_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : X.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.Pinning k H Λ)
    (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) (hdual : P.IsDual Pd)
    (hT : Function.Injective P.torus) :
    (∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      let LS := localSystems X BG
      let C := Prestack.supportedCoherent LS (nilpotentSupport X Hd η)
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
        IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
          AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
      (∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
        IsIndCompletion.{u} j → SSet.PreservesSmallColimits.{u} Ψ →
          AreEquivalentFunctors (j ≫ Ψ) C.ι → InfinityCat.IsEquivalence Ψ) ∧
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
                ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  InfinityCat.IsEquivalence c ∧ IsLanglandsFunctor η S coeff c := by
  refine langlandsForTori_of_familyMap k X θ hθ hθω H hG P Hd hGd Pd hdual hT
    fun BG η hη L hL F hF V _ i => ?_
  have hTd : Function.Injective Pd.toBorelTorus.torus :=
    hdual.injective_torus (BorelTorus.roots_eq_empty_of_injective hT) hGd
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : Coalgebra.IsCocomm k H := isCocomm_of_injective hT
  let b := Module.finBasis ℤ Λ
  let ed := torusCoordinates hTd b.dualBasis
  have hW := SatakeTheory.Tori.isPerfectArtinStack_localSystems X hη ed
  have heP := LanglandsTheory.Sections.isEquivalence_fromComplexes (k := k)
  have heB := SpectralFibre.isEquivalence_fromSheaves X BG
  obtain ⟨Γ, ⟨adj⟩⟩ := Prestack.exists_adjunction_underlyingPullback
    (isCoCartesianFamily_moduleFamilyProj k) exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange
    (Prestack.toPoint (localSystems X BG)) heB.1 heP.1 hW
    (Prestack.isPerfectArtinStack_pointPrestack k)
  obtain ⟨coeff, d, hcoeff, -, -⟩ := exists_equivalence_dualTorus hq hT hTd hη hL hF i adj
  obtain ⟨t⟩ := nonempty_iso_trivial_of_isDetLine hL
  obtain ⟨χ, hχt⟩ := exists_runScalar_eq.{u, u + 1} hG t
  have hχ : IsDetRatio χ := ⟨hL⟩
  refine ⟨coeff, hcoeff, χ, hχ, fun S hS => ?_⟩
  -- the characters of the dual torus
  obtain ⟨Z, ζ, M, O, m, Q, hζ, hM, hO, hm, hm', hQ, hW₁, hQ', hM₁⟩ := exists_heckeLineKernel hq X
  choose f hf using fun j => exists_inducedMap hη hζ (coordinate ed j)
  obtain ⟨g, hg, -⟩ := hM.1.exists_sheafClass_zpow
  obtain ⟨ψ, hψ₀, hψ, hψc⟩ := exists_torusCharacters hζ hM hg hη ed hf b.dualBasis
  -- the two embeddings
  obtain ⟨κ, D', hκ, hD', hDe', hact⟩ := exists_actsAtPoints (hχ := hχ) hG hη hT hTd t hχt hS hζ
    hM hM₁ hO hm hm' hQ hW₁ hQ' b hf hg hψ₀
  obtain ⟨D, YA, hDD', hD, hDc, hDe, hV⟩ :=
    exists_automorphicEmbedding hG hGd hη hS hW hD' hDe' hact
  obtain ⟨x₀⟩ := LanglandsSpectral.RK1.nonempty_rationalPoint X
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨YB, hff, hVB⟩ := exists_spectralEmbedding x₀ hη hW
  -- coCartesian edges
  have hkA := keeps_actOn_satakeFamily hη hGd ed hψ hG (hS := hS.1) hact hDe' hD hDe hV
  have hkB := keeps_actOn_spectralFamily hη hGd ed hψ
    (HasRestrictionValues.hasCharacterValues (isEquivalence_fromTupleSheaves X BG) hVB)
  have hYA := fun e => isCoCartesianEdge_map_satakeFamily_of_actOn (hS := hS.1)
    (leftFibrations_chains (X := X) hG).1
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) hact hDe' YA hkA
    (e := e)
  have hYB := fun e => isCoCartesianEdge_map_spectralFamily_of_actOn YB hkB (e := e)
  -- the coefficient
  obtain ⟨d, hd, hdD, hdc⟩ := exists_coefficient_of_tupleTransform
    ((leftFibrations_chains (X := X) hG).2 L χ hχ) t hW hκ (hD' 0) (hDe' 0) hT hF i hcoeff adj
  refine exists_familyMap_of_values hG hGd hη hT hTd hL hS hζ hO hm hm' hQ hW₁ hQ' b hf hg hψ₀ hψ
    hψc hD hDc hDe hV hff hVB hYA hYB hd ?_ adj hdc
  exact (congrArg (AreNaturallyEquivalent _) ((Category.assoc _ _ _).trans
    (congrArg (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ ·) (hDD' 0)))).mpr hdD

end LanglandsStatement
