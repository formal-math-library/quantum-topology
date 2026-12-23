import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SuspensionOfSpaces
import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.UniversalArrows
import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassifyingFunctor
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SphereUnique
import Canon.Lemmas.InfinityCat.Filtered.IndLeftExact
import Canon.Lemmas.InfinityCat.PrRLimits.RightMapPullback
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.UnderObjectsSlice
import Canon.Lemmas.FurtherNotions.MappingSpectrum.CorepresentedExact

/-!
# Chains and cochains with coefficients in an object of an infinity-category

Let `c` be an object of an infinity-category `D`. If `D` has small colimits, the functor of maps
out of `c` has a left adjoint, which takes a space `X` to the colimit of the constant diagram `c` on
`X`: the chains on `X`. If `D` has small limits, the functor of maps into `c` has an adjoint, which
takes `X` to the limit of that diagram: the cochains.

## Main results

* `ComplementaryLemmas.CochainAlgebras.exists_isColimitExtensionOfPoint`: chains.
* `ComplementaryLemmas.CochainAlgebras.exists_isUnitTransformation_mapsInto`: cochains.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityFoundations FoundationalLemmas.SigmaInfinity FurtherNotions.MappingSpectrum

noncomputable section

namespace ComplementaryLemmas.CochainAlgebras

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {D : SSet.{w + 1}} [Quasicategory D]

/-- An initial element of a functor to spaces gives a universal arrow from the point. -/
theorem exists_isUniversalArrow (G : D ⟶ infinityCategoryOfSpaces.{w})
    {z : (classifiedFibration G) _⦋0⦌} (hz : IsStronglyInitial z) :
    ∃ e : Edge kanComplexNerve.point.{w} (G.app _ ((classifiedFibration.proj G).app _ z)),
      IsUniversalArrow G e := by
  obtain ⟨Φ, hΦ, h⟩ := underObjects.exists_isIso_pullback_altSlice G kanComplexNerve.point.{w}
  let s := Limits.pullbackSymmetry (altSlice.forget (SSet.const kanComplexNerve.point.{w} :
    (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})) G
  have hs : (Φ ≫ s.hom) ≫ classifiedFibration.proj G = underObjects.base G _ :=
    (Category.assoc _ _ _).trans
      ((congrArg (Φ ≫ ·) (Limits.pullbackSymmetry_hom_comp_fst _ _)).trans h)
  obtain ⟨d, e, he⟩ := underObjects.exists_ofEdge_eq ((inv (Φ ≫ s.hom)).app _ z)
  have hz' : (Φ ≫ s.hom).app _ (underObjects.ofEdge e) = z := by
    rw [he]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id (Φ ≫ s.hom)) _) z
  obtain rfl : (classifiedFibration.proj G).app _ z = d :=
    (congrArg ((classifiedFibration.proj G).app _) hz').symm.trans
      ((congrArg (fun φ => φ.app _ (underObjects.ofEdge e)) hs).trans (underObjects.base_ofEdge e))
  refine ⟨e, underObjects.isUniversalArrow_of_isStronglyInitial ?_⟩
  rw [← isStronglyInitial_app_iff_of_isIso (Φ ≫ s.hom), hz']
  exact hz

/-- Every space is the colimit of a small constant diagram at the point. -/
theorem exists_isColimitCocone_const_point (x : infinityCategoryOfSpaces.{w} _⦋0⦌) :
    ∃ (K : SSet.{w + 1}) (h : K ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w}), (∀ n, Small.{w} (K.obj n)) ∧
      ι₀ ≫ h = SSet.const kanComplexNerve.point.{w} ∧ InfinityCat.IsColimitCocone h x := by
  obtain ⟨hW, Φ, E, hE, hΦ, hP, ⟨i⟩⟩ := exists_universe_equivalence.{w}
  obtain ⟨-, -, Ψ, -, hΨ⟩ := id hΦ
  obtain ⟨K, c, hK, hc₀, hc⟩ := exists_isColimitCocone_universe (hE := hE) hP (Ψ.app _ x)
  have hΦc := (preservesSmallColimits_iff Φ).1 hΦ.preservesSmallColimits K hK c _ hc
  obtain ⟨j⟩ := vertexIso_app_of_areNaturallyEquivalent hΨ x
  obtain ⟨e, he⟩ := InfinityCat.exists_isInvertibleEdge_of_iso i
  obtain ⟨d, hd⟩ := InfinityCat.exists_isInvertibleEdge_of_iso j
  obtain ⟨h, h₀, hh⟩ := hΦc.exists_of_invertible_edge d hd
  obtain ⟨h', h₀', hh'⟩ := hh.exists_of_areNaturallyEquivalent_of_apex
    (p' := SSet.const kanComplexNerve.point.{w}) (by
      rw [h₀, ← Category.assoc, hc₀, const_comp]
      exact areNaturallyEquivalent_const_of_edge e he)
  exact ⟨K, h', hK, h₀', hh'⟩

/-- **Corepresented functors have left adjoints.** Let `D` have small colimits, and let `R` be a
functor to spaces with a universal arrow from the point to `R c`. There is a left adjoint to `R`; it
preserves small colimits and takes the point to `c`. -/
theorem exists_isLeftAdjoint_of_isUniversalArrow
    (hD : ∀ K : SSet.{w + 1}, (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K D)
    {R : D ⟶ infinityCategoryOfSpaces.{w}} {c : D _⦋0⦌}
    {a : Edge kanComplexNerve.point.{w} (R.app _ c)} (ha : IsUniversalArrow R a) :
    ∃ F : infinityCategoryOfSpaces.{w} ⟶ D, IsLeftAdjoint F R ∧ IsColimitExtensionOfPoint F c := by
  obtain ⟨F, hF⟩ := exists_isLeftAdjoint_of_underObjects
    (C := ⟨infinityCategoryOfSpaces.{w}, inferInstance⟩) (D := ⟨D, inferInstance⟩)
    (ObjectProperty.homMk R) fun x => by
      obtain ⟨K, h, hK, h₀, hh⟩ := exists_isColimitCocone_const_point x
      exact exists_isStronglyInitial_underObjects h₀ hh (hD K hK)
        (underObjects.isStronglyInitial_of_isUniversalArrow ha)
  have hF' : IsLeftAdjoint F.hom R := hF
  obtain ⟨u, -, -, hu⟩ := id hF'
  obtain ⟨b, -, hb⟩ := hu kanComplexNerve.point.{w}
  exact ⟨F.hom, hF', preservesSmallColimits_of_isLeftAdjoint hF',
    vertexIso_of_isUniversalArrow hb ha⟩

/-- **Chains.** In an infinity-category with small colimits there is for each object `c` a functor
on spaces that preserves small colimits and takes the point to `c`. It is left adjoint to the
functor of maps out of `c`. -/
theorem exists_isColimitExtensionOfPoint (hD : HasSmallColimits.{w} D) (hD' : HasSmallFillers.{w} D)
    (c : D _⦋0⦌) :
    ∃ (F : infinityCategoryOfSpaces.{w} ⟶ D) (R : D ⟶ infinityCategoryOfSpaces.{w}),
      IsColimitExtensionOfPoint F c ∧ IsLeftAdjoint F R ∧ IsClassifiedBySpaces
        (altSlice.forget (SSet.const c : (Δ[0] : SSet.{w + 1}) ⟶ D)) R := by
  obtain ⟨R, hR⟩ := LeftFibration.exists_isClassifiedBySpaces_forget hD' c
  obtain ⟨h, hi⟩ := SatakeTheory.ClassifiedFibration.isStronglyInitial_id c
  obtain ⟨v, hv, hv'⟩ := exists_isStronglyInitial_of_isClassifiedBySpaces hR hi
  obtain ⟨a, ha⟩ := exists_isUniversalArrow R hv'
  obtain ⟨F, hF, hFc⟩ := exists_isLeftAdjoint_of_isUniversalArrow
    (fun K hK => hasColimitsOfShape_of_isCocomplete hD hK) ha
  exact ⟨F, R, (hv.trans h) ▸ hFc, hF, hR⟩

/-- **Cochains.** In an infinity-category with small limits the functor of maps into an object `e`
has an adjoint `X ↦ lim_X e`, with unit maps `X ⟶ Map(lim_X e, e)`. -/
theorem exists_isUnitTransformation_mapsInto (hD : HasSmallLimits.{w} D)
    {m : D.op ⊗ D ⟶ infinityCategoryOfSpaces.{w}}
    (hm : IsClassifiedBySpaces (SSet.twistedDiagonal D) m) (e : D _⦋0⦌) :
    ∃ (c : infinityCategoryOfSpaces.{w}.op ⟶ D)
      (η : infinityCategoryOfSpaces.{w} ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w}),
      IsUnitTransformation
        (opFunctorCompOpFunctorIso.inv.app infinityCategoryOfSpaces.{w} ≫ opFunctor.map c)
        (lift (𝟙 D.op) (SSet.const e) ≫ m) η := by
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have h := IsPullback.of_hasPullback D.twistedDiagonal (lift (𝟙 D.op) (SSet.const e))
  obtain ⟨v, -, hv⟩ := exists_isStronglyInitial_target e h
  obtain ⟨v', -, hv'⟩ := exists_isStronglyInitial_of_isClassifiedBySpaces
    (isClassifiedBySpaces_comp hm h) hv
  obtain ⟨a, ha⟩ := exists_isUniversalArrow _ hv'
  obtain ⟨L, ⟨η, hη⟩, -⟩ := exists_isLeftAdjoint_of_isUniversalArrow
    (fun K hK => hD.hasColimitsOfShape_op hK) ha
  refine ⟨opFunctor.map L ≫ opFunctorCompOpFunctorIso.hom.app D, η, ?_⟩
  have e : opFunctorCompOpFunctorIso.inv.app infinityCategoryOfSpaces.{w} ≫
      opFunctor.map (opFunctor.map L ≫ opFunctorCompOpFunctorIso.hom.app D) = L := by
    ext n x
    rfl
  exact (congrArg (fun F => IsUnitTransformation F _ η) e).mpr hη

end ComplementaryLemmas.CochainAlgebras
