import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.DeRhamLine.LineClauses
import Canon.Lemmas.DerivedGeometry.DeRhamLine.PointClause
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.LineLocalizations
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.LineUniversal
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.ToDeRham

/-!
# D-modules on the affine line and the Weyl algebra, from the equivalence

The clauses on the maps to de Rham prestacks, on the point and on the line follow once every map
from the derived infinity-category to the sections over the points of finite type, compatible
with the sections of connections, is an equivalence.

## Main results

* `DerivedGeometry.DeRhamLine.deRham_line_of_equivalence`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  CobordismGeneral.Localisation

namespace DerivedGeometry.DeRhamLine

open Prestack

/-- **D-modules on the affine line and the Weyl algebra**, from the equivalence out of the
derived infinity-category. -/
theorem deRham_line_of_equivalence (k : Type u) [Field k] [CharZero k]
    (hE : ∀ (L₀ : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶
        (InfinityCat.underlying (coCartesianSectionsProj (moduleFamilyProj k)
          (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) : SSet.{u + 1}))
      (E₀ : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ⟶
        (InfinityCat.underlying (coCartesianSectionsProj (moduleFamilyProj k)
          (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) : SSet.{u + 1})),
      (∀ e, nerveEdges (weylQuasiIsos k) e → SSet.IsInvertibleEdge _ (L₀.app _ e)) →
      AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
          (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
        (nerveMap (toWeylComplex k) ≫ L₀ ≫ (InfinityCat.underlying _).ι)
        (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ connectionSections k) →
      AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
          (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
        (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ≫ E₀ ≫
          (InfinityCat.underlying _).ι)
        (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫ L₀ ≫
          (InfinityCat.underlying _).ι) →
      InfinityCat.IsEquivalence E₀) :
    let ground : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
      ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
    let pt : Prestack k := Spec ((toAnimated k).app _ (algebraVertex ground))
    let line : Prestack k := Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))
    let δ := lineDerivation k
    let W := WeylAlgebra k (Fin 1)
    (∀ Y : Prestack k, (∃ q, IsToDeRham (Y := Y) q) ∧ ∀ q, IsToDeRham (Y := Y) q →
      IsSymMonFunctor (qcohProj (deRham Y)) (qcohProj Y) (pullback q)) ∧
    (∀ q₀, IsToDeRham (Y := pt) q₀ →
      IsEquivalence (pullback q₀ ≫ evaluation pt (Spec.dgIdentityPoint (algebraVertex ground)))) ∧
    ∀ q₀ q₁, IsToDeRham (Y := pt) q₀ → IsToDeRham (Y := line) q₁ →
      ∃ (V : nerve (SemifreeOperators ground.1) ⟶ DModTensor pt)
        (Λ : nerve (ConnectionTuples δ) ⟶ DModTensor line)
        (L : nerve (ChainComplex (ModuleCat.{u} W) ℤ) ⟶ DMod line)
        (E : derivedInfinityCategory (ModuleCat.{u} W) ⟶ DMod line)
        (π : line ⟶ pt),
        V ≫ qcohProj (deRham pt) = SemifreeOperators.toNFin ground.1 ∧
        AreNaturallyEquivalentOver (modProj _)
          (V ≫ pullback q₀ ≫ evaluation pt (Spec.dgIdentityPoint (algebraVertex ground)))
          (constantForms ground) ∧
        Λ ≫ qcohProj (deRham line) = ConnectionTuples.toNFin δ ∧
        IsLocalization Λ (ConnectionTuples.quasiIsos δ) ∧
        AreNaturallyEquivalentOver (modProj _)
          (Λ ≫ pullback q₁ ≫
            evaluation line (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))
          (nerveMap (ConnectionTuples.forget δ) ≫ constantForms (polynomialDGAlgebra k 1)) ∧
        AreNaturallyEquivalentOver (qcohProj (deRham line)) (V ≫ dmodPullback π)
          (nerveMap (constantConnections δ) ≫ Λ) ∧
        IsLocalization L
          {e | QuasiIso (show ComposableArrows (ChainComplex (ModuleCat.{u} W) ℤ) 1 from e).hom} ∧
        AreNaturallyEquivalentOver (qcohProj (deRham line))
          (nerveMap (toWeylComplex k) ≫ L ≫ (DMod line).ι)
          (nerveMap (ConnectionModule.single δ) ≫ Λ) ∧
        IsEquivalence E ∧
        AreNaturallyEquivalentOver (qcohProj (deRham line))
          (derivedOfFibrant (ModuleCat.{u} W) ≫ E ≫ (DMod line).ι)
          (nerveMap (IsFibrantComplex (ModuleCat.{u} W)).ι ≫ L ≫ (DMod line).ι) ∧
        ∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, qcohProj (deRham line), h⟩
          (L.app _ (ComposableArrows.mk₀
            ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
              (AffineDModule.structureSheaf k (Fin 1))))) := by
  intro ground pt line δ W
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hT := isEquivalence_toAnimated k
  refine ⟨fun Y => ⟨exists_isToDeRham Y,
      fun q _ => isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) q⟩,
    fun q₀ _ => isEquivalence_pullback_evaluation_ground hT q₀, fun q₀ q₁ _ hq₁ => ?_⟩
  obtain ⟨hΛ₀, L₀, hL₀, hL₀s, E₀, he, hE₀L⟩ := exists_lineLocalizations hE
  exact exists_lineClauses hT (isUniversalMapTo_linePrestack k) hΛ₀ L₀ hL₀ hL₀s E₀ he hE₀L q₀ q₁ hq₁

end DerivedGeometry.DeRhamLine
