import Canon.InfinityCat.DerivedCategory
import Canon.InfinityCat.Localization
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConstantFamilyPullback
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ForgetClause
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TautEdge
import Canon.Lemmas.DerivedGeometry.DeRhamLine.UnitClause
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence

/-!
# The clauses for D-modules on the line from sections over the points of finite type

Restriction of D-modules on the line to the points of finite type is an equivalence over pointed
finite sets.  So when the tuples of connections localise onto the sections over these points, and
complexes over the Weyl algebra and their derived infinity-category onto the underlying sections,
the inverse of restriction gives the same for D-modules on the line, with the compatibilities
with forgetting, with constant connections and with the unit.

## Main results

* `DerivedGeometry.DeRhamLine.exists_lineClauses`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.DeRhamLine

open Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **The clauses on the line**, from localisations onto sections over the points of finite
type. -/
theorem exists_lineClauses (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hU : IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (restrictedPoints.point (deRham (linePrestack k)) (finiteTypeEmbedding k))
          (restrictedPoints.point_proj _ _) :
        Over.mk (restrictedPoints.base (deRham (linePrestack k)) (finiteTypeEmbedding k) ≫
            finiteTypeEmbedding k) ⟶ Over.mk (deRham (linePrestack k)).proj))
    (hΛ₀ : InfinityCat.IsLocalization (connectionSections k)
      (ConnectionTuples.quasiIsos (lineDerivation k)))
    (L₀ : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶
      (InfinityCat.underlying (coCartesianSectionsProj (moduleFamilyProj k)
        (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) : SSet.{u + 1}))
    (hL₀ : InfinityCat.IsLocalization L₀ {e | QuasiIso (show ComposableArrows
      (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) 1 from e).hom})
    (hL₀s : AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
        (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
      (nerveMap (toWeylComplex k) ≫ L₀ ≫ (InfinityCat.underlying _).ι)
      (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ connectionSections k))
    (E₀ : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ⟶
      (InfinityCat.underlying (coCartesianSectionsProj (moduleFamilyProj k)
        (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) : SSet.{u + 1}))
    (hE₀ : InfinityCat.IsEquivalence E₀)
    (hE₀L : AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
        (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
      (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ≫ E₀ ≫
        (InfinityCat.underlying _).ι)
      (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫ L₀ ≫
        (InfinityCat.underlying _).ι))
    (q₀ : Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))) ⟶
      deRham (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))))
    (q₁ : linePrestack k ⟶ deRham (linePrestack k)) (hq₁ : IsToDeRham q₁) :
    ∃ (V : nerve (SemifreeOperators (groundSemifree k).1) ⟶
        DModTensor (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))))
      (Λ : nerve (ConnectionTuples (lineDerivation k)) ⟶ DModTensor (linePrestack k))
      (L : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶
        DMod (linePrestack k))
      (E : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ⟶
        DMod (linePrestack k))
      (π : linePrestack k ⟶ Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))),
      V ≫ qcohProj (deRham (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))) =
        SemifreeOperators.toNFin (groundSemifree k).1 ∧
      AreNaturallyEquivalentOver (modProj _)
        (V ≫ pullback q₀ ≫ evaluation (Spec ((toAnimated k).app _
            (algebraVertex (groundSemifree k))))
          (Spec.dgIdentityPoint (algebraVertex (groundSemifree k))))
        (constantForms (groundSemifree k)) ∧
      Λ ≫ qcohProj (deRham (linePrestack k)) = ConnectionTuples.toNFin (lineDerivation k) ∧
      InfinityCat.IsLocalization Λ (ConnectionTuples.quasiIsos (lineDerivation k)) ∧
      AreNaturallyEquivalentOver (modProj _)
        (Λ ≫ pullback q₁ ≫ evaluation (linePrestack k)
          (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))
        (nerveMap (ConnectionTuples.forget (lineDerivation k)) ≫
          constantForms (polynomialDGAlgebra k 1)) ∧
      AreNaturallyEquivalentOver (qcohProj (deRham (linePrestack k))) (V ≫ dmodPullback π)
        (nerveMap (constantConnections (lineDerivation k)) ≫ Λ) ∧
      InfinityCat.IsLocalization L {e | QuasiIso (show ComposableArrows
        (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) 1 from e).hom} ∧
      AreNaturallyEquivalentOver (qcohProj (deRham (linePrestack k)))
        (nerveMap (toWeylComplex k) ≫ L ≫ (DMod (linePrestack k)).ι)
        (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ Λ) ∧
      InfinityCat.IsEquivalence E ∧
      AreNaturallyEquivalentOver (qcohProj (deRham (linePrestack k)))
        (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ≫ E ≫
          (DMod (linePrestack k)).ι)
        (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫ L ≫
          (DMod (linePrestack k)).ι) ∧
      ∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject
        ⟨_, qcohProj (deRham (linePrestack k)), h⟩
        (L.app _ (ComposableArrows.mk₀
          ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
            (AffineDModule.structureSheaf k (Fin 1))))) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have hfam := hq.isCoCartesianFibration_familiesProj
    (g := finitePointsMap k ▷ InfinityCat.NFin.{u + 1})
  have hp : IsCoCartesianFibration (qcohProj (deRham (linePrestack k))) :=
    hq.isCoCartesianFibration_familiesProj
  have := hfam.1
  have : InnerFibration (qcohProj (deRham (linePrestack k))) := hp.1
  obtain ⟨ι, hι, hre, hedge⟩ := exists_finitePointsSections_tautEdge k hT hU
  obtain ⟨e, he⟩ := hedge q₁ hq₁
  let res : (DModTensor (linePrestack k) : SSet.{u + 1}) ⟶
      coCartesianSections (moduleFamilyProj k) (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}) :=
    coCartesianSectionsRestrict (moduleFamilyProj k)
      (dgPoints.algebra (deRham (linePrestack k)) ▷ InfinityCat.NFin.{u + 1}) ι ≫
        Subcomplex.homOfLE (le_of_eq (congrArg (coCartesianSections (moduleFamilyProj k))
          (by rw [← comp_whiskerRight, hι] :
            ι ▷ InfinityCat.NFin.{u + 1} ≫
                dgPoints.algebra (deRham (linePrestack k)) ▷ InfinityCat.NFin.{u + 1} =
              finitePointsMap k ▷ InfinityCat.NFin.{u + 1})))
  have hres : res ≫ (coCartesianSections (moduleFamilyProj k)
        (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})).ι =
      (DModTensor (linePrestack k)).ι ≫ (MonoidalClosed.pre ι).app (moduleFamily k) ▷ _ :=
    (Category.assoc _ _ _).trans ((congrArg (coCartesianSectionsRestrict _ _ _ ≫ ·)
      (Subcomplex.homOfLE_ι _)).trans (Subcomplex.lift_ι _ _))
  have hresp : res ≫ coCartesianSectionsProj (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}) = qcohProj (deRham (linePrestack k)) :=
    comp_proj_of_restriction
      (g := dgPoints.algebra (deRham (linePrestack k)) ▷ InfinityCat.NFin.{u + 1}) hres
  have : Quasicategory (DModTensor (linePrestack k) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (qcohProj (deRham (linePrestack k)))
  have : Quasicategory (coCartesianSections (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration
      (coCartesianSectionsProj (moduleFamilyProj k) (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
  have hover : IsEquivalenceOver (qcohProj (deRham (linePrestack k)))
      (coCartesianSectionsProj (moduleFamilyProj k) (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
      res :=
    InfinityCat.IsEquivalence.isEquivalenceOver hre hp hfam hresp
  obtain ⟨-, g, hg, h₁, h₂⟩ := id hover
  have hover' : IsEquivalenceOver (coCartesianSectionsProj (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) (qcohProj (deRham (linePrestack k))) g :=
    ⟨hg, res, hresp, CatTransfer.areNaturallyEquivalentOver_symm hfam h₂,
      CatTransfer.areNaturallyEquivalentOver_symm hp h₁⟩
  have hgeq : InfinityCat.IsEquivalence g := hover'.isEquivalence
  have hu : InfinityCat.IsEquivalence (InfinityCat.underlyingMap g hg) :=
    hover'.isEquivalence_underlyingMap
  let Λ := connectionSections k ≫ g
  have hΛ : Λ ≫ qcohProj (deRham (linePrestack k)) =
      ConnectionTuples.toNFin (lineDerivation k) :=
    (Category.assoc _ _ _).trans ((congrArg (connectionSections k ≫ ·) hg).trans
      (connectionSections_proj k))
  have hΛres : AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) (Λ ≫ res) (connectionSections k) := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left (connectionSections k) h₂
    rwa [Category.comp_id, ← Category.assoc] at h
  obtain ⟨π⟩ := nonempty_hom_spec_ground hT (linePrestack k)
  obtain ⟨V, hV, hVc, hVπ⟩ :=
    exists_dmodPullback_constantConnections hT q₀ π ι hι res hres hre
  have hLι : (L₀ ≫ InfinityCat.underlyingMap g hg) ≫ (DMod (linePrestack k)).ι =
      (L₀ ≫ (InfinityCat.underlying _).ι) ≫ g :=
    (Category.assoc _ _ _).trans ((congrArg (L₀ ≫ ·) (InfinityCat.underlyingMap_ι g hg)).trans
      (Category.assoc _ _ _).symm)
  have hEι : (E₀ ≫ InfinityCat.underlyingMap g hg) ≫ (DMod (linePrestack k)).ι =
      (E₀ ≫ (InfinityCat.underlying _).ι) ≫ g :=
    (Category.assoc _ _ _).trans ((congrArg (E₀ ≫ ·) (InfinityCat.underlyingMap_ι g hg)).trans
      (Category.assoc _ _ _).symm)
  have hLs : AreNaturallyEquivalentOver (qcohProj (deRham (linePrestack k)))
      (nerveMap (toWeylComplex k) ≫ (L₀ ≫ InfinityCat.underlyingMap g hg) ≫
        (DMod (linePrestack k)).ι)
      (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ Λ) := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_right
      (r := qcohProj (deRham (linePrestack k))) g hg hL₀s
    simp only [Category.assoc] at h
    rw [hLι, Category.assoc]
    exact h
  refine ⟨V, Λ, L₀ ≫ InfinityCat.underlyingMap g hg, E₀ ≫ InfinityCat.underlyingMap g hg, π, hV,
    hVc, hΛ,
    CatTransfer.isLocalization_comp_isEquivalence hΛ₀ hgeq,
    areNaturallyEquivalentOver_forget_of_restrict q₁ ι res hres e he Λ hΛ hΛres, hVπ Λ hΛres,
    CatTransfer.isLocalization_comp_isEquivalence hL₀ hu, hLs, hE₀.comp hu, ?_, ?_⟩
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_right
      (r := qcohProj (deRham (linePrestack k))) g hg hE₀L
    simp only [Category.assoc] at h
    rw [hLι, hEι]
    simp only [Category.assoc]
    exact h
  · exact exists_isUnitObject_structureSheaf Λ (isUnitVertex_unitTuple res hresp hre Λ hΛ hΛres)
      _ hLs

end DerivedGeometry.DeRhamLine
