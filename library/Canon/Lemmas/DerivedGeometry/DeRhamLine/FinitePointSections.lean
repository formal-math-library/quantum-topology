import Canon.DerivedGeometry.DG.LineConnection
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ClassifiedPoints
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.SectionsOfUniversal

/-!
# D-modules on the line as sections over the points of finite type

The points of finite type with their resolved algebras are dg points of the de Rham prestack of
the line, the point `k[X]` being the image of the identity point, and if the de Rham prestack
receives universally its points over algebras of finite type, restriction to them is an
equivalence on coCartesian sections of the family of modules.

## Main results

* `DerivedGeometry.DeRhamLine.exists_finitePointsSections`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet
  InfinityCat

namespace DerivedGeometry.DeRhamLine

open Prestack animatedAlgebras

variable (k : Type u) [Field k] [CharZero k]

/-- The line over `k`, as the affine prestack of the polynomial algebra. -/
abbrev linePrestack : Prestack k :=
  Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))

/-- The resolved algebras of the points of finite type are the resolutions of their algebras. -/
theorem nerveMap_resolvedPoints_eq :
    nerveMap (finitePointsToAlgebras k ⋙ (finiteTypeAlgebras k).ι) ≫ resolvedPoints k =
      finitePointsMap k := by
  have h : (finitePointsToAlgebras k ⋙ (finiteTypeAlgebras k).ι) ⋙ resolvedSemifree k =
      (finitePoints k).ι ⋙ pointsModel k ⋙ algebraConstantForms k :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Subtype.ext (by rfl))
  exact congrArg (fun F => nerveMap F ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj) h

/-- The natural equivalence of the discrete and the resolved algebras at the points of finite
type. -/
theorem areNaturallyEquivalent_finitePointsMap :
    AreNaturallyEquivalent (nerveMap (finitePointsToAlgebras k) ≫ finiteTypeEmbedding k)
      (finitePointsMap k ≫ toAnimated k) := by
  have := animatedAlgebras.quasicategory k
  rw [← nerveMap_resolvedPoints_eq k, Category.assoc]
  exact ((areNaturallyEquivalent_resolvedPoints_toAnimated k).comp_left
    (nerveMap (finitePointsToAlgebras k ⋙ (finiteTypeAlgebras k).ι))).symm

variable {k}

/-- The restriction of coCartesian sections to a model of the universal points is an
equivalence. -/
theorem isEquivalence_restrict_of_model (hT : InfinityCat.IsEquivalence (toAnimated k))
    {Y : Prestack k} {K N : SSet.{u + 1}} {i : N ⟶ animatedAlgebras k}
    (hU : IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (restrictedPoints.point Y i) (restrictedPoints.point_proj _ _) :
        Over.mk (restrictedPoints.base Y i ≫ i) ⟶ Over.mk Y.proj))
    {θ : K ⟶ (restrictedPoints Y i : SSet.{u + 1})} (hθ : InfinityCat.IsEquivalence θ)
    {a : K ⟶ (dgPoints Y : SSet.{u + 1})}
    (h : AreNaturallyEquivalent (θ ≫ restrictedPoints.point Y i) (a ≫ (dgPoints Y).ι ≫ fst _ _)) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1}) a) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨hDG, -, -⟩ := id hT
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensorObj _ _
  have := isEquivalence_coCartesianSectionsRestrict_of_isUniversalMapTo_model
    (χ := 𝟙 (DGAlgebra k ⊗ NFin.{u + 1})) (isCoCartesianFibration_moduleFamilyProj k) hT
    (dgPoints.algebra Y) (isEquivalence_dgPoints_fst hT Y) (isPullback_dgPoints Y).w hU hθ h
  rwa [Category.comp_id] at this

/-- A composite with the inclusion along an equality of the indexing maps is an equivalence. -/
theorem isEquivalence_restrict_comp_homOfLE {Y : Prestack k} {K : SSet.{u + 1}}
    {a : K ⟶ (dgPoints Y : SSet.{u + 1})} {m : K ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1}}
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hm : a ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1} = m)
    (h : InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1}) a)) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
        (dgPoints.algebra Y ▷ NFin.{u + 1}) a ≫
      Subcomplex.homOfLE (le_of_eq (congrArg (coCartesianSections (moduleFamilyProj k)) hm))) := by
  obtain ⟨hDG, -, -⟩ := id hT
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  exact h.comp (isEquivalence_homOfLE_of_eq hm _)

/-- **Sections over the points of finite type.** -/
theorem exists_finitePointsSections (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hU : IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (restrictedPoints.point (deRham (linePrestack k)) (finiteTypeEmbedding k))
          (restrictedPoints.point_proj _ _) :
        Over.mk (restrictedPoints.base (deRham (linePrestack k)) (finiteTypeEmbedding k) ≫
            finiteTypeEmbedding k) ⟶ Over.mk (deRham (linePrestack k)).proj))
    (e₀ : Edge ((finitePointsMap k).app _ (finiteTautVertex k))
      (algebraVertex (polynomialDGAlgebra k 1)))
    (he₀ : InfinityCat.IsInvertibleEdge e₀) :
    ∃ (ι : nerve (finitePoints k).FullSubcategory ⟶
        (dgPoints (deRham (linePrestack k)) : SSet.{u + 1}))
      (hι : ι ≫ dgPoints.algebra (deRham (linePrestack k)) = finitePointsMap k),
      InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
          (dgPoints.algebra (deRham (linePrestack k)) ▷ NFin.{u + 1}) ι ≫
        Subcomplex.homOfLE (le_of_eq (congrArg (coCartesianSections (moduleFamilyProj k))
          (by rw [← comp_whiskerRight, hι] :
            ι ▷ NFin.{u + 1} ≫ dgPoints.algebra (deRham (linePrestack k)) ▷ NFin.{u + 1} =
              finitePointsMap k ▷ NFin.{u + 1})))) ∧
      ∀ q : linePrestack k ⟶ deRham (linePrestack k), IsToDeRham q →
        ∃ e : Edge (ι.app _ (finiteTautVertex k))
            ((dgPointsMap q).app _
              (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))),
          (dgPoints.algebra (deRham (linePrestack k))).app _ e.edge = e₀.edge := by
  obtain ⟨θ, hθ, j, hj, hjθ, hje⟩ := exists_modelPoints
    (areNaturallyEquivalent_finitePointsMap k) (e₀.map (toAnimated k)) (he₀.map _)
  obtain ⟨ι, hι₁, hι₂⟩ := (isPullback_dgPoints _).exists_lift j (finitePointsMap k) hj
  refine ⟨ι, hι₂, ?_, fun q hq => ?_⟩
  · exact isEquivalence_restrict_comp_homOfLE hT (by rw [← comp_whiskerRight, hι₂])
      (isEquivalence_restrict_of_model hT hU hθ (by rw [hι₁]; exact hjθ))
  obtain ⟨e, he⟩ := hje q hq
  have hιj : ((ι.app _ (finiteTautVertex k)).1.1 = j.app _ (finiteTautVertex k)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hι₁ _) _
  have hιm : (ι.app _ (finiteTautVertex k)).1.2 =
      (finitePointsMap k).app _ (finiteTautVertex k) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hι₂ _) _
  refine ⟨Edge.mk ⟨(e.edge, e₀.edge), he⟩ ?_ ?_, rfl⟩
  · exact Subtype.ext (Prod.ext (e.src_eq.trans hιj.symm) (e₀.src_eq.trans hιm.symm))
  · exact Subtype.ext (Prod.ext e.tgt_eq e₀.tgt_eq)

end DerivedGeometry.DeRhamLine

end
