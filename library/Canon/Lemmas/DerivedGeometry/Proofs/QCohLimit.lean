import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.SimplicialDescent
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCValue
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.Proofs.LimitPresentation

/-!
# Quasi-coherent sheaves are the limit of modules over affines

Modules with base change make up a functor from animated algebras to infinity-categories: the one
that on simplicial algebras classifies the family of their modules.  Its limit over the points of a
prestack `Y`, that is, over all the affines over `Y`, is `QC(Y)`
(Ben-Zvi, Francis and Nadler, Section 3.1).

## Main results

* `DerivedGeometry.exists_moduleDiagram`: the functor.
* `DerivedGeometry.Prestack.exists_isEquivalence_limit_modules`: its limits.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.FamilySheaves (oneProj isPullback_oneProj isCoCartesianFibration_oneProj)

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The diagram on simplicial algebras of a diagram on animated algebras. -/
noncomputable abbrev onSimplicialAlgebras
    (D : SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k) ⟶ CatInfty.{u + 1}) :
    SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve (SimplicialObject (CommAlgCat.{u} k))) ⟶
      CatInfty.{u + 1} :=
  SSet.uliftFunctor.{u + 2, u + 1}.map (animatedAlgebras.ofSimplicialAlgebraFunctor k) ≫ D

/-- The modules over simplicial algebras, mapped to their algebras: the fibre over an algebra is the
infinity-category of modules over it. -/
noncomputable abbrev modulesProj :
    (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ snd _ _) (NFin.pt.{u + 1} 1) :
      SSet.{u + 1}) ⟶ nerve (SimplicialObject (CommAlgCat.{u} k)) :=
  oneProj (simplicialModuleFamilyProj k)

/-- **Modules are a functor on animated algebras.** -/
theorem exists_moduleDiagram :
    ∃ (D : SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k) ⟶ CatInfty.{u + 1})
      (e : catElements (onSimplicialAlgebras k D) ⟶ _),
      IsClassifyingEquivalence (onSimplicialAlgebras k D) (modulesProj k) e := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨M, N, q, t, r, Ψ, -, hq, sq, hΨ, -⟩ := Prestack.exists_descendedModuleFamily (k := k)
  have hp := (isCoCartesianFamily_simplicialModuleFamilyProj k).1
  obtain ⟨D, f, hf⟩ := exists_isClassifyingEquivalence (isCoCartesianFibration_oneProj hq.1)
  obtain ⟨t₁, sq₁⟩ := exists_isPullback_oneProj sq
  obtain ⟨a, -, ha⟩ := hf.2.exists_baseChange (isCoCartesianFibration_catElementsProj D) hf.1
    (isPullback_elementsPull CatObj.forget (animatedAlgebras.ofSimplicialAlgebraFunctor k) D) sq₁
  obtain ⟨b, -, hb⟩ := hΨ.exists_baseChange (hq.1.of_isPullback sq) hp isPullback_oneProj
    isPullback_oneProj
  exact ⟨D, a ≫ b, isCoCartesianFibration_oneProj hp,
    ha.comp hb (isCoCartesianFibration_catElementsProj _)⟩

namespace Prestack

/-- **`QC(Y)` is the limit of the infinity-categories of modules over the affines over `Y`.**  There
is a functor `D` from animated algebras to infinity-categories that on simplicial algebras is
`A ↦ Mod_A`.  For each such `D` and every prestack `Y` there is a limit of `D` over the points of
`Y`, which are the affines over `Y`, and every limit is equivalent to `QC(Y)`: the projection `l` to
a point is the restriction of sheaves to it. -/
theorem exists_isEquivalence_limit_modules :
    (∃ (D : SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k) ⟶ CatInfty.{u + 1})
      (e : catElements (onSimplicialAlgebras k D) ⟶ _),
      IsClassifyingEquivalence (onSimplicialAlgebras k D) (modulesProj k) e) ∧
    ∀ (D : SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k) ⟶ CatInfty.{u + 1})
      (e : catElements (onSimplicialAlgebras k D) ⟶ _),
      IsClassifyingEquivalence (onSimplicialAlgebras k D) (modulesProj k) e → ∀ Y : Prestack k,
        Nonempty (DiagramLimit (SSet.uliftFunctor.{u + 2, u + 1}.map Y.proj ≫ D)) ∧
        ∀ c : DiagramLimit (SSet.uliftFunctor.{u + 2, u + 1}.map Y.proj ≫ D),
          ∃ θ : (CatInfty.obj c.apex).obj ⟶ (QC Y : SSet.{u + 1}), IsEquivalence θ ∧
            ∀ y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌,
              ∃ l : Edge c.apex ((onSimplicialAlgebras k D).app _
                  ⟨(simplicialPointsOf.algebra Y).app _ y⟩),
                l.edge = (c.leg ⟨y.1.1⟩).edge ∧
                  AreNaturallyEquivalentOver (simplicialModuleFamilyProj k)
                    (θ ≫ (QC Y).ι ≫ qcEvaluation Y y ≫ (InfinityCat.fibre _ _).ι)
                    ((CatInfty.functor l).hom ≫ catElements.inclusion _ _ ≫ e ≫
                      (InfinityCat.fibre _ _).ι) := by
  refine ⟨exists_moduleDiagram k, fun D e he Y => ⟨⟨CatLimits.universalLimit _⟩, fun c => ?_⟩⟩
  have := animatedAlgebras.quasicategory k
  have := HomInitial.quasicategory_point.{u + 1}
  have hp := (isCoCartesianFamily_simplicialModuleFamilyProj k).1
  have := hp.1
  have hD := isCoCartesianFibration_catElementsProj D
  have hR := isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong (q := catElements.proj D)
    (χ := fst (animatedAlgebras k) (Δ[0] : SSet.{u + 1})) hD Y.proj
      ((simplicialPointsOf Y).ι ≫ fst _ _) fun z T =>
        isLocalAlong_pullbackOverMap (isLocalizationAt_ofSimplicialAlgebraFunctor k) Y
          ⟨Over.mk (markedFamiliesProj (catElements.proj D) _ T),
            leftFibrations_markedFamiliesProj hD _ T⟩
  rw [whiskerRight_fst] at hR
  obtain ⟨θ, hθ, hθe⟩ := exists_isEquivalence_sections_of_limit
    (b := simplicialPointsOf.algebra Y) (by ext d x; exact x.2) he hR c
  obtain ⟨φ, hφ, hφe⟩ := exists_isIso_sections_underlying hp (simplicialPointsOf.algebra Y)
  refine ⟨θ ≫ φ, hθ.comp (have := hθ.2.1; isEquivalence_of_isIso φ), fun y => ?_⟩
  obtain ⟨l, hl, h⟩ := hθe y
  refine ⟨l, hl, ?_⟩
  have hy := (congrArg (φ ≫ (QC Y).ι ≫ ·) (qcEvaluation_ι Y y)).trans (hφe y)
  exact (congrArg₂ (AreNaturallyEquivalentOver (simplicialModuleFamilyProj k))
    ((Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) hy.symm).trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).mp
      (h.comp_of_comm (q := simplicialModuleFamilyProj k) (InfinityCat.fibre _ _).ι
        (lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))) isPullback_oneProj.w)

end Prestack

end DerivedGeometry
