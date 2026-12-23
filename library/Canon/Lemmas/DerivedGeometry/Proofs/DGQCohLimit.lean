import Canon.Bridge.Proofs.InfinityCat.LocalizationBaseChange.LocalAlong
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.Proofs.DGPointsEquivalence
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.Proofs.LimitPresentation
import Canon.Lemmas.InfinityCat.SegalOfLocalization

/-!
# Sheaves given by dg algebras are the limit of modules over affines

Over a `ℚ`-algebra the modules over semifree dg algebras, with base change, make up a functor from
animated algebras to infinity-categories.  Its limit over the points of a prestack `Y`, that is, over
all the affines over `Y`, is `QCoh(Y)` (Gaitsgory and Rozenblyum, Chapter 3, Section 1.1).

## Main results

* `DerivedGeometry.exists_dgModuleDiagram`: the functor.
* `DerivedGeometry.Prestack.exists_isEquivalence_limit_dgModules`: its limits.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.FamilySheaves (oneProj isPullback_oneProj isCoCartesianFibration_oneProj)

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The diagram on dg algebras of a diagram on animated algebras. -/
noncomputable abbrev onDGAlgebras
    (D : SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k) ⟶ CatInfty.{u + 1}) :
    SSet.uliftFunctor.{u + 2, u + 1}.obj (DGAlgebra k) ⟶ CatInfty.{u + 1} :=
  SSet.uliftFunctor.{u + 2, u + 1}.map (toAnimated k) ≫ D

/-- The modules over dg algebras, mapped to their algebras: the fibre over an algebra is the
infinity-category of modules over it. -/
noncomputable abbrev dgModulesProj :
    (InfinityCat.fibre (moduleFamilyProj k ≫ snd _ _) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶
      DGAlgebra k :=
  oneProj (moduleFamilyProj k)

variable [Algebra ℚ k]

/-- Animated algebras are the localisation of dg algebras at no edges, as both are equivalent. -/
theorem isLocalizationAt_dgToAnimated : IsLocalizationAt (fun _ => False) (toAnimated k) := by
  have := isLocalizationAt_comp_of_isEquivalence
    (isLocalizationAt_id_of_invertible (X := DGAlgebra k) fun _ he => False.elim he)
    (SatakeTheory.RankOne.DerivedGeometry.isEquivalence_toAnimated k)
  rwa [Category.id_comp] at this

/-- **Modules over dg algebras are a functor on animated algebras.** -/
theorem exists_dgModuleDiagram :
    ∃ (D : SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k) ⟶ CatInfty.{u + 1})
      (e : catElements (onDGAlgebras k D) ⟶ _),
      IsClassifyingEquivalence (onDGAlgebras k D) (dgModulesProj k) e := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFibration_oneProj (isCoCartesianFamily_moduleFamilyProj k).1
  obtain ⟨M, q, N, t, r, Ψ, hq, sq, hΨ⟩ := exists_descended_coCartesianFibration
    (isLocalizationAt_dgToAnimated k) hp fun _ h => h.elim
  obtain ⟨D, f, hf⟩ := exists_isClassifyingEquivalence hq
  obtain ⟨a, -, ha⟩ := hf.2.exists_baseChange (isCoCartesianFibration_catElementsProj D) hf.1
    (isPullback_elementsPull CatObj.forget (toAnimated k) D) sq
  exact ⟨D, a ≫ Ψ, hp, ha.comp hΨ (isCoCartesianFibration_catElementsProj _)⟩

namespace Prestack

/-- **`QCoh(Y)` is the limit of the infinity-categories of modules over the affines over `Y`.**  Over
a `ℚ`-algebra there is a functor `D` from animated algebras to infinity-categories that on semifree
dg algebras is `R ↦ Mod_R`.  For each such `D` and every prestack `Y` there is a limit of `D` over
the points of `Y`, which are the affines over `Y`, and every limit is equivalent to `QCoh(Y)`: the
projection `l` to a point is the restriction of sheaves to it. -/
theorem exists_isEquivalence_limit_dgModules :
    (∃ (D : SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k) ⟶ CatInfty.{u + 1})
      (e : catElements (onDGAlgebras k D) ⟶ _),
      IsClassifyingEquivalence (onDGAlgebras k D) (dgModulesProj k) e) ∧
    ∀ (D : SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k) ⟶ CatInfty.{u + 1})
      (e : catElements (onDGAlgebras k D) ⟶ _),
      IsClassifyingEquivalence (onDGAlgebras k D) (dgModulesProj k) e → ∀ Y : Prestack k,
        Nonempty (DiagramLimit (SSet.uliftFunctor.{u + 2, u + 1}.map Y.proj ≫ D)) ∧
        ∀ c : DiagramLimit (SSet.uliftFunctor.{u + 2, u + 1}.map Y.proj ≫ D),
          ∃ θ : (CatInfty.obj c.apex).obj ⟶ (QCoh Y : SSet.{u + 1}), IsEquivalence θ ∧
            ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
              ∃ l : Edge c.apex ((onDGAlgebras k D).app _ ⟨(dgPoints.algebra Y).app _ y⟩),
                l.edge = (c.leg ⟨y.1.1⟩).edge ∧
                  AreNaturallyEquivalentOver (moduleFamilyProj k)
                    (θ ≫ (QCoh Y).ι ≫ evaluation Y y ≫ (Mod _).ι)
                    ((CatInfty.functor l).hom ≫ catElements.inclusion _ _ ≫ e ≫
                      (InfinityCat.fibre _ _).ι) := by
  refine ⟨exists_dgModuleDiagram k, fun D e he Y => ⟨⟨CatLimits.universalLimit _⟩, fun c => ?_⟩⟩
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := HomInitial.quasicategory_point.{u + 1}
  have hp := (isCoCartesianFamily_moduleFamilyProj k).1
  have := hp.1
  have hD := isCoCartesianFibration_catElementsProj D
  have hR := isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong (q := catElements.proj D)
    (χ := fst (animatedAlgebras k) (Δ[0] : SSet.{u + 1})) hD Y.proj
      ((dgPoints Y).ι ≫ fst _ _) fun z T =>
        isLocalAlong_pullbackOverMap (isLocalizationAt_dgToAnimated k) Y
          ⟨Over.mk (markedFamiliesProj (catElements.proj D) _ T),
            leftFibrations_markedFamiliesProj hD _ T⟩
  rw [whiskerRight_fst] at hR
  obtain ⟨θ, hθ, hθe⟩ := exists_isEquivalence_sections_of_limit
    (b := dgPoints.algebra Y) (by ext d x; exact x.2) he hR c
  obtain ⟨φ, hφ, hφe⟩ := exists_isIso_sections_underlying hp (dgPoints.algebra Y)
  refine ⟨θ ≫ φ, hθ.comp (have := hθ.2.1; isEquivalence_of_isIso φ), fun y => ?_⟩
  obtain ⟨l, hl, h⟩ := hθe y
  refine ⟨l, hl, ?_⟩
  have hev : evaluation Y y ≫ (Mod _).ι = coCartesianSectionsEval (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1}) y := Subcomplex.lift_ι _ _
  have hy := (congrArg (φ ≫ (QCoh Y).ι ≫ ·) hev).trans (hφe y)
  exact (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k))
    ((Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) hy.symm).trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).mp
      (h.comp_of_comm (q := moduleFamilyProj k) (InfinityCat.fibre _ _).ι
        (lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))) isPullback_oneProj.w)

end Prestack

end DerivedGeometry
