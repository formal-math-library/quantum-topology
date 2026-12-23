import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartModel
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FunctorialKoszulBasis
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelBundle

/-!
# The projection of a level to a chart in coordinates

The map of exterior algebras from a level to the level of a chart is the transition of the
conormal bundle followed by the coordinates on the generators of the chart.

## Main results

* `DerivedGeometry.SupportConditions.levelComparison_chartLevelMap`: the composite.
* `DerivedGeometry.SupportConditions.resolutionMap_levelMap_proj`: on the resolutions.
-/

universe u

open CategoryTheory CommDGAlgCat
open DerivedGeometry.tuplePower (SmallIndex)

noncomputable section

namespace DerivedGeometry.SupportConditions

open NerveModule

variable {k : Type u} [CommRing k] {FA FB FC : SmallIndex.{u} ⥤ CommAlgCat.{u} k}
  (ε₀ : FB ⟶ FA) (γ₀ : FB ⟶ FC) (j : SmallIndex.{u}) (r : (AsSmall.down.obj j).1 ⟶ FintypeCat.point)
  {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
  {ε : B →ₐ[k] A} {γ : B →ₐ[k] C} {fA : FA.obj j →ₐ[k] A} {fB : FB.obj j →ₐ[k] B}
  {fC : FC.obj j →ₐ[k] C} (hε : ∀ x, ε (fB x) = fA ((ε₀.app j).hom x))
  (hγ : ∀ x, γ (fB x) = fC ((γ₀.app j).hom x))
  {n : ℕ} {b : Fin n → B} (hker : RingHom.ker ε = Ideal.span (Set.range b))
  (g : (fibreNerve ε₀ γ₀).obj FintypeCat.point →ₐ[k] ClassicalFibre ε γ)
  {E' W' : Type u} [AddCommGroup E'] [Module (ClassicalFibre ε γ) E'] [AddCommGroup W']
  [Module (ClassicalFibre ε γ) W'] [Module k W'] [IsScalarTower k (ClassicalFibre ε γ) W']
  (e : Module.Basis (Fin n) (ClassicalFibre ε γ) E')
  (pair : W' →ₗ[ClassicalFibre ε γ] Module.Dual (ClassicalFibre ε γ) E')
  (w : (eval (fibreNerve ε₀ γ₀) FintypeCat.point).obj (conormalBundle ε₀ γ₀) →+ W')
  (hw : ∀ c x, w (c • x) = g c • w x)
  (hg : ∀ c, g ((fibreNerve ε₀ γ₀).map r (fibreScalars ε₀ γ₀ j c)) = ClassicalFibre.map hε hγ c)
  (hc : ∀ y, conormalGenerators γ hker (GradedAction.coordinates e pair
    (w (transition (conormalBundle ε₀ γ₀) r (bundleEquiv ε₀ γ₀ j y)))) = conormalMap hε hγ y)

include hg hc in
/-- **The projection of a level to a chart in coordinates.** -/
theorem levelComparison_chartLevelMap :
    levelComparison ε₀ γ₀ j ≫ exteriorTransition (fibreNerve_map_algebraMap ε₀ γ₀)
      (conormalBundle ε₀ γ₀) r ≫
      (letI : Module k ((eval (fibreNerve ε₀ γ₀) FintypeCat.point).obj (conormalBundle ε₀ γ₀)) :=
        Module.compHom _ (algebraMap k ((fibreNerve ε₀ γ₀).obj FintypeCat.point))
      haveI : IsScalarTower k ((fibreNerve ε₀ γ₀).obj FintypeCat.point)
          ((eval (fibreNerve ε₀ γ₀) FintypeCat.point).obj (conormalBundle ε₀ γ₀)) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      exteriorMap g w hw) ≫
        exteriorMap (AlgHom.id k (ClassicalFibre ε γ))
          (GradedAction.coordinates e pair).toAddMonoidHom
          (GradedAction.coordinates_smul e pair) ≫
          chartLevelMap γ hker = levelMap hε hγ := by
  let (S : FintypeCat.{0}) : Module k ((eval (fibreNerve ε₀ γ₀) S).obj (conormalBundle ε₀ γ₀)) :=
    Module.compHom _ (algebraMap k ((fibreNerve ε₀ γ₀).obj S))
  have (S : FintypeCat.{0}) : IsScalarTower k ((fibreNerve ε₀ γ₀).obj S)
      ((eval (fibreNerve ε₀ γ₀) S).obj (conormalBundle ε₀ γ₀)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f := (EquivariantGraded.ringMap (fibreNerve_map_algebraMap ε₀ γ₀) r).comp
    (fibreScalars ε₀ γ₀ j)
  let v := (transition (conormalBundle ε₀ γ₀) r).comp (bundleEquiv ε₀ γ₀ j).toAddMonoidHom
  have hv : ∀ c y, v (c • y) = f c • v y := fun c y =>
    (congrArg _ (bundleEquiv_smul ε₀ γ₀ j c y)).trans
      (ModuleCat.toSemilinearAddHom_smul ((restriction _ _).app _) _ _)
  let u := (conormalGenerators γ hker).toAddMonoidHom.comp
    ((GradedAction.coordinates e pair).toAddMonoidHom.comp w)
  have hu : ∀ c x, u (c • x) = g c • u x := fun c x =>
    ((congrArg (fun z => conormalGenerators γ hker (GradedAction.coordinates e pair z))
      (hw c x)).trans (congrArg (conormalGenerators γ hker) (map_smul _ _ _))).trans (map_smul _ _ _)
  have h₁ : (exteriorMap g w hw ≫ exteriorMap (AlgHom.id k (ClassicalFibre ε γ))
      (GradedAction.coordinates e pair).toAddMonoidHom (GradedAction.coordinates_smul e pair) ≫
        chartLevelMap γ hker) = exteriorMap g u hu := by
    exact (congrArg (exteriorMap g w hw ≫ ·) (exteriorMap_comp (f := AlgHom.id k _)
      (w := (GradedAction.coordinates e pair).toAddMonoidHom)
      (GradedAction.coordinates_smul e pair) (AlgHom.id k _)
      (conormalGenerators γ hker).toAddMonoidHom (conormalGenerators γ hker).map_smul
      (AlgHom.id k _) ((conormalGenerators γ hker).toAddMonoidHom.comp
        (GradedAction.coordinates e pair).toAddMonoidHom) (fun c x =>
          (congrArg (conormalGenerators γ hker) (GradedAction.coordinates_smul e pair c x)).trans
            (map_smul _ _ _)) (fun _ => rfl) fun _ => rfl)).trans
      (exteriorMap_comp _ _ _ _ _ _ hu (fun _ => rfl) fun _ => rfl)
  have h₂ : levelComparison ε₀ γ₀ j ≫ exteriorTransition (fibreNerve_map_algebraMap ε₀ γ₀)
      (conormalBundle ε₀ γ₀) r = exteriorMap f v hv :=
    exteriorMap_comp _ _ _ _ _ _ hv (fun _ => rfl) fun _ => rfl
  rw [← Category.assoc, h₂, h₁]
  exact exteriorMap_comp _ _ _ _ _ _ (conormalMap_smul hε hγ) (fun c => (hg c).symm)
    fun y => (hc y).symm

variable [Algebra ℚ k]

include hg hc in
/-- **The projection on the resolutions.** -/
theorem resolutionMap_levelMap_proj :
    resolutionMap (levelMap hε hγ) ≫ resolutionProj (levelAlgebra k ε γ) =
      resolutionProj ((levelDiagram ε₀ γ₀).obj j) ≫
        (levelComparison ε₀ γ₀ j ≫ exteriorTransition (fibreNerve_map_algebraMap ε₀ γ₀)
          (conormalBundle ε₀ γ₀) r ≫
          (letI : Module k ((eval (fibreNerve ε₀ γ₀) FintypeCat.point).obj
              (conormalBundle ε₀ γ₀)) :=
            Module.compHom _ (algebraMap k ((fibreNerve ε₀ γ₀).obj FintypeCat.point))
          haveI : IsScalarTower k ((fibreNerve ε₀ γ₀).obj FintypeCat.point)
              ((eval (fibreNerve ε₀ γ₀) FintypeCat.point).obj (conormalBundle ε₀ γ₀)) :=
            IsScalarTower.of_algebraMap_smul fun _ _ => rfl
          exteriorMap g w hw) ≫
            exteriorMap (AlgHom.id k (ClassicalFibre ε γ))
              (GradedAction.coordinates e pair).toAddMonoidHom
              (GradedAction.coordinates_smul e pair)) ≫
          chartLevelMap γ hker :=
  (resolutionMap_proj _).trans (congrArg (resolutionProj _ ≫ ·)
    ((levelComparison_chartLevelMap ε₀ γ₀ j r hε hγ hker g e pair w hw hg hc).symm.trans
      (by simp only [Category.assoc])))

end DerivedGeometry.SupportConditions

end
