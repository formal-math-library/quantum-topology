import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon
import Canon.CategoryTheory.Monoidal.Fusion.ModularOperator
import Canon.Algebra.Vertex.Virasoro.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.CategoryTheory.Monoidal.Mod

open Complex Filter Topology

noncomputable section

universe v u v₂ u₂ w

namespace ManyBodyQuantumSystem

def HasThermalHallCoefficient (I : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun T => 12 * I T / (Real.pi * T ^ 2)) (𝓝[>] 0) (𝓝 c)

structure EdgeProfile {Λ : Type*} (y : Λ → ℝ) where
  β : Λ → ℝ
  nonneg : ∀ j, 0 ≤ β j
  neBot_bulk : (comap y atBot).NeBot
  neBot_vacuum : (comap y atTop).NeBot
  tendsto_bulk : Tendsto β (comap y atBot) atTop
  tendsto_vacuum : Tendsto β (comap y atTop) (𝓝 0)

def edgeSimulatingHamiltonian {Λ A : Type*} [AddCommGroup A] [Module ℂ A] {y : Λ → ℝ}
    (h : Λ → A) (β : EdgeProfile y) : Λ → A :=
  fun j => (β.β j : ℂ) • h j

end ManyBodyQuantumSystem

namespace CategoryTheory

open MonoidalCategory MonObj
open scoped Obj

@[simps]
def Functor.mapModUnit {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u₂}
    [Category.{v₂} D] [MonoidalCategory D] (F : D ⥤ C) [F.LaxMonoidal] :
    D ⥤ Mod C (F.obj (𝟙_ D)) where
  obj X :=
    { X := F.obj X
      mod :=
        { smul := Functor.LaxMonoidal.μ F (𝟙_ D) X ≫ F.map (λ_ X).hom
          one_smul := by
            simp only [selfLeftAction_actionObj, Functor.obj.η_def, one_def,
              CategoryTheory.Functor.map_id, Category.comp_id, selfLeftAction_actionHomLeft,
              selfLeftAction_actionUnitIso, Functor.LaxMonoidal.left_unitality]
          mul_smul := by
            simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
              selfLeftAction_actionAssocIso, Functor.obj.μ_def]
            rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
              MonoidalCategory.whiskerLeft_comp, Category.assoc,
              Functor.LaxMonoidal.μ_natural_right_assoc,
              ← Functor.LaxMonoidal.associativity_assoc]
            simp only [← F.map_comp]
            congr 3
            rw [show (μ : 𝟙_ D ⊗ 𝟙_ D ⟶ 𝟙_ D) = (λ_ _).hom from rfl]
            monoidal_coherence } }
  map f := Mod.Hom.mk' (F.map f) (by
    show (Functor.LaxMonoidal.μ F _ _ ≫ F.map (λ_ _).hom) ≫ F.map f =
      _ ◁ F.map f ≫ Functor.LaxMonoidal.μ F _ _ ≫ F.map (λ_ _).hom
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
      leftUnitor_naturality])

end CategoryTheory
