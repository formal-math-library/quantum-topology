import Canon.CategoryTheory.Localization.Enriched.HomotopyCategory
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Topology.Homotopy.HomotopyGroup


universe u u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory Opposite HomotopicalAlgebra
open scoped unitInterval Topology Topology.Homotopy

namespace CategoryTheory.MonoidalCategory.ClosedModule

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] [ModelCategory V] {K : Type u₂}
  [Category.{v₂} K] [MonoidalLeftAction V K] [ModelCategory K] (C : ClosedModule V K)
  {Ho : Type u₃} [Category.{v₃} Ho] (L : V ⥤ Ho)

@[nolint unusedArguments]
def InvertsDerivedPrecomp [L.IsLocalization (weakEquivalences V)] {a b : K} (f : a ⟶ b) (k : K) :
    Prop :=
  ∀ ⦃a' b' : K⦄ (f' : a' ⟶ b') (p : a' ⟶ a) (q : b' ⟶ b), p ≫ f = f' ≫ q →
    IsCofibrant a' → IsCofibrant b' → WeakEquivalence p → WeakEquivalence q →
    ∀ ⦃k' : K⦄ (r : k ⟶ k'), IsFibrant k' → WeakEquivalence r →
      IsIso (L.map ((C.enrichedHom.map f'.op).app k'))

@[nolint unusedArguments]
def IsLocalObject [L.IsLocalization (weakEquivalences V)] (S : MorphismProperty K) (k : K) :
    Prop :=
  ∀ ⦃a b : K⦄ (f : a ⟶ b), S f → C.InvertsDerivedPrecomp L f k

@[nolint unusedArguments]
def IsLocalEquivalence [L.IsLocalization (weakEquivalences V)] (S : MorphismProperty K) {x y : K}
    (g : x ⟶ y) : Prop :=
  ∀ k : K, C.IsLocalObject L S k → C.InvertsDerivedPrecomp L g k

end CategoryTheory.MonoidalCategory.ClosedModule

namespace HomotopicalAlgebra.ModelCategory

variable {C : Type u} [Category C]

def IsLeftBousfieldLocalization (M₁ M₂ : ModelCategory C) : Prop :=
  @cofibrations C _ M₂.categoryWithCofibrations = @cofibrations C _ M₁.categoryWithCofibrations ∧
    @weakEquivalences C _ M₁.categoryWithWeakEquivalences ≤
      @weakEquivalences C _ M₂.categoryWithWeakEquivalences

end HomotopicalAlgebra.ModelCategory

def GenLoop.PathAction {N X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x)
    (f g : Ω^ N X x) : Prop :=
  ∃ H : ContinuousMap.Homotopy (g : C(I^N, X)) (f : C(I^N, X)),
    ∀ (t : I) (y : I^N), y ∈ Cube.boundary N → H (t, y) = γ t

namespace HomotopyGroup

variable {X : Type u} [TopologicalSpace X] {x : X}

def PathAction {N : Type*} (γ : Path x x) (a b : HomotopyGroup N X x) : Prop :=
  ∃ f g : Ω^ N X x, Quotient.mk (GenLoop.Homotopic.setoid N x) f = a ∧
    Quotient.mk (GenLoop.Homotopic.setoid N x) g = b ∧ GenLoop.PathAction γ f g

def IsNilpotentActionSeries (n : ℕ) (G : ℕ → Subgroup (π_ (n + 1) X x)) : Prop :=
  G 0 = ⊤ ∧ (∃ k, G k = ⊥) ∧ ∀ i, G (i + 1) ≤ G i ∧
    (∀ a ∈ G i, ∀ b ∈ G (i + 1), a * b * a⁻¹ ∈ G (i + 1)) ∧
    (∀ a ∈ G i, ∀ b ∈ G i, a * b * a⁻¹ * b⁻¹ ∈ G (i + 1)) ∧
    ∀ (γ : Path x x) (a b : π_ (n + 1) X x), PathAction γ a b → a ∈ G i →
      b ∈ G i ∧ b * a⁻¹ ∈ G (i + 1)

end HomotopyGroup

class NilpotentSpace (X : Type u) [TopologicalSpace X] : Prop where
  exists_series : ∀ (x : X) (n : ℕ), ∃ G, HomotopyGroup.IsNilpotentActionSeries (x := x) n G
