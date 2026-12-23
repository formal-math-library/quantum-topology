import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Canon.CategoryTheory.Monoidal.Fusion.Gauging
import Canon.CategoryTheory.Monoidal.Fusion.GroupTheoretical

universe w v₁ u₁

namespace CategoryTheory

open MonoidalCategory

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k]

/-- A fusion category `C` is a solvable tower if there are a sequence of fusion categories
`Vec = C₀, C₁, …, Cₙ = C` and groups `G₁, …, Gₙ` of prime order (hence cyclic) such that each
`Cᵢ` is obtained from `Cᵢ₋₁` either as a `Gᵢ`-extension or by a `Gᵢ`-equivariantization (a
`k`-linear tensor equivalence `Cᵢ ≃ Cᵢ₋₁^{Gᵢ}`).
See more: Etingof–Nikshych–Ostrik, Weakly group-theoretical and solvable fusion categories,
Proposition 4.4 (3).
Catalogue: qt-def-solvable-tower-of-fusion-categories. -/
inductive IsSolvableTowerFusionCategory : (C : Type u₁) → [Category.{v₁} C] → [Abelian C] →
    [Linear k C] → [MonoidalCategory C] → [MonoidalPreadditive C] → [MonoidalLinear k C] →
    [RigidCategory C] → Prop
  /-- `Vec`, a fusion category all of whose simple objects are isomorphic to `𝟙`, is a solvable
  tower (the sequence of length zero).
  See more: Etingof–Nikshych–Ostrik, Weakly group-theoretical and solvable fusion categories,
  Proposition 4.4 (3).
  Catalogue: qt-def-solvable-tower-of-fusion-categories. -/
  | vec (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] :
      IsFusionCategory k C → (∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) →
      IsSolvableTowerFusionCategory C
  /-- A fusion category which is a `G`-extension of a solvable tower `D`, with `G` of prime
  order, is a solvable tower.
  See more: Etingof–Nikshych–Ostrik, Weakly group-theoretical and solvable fusion categories,
  Proposition 4.4 (3).
  Catalogue: qt-def-solvable-tower-of-fusion-categories. -/
  | extension (C D : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [Category.{v₁} D] [Abelian D]
      [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
      [RigidCategory D] (G : Type) [Group G] [Finite G] (hG : (Nat.card G).Prime) :
      IsFusionCategory k C → Nonempty (Extension k C G D) →
      IsSolvableTowerFusionCategory D → IsSolvableTowerFusionCategory C
  /-- A fusion category `k`-linearly tensor equivalent, through `F : C ⥤ D^G`, to the
  equivariantization `D^G` of an action of a group `G` of prime order on a solvable tower `D` by
  `k`-linear tensor autoequivalences, is a solvable tower.
  See more: Etingof–Nikshych–Ostrik, Weakly group-theoretical and solvable fusion categories,
  Proposition 4.4 (3).
  Catalogue: qt-def-solvable-tower-of-fusion-categories. -/
  | equivariantization (C D : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C]
      [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
      [Category.{v₁} D] [Abelian D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D]
      [MonoidalLinear k D] [RigidCategory D] (G : Type) [Group G] (hG : (Nat.card G).Prime)
      (T : TensorAction k G D) (F : C ⥤ T.Equivariantization) [F.Monoidal] [F.Additive]
      [F.Linear k] [F.IsEquivalence] :
      IsFusionCategory k C → IsSolvableTowerFusionCategory D → IsSolvableTowerFusionCategory C

end CategoryTheory
