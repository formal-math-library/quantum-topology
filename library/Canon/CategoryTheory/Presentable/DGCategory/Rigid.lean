import Canon.CategoryTheory.Presentable.DGCategory.Cont

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

/-- Maps `f g : X ⟶ Y` are *naturally equivalent*: there is a natural transformation
from `f` to `g` (a `Homotopy f g`) all of whose components are equivalences.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition B.9.6.
Catalogue: rt-def-rigid-monoidal-category-2. -/
def IsNatEquiv.{u} {X Y : SSet.{u}} (f g : X ⟶ Y) : Prop :=
  ∃ H : Homotopy f g, H.ComponentwiseInvertible

/-- `F : X ⟶ Y` has a right adjoint (in `SSet.QCat`) that preserves small colimits.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition B.9.6.
Catalogue: rt-def-rigid-monoidal-category-2. -/
def HasContinuousRightAdjoint.{w, u} {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∃ (hX : X.Quasicategory) (hY : Y.Quasicategory) (G : Y ⟶ X),
    Nonempty (Bicategory.Adjunction (ObjectProperty.homMk F : (⟨X, hX⟩ : QCat) ⟶ ⟨Y, hY⟩)
      (ObjectProperty.homMk G)) ∧ PreservesSmallColimits.{w} G

/-- `G : C × C → D` is continuous in each variable and balanced over the action `A` of
`(V, μ)` on `C`: `G(v · a, b) ≃ G(a, v · b)` naturally.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition B.9.6.
Catalogue: rt-def-rigid-monoidal-category-2. -/
def IsBalancedBicontinuous.{w, u} {V C D : SSet.{u}} {μ : MonoidalData V} (A : μ.LeftAction C)
    (G : C ⊗ C ⟶ D) : Prop :=
  (∀ c : C _⦋0⦌, PreservesSmallColimits.{w} (lift (𝟙 C) (const c) ≫ G)) ∧
    (∀ c : C _⦋0⦌, PreservesSmallColimits.{w} (lift (const c) (𝟙 C) ≫ G)) ∧
    IsNatEquiv ((α_ V C C).inv ≫ A.act ▷ C ≫ G)
      (lift (snd V (C ⊗ C) ≫ fst C C) (lift (fst V (C ⊗ C)) (snd V (C ⊗ C) ≫ snd C C) ≫ A.act) ≫ G)

end SSet
