import Canon.CategoryTheory.Presentable.DGCategory.Balancing
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Canon.CategoryTheory.Presentable.DGCategory.Objects

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

/-- `G : C × D → E` is `V`-bilinear: continuous in each variable and balanced,
`G(v · c, d) ≃ G(c, v · d)` naturally.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §G.6.1.
Catalogue: rt-def-smoothness-dg-category. -/
def DGCat.IsBilinear.{w, u} {V : SSet.{u}} {μ : MonoidalData V} (C D : DGCat.{w} V μ)
    {E : SSet.{u}} (G : C.carrier ⊗ D.carrier ⟶ E) : Prop :=
  (∀ d : D.carrier _⦋0⦌, PreservesSmallColimits.{w} (lift (𝟙 C.carrier) (const d) ≫ G)) ∧
    (∀ c : C.carrier _⦋0⦌, PreservesSmallColimits.{w} (lift (const c) (𝟙 D.carrier) ≫ G)) ∧
    ∃ H : Homotopy ((α_ V C.carrier D.carrier).inv ≫ C.action.act ▷ D.carrier ≫ G)
      (lift (snd V (C.carrier ⊗ D.carrier) ≫ fst C.carrier D.carrier)
        (lift (fst V (C.carrier ⊗ D.carrier)) (snd V (C.carrier ⊗ D.carrier) ≫
          snd C.carrier D.carrier) ≫ D.action.act) ≫ G), H.ComponentwiseInvertible

section

universe w u

/-- `pair : C × D → T` exhibits `T` as the tensor product `C ⊗ D` over `V`: `pair` is
bilinear, and every bilinear functor to a cocomplete quasi-category factors through it by a
continuous functor, unique up to natural equivalence.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §G.6.1.
Catalogue: rt-def-smoothness-dg-category. -/
structure DGCat.DualityDatum {V : SSet.{u}} {μ : MonoidalData V} (C : DGCat.{w} V μ) where
  /-- The dual `C^∨`. -/
  dual : DGCat.{w} V μ
  /-- The underlying ∞-category of `C ⊗ C^∨`. -/
  tensor : SSet.{u}
  /-- The symmetry of the tensor product of `V`. -/
  symmetric : μ.SymmetricData
  /-- The universal functor `(c, ξ) ↦ c ⊠ ξ`. -/
  pair : C.carrier ⊗ dual.carrier ⟶ tensor
  isTensorProduct : DGCat.IsTensorProduct symmetric C dual pair
  /-- The evaluation `(ξ, c) ↦ ξ(c)`. -/
  ev : dual.carrier ⊗ C.carrier ⟶ V
  isBilinear_ev : dual.IsBilinear C ev
  /-- The unit `u_C`, the image of `𝟙_V` under the coevaluation. -/
  unit : tensor _⦋0⦌
  /-- `(c ⊠ ξ, c') ↦ ξ(c') · c`, the functor `id ⊗ ev`. -/
  contract : tensor ⊗ C.carrier ⟶ C.carrier
  continuous_contract (c : C.carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (𝟙 tensor) (const c) ≫ contract)
  pair_contract : ∃ H : Homotopy (pair ▷ C.carrier ≫ contract)
      (lift (lift (fst (C.carrier ⊗ dual.carrier) C.carrier ≫ snd C.carrier dual.carrier)
        (snd (C.carrier ⊗ dual.carrier) C.carrier) ≫ ev)
        (fst (C.carrier ⊗ dual.carrier) C.carrier ≫ fst C.carrier dual.carrier) ≫ C.action.act),
    H.ComponentwiseInvertible
  zigzag : ∃ H : Homotopy (lift (const unit) (𝟙 C.carrier) ≫ contract) (𝟙 C.carrier),
    H.ComponentwiseInvertible
  /-- `(ξ', c ⊠ ξ) ↦ ξ'(c) · ξ`, the functor `ev ⊗ id`. -/
  contractDual : dual.carrier ⊗ tensor ⟶ dual.carrier
  continuous_contractDual (ξ : dual.carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (const ξ) (𝟙 tensor) ≫ contractDual)
  pair_contractDual : ∃ H : Homotopy (dual.carrier ◁ pair ≫ contractDual)
      (lift (lift (fst dual.carrier (C.carrier ⊗ dual.carrier))
        (snd dual.carrier (C.carrier ⊗ dual.carrier) ≫ fst C.carrier dual.carrier) ≫ ev)
        (snd dual.carrier (C.carrier ⊗ dual.carrier) ≫ snd C.carrier dual.carrier) ≫
          dual.action.act), H.ComponentwiseInvertible
  zigzagDual : ∃ H : Homotopy (lift (𝟙 dual.carrier) (const unit) ≫ contractDual)
    (𝟙 dual.carrier), H.ComponentwiseInvertible

end

/-- A DG category `C` is *smooth* (a smooth dualizable DG category): it is dualizable and its unit
`u_C ∈ C ⊗ C^∨` is compact (`ℵ₀`-compact).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §G.6.1.
Catalogue: rt-def-smoothness-dg-category. -/
def DGCat.IsSmooth.{w, u} {V : SSet.{u}} {μ : MonoidalData V} (C : DGCat.{w} V μ) : Prop :=
  ∃ D : C.DualityDatum, IsCardinalCompact.{w} Cardinal.aleph0 D.unit

end SSet
