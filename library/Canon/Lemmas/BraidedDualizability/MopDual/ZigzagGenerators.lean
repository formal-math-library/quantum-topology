/-
Generators of the triple product of the first zigzag in the presentable setting.
-/
import Canon.BraidedDualizability.Product
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.BraidedDualizability.MopDual.Mop
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Lemmas.TensorCat.Dual.ProductAction
import Canon.Lemmas.TensorCat.Dual.UnitSectionMonoidal
import Canon.Lemmas.TensorCat.Dual.ZigzagAction

/-!
# Generators for the first zigzag, in the presentable setting

Let `E` be a product `C ⊠ Cᴹᵒᵖ`, `E'` a product `Cᴹᵒᵖ ⊠ C` and `W` the triple product, presented
as `C ⊠ E'` by `T` and as `E ⊠ C` by `T'`.

* `zigzagGenerators P' T`: the monoidal functor `(c₁, d, c₂) ↦ c₁ ⊠ (d ⊠ c₂)` to `W`.
* `isCocontDense_zigzagGenerators`: these generators are dense for cocontinuous functors.
* `zigzagBracketing P`: the monoidal functor `(c₁, d, c₂) ↦ (c₁ ⊠ d, c₂)` to `E × C`.
* `zigzagRightAction`, `zigzagLeftAction`, `zigzagOuterLeftAction`, `zigzagOuterRightAction`,
  `zigzagRightBimodule`, `zigzagLeftBimodule`: the zigzag actions on `C × C`, with the monoidal
  opposite written as a tensor category.
* `exists_zigzagGeneratorsIso`, `exists_sectLUnitIso`, `exists_sectRUnitIso`: the associativity
  and unit constraints, as monoidal isomorphisms of functors on generators.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] {C E E' W : TensCat k}

section Actions

variable (C)

/-- The right action `(x, y) ⊙ᵣ (c₁, d, c₂) = (x ⊗ c₁, (d ⊗ y) ⊗ c₂)` on `C × C`, with the
monoidal opposite written as a tensor category. -/
@[reducible]
def zigzagRightAction :
    MonoidalRightAction (C.carrier × ((mop C).carrier × C.carrier)) (C.carrier × C.carrier) :=
  TensorCat.zigzagRightAction C.carrier

/-- The left action `(c₁, d, c₂) ⊙ₗ (u, v) = ((c₁ ⊗ u) ⊗ d, c₂ ⊗ v)` on `C × C`, with the
monoidal opposite written as a tensor category. -/
@[reducible]
def zigzagLeftAction :
    MonoidalLeftAction (C.carrier × ((mop C).carrier × C.carrier)) (C.carrier × C.carrier) :=
  TensorCat.zigzagLeftAction C.carrier

/-- The left action `c ⊙ₗ (x, y) = (c ⊗ x, y)` of `C` on `C × C`. -/
@[reducible]
def zigzagOuterLeftAction : MonoidalLeftAction C.carrier (C.carrier × C.carrier) :=
  TensorCat.zigzagOuterLeftAction C.carrier

/-- The right action `(u, v) ⊙ᵣ c = (u, v ⊗ c)` of `C` on `C × C`. -/
@[reducible]
def zigzagOuterRightAction : MonoidalRightAction C.carrier (C.carrier × C.carrier) :=
  TensorCat.zigzagOuterRightAction C.carrier

attribute [local instance] zigzagRightAction zigzagLeftAction zigzagOuterLeftAction
  zigzagOuterRightAction

/-- The bimodule structure of `C × C` for the outer left action and the zigzag right action. -/
@[reducible]
def zigzagRightBimodule :
    TensorCat.BimoduleCategory C.carrier (C.carrier × ((mop C).carrier × C.carrier))
      (C.carrier × C.carrier) :=
  TensorCat.zigzagRightBimodule C.carrier

/-- The bimodule structure of `C × C` for the zigzag left action and the outer right action. -/
@[reducible]
def zigzagLeftBimodule :
    TensorCat.BimoduleCategory (C.carrier × ((mop C).carrier × C.carrier)) C.carrier
      (C.carrier × C.carrier) :=
  TensorCat.zigzagLeftBimodule C.carrier

end Actions

/-- The functor `(c₁, d, c₂) ↦ c₁ ⊠ (d ⊠ c₂)` to a product of `C` and a product of `Cᴹᵒᵖ` and
`C`. -/
def zigzagGenerators (P' : TensCat.Product (mop C) C E') (T : TensCat.Product C E' W) :
    C.carrier × ((mop C).carrier × C.carrier) ⥤ W.carrier :=
  (𝟭 C.carrier).prod P'.functor ⋙ T.functor

instance (P' : TensCat.Product (mop C) C E') (T : TensCat.Product C E' W) :
    (zigzagGenerators P' T).Monoidal :=
  inferInstanceAs ((𝟭 C.carrier).prod P'.functor ⋙ T.functor).Monoidal

/-- The generators `c₁ ⊠ (d ⊠ c₂)` of a triple product are dense for cocontinuous functors. -/
theorem isCocontDense_zigzagGenerators (P' : TensCat.Product (mop C) C E')
    (T : TensCat.Product C E' W) : IsCocontDense k (zigzagGenerators P' T) := by
  have h := (isCocontDense_id (k := k) (P₁ := C.carrier)).product (isCocontDense_tensProduct P')
    T.isDeligneKellyProduct
  rwa [Functor.uncurry_obj_curry_obj] at h

/-- The functor `(c₁, d, c₂) ↦ (c₁ ⊠ d, c₂)` to the pairs of a product of `C` and `Cᴹᵒᵖ` and of
`C`. -/
def zigzagBracketing (P : TensCat.Product C (mop C) E) :
    C.carrier × ((mop C).carrier × C.carrier) ⥤ E.carrier × C.carrier :=
  prod.inverseAssociator C.carrier (mop C).carrier C.carrier ⋙ P.functor.prod (𝟭 C.carrier)

/-- The functor `(c₁, d, c₂) ↦ (c₁ ⊠ d, c₂)` is monoidal: its tensorator is that of the
presentation of `E` in the first component and the identity in the second. -/
instance (P : TensCat.Product C (mop C) E) : (zigzagBracketing P).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso P.functor).prod (Iso.refl (𝟙_ C.carrier))
      μIso := fun ξ ξ' => (Functor.Monoidal.μIso P.functor (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1)).prod
        (Iso.refl (ξ.2.2 ⊗ ξ'.2.2))
      μIso_hom_natural_left := fun f ξ' => Prod.ext
        (μ_natural_left (F := P.functor) (Prod.mkHom f.1 f.2.1) (ξ'.1, ξ'.2.1))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun ξ' f => Prod.ext
        (μ_natural_right (F := P.functor) (ξ'.1, ξ'.2.1) (Prod.mkHom f.1 f.2.1))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun ξ ξ' ξ'' => Prod.ext
        (associativity (F := P.functor) (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1) (ξ''.1, ξ''.2.1))
        (by
          change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ ξ.2.2 ξ'.2.2 ξ''.2.2).hom =
            (α_ ξ.2.2 ξ'.2.2 ξ''.2.2).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
          simp)
      left_unitality := fun ξ => Prod.ext
        (left_unitality (F := P.functor) (ξ.1, ξ.2.1))
        (by
          change (λ_ ξ.2.2).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ ξ.2.2).hom
          simp)
      right_unitality := fun ξ => Prod.ext
        (right_unitality (F := P.functor) (ξ.1, ξ.2.1))
        (by
          change (ρ_ ξ.2.2).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ ξ.2.2).hom
          simp) }

/-- The associativity constraint of two presentations of a triple product is a monoidal
isomorphism between the two functors on generators. -/
theorem exists_zigzagGeneratorsIso {P : TensCat.Product C (mop C) E}
    {P' : TensCat.Product (mop C) C E'} {T : TensCat.Product C E' W}
    {T' : TensCat.Product E C W}
    (hT : IsAssociatedProduct P.functor P'.functor T.functor T'.functor) :
    ∃ e : zigzagGenerators P' T ≅ zigzagBracketing P ⋙ T'.functor,
      NatTrans.IsMonoidal e.hom ∧ NatTrans.IsMonoidal e.symm.hom := by
  obtain ⟨φ, hφ₁, hφ₂, hφ₃⟩ := hT
  let e : zigzagGenerators P' T ≅ zigzagBracketing P ⋙ T'.functor :=
    NatIso.ofComponents (fun ξ => φ ξ.1 ξ.2.1 ξ.2.2) (fun f => hφ₁ f.1 f.2.1 f.2.2)
  have : NatTrans.IsMonoidal e.hom :=
    { unit := (Category.assoc _ _ _).trans hφ₃
      tensor := fun ξ ξ' =>
        (Category.assoc _ _ _).trans (hφ₂ ξ.1 ξ'.1 ξ.2.1 ξ'.2.1 ξ.2.2 ξ'.2.2) }
  exact ⟨e, this, inferInstanceAs (NatTrans.IsMonoidal e.inv)⟩

attribute [local instance] TensorCat.sectLUnitMonoidal TensorCat.sectRUnitMonoidal

section Unit

variable {C V : Type*} [Category C] [Category V] [MonoidalCategory C] [MonoidalCategory V]

/-- A right unit constraint is a monoidal isomorphism `c ⊠ 𝟙 ≅ c`. -/
theorem exists_sectLUnitIso {U : C × V ⥤ C} [U.Monoidal] (hU : IsRightUnitProduct U) :
    ∃ e : Prod.sectL C (𝟙_ V) ⋙ U ≅ 𝟭 C, NatTrans.IsMonoidal e.hom := by
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := hU
  refine ⟨NatIso.ofComponents ψ (fun f => hψ₁ f), ?_, ?_⟩
  · have h : ε (Prod.sectL C (𝟙_ V) ⋙ U) = ε U :=
      (congrArg (ε U ≫ ·) (U.map_id _)).trans (Category.comp_id _)
    exact (congrArg (· ≫ (ψ (𝟙_ C)).hom) h).trans hψ₃
  · exact fun c c' => ((Category.assoc _ _ _).trans (hψ₂ c c')).trans (Category.comp_id _).symm

/-- A left unit constraint is a monoidal isomorphism `𝟙 ⊠ c ≅ c`. -/
theorem exists_sectRUnitIso {U : V × C ⥤ C} [U.Monoidal] (hU : IsLeftUnitProduct U) :
    ∃ e : Prod.sectR (𝟙_ V) C ⋙ U ≅ 𝟭 C, NatTrans.IsMonoidal e.hom := by
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := hU
  refine ⟨NatIso.ofComponents ψ (fun f => hψ₁ f), ?_, ?_⟩
  · have h : ε (Prod.sectR (𝟙_ V) C ⋙ U) = ε U :=
      (congrArg (ε U ≫ ·) (U.map_id _)).trans (Category.comp_id _)
    exact (congrArg (· ≫ (ψ (𝟙_ C)).hom) h).trans hψ₃
  · exact fun c c' => ((Category.assoc _ _ _).trans (hψ₂ c c')).trans (Category.comp_id _).symm

end Unit

end BraidedDualizability.TensDual
