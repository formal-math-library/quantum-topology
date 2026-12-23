/-
The generators of `id_C ⊠ coev` are linear over the generators of the triple product, in the
presentable setting.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.Evaluation
import Canon.Lemmas.BraidedDualizability.MopDual.ExternalProductLinear
import Canon.Lemmas.BraidedDualizability.MopDual.ZigzagGenerators
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse

/-!
# The first factor of the zigzag on generators, in the presentable setting

Let `C` be a tensor category in the presentable setting, `E'` a product `Cᴹᵒᵖ ⊠ C`, `W` a product
`C ⊠ E'` and `I` an external product of the identity bimodule category of `C` and the coevaluation.

* `zigzagSource eI`: the generators `x ⊠ y` of `I`, dense for cocontinuous functors
  (`isCocontDense_zigzagSource`).
* `exists_linearOver_zigzagSource`: they commute with the outer left action of `C` and the zigzag
  right action, compatibly.

The argument is the one of `Canon.Lemmas.TensorCat.Dual.ZigzagSource` for finite tensor categories.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] {C E' W : TensCat k} {P' : TensCat.Product (mop C) C E'}
  {T : TensCat.Product C E' W} {U : TensCat.Product C (BrTensCat.vect k).toTensCat C}
  {I : BimodCatB C W}

attribute [local instance] zigzagRightAction zigzagOuterLeftAction zigzagRightBimodule

attribute [local instance] TensorCat.prodLeftAction TensorCat.prodRightAction
  TensorCat.prodBimoduleCategory TensorCat.sectLUnitMonoidal

/-- The identity functor of `C × C`, with values in the product of the underlying categories of
the identity bimodule category of `C` and of the coevaluation. -/
def toCoevaluationProd (P' : TensCat.Product (mop C) C E') :
    C.carrier × C.carrier ⥤ (BimodCatB.regular C).carrier × (coevaluation P').carrier :=
  𝟭 (C.carrier × C.carrier)

/-- The zigzag right action on `C × C` is the componentwise action of `C × E'` on `C` and on the
coevaluation, through the functor `(c₁, d, c₂) ↦ (c₁, d ⊠ c₂)`. -/
noncomputable def coevaluationRightLinearOver (P' : TensCat.Product (mop C) C E') :
    TensorCat.RightLinearOver ((𝟭 C.carrier).prod P'.functor) (toCoevaluationProd P') where
  iso i ξ := (Iso.refl (i.1 ⊗ ξ.1)).prod (coevaluationIso P' i.2 ξ.2).symm
  naturality_left {i i'} g ξ :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (TensorCat.comp_inv_eq_inv_comp (coevaluationIso P' i.2 ξ.2) (coevaluationIso P' i'.2 ξ.2)
        (coevaluationIso_naturality_left P' g.2 ξ.2))
  naturality_right i {ξ ξ'} f :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (TensorCat.comp_inv_eq_inv_comp (coevaluationIso P' i.2 ξ.2) (coevaluationIso P' i.2 ξ'.2)
        (coevaluationIso_naturality_right P' i.2 f.2))
  associativity i ξ ξ' := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ i.1 ◁ 𝟙 _ ≫ (α_ i.1 ξ.1 ξ'.1).inv = (α_ i.1 ξ.1 ξ'.1).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ ξ'.1
      simp
    · exact TensorCat.rightComparison_inv_associativity (μ P'.functor ξ.2 ξ'.2)
        (δ P'.functor ξ.2 ξ'.2) (Functor.Monoidal.δ_μ _ _ _) _ _ _ _
        (coevaluationIso_associativity P' i.2 ξ.2 ξ'.2)
  unitality i := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ i.1 ◁ 𝟙 _ ≫ (ρ_ i.1).hom = (ρ_ i.1).hom
      simp
    · exact TensorCat.rightComparison_inv_unitality (ε P'.functor) (η P'.functor)
        (Functor.Monoidal.η_ε _) _ _ (coevaluationIso_unitality P' i.2)

/-- The outer left action of `C` on `C × C` is the componentwise action of `C × Vect` on `C` and
on the coevaluation, through the functor `c ↦ (c, k)`. -/
noncomputable def coevaluationLeftLinearOver (P' : TensCat.Product (mop C) C E') :
    TensorCat.LeftLinearOver (Prod.sectL C.carrier (𝟙_ (BrTensCat.vect k).toTensCat.carrier))
      (toCoevaluationProd P') where
  iso c i := (Iso.refl (c ⊗ i.1)).prod
    (λₗ[(BrTensCat.vect k).toTensCat.carrier] ((toCoevaluationProd P').obj i).2).symm
  naturality_left {c c'} f i := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ (λₗ[(BrTensCat.vect k).toTensCat.carrier] ((toCoevaluationProd P').obj i).2).inv =
      (λₗ[(BrTensCat.vect k).toTensCat.carrier] ((toCoevaluationProd P').obj i).2).inv ≫
        𝟙 (𝟙_ (BrTensCat.vect k).toTensCat.carrier) ⊵ₗ ((toCoevaluationProd P').obj i).2
    simp
  naturality_right c {i i'} g :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (MonoidalLeftAction.actionUnitIso_inv_naturality (C := (BrTensCat.vect k).toTensCat.carrier)
        (D := (coevaluation P').carrier) g.2).symm
  associativity c c' i := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ 𝟙 _ ▷ i.1 ≫ (α_ c c' i.1).hom = (α_ c c' i.1).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 _
      simp
    · exact TensorCat.leftUnitIso_inv_associativity (A := (BrTensCat.vect k).toTensCat.carrier)
        ((toCoevaluationProd P').obj i).2
  unitality i := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ 𝟙 _ ▷ i.1 ≫ (λ_ i.1).hom = (λ_ i.1).hom
      simp
    · change (λₗ[(BrTensCat.vect k).toTensCat.carrier] ((toCoevaluationProd P').obj i).2).inv ≫
        𝟙 (𝟙_ (BrTensCat.vect k).toTensCat.carrier) ⊵ₗ ((toCoevaluationProd P').obj i).2 ≫
          (λₗ[(BrTensCat.vect k).toTensCat.carrier] ((toCoevaluationProd P').obj i).2).hom = 𝟙 _
      simp

/-- The two linear structures of the identity functor of `C × C` are compatible. -/
theorem isBilinearOver_coevaluation (P' : TensCat.Product (mop C) C E') :
    TensorCat.IsBilinearOver (coevaluationLeftLinearOver P') (coevaluationRightLinearOver P') := by
  intro c i ξ
  refine Prod.ext ?_ ?_
  · change (α_ c i.1 ξ.1).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ ξ.1 ≫ (α_ c i.1 ξ.1).hom
    simp
  · exact TensorCat.rightComparison_inv_leftUnitIso (A := (BrTensCat.vect k).toTensCat.carrier)
      (P'.functor.obj ξ.2) (coevaluationIso P' i.2 ξ.2)

/-- The generators `x ⊠ y` of a product `id_C ⊠ coev`, as a functor from `C × C`. -/
def zigzagSource
    (eI : BimodCatB.ExternalProduct (BimodCatB.regular C) (coevaluation P') U T I) :
    C.carrier × C.carrier ⥤ I.carrier :=
  Functor.uncurry.obj eI.functor

/-- The generators `x ⊠ y` of `id_C ⊠ coev` are dense for cocontinuous functors. -/
theorem isCocontDense_zigzagSource
    (eI : BimodCatB.ExternalProduct (BimodCatB.regular C) (coevaluation P') U T I) :
    IsCocontDense k (zigzagSource eI) := by
  have h := isCocontDense_product eI.isDeligneKellyProduct
  exact h

/-- The generators `x ⊠ y` of `id_C ⊠ coev` commute with the left action of `C`, and with the
zigzag right action through the generators of the triple product; the two structures are
compatible. -/
theorem exists_linearOver_zigzagSource (hU : IsRightUnitProduct U.functor)
    (eI : BimodCatB.ExternalProduct (BimodCatB.regular C) (coevaluation P') U T I) :
    ∃ (lo : TensorCat.LeftLinearOver (𝟭 C.carrier) (zigzagSource eI))
      (r : TensorCat.RightLinearOver (zigzagGenerators P' T) (zigzagSource eI)),
        TensorCat.IsBilinearOver lo r := by
  obtain ⟨eψ, hψ⟩ := exists_sectLUnitIso hU
  let eT : (𝟭 C.carrier).prod P'.functor ⋙ T.functor ≅ zigzagGenerators P' T := Iso.refl _
  have : NatTrans.IsMonoidal eT.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (zigzagGenerators P' T)))
  exact ⟨((coevaluationLeftLinearOver P').comp (externalLeftLinearOver eI)).ofIso eψ,
    ((coevaluationRightLinearOver P').comp (externalRightLinearOver eI)).ofIso eT,
    ((isBilinearOver_coevaluation P').comp (isBilinearOver_external eI)).ofIso eψ eT⟩

end BraidedDualizability.TensDual
