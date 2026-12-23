/-
The generators of `ev ⊠ id_C` are linear over the generators of the triple product, in the
presentable setting.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.Evaluation
import Canon.Lemmas.BraidedDualizability.MopDual.ExternalProductLinear
import Canon.Lemmas.BraidedDualizability.MopDual.ZigzagGenerators
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse

/-!
# The second factor of the zigzag on generators, in the presentable setting

Let `C` be a tensor category in the presentable setting, `E` a product `C ⊠ Cᴹᵒᵖ`, `W` a triple
product presented as `C ⊠ (Cᴹᵒᵖ ⊠ C)` and as `E ⊠ C`, and `J` an external product of the
evaluation and the identity bimodule category of `C`.

* `zigzagTarget eJ`: the generators `u ⊠ v` of `J`, dense for cocontinuous functors
  (`isCocontDense_zigzagTarget`).
* `exists_linearOver_zigzagTarget`: they commute with the zigzag left action and the outer right
  action of `C`, compatibly.

The argument is the one of `Canon.Lemmas.TensorCat.Dual.ZigzagTarget` for finite tensor categories.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] {C E E' W : TensCat k} {P : TensCat.Product C (mop C) E}
  {P' : TensCat.Product (mop C) C E'} {T : TensCat.Product C E' W}
  {T' : TensCat.Product E C W} {U' : TensCat.Product (BrTensCat.vect k).toTensCat C C}
  {J : BimodCatB W C}

attribute [local instance] zigzagLeftAction zigzagOuterRightAction zigzagLeftBimodule

attribute [local instance] TensorCat.prodLeftAction TensorCat.prodRightAction
  TensorCat.prodBimoduleCategory TensorCat.sectRUnitMonoidal

/-- The identity functor of `C × C`, with values in the product of the underlying categories of
the evaluation and of the identity bimodule category of `C`. -/
def toEvaluationProd (P : TensCat.Product C (mop C) E) :
    C.carrier × C.carrier ⥤ (evaluation P).carrier × (BimodCatB.regular C).carrier :=
  𝟭 (C.carrier × C.carrier)

/-- The zigzag left action on `C × C` is the componentwise action of `E × C` on the evaluation
and on `C`, through the functor `(c₁, d, c₂) ↦ (c₁ ⊠ d, c₂)`. -/
noncomputable def evaluationLeftLinearOver (P : TensCat.Product C (mop C) E) :
    TensorCat.LeftLinearOver (zigzagBracketing P) (toEvaluationProd P) where
  iso ξ j := (evaluationIso P (ξ.1, ξ.2.1) j.1).symm.prod (Iso.refl (ξ.2.2 ⊗ j.2))
  naturality_left {ξ ξ'} f j :=
    Prod.ext
      (TensorCat.comp_inv_eq_inv_comp (evaluationIso P (ξ.1, ξ.2.1) j.1)
        (evaluationIso P (ξ'.1, ξ'.2.1) j.1)
        (evaluationIso_naturality_left P (Prod.mkHom f.1 f.2.1) j.1))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  naturality_right ξ {j j'} g :=
    Prod.ext
      (TensorCat.comp_inv_eq_inv_comp (evaluationIso P (ξ.1, ξ.2.1) j.1)
        (evaluationIso P (ξ.1, ξ.2.1) j'.1)
        (evaluationIso_naturality_right P (ξ.1, ξ.2.1) g.1))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity ξ ξ' j := by
    refine Prod.ext ?_ ?_
    · exact TensorCat.leftComparison_inv_associativity (μ P.functor (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1))
        (δ P.functor (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1)) (Functor.Monoidal.δ_μ _ _ _) _ _ _ _
        (evaluationIso_associativity P (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1) j.1)
    · change 𝟙 _ ≫ 𝟙 _ ▷ j.2 ≫ (α_ ξ.2.2 ξ'.2.2 j.2).hom =
        (α_ ξ.2.2 ξ'.2.2 j.2).hom ≫ 𝟙 _ ≫ ξ.2.2 ◁ 𝟙 _
      simp
  unitality j := by
    refine Prod.ext ?_ ?_
    · exact TensorCat.leftComparison_inv_unitality (ε P.functor) (η P.functor)
        (Functor.Monoidal.η_ε _) _ _ (evaluationIso_unitality P j.1)
    · change 𝟙 _ ≫ 𝟙 _ ▷ j.2 ≫ (λ_ j.2).hom = (λ_ j.2).hom
      simp

/-- The outer right action of `C` on `C × C` is the componentwise action of `Vect × C` on the
evaluation and on `C`, through the functor `c ↦ (k, c)`. -/
noncomputable def evaluationRightLinearOver (P : TensCat.Product C (mop C) E) :
    TensorCat.RightLinearOver (Prod.sectR (𝟙_ (BrTensCat.vect k).toTensCat.carrier) C.carrier)
      (toEvaluationProd P) where
  iso j c := (ρᵣ[(BrTensCat.vect k).toTensCat.carrier] ((toEvaluationProd P).obj j).1).symm.prod
    (Iso.refl (j.2 ⊗ c))
  naturality_left {j j'} g c :=
    Prod.ext (MonoidalRightAction.actionUnitIso_inv_naturality
        (C := (BrTensCat.vect k).toTensCat.carrier) (D := (evaluation P).carrier) g.1).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  naturality_right j {c c'} f := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (ρᵣ[(BrTensCat.vect k).toTensCat.carrier] ((toEvaluationProd P).obj j).1).inv =
      (ρᵣ[(BrTensCat.vect k).toTensCat.carrier] ((toEvaluationProd P).obj j).1).inv ≫
        ((toEvaluationProd P).obj j).1 ⊴ᵣ 𝟙 (𝟙_ (BrTensCat.vect k).toTensCat.carrier)
    simp
  associativity j c c' := by
    refine Prod.ext ?_ ?_
    · exact TensorCat.rightUnitIso_inv_associativity (A := (BrTensCat.vect k).toTensCat.carrier)
        ((toEvaluationProd P).obj j).1
    · change 𝟙 _ ≫ j.2 ◁ 𝟙 _ ≫ (α_ j.2 c c').inv = (α_ j.2 c c').inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ c'
      simp
  unitality j := by
    refine Prod.ext ?_ ?_
    · change (ρᵣ[(BrTensCat.vect k).toTensCat.carrier] ((toEvaluationProd P).obj j).1).inv ≫
        ((toEvaluationProd P).obj j).1 ⊴ᵣ 𝟙 (𝟙_ (BrTensCat.vect k).toTensCat.carrier) ≫
          (ρᵣ[(BrTensCat.vect k).toTensCat.carrier] ((toEvaluationProd P).obj j).1).hom = 𝟙 _
      simp
    · change 𝟙 _ ≫ j.2 ◁ 𝟙 _ ≫ (ρ_ j.2).hom = (ρ_ j.2).hom
      simp

/-- The two linear structures of the identity functor of `C × C` are compatible. -/
theorem isBilinearOver_evaluation (P : TensCat.Product C (mop C) E) :
    TensorCat.IsBilinearOver (evaluationLeftLinearOver P) (evaluationRightLinearOver P) := by
  intro ξ j c
  refine Prod.ext ?_ ?_
  · exact TensorCat.leftComparison_inv_rightUnitIso (B := (BrTensCat.vect k).toTensCat.carrier)
      (P.functor.obj (ξ.1, ξ.2.1)) (evaluationIso P (ξ.1, ξ.2.1) j.1)
  · change (α_ ξ.2.2 j.2 c).hom ≫ 𝟙 _ ≫ ξ.2.2 ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ c ≫ (α_ ξ.2.2 j.2 c).hom
    simp

/-- The generators `u ⊠ v` of a product `ev ⊠ id_C`, as a functor from `C × C`. -/
def zigzagTarget
    (eJ : BimodCatB.ExternalProduct (evaluation P) (BimodCatB.regular C) T' U' J) :
    C.carrier × C.carrier ⥤ J.carrier :=
  Functor.uncurry.obj eJ.functor

/-- The generators `u ⊠ v` of `ev ⊠ id_C` are dense for cocontinuous functors. -/
theorem isCocontDense_zigzagTarget
    (eJ : BimodCatB.ExternalProduct (evaluation P) (BimodCatB.regular C) T' U' J) :
    IsCocontDense k (zigzagTarget eJ) := by
  have h := isCocontDense_product eJ.isDeligneKellyProduct
  exact h

/-- The generators `u ⊠ v` of `ev ⊠ id_C` commute with the zigzag left action through the
generators of the triple product, and with the right action of `C`; the two structures are
compatible. -/
theorem exists_linearOver_zigzagTarget
    (hT : IsAssociatedProduct P.functor P'.functor T.functor T'.functor)
    (hU' : IsLeftUnitProduct U'.functor)
    (eJ : BimodCatB.ExternalProduct (evaluation P) (BimodCatB.regular C) T' U' J) :
    ∃ (l : TensorCat.LeftLinearOver (zigzagGenerators P' T) (zigzagTarget eJ))
      (ro : TensorCat.RightLinearOver (𝟭 C.carrier) (zigzagTarget eJ)),
        TensorCat.IsBilinearOver l ro := by
  obtain ⟨eφ, -, hφ⟩ := exists_zigzagGeneratorsIso hT
  obtain ⟨eψ, hψ⟩ := exists_sectRUnitIso hU'
  exact ⟨((evaluationLeftLinearOver P).comp (externalLeftLinearOver eJ)).ofIso eφ.symm,
    ((evaluationRightLinearOver P).comp (externalRightLinearOver eJ)).ofIso eψ,
    ((isBilinearOver_evaluation P).comp (isBilinearOver_external eJ)).ofIso eφ.symm eψ⟩

end BraidedDualizability.TensDual
