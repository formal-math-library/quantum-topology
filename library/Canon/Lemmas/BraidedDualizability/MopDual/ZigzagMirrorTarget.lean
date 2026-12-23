/-
The generators of `id ⊠ ev` are linear over the generators of the triple product
`Cᴹᵒᵖ ⊠ (C ⊠ Cᴹᵒᵖ)`.
-/
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Lemmas.TensorCat.Dual.UnitSectionMonoidal
import Canon.Lemmas.BraidedDualizability.MopDual.ZigzagMirrorGenerators

/-!
# The second factor of the second zigzag on generators

Let `C` be a tensor category, `E` a product `C ⊠ Cᴹᵒᵖ`, `W` a triple product
`Cᴹᵒᵖ ⊠ (C ⊠ Cᴹᵒᵖ)`, and `J` a product `id ⊠ ev` of the identity bimodule category of the
monoidal opposite of `C` and the evaluation, a bimodule category from `W` to `Cᴹᵒᵖ`, the
latter presented as `Cᴹᵒᵖ ⊠ Vect`. The generators `z ⊠ u` of `J` form a functor
`Cᴹᵒᵖ × C ⥤ J` (`BraidedDualizability.TensDual.zigzagMirrorTarget`).

* `BraidedDualizability.TensDual.exists_linearOver_zigzagMirrorTarget`: this functor commutes with
  the left action `(d₁, c, d₂) ⊙ₗ (z, u) = (d₁ ⊗ z, (c ⊗ u) ⊗ d₂)` of the second zigzag
  through the generators `d₁ ⊠ (c ⊠ d₂)` of `W`, and with the right action
  `(z, u) ⊙ᵣ d = (z ⊗ d, u)` of `Cᴹᵒᵖ`, by compatible isomorphisms.

The left structure is the composite of two comparisons: of the two-sided action on `C`
with the action of `E` on the evaluation
(`BraidedDualizability.TensDual.mirrorEvaluationLeftLinearOver`), and of the external
product with the componentwise actions. The right structure is the composite of the unit
isomorphism of the action of vector spaces on the evaluation
(`BraidedDualizability.TensDual.mirrorEvaluationRightLinearOver`), of the external product,
and of the unit constraint `d ⊠ k ≅ d`.

The statement for the first zigzag is
`BraidedDualizability.TensDual.exists_linearOver_zigzagTarget`.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] {C E W : TensCat k}
  {P : TensCat.Product C (mop C) E} {T : TensCat.Product (mop C) E W}
  {U : TensCat.Product (mop C) (BrTensCat.vect k).toTensCat (mop C)}
  {J : BimodCatB W (mop C)}

attribute [local instance] zigzagMirrorLeftAction zigzagMirrorOuterRightAction
  zigzagMirrorLeftBimodule

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory sectLUnitMonoidal

/-- The identity functor of `Cᴹᵒᵖ × C`, with values in the product of the underlying
categories of the identity bimodule category of `Cᴹᵒᵖ` and of the evaluation. -/
def toMirrorEvaluationProd (P : TensCat.Product C (mop C) E) :
    (mop C).carrier × C.carrier ⥤ (BimodCatB.regular (mop C)).carrier × (evaluation P).carrier :=
  𝟭 ((mop C).carrier × C.carrier)

/-- The left action of the second zigzag of `Cᴹᵒᵖ × (C × Cᴹᵒᵖ)` on `Cᴹᵒᵖ × C` is the
componentwise action of `Cᴹᵒᵖ × E` on `Cᴹᵒᵖ` and on the evaluation, through the functor
`(d₁, c, d₂) ↦ (d₁, c ⊠ d₂)`. -/
noncomputable def mirrorEvaluationLeftLinearOver (P : TensCat.Product C (mop C) E) :
    LeftLinearOver ((𝟭 (mop C).carrier).prod P.functor) (toMirrorEvaluationProd P) where
  iso ξ j := (Iso.refl (ξ.1 ⊗ j.1)).prod (evaluationIso P ξ.2 j.2).symm
  naturality_left {ξ ξ'} f j :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (comp_inv_eq_inv_comp (evaluationIso P ξ.2 j.2) (evaluationIso P ξ'.2 j.2)
        (evaluationIso_naturality_left P f.2 j.2))
  naturality_right ξ {j j'} g :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (comp_inv_eq_inv_comp (evaluationIso P ξ.2 j.2) (evaluationIso P ξ.2 j'.2)
        (evaluationIso_naturality_right P ξ.2 g.2))
  associativity ξ ξ' j := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ 𝟙 _ ▷ j.1 ≫ (α_ ξ.1 ξ'.1 j.1).hom =
        (α_ ξ.1 ξ'.1 j.1).hom ≫ 𝟙 _ ≫ ξ.1 ◁ 𝟙 _
      simp
    · exact leftComparison_inv_associativity (μ P.functor ξ.2 ξ'.2) (δ P.functor ξ.2 ξ'.2)
        (Functor.Monoidal.δ_μ _ _ _) _ _ _ _ (evaluationIso_associativity P ξ.2 ξ'.2 j.2)
  unitality j := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ 𝟙 _ ▷ j.1 ≫ (λ_ j.1).hom = (λ_ j.1).hom
      simp
    · exact leftComparison_inv_unitality (ε P.functor) (η P.functor) (Functor.Monoidal.η_ε _) _ _
        (evaluationIso_unitality P j.2)

/-- The outer right action of `Cᴹᵒᵖ` on `Cᴹᵒᵖ × C` is the componentwise action of
`Cᴹᵒᵖ × Vect` on `Cᴹᵒᵖ` and on the evaluation, through the functor `d ↦ (d, k)`. -/
noncomputable def mirrorEvaluationRightLinearOver (P : TensCat.Product C (mop C) E) :
    RightLinearOver (Prod.sectL (mop C).carrier (𝟙_ (BrTensCat.vect k).toTensCat.carrier))
      (toMirrorEvaluationProd P) where
  iso j d := (Iso.refl (j.1 ⊗ d)).prod
    (ρᵣ[(BrTensCat.vect k).toTensCat.carrier] ((toMirrorEvaluationProd P).obj j).2).symm
  naturality_left {j j'} g d :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (MonoidalRightAction.actionUnitIso_inv_naturality (C := (BrTensCat.vect k).toTensCat.carrier)
        (D := (evaluation P).carrier) g.2).symm
  naturality_right j {d d'} f := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ (ρᵣ[(BrTensCat.vect k).toTensCat.carrier]
        ((toMirrorEvaluationProd P).obj j).2).inv =
      (ρᵣ[(BrTensCat.vect k).toTensCat.carrier] ((toMirrorEvaluationProd P).obj j).2).inv ≫
        ((toMirrorEvaluationProd P).obj j).2 ⊴ᵣ 𝟙 (𝟙_ (BrTensCat.vect k).toTensCat.carrier)
    simp
  associativity j d d' := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ j.1 ◁ 𝟙 _ ≫ (α_ j.1 d d').inv = (α_ j.1 d d').inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ d'
      simp
    · exact rightUnitIso_inv_associativity (A := (BrTensCat.vect k).toTensCat.carrier)
        ((toMirrorEvaluationProd P).obj j).2
  unitality j := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ j.1 ◁ 𝟙 _ ≫ (ρ_ j.1).hom = (ρ_ j.1).hom
      simp
    · change (ρᵣ[(BrTensCat.vect k).toTensCat.carrier]
          ((toMirrorEvaluationProd P).obj j).2).inv ≫
        ((toMirrorEvaluationProd P).obj j).2 ⊴ᵣ 𝟙 (𝟙_ (BrTensCat.vect k).toTensCat.carrier) ≫
          (ρᵣ[(BrTensCat.vect k).toTensCat.carrier]
            ((toMirrorEvaluationProd P).obj j).2).hom = 𝟙 _
      simp

/-- The two linear structures of the identity functor of `Cᴹᵒᵖ × C` are compatible. -/
theorem isBilinearOver_mirrorEvaluation (P : TensCat.Product C (mop C) E) :
    IsBilinearOver (mirrorEvaluationLeftLinearOver P) (mirrorEvaluationRightLinearOver P) := by
  intro ξ j d
  refine Prod.ext ?_ ?_
  · change (α_ ξ.1 j.1 d).hom ≫ 𝟙 _ ≫ ξ.1 ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ d ≫ (α_ ξ.1 j.1 d).hom
    simp
  · exact leftComparison_inv_rightUnitIso (B := (BrTensCat.vect k).toTensCat.carrier)
      (P.functor.obj ξ.2)
      (evaluationIso P ξ.2 j.2)

/-- The generators `z ⊠ u` of `id ⊠ ev` commute with the left action of the second zigzag of
`Cᴹᵒᵖ × (C × Cᴹᵒᵖ)` through the generators `d₁ ⊠ (c ⊠ d₂)` of the triple product, and with
the right action of `Cᴹᵒᵖ`; the two structures are compatible. -/
theorem exists_linearOver_zigzagMirrorTarget (hU : IsRightUnitProduct U.functor)
    (eJ : BimodCatB.ExternalProduct (BimodCatB.regular (mop C)) (evaluation P) T U J) :
    ∃ (l : LeftLinearOver (zigzagMirrorGenerators P T) (zigzagMirrorTarget eJ))
      (ro : RightLinearOver (𝟭 (mop C).carrier) (zigzagMirrorTarget eJ)),
      IsBilinearOver l ro := by
  obtain ⟨eψ, _⟩ := exists_sectLUnitIso hU
  let eT : (𝟭 (mop C).carrier).prod P.functor ⋙ T.functor ≅ (zigzagMirrorGenerators P T) :=
    Iso.refl _
  have : NatTrans.IsMonoidal eT.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (zigzagMirrorGenerators P T)))
  exact ⟨((mirrorEvaluationLeftLinearOver P).comp (externalLeftLinearOver eJ)).ofIso eT,
    ((mirrorEvaluationRightLinearOver P).comp (externalRightLinearOver eJ)).ofIso eψ,
    ((isBilinearOver_mirrorEvaluation P).comp (isBilinearOver_external eJ)).ofIso eT eψ⟩

end BraidedDualizability.TensDual
