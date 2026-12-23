import Canon.AlgebraicTopology.Quasicategory.Model.Cosmos
import Canon.AlgebraicTopology.Quasicategory.Model.Covariant
import Canon.AlgebraicTopology.SimplicialSet.Subdivision
import Canon.CategoryTheory.Limits.Weighted.Basic
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Canon.AlgebraicTopology.Quasicategory.Cocartesian

universe v u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
open scoped MonoidalCategory.ExternalProduct

namespace SSet

/-- Every edge `f : x → y` of `K` is inverted in `K̃♯`: there is a marked edge of `K̃♯` from the
image of `y` to the image of `x`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.5.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 2.3.2;
Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 6.1.1.
Catalogue: ht-con-free-inversion-functor. -/
theorem exists_marked_inverse_edge_freeInversion (K : SSet.{u}) (f : K _⦋1⦌) :
    ∃ e ∈ (Marked.freeInversion K).marked,
      (codiscreteRealization K).δ 1 e = (toFreeInversion K).app _ (K.δ 0 f) ∧
        (codiscreteRealization K).δ 0 e = (toFreeInversion K).app _ (K.δ 1 f) := by
  let F := CategoryOfElements.πOp K ⋙ codiscreteSimplex.{u}
  let r : (F.obj (op (K.elementsMk (op ⦋1⦌) f))) _⦋1⦌ :=
    (Codiscrete.equivFun (X := ULift.{u} (Fin 2)) (n := 1)).symm fun k ↦ ULift.up k.rev
  refine ⟨(colimit.ι F (op (K.elementsMk _ f))).app _ r, Set.mem_univ _, ?_, ?_⟩
  · have hw := colimit.w F (CategoryOfElements.homMk (K.elementsMk _ f)
      (K.elementsMk _ (K.δ 0 f)) (SimplexCategory.δ 0).op rfl).op
    change (colimit F).δ 1 _ = (colimit.ι F (op (K.elementsMk _ (K.δ 0 f)))).app _ _
    rw [← hw, NatTrans.comp_app, types_comp_apply, SimplicialObject.δ]
    refine (NatTrans.naturality_apply (colimit.ι F _) _ r).symm.trans
      (congrArg (fun t ↦ (colimit.ι F (op (K.elementsMk (op ⦋1⦌) f))).app (op ⦋0⦌) t) ?_)
    apply (Codiscrete.equivFun (X := ULift.{u} (Fin 2)) (n := 0)).injective
    funext k
    fin_cases k
    rfl
  · have hw := colimit.w F (CategoryOfElements.homMk (K.elementsMk _ f)
      (K.elementsMk _ (K.δ 1 f)) (SimplexCategory.δ 1).op rfl).op
    change (colimit F).δ 0 _ = (colimit.ι F (op (K.elementsMk _ (K.δ 1 f)))).app _ _
    rw [← hw, NatTrans.comp_app, types_comp_apply, SimplicialObject.δ]
    refine (NatTrans.naturality_apply (colimit.ι F _) _ r).symm.trans
      (congrArg (fun t ↦ (colimit.ι F (op (K.elementsMk (op ⦋1⦌) f))).app (op ⦋0⦌) t) ?_)
    apply (Codiscrete.equivFun (X := ULift.{u} (Fin 2)) (n := 0)).injective
    funext k
    fin_cases k
    rfl

/-- The map `K ⟶ K̃` is natural in `K`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.5.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §1, before Proposition
1.18 and before Proposition 1.20.
Catalogue: ht-con-free-inversion-functor. -/
theorem toFreeInversion_naturality {K L : SSet.{u}} (h : K ⟶ L) :
    toFreeInversion K ≫ codiscreteRealizationFunctor.map h = h ≫ toFreeInversion L := by
  ext n x
  exact congrArg (fun t ↦ t.app n (yonedaEquiv (codiscreteSimplexι.{u}.app n.unop)))
    (colimit.ι_pre (CategoryOfElements.πOp L ⋙ codiscreteSimplex.{u})
      (CategoryOfElements.map h).op (op (K.elementsMk n x)))

/-- `Δ[n]` is represented by `⦋n⦌` (Mathlib's `stdSimplex` is `uliftYoneda`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.5.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 2.3.2;
Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 6.1.1.
Catalogue: ht-con-free-inversion-functor. -/
def stdSimplexRepresentableBy (n : ℕ) : (Δ[n] : SSet.{u}).RepresentableBy ⦋n⦌ where
  homEquiv := Equiv.ulift.symm
  homEquiv_comp _ _ := rfl

/-- The value at `K = Δ[n]`: `K̃ ≅ 𝕀[n] = codiscreteSimplex ⦋n⦌`, and `K ⟶ K̃` is the inclusion
`codiscreteSimplexι : Δ[n] ⟶ 𝕀[n]` followed by that isomorphism (the colimit leg at the terminal
simplex `id ⦋n⦌`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.5.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §1, before Proposition
1.18 and before Proposition 1.20.
Catalogue: ht-con-free-inversion-functor. -/
theorem toFreeInversion_stdSimplex (n : ℕ) :
    ∃ g : codiscreteSimplex.obj ⦋n⦌ ⟶ (Δ[n] : SSet.{u}).codiscreteRealization,
      IsIso g ∧ codiscreteSimplexι.app ⦋n⦌ ≫ g = toFreeInversion Δ[n] := by
  have hT := (Functor.Elements.isInitialOfRepresentableBy
    (stdSimplexRepresentableBy.{u} n)).op
  refine ⟨colimit.ι (CategoryOfElements.πOp (Δ[n] : SSet.{u}) ⋙ codiscreteSimplex)
    (op (Functor.Elements.initialOfRepresentableBy (stdSimplexRepresentableBy n))),
    isIso_ι_of_isTerminal hT _, ?_⟩
  apply yonedaEquiv.injective
  rfl

/-- Degenerate case `K = ∅`: the free inversion of a simplicial set with no simplices has no
simplices (an empty colimit).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.5.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 2.3.2;
Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 6.1.1.
Catalogue: ht-con-free-inversion-functor. -/
theorem isEmpty_freeInversion_obj (K : SSet.{u}) (hK : ∀ n, IsEmpty (K.obj n))
    (m : SimplexCategoryᵒᵖ) : IsEmpty ((Marked.freeInversion K).toSSet.obj m) := by
  let E : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}
  let c : Cocone (CategoryOfElements.πOp K ⋙ codiscreteSimplex) :=
    { pt := E
      ι := { app := fun j ↦ (hK j.unop.1).elim j.unop.2
             naturality := fun j _ _ ↦ (hK j.unop.1).elim j.unop.2 } }
  exact ⟨fun y ↦ PEmpty.elim ((colimit.desc _ c).app m y)⟩

/-- Trivial Kan fibrations (right lifting against `∂Δⁿ ⟶ Δⁿ`) are Joyal fibrations.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Theorem 1.9; Stacks
Project, Tag 08NN.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
theorem rlp_I_le_joyalFibrations :
    modelCategoryQuillen.I.{u}.rlp ≤ joyalFibrations.{u} := by
  rw [← rlp_monomorphisms]
  exact MorphismProperty.antitone_rlp inf_le_left

/-- `joyalFibrations` agrees with the Joyal fibrations of `SSet.Joyal` (the right lifting class of
the monic categorical equivalences, `Quasicategory.Model.Covariant`), by definition.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531; Riehl, Categorical Homotopy Theory, Remark 15.4.5.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, Theorem 2.13 and the
paragraph after it; Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.2.34; Groth, A short
course on ∞-categories, arXiv:1007.2925.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
theorem joyalFibrations_eq_fibrations_joyal :
    joyalFibrations.{u} = (fibrations Joyal.{u} : MorphismProperty Joyal.{u}) :=
  rfl

end SSet

namespace QuasicategoryModelCosmosSanity

/-- `Δ[n] □ Δ[m]` is the presheaf on `Δ₊ × Δ₊` represented by `([n], [m])` (through Mathlib's
`prodOpEquiv : (Δ₊ × Δ₊)ᵒᵖ ≌ Δ₊ᵒᵖ × Δ₊ᵒᵖ`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 527.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815.
Catalogue: ht-con-external-product. -/
theorem nonempty_iso_yoneda_externalProduct (n m : AugmentedSimplexCategory) :
    Nonempty ((prodOpEquiv AugmentedSimplexCategory (D := AugmentedSimplexCategory)).inverse ⋙
      yoneda.obj (n, m) ≅ yoneda.obj n ⊠ yoneda.obj m) :=
  ⟨NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)⟩

/-- Degenerate case: if `X` is empty at every level, then `X □ Y` is empty at every pair of
levels (`(X □ Y)([n], [m]) = X_n × Y_m`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 527.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815.
Catalogue: ht-con-external-product. -/
theorem isEmpty_externalProduct_obj (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type u)
    (hX : ∀ a, IsEmpty (X.obj a)) (a b : AugmentedSimplexCategoryᵒᵖ) :
    IsEmpty ((X ⊠ Y).obj (a, b)) :=
  ⟨fun p ↦ (hX a).elim p.1⟩

/-- Statement (unproved): The colimit of
`F⋆ = yoneda ∘ ⊕ : Δ₊ × Δ₊ ⥤ Set^{Δ₊ᵒᵖ}` (`F⋆([n], [m]) = Δ[n] ⋆ Δ[m] = Δ[n + m + 1]`) weighted
by `X □ Y` is the join `X ⋆ Y = SSet.Augmented.presheafJoin.obj (X, Y)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 527.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815.
Catalogue: ht-con-external-product. -/
def presheafJoin_weightedColim_statement : Prop :=
  ∀ (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type)
    [HasWeightedColimit
      ((prodOpEquiv AugmentedSimplexCategory (D := AugmentedSimplexCategory)).functor ⋙ (X ⊠ Y))
      (tensor AugmentedSimplexCategory ⋙ yoneda)],
    Nonempty (((prodOpEquiv AugmentedSimplexCategory (D := AugmentedSimplexCategory)).functor ⋙
      (X ⊠ Y)).weightedColimObjObj (tensor AugmentedSimplexCategory ⋙ yoneda) ≅
        SSet.Augmented.presheafJoin.obj (X, Y))

end QuasicategoryModelCosmosSanity
