import Canon.Lemmas.DeligneProduct.Solvable.Base
import Canon.Lemmas.DeligneProduct.Solvable.ComponentOne
import Canon.Lemmas.DeligneProduct.Solvable.Faithful
import Canon.Lemmas.DeligneProduct.Solvable.Grading
import Canon.Lemmas.DeligneProduct.Solvable.ProdComp
import Canon.Lemmas.DeligneProduct.Solvable.Swap
import Canon.Lemmas.TensorCat.CyclicallyNilpotentEquivalence
import Canon.Lemmas.TensorCat.NilpotentExtension

/-!
# A Deligne product of cyclically nilpotent fusion categories is cyclically nilpotent

Let `T : C × D ⥤ E` exhibit the fusion category `E` as a Deligne
product of the fusion categories `C` and `D`, compatibly with units and tensor products up to
isomorphism (`TensorCat.IsMultiplicativeDeligneProduct`). If `C` and `D` are cyclically
nilpotent, so is `E` (`TensorCat.IsCyclicallyNilpotent.of_isMultiplicativeDeligneProduct`).

Induction on the chain of `C`, then on the chain of `D`: a faithful grading of a factor by a
cyclic group induces a faithful grading of the product, whose component of degree `1` is a
Deligne product of the component of the factor and the other factor; the factors may be
exchanged and replaced by tensor equivalent categories; a Deligne product of two copies of
the vector spaces is the vector spaces.
-/

universe w v u₁ u₂ u₃ x

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [IsFusion k C] [IsFusion k D] [IsFusion k E]

omit [IsFusion k C] in
/-- The step of the induction: a multiplicative Deligne product whose first factor has a
faithful grading by a cyclic group is cyclically nilpotent as soon as the multiplicative
Deligne products of a model of the component of degree `1` with the second factor are. -/
theorem IsCyclicallyNilpotent.of_isMultiplicativeDeligneProduct_of_grading {T : C × D ⥤ E}
    (hT : IsMultiplicativeDeligneProduct k T) {G : Type x} [Group G] [IsCyclic G]
    (γ : Grading G C) (hγ : γ.IsFaithful)
    {C₀ : Type u₁} [Category.{v} C₀] [Preadditive C₀] [Linear k C₀] [MonoidalCategory C₀]
    (hC₀ : IsTensorEquivalent k C₀ (γ.component 1).FullSubcategory)
    (ih : ∀ {E₁ : Type u₃} [Category.{v} E₁] [Preadditive E₁] [Linear k E₁]
      [MonoidalCategory E₁] [IsFusion k E₁] (T₁ : C₀ × D ⥤ E₁),
      IsMultiplicativeDeligneProduct k T₁ → IsCyclicallyNilpotent k E₁) :
    IsCyclicallyNilpotent k E := by
  obtain ⟨γE, hγE⟩ := hT.exists_grading γ
  have hfaith : γE.IsFaithful := fun g => by
    obtain ⟨Z, hZ, hZ0⟩ := hT.toIsDeligneProduct.exists_leftDegree_not_isZero γ hγ g
    exact ⟨Z, (hγE g Z).2 hZ, hZ0⟩
  obtain ⟨T₁, hT₁⟩ := hT.exists_component_one γ γE hγE
  obtain ⟨F, hM, hF, hE⟩ := hC₀
  have := hF.additive
  have := hF.linear
  have : IsFusion k (γE.component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (γE.component 1)
  exact IsCyclicallyNilpotent.of_grading γE hfaith (IsTensorEquivalent.refl k _)
    (ih _ (hT₁.prod_comp F (𝟭 D)))

omit [IsFusion k C] [IsFusion k D] [IsFusion k E] in
/-- The induction, with the fusion hypotheses in the statement. -/
theorem IsCyclicallyNilpotent.of_isMultiplicativeDeligneProduct_aux
    (hC : IsCyclicallyNilpotent k C) : IsFusion k C →
    ∀ {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D],
    IsFusion k D → IsCyclicallyNilpotent k D →
    ∀ {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E],
    IsFusion k E → ∀ T : C × D ⥤ E, IsMultiplicativeDeligneProduct k T →
      IsCyclicallyNilpotent k E := by
  induction hC with
  | vec C h =>
    intro hfC D _ _ _ _ hfD hD
    induction hD with
    | vec D h' =>
      intro E _ _ _ _ hfE T hT
      exact IsCyclicallyNilpotent.vec E (hT.isTensorEquivalent_fgModuleCat h h')
    | extension D D₀ G γ hγ hD₀ hcn ih' =>
      intro E _ _ _ _ hfE T hT
      have hfD₀ : IsFusion k D₀ := Grading.isFusion_of_isTensorEquivalent_component_one k γ hD₀
      exact IsCyclicallyNilpotent.of_isMultiplicativeDeligneProduct_of_grading hT.swap γ hγ hD₀
        fun {E₁} _ _ _ _ hfE₁ T₁ hT₁ => ih' hfD₀ hfE₁ (CategoryTheory.Prod.swap C D₀ ⋙ T₁) hT₁.swap
  | extension C C₀ G γ hγ hC₀ hcn ih =>
    intro hfC D _ _ _ _ hfD hD E _ _ _ _ hfE T hT
    have hfC₀ : IsFusion k C₀ := Grading.isFusion_of_isTensorEquivalent_component_one k γ hC₀
    exact IsCyclicallyNilpotent.of_isMultiplicativeDeligneProduct_of_grading hT γ hγ hC₀
      fun {E₁} _ _ _ _ hfE₁ T₁ hT₁ => ih hfC₀ hfD hD hfE₁ T₁ hT₁

/-- **CN.** A multiplicative Deligne product of two cyclically nilpotent fusion categories,
itself a fusion category, is cyclically nilpotent. -/
theorem IsCyclicallyNilpotent.of_isMultiplicativeDeligneProduct {T : C × D ⥤ E}
    (hT : IsMultiplicativeDeligneProduct k T) (hC : IsCyclicallyNilpotent k C)
    (hD : IsCyclicallyNilpotent k D) : IsCyclicallyNilpotent k E :=
  IsCyclicallyNilpotent.of_isMultiplicativeDeligneProduct_aux hC inferInstance inferInstance hD
    inferInstance T hT

end TensorCat
