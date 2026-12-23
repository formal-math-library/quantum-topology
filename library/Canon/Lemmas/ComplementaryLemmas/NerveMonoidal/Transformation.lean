/-
Composites of natural transformations with values in the nerve of a category.
-/
import Canon.InfinityCat.MultilinearTransformation
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.NerveSquares
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.NerveExt

/-!
# Natural transformations into the nerve of a category

Natural transformations between maps into the nerve of a category compose exactly when their
components do.

## Main definitions and results

* `ComplementaryLemmas.NerveMonoidal.componentAt`: the component of a homotopy at a vertex.
* `ComplementaryLemmas.NerveMonoidal.componentAt_of_isComposite`: the components of a composite.
* `ComplementaryLemmas.NerveMonoidal.isComposite_of_components`: composites are seen on components.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

namespace ComplementaryLemmas.NerveMonoidal

/-- The component of a homotopy at a vertex. -/
abbrev componentAt {X K : SSet.{u}} (t : K ⊗ Δ[1] ⟶ X) (k : K _⦋0⦌) : X _⦋1⦌ :=
  t.app _ (K.σ 0 k, stdSimplex.objMk₁ 1)

/-- The components of a composite are composites. -/
theorem exists_triangle_of_isComposite {X K : SSet.{u}} {r s t : K ⊗ Δ[1] ⟶ X}
    (h : IsCompositeTransformation r s t) (k : K _⦋0⦌) :
    ∃ σ : X _⦋2⦌, X.δ 2 σ = componentAt r k ∧ X.δ 0 σ = componentAt s k ∧
      X.δ 1 σ = componentAt t k := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  refine ⟨σ.app _ (K.σ 0 (K.σ 0 k), SSet.yonedaEquiv (𝟙 _)), ?_, ?_, ?_⟩
  · refine (δ_naturality_apply σ _ _).symm.trans (congrArg (σ.app _) (Prod.ext ?_ ?_))
    · exact (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans
        (congrArg (K.σ 0) (SSet.δ_comp_σ_succ_apply (i := 0) k))
    · exact stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (by ext l; fin_cases l <;> rfl))
  · refine (δ_naturality_apply σ _ _).symm.trans (congrArg (σ.app _) (Prod.ext ?_ ?_))
    · exact SSet.δ_comp_σ_self_apply (i := 0) _
    · exact stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (by ext l; fin_cases l <;> rfl))
  · refine (δ_naturality_apply σ _ _).symm.trans (congrArg (σ.app _) (Prod.ext ?_ ?_))
    · exact SSet.δ_comp_σ_succ_apply (i := 0) _
    · exact stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (by ext l; fin_cases l <;> rfl))

variable {D : Type u} [Category.{v} D] {K : SSet.{max u v}} {r s t : K ⊗ Δ[1] ⟶ nerve D}

/-- Composites of natural transformations into a nerve exist. -/
theorem exists_isComposite (h : ι₁ ≫ r = ι₀ ≫ s) :
    ∃ c, IsCompositeTransformation r s c ∧ ι₀ ≫ c = ι₀ ≫ r ∧ ι₁ ≫ c = ι₁ ≫ s := by
  obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq (MapEdge.cls r rfl h ≫ MapEdge.cls s rfl rfl)
  exact ⟨c, (MapEdge.cls_comp_cls_iff r s c rfl h rfl rfl c₀ c₁).1 hc.symm, c₀, c₁⟩

/-- The component of a composite is the composite of the components. -/
theorem componentAt_of_isComposite (h : IsCompositeTransformation r s t) {k : K _⦋0⦌} {x y z : D}
    {f : x ⟶ y} {g : y ⟶ z} (hr : componentAt r k = ComposableArrows.mk₁ f)
    (hs : componentAt s k = ComposableArrows.mk₁ g) :
    componentAt t k = ComposableArrows.mk₁ (f ≫ g) := by
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := exists_triangle_of_isComposite h k
  obtain rfl : σ = ComposableArrows.mk₂ f g := LanglandsTheory.Hecke.nerve_triangle_ext
    ((σ₂.trans hr).trans (nerve.δ₂_mk₂_eq f g).symm)
    ((σ₀.trans hs).trans (nerve.δ₀_mk₂_eq f g).symm)
  exact σ₁.symm.trans (nerve.δ₁_mk₂_eq f g)

/-- In the nerve of a category, natural transformations compose when their components do. -/
theorem isComposite_of_components (h : ι₁ ≫ r = ι₀ ≫ s) (h₀ : ι₀ ≫ t = ι₀ ≫ r)
    (h₁ : ι₁ ≫ t = ι₁ ≫ s) (hc : ∀ k : K _⦋0⦌, ∃ (x y z : D) (f : x ⟶ y) (g : y ⟶ z),
      componentAt r k = ComposableArrows.mk₁ f ∧ componentAt s k = ComposableArrows.mk₁ g ∧
        componentAt t k = ComposableArrows.mk₁ (f ≫ g)) : IsCompositeTransformation r s t := by
  obtain ⟨c, hrs, c₀, c₁⟩ := exists_isComposite h
  obtain rfl : c = t := by
    refine FieldTheoryResults.DefectTriple.nerve_cylinder_hom_ext (c₀.trans h₀.symm) (c₁.trans h₁.symm)
      fun k => ?_
    obtain ⟨x, y, z, f, g, hf, hg, ht⟩ := hc k
    exact (componentAt_of_isComposite hrs hf hg).trans ht.symm
  exact hrs

end ComplementaryLemmas.NerveMonoidal
