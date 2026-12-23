import Canon.AlgebraicTopology.Quasicategory.Fundamental
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

open CategoryTheory Simplicial

namespace SSet.WideningSubcategory

/-- The inner horn `Λ[2, 1]` is not a quasi-category: a filler of the identity `Λ[2, 1] ⟶ Λ[2, 1]`
along `Λ[2, 1] ⊆ Δ[2]` would send the top simplex of `Δ[2]` to a 2-simplex of the horn that meets
every vertex, and the horn has none.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 1.10.
Catalogue: ht-con-1-full-subcategory-of-an-1-category. -/
theorem not_quasicategory_horn : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  refine (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, ?_⟩)
  exact hv j

/-- The whole of any simplicial set `A` is a subcategory of `A`: the pullback of the nerve of the
subcategory `hA ⊆ hA` (all objects, all morphisms) along the unit `A ⟶ N(hA)`.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 1.10.
Catalogue: ht-con-1-full-subcategory-of-an-1-category. -/
theorem isSubcategory_top (A : SSet.{u}) : (⊤ : A.Subcomplex).IsSubcategory := by
  refine ⟨⟨Set.univ, ⊤, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
    fun _ _ ↦ MorphismProperty.top_apply _, fun _ _ _ _ _ _ _ ↦ MorphismProperty.top_apply _⟩, ?_⟩
  ext n σ
  exact ⟨fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ _ ↦ MorphismProperty.top_apply _⟩, fun _ ↦ trivial⟩

/-- The witness of the width: the inner horn `Λ[2, 1]`, which is no ∞-category
(`not_quasicategory_horn`), has a subcategory in the sense of `SSet.Subcomplex.IsSubcategory`,
namely its whole. The witness is degenerate, the maximal subcategory; no other subcategory of the
horn is given here.

See more: Barwick, On the algebraic K-theory of higher categories, Recollection 1.10.
Catalogue: ht-con-1-full-subcategory-of-an-1-category. -/
theorem isSubcategory_top_horn :
    (⊤ : (Λ[2, 1] : SSet.{u}).Subcomplex).IsSubcategory ∧
      ¬ (Λ[2, 1] : SSet.{u}).Quasicategory :=
  ⟨isSubcategory_top _, not_quasicategory_horn⟩

/-- An instance inside the source's case: for the ∞-category `N(0 < 1)` (a quasi-category, as the
nerve of
a category), its whole is a subcategory.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 1.10.
Catalogue: ht-con-1-full-subcategory-of-an-1-category. -/
theorem isSubcategory_top_nerve :
    (nerve (Fin 2)).Quasicategory ∧ (⊤ : (nerve (Fin 2)).Subcomplex).IsSubcategory :=
  ⟨inferInstance, isSubcategory_top _⟩

end SSet.WideningSubcategory
