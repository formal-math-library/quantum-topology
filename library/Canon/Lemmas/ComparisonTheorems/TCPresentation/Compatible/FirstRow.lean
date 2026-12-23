/-
The Duskin nerve of a bicategory as its first row.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.Homotopies
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.FixedEnds
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Rows.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.ComparisonMap

/-!
# The Duskin nerve of a bicategory as its first row

* `ComparisonTheorems.TCPresentation.isIso_firstRow`: the Duskin nerve of a bicategory is isomorphic to
  that of its chains of length zero.
* `ComparisonTheorems.TCPresentation.IsReadAs.component_firstRow`: the edges of the homotopy of a
  transformation in the first row.
* `ComparisonTheorems.TCPresentation.eq_snd_comp_of_edges`: a homotopy to a nerve over an edge.
-/

universe u v w w'

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

section

variable (B : Type v) [Bicategory.{w, w'} B]

/-- The first row of a bicategory is its Duskin nerve. -/
instance isIso_firstRow : IsIso (firstRow B) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  exact (Function.Bijective.of_comp_iff' Chains.eval_bijective _).1 Function.bijective_id

variable {B}

/-- The edge of a 1-cell in the first row. -/
theorem firstRow_cellEdge {x y : B} (f : x ⟶ y) :
    (firstRow B).app _ (cellEdge f) = cellEdge (Chains.const ⦋0⦌ f) := by
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega
  · fin_cases i <;> rfl
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    rfl

/-- The edges of the homotopy of a transformation in the first row are its 1-cells. -/
theorem IsReadAs.component_firstRow {K : SSet.{max v w w'}} {X Y : Diagrams K B} {F : X ⟶ Y}
    {c : K ⊗ Δ[1] ⟶ duskinNerve B} (h : IsReadAs c F) (x : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ c ≫ firstRow B) =
      cellEdge (Chains.const ⦋0⦌ (F.app x)) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp, h.component, firstRow_cellEdge]

end

/-- A homotopy to a nerve lies over an edge if its ends and its edges do. -/
theorem eq_snd_comp_of_edges {D : Type u} [Category.{v} D] {K : SSet.{max u v}}
    {s t : (nerve D) _⦋0⦌} (f : Edge s t) {h : K ⊗ Δ[1] ⟶ nerve D}
    (h₀ : ι₀ ≫ h = SSet.const s) (h₁ : ι₁ ≫ h = SSet.const t)
    (hc : ∀ x : K _⦋0⦌, SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h) = f.edge) :
    h = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge := by
  refine cylinder_hom_ext (h₀.trans (ι₀_snd_edge f K).symm) (h₁.trans (ι₁_snd_edge f K).symm)
    fun x => ?_
  rw [← component_eq_app_σ, ← component_eq_app_σ, hc, lift_snd_assoc, Category.id_comp,
    Equiv.apply_symm_apply]

end ComparisonTheorems.TCPresentation
