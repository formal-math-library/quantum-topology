import Canon.InfinityCat.MultilinearTransformation
import Canon.Lemmas.InfinityCat.Operators.DualPairAdjunction

/-!
# Composites of homotopies and of morphisms of diagrams

## Main results

* `ComplementaryLemmas.CoherentMonoidal.diagramHom_comp_iff`: a homotopy is a composite of two others, in
  the sense that a prism has them as faces, exactly when its morphism of diagrams is the composite.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

namespace ComplementaryLemmas.CoherentMonoidal

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}}

/-- Composites of morphisms of diagrams are witnessed by prisms. -/
theorem diagramHom_comp_iff {p q r : K ⟶ underlyingSSet C}
    {a b c : K ⊗ Δ[1] ⟶ underlyingSSet C} (a₀ : ι₀ ≫ a = p) (a₁ : ι₁ ≫ a = q) (b₀ : ι₀ ≫ b = q)
    (b₁ : ι₁ ≫ b = r) (c₀ : ι₀ ≫ c = p) (c₁ : ι₁ ≫ c = r) :
    diagramHom a a₀ a₁ ≫ diagramHom b b₀ b₁ = diagramHom c c₀ c₁ ↔
      IsCompositeTransformation a b c := by
  refine ⟨fun h => ?_, fun ⟨σ, h₂, h₀, h₁⟩ => ?_⟩
  · -- a triangle in the fibre gives a prism
    let P := pointwise C K
    let Fb : SSet.{u} := (fibre P.proj (NFin.pt 1) : SSet.{u})
    have : InnerFibration P.proj := P.isSymmetricMonoidal.isCoCartesianFibration.1
    let v : (K ⟶ underlyingSSet C) → Fb _⦋0⦌ := fun p =>
      ⟨diagram p, (vertex_mem_fibre_iff _ _ _).2 (proj_diagram p)⟩
    let l : ∀ {n : ℕ}, (K ⊗ Δ[n] ⟶ underlyingSSet C) → Fb _⦋n⦌ := fun c =>
      SSet.yonedaEquiv (Subcomplex.lift (diagramMap c)
        (range_le_fibre _ _ _ (diagramMap_proj c)))
    have hl : ∀ {n : ℕ} (c : K ⊗ Δ[n] ⟶ underlyingSSet C),
        (l c).1 = SSet.yonedaEquiv (diagramMap c) := fun c => rfl
    let e : ∀ (p q : K ⟶ underlyingSSet C) (c : K ⊗ Δ[1] ⟶ underlyingSSet C) (c₀ : ι₀ ≫ c = p)
        (c₁ : ι₁ ≫ c = q), Edge (v p) (v q) := fun p q c c₀ c₁ =>
      Edge.mk (l c) (Subtype.ext ((diagramEdge c c₀ c₁).src_eq))
        (Subtype.ext ((diagramEdge c c₀ c₁).tgt_eq))
    have he : Truncated.HomotopyCategory.homMk (e p q a a₀ a₁).toTruncated ≫
        Truncated.HomotopyCategory.homMk (e q r b b₀ b₁).toTruncated =
          Truncated.HomotopyCategory.homMk (e p r c c₀ c₁).toTruncated :=
      (underlyingToColours P).map_injective (((underlyingToColours P).map_comp _ _).trans
        (Subtype.ext (congrArg Subtype.val h)))
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e p q a a₀ a₁) (e q r b b₀ b₁)
      (e p r c c₀ c₁)).2 he
    obtain ⟨σ, hσ⟩ := exists_diagramMap (C := C) (K := K) (n := 1)
      (SSet.yonedaEquiv.symm s.simplex ≫ (fibre P.proj (NFin.pt 1)).ι)
      (by rw [Category.assoc, fibre_ι_comp, comp_const])
    have face : ∀ (i : Fin 3) (c : K ⊗ Δ[1] ⟶ underlyingSSet C),
        Fb.δ i s.simplex = l c → (K ◁ stdSimplex.δ i) ≫ σ = c := by
      intro i c hc
      apply diagramMap_injective
      rw [← comp_diagramMap, hσ]
      apply SSet.yonedaEquiv.injective
      rw [← hl, ← hc, stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    exact ⟨σ, face 2 a s.d₂, face 0 b s.d₀, face 1 c s.d₁⟩
  · have face : ∀ (i : Fin 3) (c : K ⊗ Δ[1] ⟶ underlyingSSet C),
        (K ◁ stdSimplex.δ i) ≫ σ = c →
        (pointwise C K).total.δ i (SSet.yonedaEquiv (diagramMap σ)) =
          SSet.yonedaEquiv (diagramMap c) := by
      rintro i c rfl
      rw [← comp_diagramMap, stdSimplex.yonedaEquiv_δ_comp]
    exact Subtype.ext (Truncated.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := diagramEdge a a₀ a₁) (e₁₂ := diagramEdge b b₀ b₁)
        (e₀₂ := diagramEdge c c₀ c₁) (SSet.yonedaEquiv (diagramMap σ)) (face 2 a h₂)
        (face 0 b h₀) (face 1 c h₁)).toTruncated)

end ComplementaryLemmas.CoherentMonoidal
