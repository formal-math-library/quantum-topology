/-
Two solutions glued along solid tori give a solution for the splice.
-/
import Canon.Bridge.Proofs.Knot.Solvable.SpliceBordism
import Canon.Lemmas.Knot.Solvable.H1Bordism

/-!
# Solutions of splices

Let `W₁` and `W₂` be `(m/2)`-solutions for `M₁` and `M₂`.  Gluing them along solid tori of their
boundaries which carry first homology gives an `(m/2)`-solution for the splice: it is an
`H₁`-bordism, and the Lagrangians with duals of the two pieces form one of the whole.

## Main results

* `TopManifold.IsSolution.exists_of_splice`
-/

open CategoryTheory AlgebraicTopology Function Supplements Set Topology

noncomputable section

namespace TopManifold

/-- **Solutions splice.**  From `(m/2)`-solutions for `M₁` and `M₂` and solid tori `z₁`, `z₂` in
them that carry first homology, with longitudes that carry the first homology of the complements,
the space covered by the two complements glued along their tori has an `(m/2)`-solution. -/
theorem IsSolution.exists_of_splice {m : ℕ} {M₁ M₂ M W₁ W₂ : Type} [TopologicalSpace M₁]
    [TopologicalSpace M₂] [TopologicalSpace M] [TopologicalSpace W₁] [TopologicalSpace W₂]
    {i₁ : C(M₁, W₁)} {i₂ : C(M₂, W₂)} (h₁ : IsSolution m i₁) (h₂ : IsSolution m i₂)
    {z₁ : C(Circle × ℂ, M₁)} {z₂ : C(Circle × ℂ, M₂)} (hz₁ : IsOpenEmbedding z₁)
    (hz₂ : IsOpenEmbedding z₂)
    (hH₁ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₁)))
    (hH₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₂)))
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (ha₁ : IsClosedEmbedding a₁) (ha₂ : IsClosedEmbedding a₂)
    {c₁ : C(Circle, ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ)} {c₂ : C(Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ)}
    (hc₁ : ∀ u, (c₁ u : M₁) = z₁ (u, 1)) (hc₂ : ∀ u, (c₂ u : M₂) = z₂ (u, 1))
    (hC₁ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₁)))
    (hC₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₂)))
    (hcov : Set.range a₁ ∪ Set.range a₂ = Set.univ)
    (hmeet : ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)), IsSolution m i := by
  obtain ⟨W, _, i, _, _, hi, -, -, -, -, -, -, -, -, -, -, hH, h⟩ :=
    h₁.isH1Bordism.exists_splice h₂.isH1Bordism hz₁ hz₂ hH₁ hH₂ ha₁ ha₂ hc₁ hc₂ hC₁ hC₂ hcov hmeet
  have := isTorsionFree_of_isSolution h₁
  have := isTorsionFree_of_isSolution h₂
  have := isTorsionFree_of_bijective hH
  exact ⟨W, _, i, (h (by omega) (hasDualClasses_of_isSolution h₁)
    (hasDualClasses_of_isSolution h₂)).isSolution hi⟩

end TopManifold

end
