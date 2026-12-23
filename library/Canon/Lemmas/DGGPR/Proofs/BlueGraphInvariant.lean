/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DGGPR.StateSpace.Proofs.GraphValue.Existence
import Canon.Lemmas.DGGPR.Bichrome.RedLinks
import Canon.Lyubashenko.RenormalizedInvariant.Proofs

/-!
# The renormalised invariant of blue graphs in closed manifolds

A graph with blue edges only in a closed manifold has the renormalised invariant of a bichrome graph
and that of a ribbon graph labelled by the category.  Over a unimodular category they agree.

## Main results

* `DGGPR.exists_isRenormalizedValueAt_iff_of_blue`: the two invariants of a blue graph agree.
-/

open scoped Manifold ContDiff
open CategoryTheory LatticeConjectures.Skein MonoidalCategory RibbonGraphB TensorCat

universe v u

namespace DGGPR

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {Λ : 𝟙_ C ⟶ F} {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **A graph with blue edges only has one renormalised invariant**: as a bichrome graph and as a
ribbon graph labelled by `C` it has the same values. -/
theorem exists_isRenormalizedValueAt_iff_of_blue [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) (hθ : IsRibbon θ)
    (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i) {T₀ : InManifold C o}
    (h₀ : ∃ e ∈ T₀.strands, Projective e.2.2.2) {T : InManifold (BichromeColour C) o}
    (hT : T.figure = mapFigure (Functor.const (Discrete C)) T₀.figure) (z : k) :
    (∃ V, IsRenormalizedValueAt k θ hF Λ t D δ T V z) ↔
      ∃ V, Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T₀ V z := by
  obtain ⟨a, rfl⟩ := hC.1.abelian
  have : Nontrivial C := by
    obtain ⟨X, hX⟩ := (inferInstance : Limits.HasZeroObject C)
    exact ⟨X, 𝟙_ C, fun h => Simple.not_isZero (𝟙_ C) (h ▸ hX)⟩
  refine ⟨fun ⟨V, hz⟩ => ⟨V, (isRenormalizedValueAt_iff hT V z).1 hz⟩, fun ⟨W, hz⟩ => ?_⟩
  obtain ⟨hN, n, L, Tb, φ, G, κ, x, h, hx, -⟩ := id hz
  obtain ⟨e, he, hP⟩ := id h₀
  obtain ⟨r, hr, hcol⟩ := Lyubashenko.exists_ribbon_of_mem_strands h he
  have hκ : ∀ j, G.graph.annular (κ j) = true := fun j => (h.2.2.1 j).1
  obtain ⟨y, hy⟩ := IsBichrome.exists_isGraphValueAt k hθ hx.2.1 hx.1 (isBichrome_redAlong i G hκ)
    hP (r := r) ((if_neg hr).trans (congrArg BichromeColour.blue hcol))
  have hz' : IsRenormalizedValueAt k θ hF Λ t D δ T e.2.2.2 _ :=
    ⟨hN, n, L, Tb, φ, redAlong G hκ, κ, y, isSurgeryPresentation_redAlong hT hκ h,
      fun j => if_pos ⟨j, rfl⟩, hy, rfl⟩
  obtain ⟨hΛ, m, ε, hm, hε, hΛi⟩ := hx.2.1
  obtain ⟨dp, dm, ⟨ε', θF, hε', hθF, hdp, hdm, hp, hq⟩, hD, rfl⟩ := hN
  obtain rfl : ε' = ε := hF.hom_ext fun X => (hε'.2 X).trans (hε.2 X).symm
  have hid : Lyubashenko.IsPairDiffeomorphism (Diffeomorph.refl (𝓡 3) M ∞) T₀ T₀ := by
    refine ⟨Manifold.Orientation.Preserves.id o, InManifold.carries_iff.2
      ⟨((Set.image_congr fun p _ => ?_).trans (Set.image_id _)).symm, (Set.image_id _).symm⟩⟩
    simp only [Diffeomorph.coe_refl, mfderiv_id]
    rfl
  obtain rfl := ((Lyubashenko.renormalized_invariant_proved hC h1 hθ hu).2 hF hm hε hθF hΛ hΛi hdp
    hdm (mul_ne_zero hp hq) hD hx.1 T₀ h₀).2 M o T₀ _ hid _ _ _ _ hz
      ((isRenormalizedValueAt_iff hT _ _).1 hz')
  exact ⟨_, hz'⟩

end DGGPR
