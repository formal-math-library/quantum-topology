/-
Operators on test spaces are Fredholm if their pieces are.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Transfer
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Intertwined

/-!
# Localisation of Fredholm operators

A function is cut into pieces on other sets, and the pieces are glued.  If an operator and the
operators on the pieces correspond up to parts of order zero that are small at the ends, then it is
Fredholm if those on the pieces are.

## Main results

* `FarFloer.Taubes.TestSpace.isFredholm_of_pieces`
-/

open Set Filter Topology

noncomputable section

namespace FarFloer.Taubes.TestSpace

variable {X ι : Type*} [Fintype ι] {𝒳 : TestSpace X} {Y : ι → Type*} {𝒴 : ∀ i, TestSpace (Y i)}

/-- **Localisation.** -/
theorem isFredholm_of_pieces {𝓮 : Filter X} (hX : 𝒳.IsRellich 𝓮) {𝓯 : ∀ i, Filter (Y i)}
    (hY : ∀ i, (𝒴 i).IsRellich (𝓯 i)) (cut : ∀ i, Transfer 𝒳 (𝒴 i)) (glue : ∀ i, Transfer (𝒴 i) 𝒳)
    (hm : ∀ f ∈ 𝒳.tests, ∀ x, ∑ i, (glue i).m x ((cut i).m ((glue i).map x)
      (f ((cut i).map ((glue i).map x)))) = f x)
    (hn : ∀ f ∈ 𝒳.tests, ∀ x, ∑ i, (glue i).n x ((cut i).n ((glue i).map x)
      (f ((cut i).map ((glue i).map x)))) = f x)
    {A : 𝒳.potentials} {B : ∀ i, (𝒴 i).potentials}
    (hB : ∀ i, ((𝒴 i).operator (B i)).IsFredholm)
    (hcut : ∀ i, ∀ ε > 0, ∀ᶠ x in 𝓮, ∀ y, (cut i).map y = x → ‖(cut i).defect A (B i) y‖ ≤ ε)
    (hglue : ∀ i, ∀ ε > 0, ∀ᶠ y in 𝓯 i, ∀ x, (glue i).map x = y →
      ‖(glue i).defect (B i) A x‖ ≤ ε) : (𝒳.operator A).IsFredholm := by
  have h1 : ∑ i, (glue i).onFields ∘L (cut i).onFields = .id ℝ 𝒳.fields := by
    refine ContinuousLinearMap.coeFn_injective (denseRange_graph.equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun f => ?_))
    simp only [Function.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, Transfer.onFields_graph]
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    refine (map_sum 𝒳.graph _ _).symm.trans (congrArg 𝒳.graph (Subtype.ext (funext fun x => ?_)))
    refine Eq.trans ?_ (hm f f.2 x)
    rw [Submodule.coe_sum, Finset.sum_apply]
  have h2 : ∑ i, (glue i).onValues ∘L (cut i).onValues = .id ℝ 𝒳.values := by
    refine ContinuousLinearMap.coeFn_injective (denseRange_value.equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun f => ?_))
    refine Subtype.ext (BoundedMap.ext fun x => Eq.trans ?_ (hn f f.2 x))
    simp only [Function.comp_apply, FunLike.coe_sum, Finset.sum_apply, Submodule.coe_sum,
      BoundedMap.sum_apply]
    rfl
  refine FloerAnalysis.isFredholm_of_localisation (fun i => (𝒴 i).operator (B i)) hB
    (fun i => (glue i).onFields) (fun i => (cut i).onFields) (fun i => (glue i).onValues)
    (fun i => (cut i).onValues) ?_ ?_ (fun i => ?_) fun i => ?_
  · rw [h1, sub_self]
    exact isCompactOperator_zero
  · rw [h2, sub_self]
    exact isCompactOperator_zero
  · exact FurtherProofs.PropertyP.isCompactOperator_of_mem_approximable
      ((glue i).operator_sub_mem (hY i) (hglue i))
  · exact FurtherProofs.PropertyP.isCompactOperator_of_mem_approximable
      ((cut i).operator_sub_mem hX (hcut i))

end FarFloer.Taubes.TestSpace
