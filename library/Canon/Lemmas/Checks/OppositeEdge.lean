import Canon.CGP.CompatibleTriple
import Canon.Lemmas.Checks.RibbonGraph.Meridian.Reversed

/-!
# The edge with the opposite direction

If an edge of a ribbon graph gets the opposite direction, then its meridians run backwards, so that
the colour of the new edge in a compatible triple has the opposite degree.

## Main results

* `Checks.OppositeEdge.hasDegree_neg`: the degree of the colour of the opposite edge.
-/

open AlgebraicTopology CGP Checks.RibbonGraph FundamentalGroup QuantumGroup RibbonGraphB UnrolledSl2
open scoped ContDiff Manifold

noncomputable section

namespace Checks.OppositeEdge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Let the ribbon graphs `T` and `T'` have the same points, with opposite directions of the edge
`e`.  If `T'` is compatible with the class `w` of the complement, then the colour of `e` in `T'` has
the degree `-w(m)`, for every meridian `m` of `e` in `T`. -/
theorem hasDegree_neg {r : ℕ} [NeZero r] {T T' : InManifold (WeightModuleB r) o}
    (hT : T'.support = T.support) {e : Set M} {X' : WeightModuleB r} (he' : T'.IsEdge e X')
    (h : ∀ x ∈ e, ∀ (τ ν : TangentSpace I x) (X : WeightModuleB r), T.IsEdge e X →
      ⟨x, τ, ν, X⟩ ∈ T.strands → ∃ ν' : TangentSpace I x, ⟨x, -τ, ν', X'⟩ ∈ T'.strands)
    {f : C(↥(T'.support)ᶜ, ↥(T.support)ᶜ)} (hf : ∀ x, (f x : M) = x)
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hw : IsCompatible r T' (singularCohomologyB.map ℤ _ 1 f w))
    {μ : C(Circle, ↥(T.support)ᶜ)} (hμ : T.IsMeridian e μ) :
    WeightModuleB.hasDegree r (-singularCohomologyB.evalLoop ℤ _ (circleLoop μ) w) X' := by
  let μ' : C(Circle, ↥(T'.support)ᶜ) :=
    ⟨fun z => ⟨μ z⁻¹, fun hz => (μ z⁻¹).2 (hT.subset hz)⟩, by fun_prop⟩
  have key := hw e X' he' μ' (isMeridian_of_reversed hT (fun x hx τ ν X hX hs =>
    (h x hx τ ν X hX hs).imp fun _ hν => ⟨X', he', hν⟩) hμ fun _ => rfl)
  rw [singularCohomologyB.evalLoop_map] at key
  rwa [← evalLoop_inv (μ' := f.comp μ') w fun z => Subtype.ext (hf _)]

end Checks.OppositeEdge
