/-
The quadratic linking function of a closed 3-manifold is quadratic over the linking pairing.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.BoundaryProducts
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Proofs.WellDefined
import Canon.Lemmas.RelativeCohomology.CupOrder

/-!
# The quadratic linking function and the linking pairing

On two classes of `H₂(M; ℂ/ℤ)` whose Poincaré duals have the complex lifts `v` and `v'` the linking
pairing of `M` is `(δv ⌣ v')[M]`.  The quadratic linking function of every complex spin structure is
quadratic over this pairing: `ComparisonTheorems.QuadraticLinking.isLinkingValue_add_iff`.
-/

open AlgebraicTopology CGP.IsQuadraticLinkingValue FurtherNotions FurtherNotions.QuadraticCorrection
open scoped Manifold ContDiff

namespace FurtherNotions

/-- The sum of two lifts lifts the coboundary of the sum. -/
theorem IsConnectingLift.add {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] {j : C(M, W)} {a : ℂ}
    {u u' : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    {y y' : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2} (h : IsConnectingLift j u y)
    (h' : IsConnectingLift j u' y') : IsConnectingLift j (u + u') (y + y') := by
  obtain ⟨b, v, hb, rfl, hy⟩ := h
  obtain ⟨b', v', hb', rfl, hy'⟩ := h'
  refine ⟨b + b', v + v', ?_, rfl, fun s => ?_⟩
  · rw [map_add, hb, hb']
    rfl
  · rw [map_add]
    exact congrArg₂ (· + ·) (hy s) (hy' s)

end FurtherNotions

namespace ComparisonTheorems.QuadraticLinking

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
  {o : Manifold.Orientation (𝓡 3) M} {τ : SmoothEulerStructure (𝓡 3) M}
  {x x' : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))}
  {q q' r : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)}

/-- **The quadratic linking function is quadratic over the linking pairing.**  If the complex
cochains `v` and `v'` lift cocycles with the Poincaré duals `x` and `x'`, then its value at `x + x'`
is the sum of those at `x` and `x'` and of the linking number `(δv ⌣ v')[M]`. -/
theorem isLinkingValue_add_iff (h : IsLinkingValue o τ x q) (h' : IsLinkingValue o τ x' q')
    {w w' : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1}
    (hw : IsPoincareDual o (Submodule.Quotient.mk w) x)
    (hw' : IsPoincareDual o (Submodule.Quotient.mk w') x') {v v' : singularCochain M ℂ 1}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = w.1 s)
    (hv' : ∀ s, ((v' s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = w'.1 s)
    {μ : singularChain M 3} (hμ : Manifold.IsFundamentalCycle o μ) :
    IsLinkingValue o τ (x + x') r ↔ r = q + q' + ((Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℂ ℂ) 2 1 (singularCoboundary ℂ M ℂ 1 v) v') μ : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  suffices H : IsLinkingValue o τ (x + x') (q + q' + ((Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℂ ℂ) 2 1 (singularCoboundary ℂ M ℂ 1 v) v') μ : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) from
    ⟨fun hr => (existsUnique_isLinkingValue o τ (x + x')).unique hr H, fun hr => hr ▸ H⟩
  obtain ⟨W, _, _, _, _, _, oW, j, S, hj, hS, hlift⟩ := exists_filling o τ
  obtain ⟨y, hy⟩ := hlift (Submodule.Quotient.mk w)
  obtain ⟨y', hy'⟩ := hlift (Submodule.Quotient.mk w')
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace oW
  obtain ⟨c, hc, -⟩ := S.existsUnique_isChernClass
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨u, hu⟩ := exists_isPoincareDual_eq o (x + x')
  have huw := add_eq_of_isPoincareDual hw hw' hu
  subst huw
  obtain rfl := (existsUnique_isLinkingValue o τ x).unique h
    ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S, c, _, y, hz, hj, hS, hc, hw, hy, rfl⟩
  obtain rfl := (existsUnique_isLinkingValue o τ x').unique h'
    ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S, c, _, y', hz, hj, hS, hc, hw', hy', rfl⟩
  refine ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S, c, _, y + y', hz, hj, hS, hc, hu, hy.add hy', ?_⟩
  obtain ⟨m, hm⟩ := exists_product_eq hj hS.1.1 hz hy hy' hv hv' hμ
  have hcomm := linearCombination_cochainCup_comm hz.2.1 y.2 (mem_singularCocycles.1 y'.2.2)
  have hadd : ∀ f g : singularCochain W ℂ 4, Finsupp.linearCombination ℤ (f + g) z =
      Finsupp.linearCombination ℤ f z + Finsupp.linearCombination ℤ g z := fun f g => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨-m, ?_⟩
  have hsum : (y + y').1 = y.1 + y'.1 := rfl
  simp only [intersection, hsum, map_add, LinearMap.add_apply, hadd, hcomm, hm]
  simp
  ring

end ComparisonTheorems.QuadraticLinking
