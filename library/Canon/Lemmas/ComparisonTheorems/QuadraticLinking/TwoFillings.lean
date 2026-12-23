/-
Products with the first Chern class on the common boundary of two 4-manifolds.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.BoundaryChern
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.BoundaryProducts
import Canon.Lemmas.HeegaardFloer.Reversal.Restriction

/-!
# First Chern classes of two fillings on the boundary

Let a framed closed oriented 3-manifold `M` bound two 4-manifolds with complex spin structures that
have one restriction to `M`.  Then the products of the two first Chern classes with a class of
`H¹(M; ℂ/aℤ)`, taken on the boundary, differ by an integral multiple of `a`.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_cochainCup_chernClass_eq`
-/

open AlgebraicTopology FurtherNotions
open scoped Manifold ContDiff

namespace ComparisonTheorems.QuadraticLinking

/-- The product of a complex cochain that is a cocycle modulo `a` with an integral coboundary is a
multiple of `a` on a cycle. -/
private theorem exists_linearCombination_cochainCup_coboundary_eq {M : Type} [TopologicalSpace M]
    {a : ℂ} {v : singularCochain M ℂ 1}
    {w : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) = w.1 s) (f : singularCochain M ℤ 1)
    {μ : singularChain M 3} (hμ : singularChainBoundary M 3 μ = 0) :
    ∃ n : ℤ, Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 1 2 v
      fun s => ((singularCoboundary ℤ M ℤ 1 f s : ℤ) : ℂ)) μ = n * a := by
  have hk : ∀ s, ∃ k : ℤ, singularCoboundary ℂ M ℂ 1 v s = k * a := fun s => by
    have h := congrFun (singularCoboundary_comp_addMonoidHom_ringChange ℂ ℤ
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples a)) v) s
    rw [show ⇑(QuotientAddGroup.mk' (AddSubgroup.zmultiples a)) ∘ v = w.1 from funext hv,
      mem_singularCocycles_iff.1 w.2] at h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h.symm)
    exact ⟨k, by rw [← hk, zsmul_eq_mul]⟩
  choose k hk using hk
  let f' : singularCochain M ℂ 1 := fun s => ((f s : ℤ) : ℂ)
  have hf : (fun s => ((singularCoboundary ℤ M ℤ 1 f s : ℤ) : ℂ)) = singularCoboundary ℂ M ℂ 1 f' :=
    (singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ (Int.castAddHom ℂ) f).symm
  have h : Finsupp.linearCombination ℤ (singularCoboundary ℂ M ℂ 2
      (cochainCup (LinearMap.mul ℂ ℂ) 1 1 v f')) μ = 0 :=
    (linearCombination_singularCoboundary_eq 2 _ μ).trans ((congrArg _ hμ).trans (map_zero _))
  have h1 : singularCoboundary ℂ M ℂ 2 (cochainCup (LinearMap.mul ℂ ℂ) 1 1 v f') =
      cochainCup (LinearMap.mul ℂ ℂ) 2 1 (singularCoboundary ℂ M ℂ 1 v) f' -
        cochainCup (LinearMap.mul ℂ ℂ) 1 2 v (singularCoboundary ℂ M ℂ 1 f') := by
    refine (singularCoboundary_cochainCupAux (LinearMap.mul ℂ ℂ) 1 1 v f').trans ?_
    rw [pow_one, neg_one_smul, ← sub_eq_add_neg]
    rfl
  have h2 : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℂ ℂ) 2 1 (singularCoboundary ℂ M ℂ 1 v) f') μ =
        (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 1 k f) μ : ℤ) * a := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [cochainCup_apply, LinearMap.mul_apply', zsmul_eq_mul, smul_eq_mul, hk, f']
    push_cast
    ring
  refine ⟨Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 1 k f) μ, ?_⟩
  rw [hf, ← h2, ← sub_eq_zero, ← neg_eq_zero, neg_sub, ← h, h1]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, mul_sub]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {j : C(M, W)}
  {W' : Type} [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
  [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
  {oW' : Manifold.Orientation (𝓡∂ 4) W'} {j' : C(M, W')}

/-- The product with the first Chern class on the boundary is the same on two fillings, up to
integral multiples of `a`. -/
theorem exists_cochainCup_chernClass_eq
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : FloerAnalysis.IsPositiveFrame o e) {τ : SmoothEulerStructure (𝓡 3) M}
    (hj : o.IsBoundary j oW) {S : FloerAnalysis.AlmostComplexPair oW}
    (hS : FloerAnalysis.RestrictsTo (-o) j S.spinC τ) {c : relativeCocycles ℤ W ℤ (∅ : Set W) 2}
    (hc : S.IsChernClass (Submodule.Quotient.mk c))
    (hj' : o.IsBoundary j' oW') {S' : FloerAnalysis.AlmostComplexPair oW'}
    (hS' : FloerAnalysis.RestrictsTo (-o) j' S'.spinC τ)
    {c' : relativeCocycles ℤ W' ℤ (∅ : Set W') 2} (hc' : S'.IsChernClass (Submodule.Quotient.mk c'))
    {a : ℂ} {v : singularCochain M ℂ 1}
    {w : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) = w.1 s) {μ : singularChain M 3}
    (hμ : singularChainBoundary M 3 μ = 0) : ∃ n : ℤ,
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 1 2 v
          fun s => ((singularCochainMap ℤ ℤ 2 j c.1 s : ℤ) : ℂ)) μ =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 1 2 v
          fun s => ((singularCochainMap ℤ ℤ 2 j' c'.1 s : ℤ) : ℂ)) μ + n * a := by
  have := Manifold.metrizableSpace (𝓡 3) M
  have hτ := hS.neg
  have hτ' := hS'.neg
  rw [Manifold.Orientation.neg_neg] at hτ hτ'
  obtain ⟨f, hf⟩ := (Submodule.Quotient.eq _).1
    (map_chernClass_eq_of_restrictsTo he hj hj' hτ hτ' hc hc')
  obtain ⟨k, hk⟩ := exists_linearCombination_cochainCup_coboundary_eq hv f hμ
  have e : (fun s => ((singularCochainMap ℤ ℤ 2 j c.1 s : ℤ) : ℂ)) =
      (fun s => ((singularCochainMap ℤ ℤ 2 j' c'.1 s : ℤ) : ℂ)) +
        fun s => ((singularCoboundary ℤ M ℤ 1 f s : ℤ) : ℂ) := funext fun s => by
    rw [hf]
    exact ((Int.cast_add _ _).symm.trans (congrArg _ (add_sub_cancel _ _))).symm
  have hadd : ∀ f g : singularCochain M ℂ 3, Finsupp.linearCombination ℤ (f + g) μ =
      Finsupp.linearCombination ℤ f μ + Finsupp.linearCombination ℤ g μ := fun f g => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  exact ⟨k, by rw [e, map_add, hadd, hk]⟩

end ComparisonTheorems.QuadraticLinking
