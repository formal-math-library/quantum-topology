/-
The values of the quadratic linking function are unique.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.ChernClass
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Gluing
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.OppositePair
import Canon.Lemmas.HeegaardFloer.Reversal.Restriction
import Canon.Lemmas.Manifold.LinkingFormSign
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Conjugate
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.DualClass
import Canon.FurtherNotions.QuadraticLinking

/-!
# Independence of the filling

Let a closed oriented 3-manifold `M` with a complex spin structure bound two compact 4-manifolds
with complex spin structures that restrict to it, and let complex classes `y` of the pairs lift the
coboundary of one class of `H¹(M; ℂ/ℤ)`.  Each of the two makes, with the opposite of the first,
a closed 4-manifold, and an integral class `n` of a closed 4-manifold has an even number
`n · n - n · c`.  So the numbers `y · y - y · c` of the two differ by an even integer: they give
one value of the quadratic linking function.

The gluing of complex spin structures uses a positive frame of `M`, which is given here.

## Main results

* `ComparisonTheorems.QuadraticLinking.IsLinkingValue.unique`: the quadratic linking function.
* `CGP.IsQuadraticLinkingValue.unique`: the quadratic correction function.
-/

open scoped Manifold ContDiff
open FloerAnalysis AlgebraicTopology

noncomputable section

/-- The opposite of a positive frame is positive for the opposite orientation. -/
theorem FloerAnalysis.IsPositiveFrame.neg {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y} (he : IsPositiveFrame o e) :
    IsPositiveFrame (-o) fun y => -e y := by
  refine ⟨?_, fun y => ?_, fun y B hB => ?_⟩
  · exact (he.continuous.comp (continuous_fst.prodMk continuous_snd.neg)).congr fun p =>
      congrArg (Bundle.TotalSpace.mk p.1) (map_neg (e p.1) p.2)
  · exact (neg_bijective.comp (he.bijective y))
  · have h := he.positive y (B.unitsSMul fun _ => -1) fun i => by
      rw [Module.Basis.unitsSMul_apply, hB]
      simp
    have hr : (B.unitsSMul fun _ => (-1 : ℝˣ)).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) =
          (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).unitsSMul
            fun _ => -1 :=
      Module.Basis.eq_of_apply_eq fun i => by simp [Module.Basis.unitsSMul_apply]
    have h3 : (∏ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))), (-1 : ℝˣ))⁻¹ = -1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin]
      norm_num
    rw [hr, Module.Basis.orientation_unitsSMul, h3, Module.Ray.units_smul_of_neg _ (by norm_num)]
      at h
    rw [Manifold.Orientation.neg_toFun, ← h]
    exact (_root_.Orientation.neg_neg_eq _).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
  {o : Manifold.Orientation (𝓡 3) M}
  {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
  {q q' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)}

/-- **The values of the quadratic linking function are unique.** -/
theorem ComparisonTheorems.QuadraticLinking.IsLinkingValue.unique (he : IsPositiveFrame o e)
    {τ : SmoothEulerStructure (𝓡 3) M}
    {x : CGP.IsQuadraticLinkingValue.SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))}
    (h : IsLinkingValue o τ x q) (h' : IsLinkingValue o τ x q') : q = q' := by
  have := Manifold.metrizableSpace (𝓡 3) M
  obtain ⟨V, _, _, _, _, _, oV, z₂, k, T, -, u, x₂, hz₂, hk, hT, -, hu, hx₂, -⟩ := id h
  obtain ⟨T, hT⟩ := exists_restrictsTo_neg he.neg hk hT
  obtain ⟨c₂, hc₂, -⟩ := T.conjugate.existsUnique_isChernClass
  obtain ⟨c₂, rfl⟩ := Submodule.Quotient.mk_surjective _ c₂
  have hT' := hT.conjugate.neg
  rw [Manifold.Orientation.neg_neg] at hT'
  have key : ∀ q, IsLinkingValue o τ x q → q = ((1 / 2 * (intersection (-z₂) x₂.1 x₂.1 -
      intersection (-z₂) x₂.1 fun s => (c₂.1 s : ℂ)) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
    rintro _ ⟨W, _, _, _, _, _, oW, z, j, S, c, u', y, hz, hj, hS, hc, hu', hy, rfl⟩
    obtain rfl := FurtherNotions.QuadraticCorrection.eq_of_isPoincareDual hu hu'
    have hS' := hS.neg
    rw [Manifold.Orientation.neg_neg] at hS'
    obtain ⟨X, R, c', n, w, hR, hw, e⟩ := exists_closed_products_of_isPositiveFrame he hj hk.neg hS'
      hT' hc hc₂ hy hx₂ hz hz₂.neg_orientation
    obtain ⟨m, hm⟩ := even_self_sub_chernClass X R hR n hw
    rw [hm, Int.cast_add] at e
    refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-m, ?_⟩)
    unfold intersection
    rw [zsmul_one, Int.cast_neg]
    linear_combination -(1 / 2) * e
  exact (key q h).trans (key q' h').symm

/-- **The values of the quadratic correction function are unique.** -/
theorem CGP.IsQuadraticLinkingValue.unique (he : IsPositiveFrame o e)
    {σ : SmoothEulerStructure (𝓡 3) M}
    {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : CGP.IsQuadraticLinkingValue o σ w q) (h' : CGP.IsQuadraticLinkingValue o σ w q') :
    q = q' := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨x', hx', h'⟩ := h'
  obtain ⟨u, hux, hu⟩ := exists_isPoincareDual_halfHomology hx
  obtain ⟨u', hux', hu'⟩ := exists_isPoincareDual_halfHomology hx'
  obtain rfl : u = u' := sub_eq_zero.1 <|
    singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ M _ _ fun y γ => by
      rw [map_sub, hux, hux', sub_self]
  refine h.unique he ?_
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, v, y, hz, hj, hS, hc, hv, hy, rfl⟩ := h'
  obtain rfl := FurtherNotions.QuadraticCorrection.eq_of_isPoincareDual hu' hv
  exact ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S, c, _, y, hz, hj, hS, hc, hu, hy, rfl⟩

end
