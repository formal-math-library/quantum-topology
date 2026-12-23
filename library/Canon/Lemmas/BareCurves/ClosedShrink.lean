/-
Closed components of curves in the resolved conifold, for small perturbations.
-/
import Canon.Lemmas.BareCurves.ClosedComponents
import Canon.Lemmas.BareCurves.ConifoldPath
import Canon.Lemmas.BareCurves.CurveValue

/-!
# Closed components in the resolved conifold

The closed components of a curve can be moved to the zero section of the resolved conifold by a
scaling of the fibres.

## Main results

* `BareCurves.exists_forall_shrink_notMem`: on this way they do not meet a threefold, if the closed
  curves for the unperturbed structure do not.
-/

open AlgebraicTopology ConifoldTransition Manifold Set SkeinCount
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- If the closed curves shrink to the zero section without meeting the threefold, so do the closed
components of curves for small perturbations. -/
theorem exists_forall_shrink_notMem {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {e : X → Coord}
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold) {i : M → X}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (h0 : ∀ m, (e (i m)).2 ≠ 0)
    (h : ∀ u : BareMap (∅ : Set X), u.IsHolomorphic (fun _ => J) →
      ∀ p, ∀ s ≤ 0, conifoldFlow s (e (u.toFun p)) ∉ range (e ∘ i)) {K : Set X} (hK : IsCompact K)
    (a : ℝ) (n : ℤ) : ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p x, (J' p x).comp (J' p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      (∀ p, u.toFun p ∈ K) → area u σ ≤ a → n ≤ eulerCharacteristic u.carrier →
      ∀ p ∉ openPart u.carrier, ∀ r ∈ Icc (0 : ℝ) 1, ∀ m,
        e (i m) ≠ ((e (u.toFun p)).1, r • (e (u.toFun p)).2) := by
  have hg : ∀ q : Icc (0 : ℝ) 1 × X, ∃ y, e y = ((e q.2).1, (q.1 : ℝ) • (e q.2).2) := fun q => by
    have hq := hr.le (mem_range_self q.2)
    exact hr.ge ⟨hq.1, (Matrix.mul_smul _ (q.1 : ℝ) _).trans (congrArg _ hq.2)⟩
  choose g hg using hg
  have hgc : Continuous g := by
    refine he.isEmbedding.continuous_iff.2 ?_
    have hec := he.isEmbedding.continuous.comp (continuous_snd (X := Icc (0 : ℝ) 1))
    exact (hec.fst.prodMk ((continuous_subtype_val.comp continuous_fst).smul hec.snd)).congr
      fun q => (hg q).symm
  have hF : ∀ u : BareMap (∅ : Set X), u.IsHolomorphic (fun _ => J) →
      ∀ p, u.toFun p ∉ Prod.snd '' (g ⁻¹' range i) := by
    rintro u hu p ⟨⟨⟨r, hr0, hr1⟩, x⟩, ⟨m, hm⟩, rfl⟩
    have hm' := (congrArg e hm).trans (hg _)
    rcases hr0.eq_or_lt with rfl | hr0
    · exact h0 m (by rw [hm', zero_smul])
    refine h u hu p (2 * Real.log r) (mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (Real.log_nonpos hr0.le hr1)) ⟨m, hm'.trans ?_⟩
    rw [conifoldFlow, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hr0]
  obtain ⟨ε, hε, hu⟩ := exists_forall_notMem hJ ht he hi hc hK
    (isClosedMap_snd_of_compactSpace _ (hc.preimage hgc)) hF a n
  exact ⟨ε, hε, fun u J' h1 h2 h3 h4 h5 h6 p hp r hr m hm => hu u J' h1 h2 h3 h4 h5 h6 p
    (fun q hq hb => hp ⟨q, hq, hb⟩) ⟨(⟨r, hr⟩, u.toFun p),
      ⟨m, he.isEmbedding.injective (hm.trans (hg (⟨r, hr⟩, _)).symm)⟩, rfl⟩⟩

end BareCurves
