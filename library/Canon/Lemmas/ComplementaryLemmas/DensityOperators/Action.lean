/-
The right action of differential operators on densities.
-/
import Canon.Lemmas.ComplementaryLemmas.DensityOperators.Transpose

/-!
# Differential operators act on densities from the right

On a real analytic manifold without boundary, the differential operators on an open set act on the
densities from the right: functions act by multiplication and a vector field acts as minus the
divergence of its product with the density.

## Main results

* `ComplementaryLemmas.DensityOperators.transpose`: the ring map from the opposite of the differential
  operators on `U` to the endomorphisms of the sheaf of densities on `U`.
-/

universe u

open scoped Manifold Topology ContDiff
open TopologicalSpace Set Module MulOpposite

noncomputable section

namespace ComplementaryLemmas.DensityOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M] [I.Boundaryless]

/-- The pairs do not depend on the chart. -/
theorem chartPairs_le {p q : M} {W : Opens M} (hp : (W : Set M) ⊆ (chartAt H p).source)
    (hq : (W : Set M) ⊆ (chartAt H q).source) : chartPairs I q hq ≤ chartPairs I p hp := by
  have hmul (a : realAnalyticSubalgebra I M W) :
      (mulEndo I W a, mulDensity I W a) ∈ chartPairs I p hp :=
    Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
  refine Algebra.adjoin_le ?_
  rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
  · exact hmul a
  · have h : (derivEndo I q hq i, derivDensity I q hq i) =
        ∑ j, (mulEndo I W (coordDeriv I q hq i (coord I p hp j)),
          mulDensity I W (coordDeriv I q hq i (coord I p hp j))) *
            (derivEndo I p hp j, derivDensity I p hp j) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        refine Subtype.ext (funext fun V => LinearMap.ext fun f => ?_)
        have hVp := (SetLike.coe_subset_coe.2 V.2).trans hp
        have hVq := (SetLike.coe_subset_coe.2 V.2).trans hq
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
        refine (coordDeriv_eq_sum I hVp hVq i f).trans (Finset.sum_congr rfl fun j _ => ?_)
        exact congrArg (· * coordDeriv I p hVp j f)
          (partialDeriv_restrict I q hq V.2 _ (coord I p hp j))
      · rw [Prod.snd_sum]
        apply unop_injective
        rw [Finset.unop_sum]
        refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
        have hVp := (SetLike.coe_subset_coe.2 V.2).trans hp
        have hVq := (SetLike.coe_subset_coe.2 V.2).trans hq
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
        refine (transposeDeriv_eq_sum I hVp hVq i s).trans (Finset.sum_congr rfl fun j _ => ?_)
        exact congrArg (fun a => transposeDeriv I p hVp j (a • s))
          (partialDeriv_restrict I q hq V.2 _ (coord I p hp j))
    change (derivEndo I q hq i, derivDensity I q hq i) ∈ chartPairs I p hp
    rw [h]
    exact sum_mem fun j _ => mul_mem (hmul _) (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))

/-- Restriction of pairs. -/
def pairRestrict {U V : Opens M} (h : V ≤ U) :
    analyticEndomorphisms I M U × (densityEndomorphisms I U)ᵐᵒᵖ →ₐ[ℂ]
      analyticEndomorphisms I M V × (densityEndomorphisms I V)ᵐᵒᵖ :=
  AlgHom.prodMap (analyticEndomorphismsRestrict h) (AlgHom.op (densityEndomorphismsRestrict I h))

omit [I.Boundaryless] in
/-- Restriction of a product of pairs. -/
theorem pairRestrict_mul {U V : Opens M} (h : V ≤ U)
    (z w : analyticEndomorphisms I M U × (densityEndomorphisms I U)ᵐᵒᵖ) :
    pairRestrict I h (z * w) = pairRestrict I h z * pairRestrict I h w :=
  (pairRestrict I h).map_mul' z w

omit [I.Boundaryless] in
/-- Restriction of a sum of pairs. -/
theorem pairRestrict_add {U V : Opens M} (h : V ≤ U)
    (z w : analyticEndomorphisms I M U × (densityEndomorphisms I U)ᵐᵒᵖ) :
    pairRestrict I h (z + w) = pairRestrict I h z + pairRestrict I h w :=
  (pairRestrict I h).map_add' z w

omit [I.Boundaryless] in
/-- Restriction in two steps. -/
theorem pairRestrict_pairRestrict {U V W : Opens M} (h : V ≤ U) (h' : W ≤ V)
    (z : analyticEndomorphisms I M U × (densityEndomorphisms I U)ᵐᵒᵖ) :
    pairRestrict I h' (pairRestrict I h z) = pairRestrict I (h'.trans h) z :=
  rfl

/-- Pairs generated in a chart restrict to such pairs. -/
theorem pairRestrict_mem (p : M) {U V : Opens M} (h : V ≤ U)
    (hU : (U : Set M) ⊆ (chartAt H p).source)
    {z : analyticEndomorphisms I M U × (densityEndomorphisms I U)ᵐᵒᵖ} (hz : z ∈ chartPairs I p hU) :
    pairRestrict I h z ∈ chartPairs I p ((SetLike.coe_subset_coe.2 h).trans hU) := by
  have : chartPairs I p hU ≤
      (chartPairs I p ((SetLike.coe_subset_coe.2 h).trans hU)).comap (pairRestrict I h) := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨realAnalyticRestrict h a, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  exact this hz

/-- A pair of an operator on functions and an operator on densities is *transposed* when near every
point it is generated, in a chart, by the pairs of equal multiplications and the pairs
`(∂ᵢ, -∂ᵢ)`. -/
def IsTransposed {U : Opens M}
    (z : analyticEndomorphisms I M U × (densityEndomorphisms I U)ᵐᵒᵖ) : Prop :=
  ∀ x ∈ U, ∃ (W : Opens M) (hU : W ≤ U) (hW : (W : Set M) ⊆ (chartAt H x).source),
    x ∈ W ∧ pairRestrict I hU z ∈ chartPairs I x hW

variable {I}

namespace IsTransposed

variable {U V : Opens M} {z w : analyticEndomorphisms I M U × (densityEndomorphisms I U)ᵐᵒᵖ}

/-- Two transposed pairs are generated in a chart on a common neighbourhood. -/
theorem exists_common (hz : IsTransposed I z) (hw : IsTransposed I w) {x : M} (hx : x ∈ U) :
    ∃ (W : Opens M) (hU : W ≤ U) (hW : (W : Set M) ⊆ (chartAt H x).source),
      x ∈ W ∧ pairRestrict I hU z ∈ chartPairs I x hW ∧
        pairRestrict I hU w ∈ chartPairs I x hW := by
  have h := hz x hx
  have h' := hw x hx
  obtain ⟨W, hU, hW, hxW, h⟩ := h
  obtain ⟨W', hU', hW', hxW', h'⟩ := h'
  have hl : W ⊓ W' ≤ W := inf_le_left
  have hr : W ⊓ W' ≤ W' := inf_le_right
  have h1 := pairRestrict_mem I x hl hW h
  have h2 := pairRestrict_mem I x hr hW' h'
  rw [pairRestrict_pairRestrict] at h1 h2
  exact ⟨W ⊓ W', hl.trans hU, (SetLike.coe_subset_coe.2 hl).trans hW, ⟨hxW, hxW'⟩, h1, h2⟩

/-- Products of transposed pairs are transposed. -/
theorem mul (hz : IsTransposed I z) (hw : IsTransposed I w) : IsTransposed I (z * w) := by
  intro x hx
  obtain ⟨W, hU, hW, hxW, h, h'⟩ := hz.exists_common hw hx
  refine ⟨W, hU, hW, hxW, ?_⟩
  rw [pairRestrict_mul]
  exact (chartPairs I x hW).mul_mem h h'

/-- Sums of transposed pairs are transposed. -/
theorem add (hz : IsTransposed I z) (hw : IsTransposed I w) : IsTransposed I (z + w) := by
  intro x hx
  obtain ⟨W, hU, hW, hxW, h, h'⟩ := hz.exists_common hw hx
  refine ⟨W, hU, hW, hxW, ?_⟩
  rw [pairRestrict_add]
  exact (chartPairs I x hW).add_mem h h'

/-- An operator on functions has at most one transpose on densities. -/
theorem snd_eq (hz : IsTransposed I z) (hw : IsTransposed I w) (h : z.1 = w.1) : z.2 = w.2 := by
  apply unop_injective
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => Subtype.ext (funext fun y => ?_))
  obtain ⟨W, hU, hW, hyW, hz, hw⟩ := hz.exists_common hw (V.2 y.2)
  have h1 := injOn_fst_chartPairs I y.1 hW hz hw (congrArg (analyticEndomorphismsRestrict hU) h)
  have h2 := congrArg (fun T => (T.2.unop.1 ⟨W ⊓ V.1, inf_le_left⟩
    (densityRestrict I inf_le_right s)).1 ⟨y.1, hyW, y.2⟩) h1
  change (z.2.unop.1 ⟨W ⊓ V.1, _⟩ _).1 _ = (w.2.unop.1 ⟨W ⊓ V.1, _⟩ _).1 _ at h2
  rw [z.2.unop.2 V ⟨W ⊓ V.1, inf_le_left.trans hU⟩ inf_le_right s,
    w.2.unop.2 V ⟨W ⊓ V.1, inf_le_left.trans hU⟩ inf_le_right s] at h2
  exact h2

end IsTransposed

end ComplementaryLemmas.DensityOperators
