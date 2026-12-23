/-
The orbits of a field relative to the boundary.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Ends
import Canon.Bridge.Proofs.Sutured.EndFlow.Pair
import Canon.Bridge.Proofs.Sutured.Moves.RelativeCuts
import Canon.Bridge.Proofs.Sutured.Moves.RelativeFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basins
import Mathlib.Topology.Metrizable.Basic

/-!
# Orbits of relative fields

A field that is the given one near the boundary and a pseudo-gradient in the interior has flows on
the manifold and on the model.  With the two ends collapsed the height increases strictly along
all orbits but finitely many rest points, so on the model every orbit tends in both directions to a
critical point or leaves every compact set.

## Main definitions

* `Sutured.Moves.restEnds ι f`: the rest points in the collapsed space.

## Main results

* `Sutured.Moves.IsRelField.isLyapunovFlow`: the collapsed flow increases the height.
* `Sutured.Moves.IsRelField.hasEndLimits`: the limits of the orbits.
* `Sutured.Moves.exists_flow_of_eventually_zero`: fields with compact support have flows.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ v : M → EuclideanSpace ℝ (Fin 3)} {g f : M → ℝ}

/-- The two ends and the critical points in the space with the ends collapsed. -/
def restEnds (ι : P → M) (f : M → ℝ) : Set (Ends f) :=
  {c | |Ends.height c| = 1} ∪
    (fun y => Ends.mk f (ι y)) '' {y | IsCriticalPoint (𝓡 3) (f ∘ ι) y}

variable [CompactSpace M] [T2Space M]

omit [IsManifold (𝓡 3) ∞ P] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The model is locally compact and σ-compact. -/
theorem locallyCompact_and_sigmaCompact (hι : IsInteriorModel (n := 3) ι) :
    LocallyCompactSpace P ∧ SigmaCompactSpace P := by
  have : LocallyCompactSpace P := hι.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : SecondCountableTopology P := hι.isOpenEmbedding.isEmbedding.secondCountableTopology
  exact ⟨inferInstance, inferInstance⟩

/-- A field of the model with compact support has a flow. -/
theorem exists_flow_of_eventually_zero [T2Space P] (hι : IsInteriorModel (n := 3) ι)
    {Y : P → EuclideanSpace ℝ (Fin 3)}
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) P))
    (h0 : ∀ᶠ y in cocompact P, Y y = 0) : ∃ ψ, IsFlowOf ψ Y := by
  obtain ⟨K, hK, hKY⟩ := mem_cocompact.1 h0
  have hz : ∀ y ∉ K, Y y = 0 := fun y hy => hKY hy
  obtain ⟨-, ψ, -, hψ, -⟩ := hι.exists_flow (hι.contMDiff_extendField hY hK hz) fun q hq => by
    have hne : q ∉ ι '' K := by
      rintro ⟨y, -, rfl⟩
      exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).1 hq (hι.mem_interior y)
    rw [hι.extendField_eq_zero hz hne]
    rfl
  rw [show pullField ι (extendField ι Y) = Y from funext (hι.pullField_extendField Y)] at hψ
  exact ⟨ψ, hψ⟩

namespace IsRelField

variable (hB : IsBoundaryPair ι v₀ g) (hf : IsRelFunction ι g f) (hv : IsRelField ι v₀ f v)
include hB hf

omit [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ P] in
/-- The height is between the ends. -/
theorem abs_le (q : M) : |f q| ≤ 1 := by
  by_cases hq : (𝓡∂ 3).IsBoundaryPoint q
  · rw [hf.eventuallyEq.self_of_nhdsSet hq]
    exact hB.abs_le q
  · obtain ⟨y, rfl⟩ := hB.isInteriorModel.range_eq.ge
      (by_contra fun hi => hq (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint q).2 hi))
    exact (hf.abs_lt y).le

include hv

omit [CompactSpace M] [T2Space M] in
/-- Off the ends and the critical points the height increases along the field, and there the
field does not vanish; at those points it does. -/
theorem increases_or_zero (q : M) :
    (0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (v q)) ∧ |f q| ≠ 1 ∧
        ∀ y, ι y = q → ¬IsCriticalPoint (𝓡 3) (f ∘ ι) y) ∨
      v q = 0 ∧ (|f q| = 1 ∨ ∃ y, ι y = q ∧ IsCriticalPoint (𝓡 3) (f ∘ ι) y) := by
  have hι := hB.isInteriorModel
  by_cases hq : (𝓡∂ 3).IsBoundaryPoint q
  · have hvq : v q = v₀ q := hv.eventuallyEq.self_of_nhdsSet hq
    have hfq : f q = g q := hf.eventuallyEq.self_of_nhdsSet hq
    have hne : ∀ y, ι y ≠ q := by
      rintro y rfl
      exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).1 hq (hι.mem_interior y)
    by_cases h1 : |g q| = 1
    · exact Or.inr ⟨by rw [hvq, (hB.eq_zero_iff q hq).2 h1], Or.inl (by rw [hfq]; exact h1)⟩
    · refine Or.inl ⟨?_, by rw [hfq]; exact h1, fun y hy => absurd hy (hne y)⟩
      have he : f =ᶠ[𝓝 q] g := hf.eventuallyEq.filter_mono (nhds_le_nhdsSet hq)
      rw [hvq, he.mfderiv_eq]
      exact hB.increases_boundary q hq fun h0 => h1 ((hB.eq_zero_iff q hq).1 h0)
  · obtain ⟨y, rfl⟩ := hι.range_eq.ge
      (by_contra fun hi => hq (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint q).2 hi))
    by_cases hc : IsCriticalPoint (𝓡 3) (f ∘ ι) y
    · exact Or.inr ⟨(hι.pullField_eq_zero_iff v y).1 (hv.isPseudoGradient.eq_zero y hc),
        Or.inr ⟨y, rfl, hc⟩⟩
    · refine Or.inl ⟨?_, (hf.abs_lt y).ne,
        fun z hz => (hι.isOpenEmbedding.injective hz).symm ▸ hc⟩
      have h := hv.isPseudoGradient.pos y hc
      rw [differential, mfderiv_comp y (hf.contMDiff.mdifferentiable (by simp) _)
        (hι.contMDiff.mdifferentiable (by simp) _)] at h
      have e : mfderiv (𝓡 3) (𝓡∂ 3) ι y (pullField ι v y) = v (ι y) := hι.mfderiv_pullField v y
      rw [← e]
      exact h

omit [CompactSpace M] [T2Space M] in
/-- The field vanishes exactly at the ends and the critical points. -/
theorem eq_zero_iff (q : M) :
    v q = 0 ↔ |f q| = 1 ∨ ∃ y, ι y = q ∧ IsCriticalPoint (𝓡 3) (f ∘ ι) y := by
  rcases hv.increases_or_zero hB hf q with ⟨hp, h1, h2⟩ | ⟨h0, h⟩
  · refine iff_of_false (fun h0 => ?_) fun h => h.elim h1 fun ⟨y, hy, hc⟩ => h2 y hy hc
    rw [h0] at hp
    exact lt_irrefl (0 : ℝ) (hp.trans_eq (map_zero _))
  · exact iff_of_true h0 h

omit hf in
/-- The field has flows. -/
theorem exists_isPairFlow [T2Space P] : ∃ Θ φ, IsPairFlow ι v Θ φ := by
  obtain ⟨Θ, φ, h₁, h₂, h₃⟩ :=
    hB.isInteriorModel.exists_flow hv.contMDiff fun q hq => hv.tangent hB q hq
  exact ⟨Θ, φ, h₁, h₂, h₃⟩

variable {Θ : Flow ℝ M} {φ : ℝ → P → P}

omit hB hf [CompactSpace M] in
/-- A zero of the field is fixed. -/
theorem eq_self (hF : IsPairFlow ι v Θ φ) {q : M} (hq : v q = 0) (t : ℝ) : Θ t q = q :=
  Manifold.eqOn_Ioo_of_isMIntegralCurveOn (hv.contMDiff.of_le (by simp))
    (show (0 : ℝ) ∈ Ioo (-(|t| + 1)) (|t| + 1) from
      ⟨neg_lt_zero.2 (add_pos_of_nonneg_of_pos (abs_nonneg t) zero_lt_one), add_pos_of_nonneg_of_pos
          (abs_nonneg t) zero_lt_one⟩)
    ((hF.isIntegralCurve q).isMIntegralCurveOn _)
    ((isMIntegralCurve_const (x := q) (v := fun q => v q) hq).isMIntegralCurveOn _)
    (Θ.map_zero_apply q) (abs_lt.1 (lt_add_one _))

omit [CompactSpace M] in
/-- An end is fixed. -/
theorem eq_self_of_abs (hF : IsPairFlow ι v Θ φ) (q : M) (hq : |f q| = 1) (t : ℝ) : Θ t q = q :=
  hv.eq_self hF ((hv.eq_zero_iff hB hf q).2 (Or.inl hq)) t

omit [CompactSpace M] in
/-- Off the zeros the height increases strictly along the orbit. -/
theorem strictMono_height (hF : IsPairFlow ι v Θ φ) {q : M} (hq : v q ≠ 0) :
    StrictMono fun t => f (Θ t q) := by
  refine strictMono_of_hasDerivAt_pos
    (f' := fun t => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (Θ t q) (v (Θ t q)))) (fun t => ?_)
    fun t => ?_
  · have h1 := ((hf.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt (x := Θ t q)).comp t
      (hF.isIntegralCurve q t)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h1
    have h2 : HasFDerivAt (fun s => f (Θ s q))
        ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (Θ t q)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Θ t q)))) t := h1
    refine h2.hasDerivAt.congr_deriv ?_
    show (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (Θ t q))
      ((1 : ℝ) • v (Θ t q)) = _
    rw [one_smul]
    rfl
  · rcases hv.increases_or_zero hB hf (Θ t q) with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · refine absurd ?_ hq
      have := hv.eq_self hF h (-t)
      rw [← Θ.map_add, neg_add_cancel, Θ.map_zero_apply] at this
      rw [this]
      exact h

/-- With the ends collapsed the height increases strictly along the orbits off finitely many rest
points. -/
theorem isLyapunovFlow (hF : IsPairFlow ι v Θ φ) :
    IsLyapunovFlow (fun t c => endFlow hf.contMDiff.continuous Θ (hv.eq_self_of_abs hB hf hF) t c)
      (Ends.height (f := f)) (restEnds ι f) where
  continuous := (endFlow hf.contMDiff.continuous Θ _).continuous continuous_fst continuous_snd
  map_zero c := Flow.map_zero_apply _ c
  map_add s t c := Flow.map_add _ s t c
  continuous_height := Ends.continuous_height hf.contMDiff.continuous
  finite := by
    have hsub : ∀ r : ℝ, |r| = 1 → {c : Ends f | Ends.height c = r}.Subsingleton := by
      intro r hr c hc d hd
      obtain ⟨x, rfl⟩ := Ends.mk_surjective c
      obtain ⟨y, rfl⟩ := Ends.mk_surjective d
      exact Ends.mk_eq_of_abs (show |f x| = 1 by rw [show f x = r from hc, hr])
        (show f x = f y from (show f x = r from hc).trans (show f y = r from hd).symm)
    refine Set.Finite.union (((hsub (-1) (by norm_num)).finite.union
      (hsub 1 (by norm_num)).finite).subset fun c (hc : |Ends.height c| = 1) => ?_)
      ((hf.finite_critical hB).image _)
    rcases (abs_eq (zero_le_one (α := ℝ))).1 hc with e | e
    · exact Or.inr e
    · exact Or.inl e
  fixed c hc t := by
    obtain ⟨x, rfl⟩ := Ends.mk_surjective c
    show Ends.mk f (Θ t x) = Ends.mk f x
    rcases hc with hc | ⟨y, hy, hyx⟩
    · rw [hv.eq_self_of_abs hB hf hF x hc]
    · rw [← Ends.eq_of_mk_eq (hf.abs_lt y).ne hyx,
        hv.eq_self hF ((hv.eq_zero_iff hB hf (ι y)).2 (Or.inr ⟨y, rfl, hy⟩))]
  strictMono c hc := by
    obtain ⟨x, rfl⟩ := Ends.mk_surjective c
    refine hv.strictMono_height hB hf hF fun h0 => hc ?_
    rcases (hv.eq_zero_iff hB hf x).1 h0 with h | ⟨y, rfl, hy⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, rfl⟩

omit hv [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ P] in
/-- The model is an open subspace of the collapsed space. -/
theorem isOpenEmbedding_mk : Topology.IsOpenEmbedding fun y => Ends.mk f (ι y) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Ends.continuous_mk.comp hB.isInteriorModel.contMDiff.continuous) (fun y z hyz => ?_)
    fun U hU => ?_
  · exact hB.isInteriorModel.isOpenEmbedding.injective (Ends.eq_of_mk_eq (hf.abs_lt y).ne hyz)
  · rw [show (fun y => Ends.mk f (ι y)) '' U = Ends.mk f '' (ι '' U) from (image_image _ _ _).symm]
    exact Ends.isOpen_image (hB.isInteriorModel.isOpenEmbedding.isOpenMap U hU)
      (by rintro _ ⟨y, -, rfl⟩; exact (hf.abs_lt y).ne)

/-- On the model every orbit tends in both directions to a critical point or leaves every compact
set. -/
theorem hasEndLimits (hF : IsPairFlow ι v Θ φ) : HasEndLimits (pullField ι v) φ := by
  have := Ends.t2Space (f := f) hf.contMDiff.continuous
  have hψ := hv.isLyapunovFlow hB hf hF
  have hemb := isOpenEmbedding_mk hB hf
  have key : ∀ (l : Filter ℝ) (x : P) (c : Ends f), c ∈ restEnds ι f →
      Tendsto (fun t => Ends.mk f (ι (φ t x))) l (𝓝 c) →
      (∃ a, pullField ι v a = 0 ∧ Tendsto (fun t => φ t x) l (𝓝 a)) ∨
        Tendsto (fun t => φ t x) l (cocompact P) := by
    rintro l x c (hc | ⟨y, hy, rfl⟩) hlim
    · refine Or.inr ((Filter.hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_)
      have hcl : IsClosed ((fun y => Ends.mk f (ι y)) '' K) :=
        (hK.image hemb.continuous).isClosed
      have hcK : c ∉ (fun y => Ends.mk f (ι y)) '' K := by
        rintro ⟨y, -, rfl⟩
        exact (hf.abs_lt y).ne hc
      filter_upwards [hlim.eventually (hcl.isOpen_compl.mem_nhds hcK)] with t ht htK
      exact ht ⟨_, htK, rfl⟩
    · exact Or.inl ⟨y, hv.isPseudoGradient.eq_zero y hy,
        hemb.isEmbedding.tendsto_nhds_iff.2 hlim⟩
  intro x
  obtain ⟨c, hc, hcl⟩ := hψ.exists_tendsto (Ends.mk f (ι x))
  obtain ⟨d, hd, hdl⟩ := hψ.reverse.exists_tendsto (Ends.mk f (ι x))
  refine ⟨key atBot x d hd ?_, key atTop x c hc ?_⟩
  · simpa [Function.comp_def, hF.map_flow] using hdl.comp tendsto_neg_atBot_atTop
  · simpa [hF.map_flow] using hcl

end IsRelField

end Sutured.Moves
