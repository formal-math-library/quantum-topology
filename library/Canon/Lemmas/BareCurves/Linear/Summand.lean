/-
Bundles along a holomorphic curve with boundary are summands of trivial bundles.
-/
import Canon.Lemmas.BareCurves.Linear.SpanningFields
import Canon.Lemmas.BareCurves.Linear.SplitFrame

/-!
# Bundles along a curve are summands

A complex bundle along a compact holomorphic curve with boundary, with its real form at the
boundary, is a summand of the trivial bundle `ℂ ^ n` with the real form `ℝ ^ n`: the projection
factors through smooth fields of complex linear maps to and from `ℂ ^ n` that respect the real
forms.

## Main results

* `BareCurves.SpansAlong.exists_summand`: the two fields of linear maps, for any field of complex
  structures and any real forms at the boundary.
* `BareCurves.IsComplexField.exists_summand`: the same for the tangent spaces of a threefold.
* `BareCurves.exists_isSummand`: the two fields of linear maps for a holomorphic curve.
* `BareCurves.exists_isSummand_fields`: their relation to fields tangent to the threefold.
-/

open SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π : S → E →L[ℝ] E}

/-- A bundle along a map is a summand of the trivial bundle with its real form: `a` embeds it in
`ℂ ^ n`, and `b` projects to it.  The basis vectors are carried to the projections of fields `s`
with values in `R` at the boundary. -/
theorem SpansAlong.exists_summand {I : S → E →L[ℝ] E} {R : S → Set E} (hu : SpansAlong I R u)
    (hπ : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => π p (w p))
    (hππ : ∀ p e, π p (π p e) = π p e) (hπI : ∀ p e, π p (I p e) = I p (π p e))
    (hπr : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ v ∈ R p, ∀ w ∈ R p, π p v = I p (π p w) → π p v = 0) :
    ∃ (n : ℕ) (s : Fin n → S → E) (a : S → E →L[ℝ] (Fin n → ℂ)) (b : S → (Fin n → ℂ) →L[ℝ] E),
      ((∀ k, IsSmoothAlong u (s k)) ∧ (∀ k, ∀ p ∈ (𝓡∂ 2).boundary S, s k p ∈ R p) ∧
        ∀ p z, b p z = π p (∑ k, ((z k).re • s k p + (z k).im • I p (s k p)))) ∧
      (∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (w p)) ∧
      (∀ z, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z → IsSmoothAlong u fun p => b p (z p)) ∧
      (∀ p e, b p (a p e) = π p e ∧ a p (π p e) = a p e ∧
        a p (I p e) = Complex.I • a p e) ∧
      (∀ p z, π p (b p z) = b p z ∧ b p (Complex.I • z) = I p (b p z)) ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, (∀ v ∈ R p, ∀ k, (a p v k).im = 0) ∧
        ∀ x : Fin n → ℝ, ∃ v ∈ R p, b p (fun k => x k) = π p v := by
  obtain ⟨n, s, hs, hsb, hspan⟩ := hu.exists_spanning_fields
  let q (p : S) : Fin 4 → Fin n → E := splitFrame (I p) (π p) fun k => s k p
  let C (p₀ p : S) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (u p) (u p₀) (u p)
  have hq (p₀ : S) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 4 → Fin n → E) ∞
      (fun p j k => C p₀ p (q p j k)) p₀ := by
    have h {w : S → E} (hw : IsSmoothAlong u w) := (contMDiff_field_iff.1 hw p₀).2
    refine contMDiffAt_pi_space.2 fun j => contMDiffAt_pi_space.2 fun k => ?_
    have h1 := h (hs k)
    have h2 := h (hu.isSmoothAlong _ (hs k))
    have h3 := h (hπ _ (hs k))
    have h4 := h (hπ _ (hu.isSmoothAlong _ (hs k)))
    fin_cases j
    exacts [h3, h4,
      (h1.sub h3).congr_of_eventuallyEq (.of_forall fun p => map_sub (C p₀ p) _ _),
      (h2.sub h4).congr_of_eventuallyEq (.of_forall fun p => map_sub (C p₀ p) _ _)]
  refine ⟨n, s, fun p => (coordTranspose (q p 0) (q p 1)).comp
    ((coordForm (q p)).inverse.comp (π p)), fun p => coordMap (q p 0) (q p 1),
    ⟨hs, hsb, fun p => coordMap_splitFrame⟩, fun w hw p₀ => ?_, fun z hz => ?_, fun p e => ?_,
    fun p z => ?_, fun p hp => ?_⟩
  · have hC (e) : C p₀ p₀ e = e := tangentCoordChange_self (mem_extChartAt_source (u p₀))
    have h1 : (coordForm fun j k => C p₀ p₀ (q p₀ j k)).IsInvertible := by
      simp only [hC]
      exact isInvertible_coordForm (splitFrame_spans (hspan p₀))
    refine ((contDiffAt_coordInverse (x := (fun j k => C p₀ p₀ (q p₀ j k),
      C p₀ p₀ (π p₀ (w p₀)))) h1).contMDiffAt.comp p₀ ((hq p₀).prodMk_space
        (contMDiff_field_iff.1 (hπ w hw) p₀).2)).congr_of_eventuallyEq ?_
    filter_upwards [hu.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p₀))] with p hp
    have h2 : Function.LeftInverse (tangentCoordChange 𝓘(ℝ, E) (u p₀) (u p) (u p)) (C p₀ p) :=
      fun e => (tangentCoordChange_comp ⟨⟨mem_extChartAt_source (u p), hp⟩,
        mem_extChartAt_source (u p)⟩).trans (tangentCoordChange_self (mem_extChartAt_source (u p)))
    exact (coordInverse_map (splitFrame_spans (hspan p)) (C p₀ p) h2.injective _).symm
  · refine contMDiff_field_iff.2 fun p₀ => ⟨hu.contMDiff p₀,
      (contDiff_coordMap.contDiffAt.contMDiffAt.comp p₀
        ((hq p₀).prodMk_space (hz p₀))).congr_of_eventuallyEq (.of_forall fun p => ?_)⟩
    simp [coordMap_apply, C]
  · exact ⟨coordMap_coordInverse (hspan p) (hππ p) e,
      congrArg (coordInverse (q p)) (hππ p e),
      (congrArg (coordInverse (q p)) (hπI p e)).trans
        (coordInverse_structure (hspan p) (hu.apply_apply p) (hπI p) _)⟩
  · refine ⟨?_, coordMap_structure (hu.apply_apply p) (hπI p) z⟩
    rw [coordMap_splitFrame, hππ]
  · obtain ⟨V, hV⟩ := hu.exists_submodule p hp
    have hR (k) : s k p ∈ V := hV.ge (hsb k p hp)
    refine ⟨fun v hv => coordInverse_im (hspan p) (hππ p) (hπI p) hR
      (fun v hv w hw => hπr p hp v (hV.le hv) w (hV.le hw)) (hV.ge hv), fun x =>
      ⟨∑ k, x k • s k p, hV.le (V.sum_mem fun k _ => V.smul_mem _ (hR k)), ?_⟩⟩
    rw [coordMap_splitFrame]
    simp

/-- A bundle along a map with boundary on a threefold is a summand of the trivial bundle: `a` embeds
it in `ℂ ^ n`, and `b` projects to it.  The basis vectors are carried to the projections of fields
`s` that are tangent to the threefold at the boundary. -/
theorem IsComplexField.exists_summand {I : S → E →L[ℝ] E} (hu : IsComplexField I i u)
    (hπ : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => π p (w p))
    (hππ : ∀ p e, π p (π p e) = π p e) (hπI : ∀ p e, π p (I p e) = I p (π p e))
    (hπr : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p → ∀ v w,
      π p (threefoldDeriv i m v) = I p (π p (threefoldDeriv i m w)) →
        π p (threefoldDeriv i m v) = 0) :
    ∃ (n : ℕ) (s : Fin n → S → E) (a : S → E →L[ℝ] (Fin n → ℂ)) (b : S → (Fin n → ℂ) →L[ℝ] E),
      ((∀ k, IsSmoothAlong u (s k)) ∧
        (∀ k, ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ v, s k p = threefoldDeriv i m v) ∧
        ∀ p z, b p z = π p (∑ k, ((z k).re • s k p + (z k).im • I p (s k p)))) ∧
      (∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (w p)) ∧
      (∀ z, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z → IsSmoothAlong u fun p => b p (z p)) ∧
      (∀ p e, b p (a p e) = π p e ∧ a p (π p e) = a p e ∧
        a p (I p e) = Complex.I • a p e) ∧
      (∀ p z, π p (b p z) = b p z ∧ b p (Complex.I • z) = I p (b p z)) ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p →
        (∀ v k, (a p (threefoldDeriv i m v) k).im = 0) ∧
        ∀ x : Fin n → ℝ, ∃ v, b p (fun k => x k) = π p (threefoldDeriv i m v) := by
  obtain ⟨n, s, a, b, h, ha, hb, hab, hba, hr⟩ := hu.spansAlong.exists_summand hπ hππ hπI (by
    rintro p hp _ ⟨m, hm, v, rfl⟩ _ ⟨m', hm', w, rfl⟩
    obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm'.trans hm.symm)
    exact hπr p hp m' hm v w)
  refine ⟨n, s, a, b, h, ha, hb, hab, hba, fun p hp m hm =>
    ⟨fun v => (hr p hp).1 _ ⟨m, hm, v, rfl⟩, fun x => ?_⟩⟩
  obtain ⟨_, ⟨m', hm', v, rfl⟩, h⟩ := (hr p hp).2 x
  obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm'.trans hm.symm)
  exact ⟨v, h⟩

/-- A bundle along a curve is a summand of the trivial bundle with its real form: `a` embeds it in
`ℂ ^ n`, and `b` projects to it.  The basis vectors are carried to the projections of fields `s`
that are tangent to the threefold at the boundary. -/
theorem exists_isSummand_fields (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π) :
    ∃ (n : ℕ) (s : Fin n → S → E) (a : S → E →L[ℝ] (Fin n → ℂ)) (b : S → (Fin n → ℂ) →L[ℝ] E),
      ((∀ k, IsSmoothAlong u (s k)) ∧
        (∀ k, ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ v, s k p = threefoldDeriv i m v) ∧
        ∀ p z, b p z = π p (∑ k, ((z k).re • s k p + (z k).im • structureAt J (u p) (s k p)))) ∧
      (∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (w p)) ∧
      (∀ z, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z → IsSmoothAlong u fun p => b p (z p)) ∧
      (∀ p e, b p (a p e) = π p e ∧ a p (π p e) = a p e ∧
        a p (structureAt J (u p) e) = Complex.I • a p e) ∧
      (∀ p z, π p (b p z) = b p z ∧ b p (Complex.I • z) = structureAt J (u p) (b p z)) ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p →
        (∀ v k, (a p (threefoldDeriv i m v) k).im = 0) ∧
        ∀ x : Fin n → ℝ, ∃ v, b p (fun k => x k) = π p (threefoldDeriv i m v) :=
  hu.isComplexField.exists_summand hπ.isSmoothAlong hπ.apply_apply hπ.map_structure hπ.isTotallyReal

/-- A bundle along a curve is a summand of the trivial bundle with its real form: `a` embeds it in
`ℂ ^ n`, and `b` projects to it. -/
theorem exists_isSummand (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π) :
    ∃ (n : ℕ) (a : S → E →L[ℝ] (Fin n → ℂ)) (b : S → (Fin n → ℂ) →L[ℝ] E),
      (∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (w p)) ∧
      (∀ z, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z → IsSmoothAlong u fun p => b p (z p)) ∧
      (∀ p e, b p (a p e) = π p e ∧ a p (π p e) = a p e ∧
        a p (structureAt J (u p) e) = Complex.I • a p e) ∧
      (∀ p z, π p (b p z) = b p z ∧ b p (Complex.I • z) = structureAt J (u p) (b p z)) ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p →
        (∀ v k, (a p (threefoldDeriv i m v) k).im = 0) ∧
        ∀ x : Fin n → ℝ, ∃ v, b p (fun k => x k) = π p (threefoldDeriv i m v) :=
  let ⟨n, _, a, b, _, h⟩ := exists_isSummand_fields hu hπ
  ⟨n, a, b, h⟩

end BareCurves
