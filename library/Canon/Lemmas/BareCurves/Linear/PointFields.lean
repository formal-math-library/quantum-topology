/-
Fields along a curve that solve the linearised equation at finitely many points.
-/
import Canon.Lemmas.BareCurves.Linear.Leibniz
import Canon.Lemmas.BareCurves.Linear.SheetForms

/-!
# Fields that solve the linearised equation at finitely many points

A field along a curve that is tangent to the threefold at the boundary may be changed, without
changing its values at given points and its derivatives in one direction there, so that it solves
the linearised Cauchy–Riemann equation at these points.

## Main result

* `BareCurves.exists_field_linearisedEquation_eq_zero`
-/

open Manifold Manifold.BoundaryChartChange Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- Functions with a given differential at a point that vanish on the boundary and away from the
point. -/
private theorem exists_mvfderiv_eq [T2Space S] (p : S) {l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hl : p ∈ (𝓡∂ 2).boundary S → ∀ v, v 0 = 0 → l v = 0) {O : Set S} (hO : O ∈ 𝓝 p) :
    ∃ f : S → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ f ∧ (∀ q ∈ (𝓡∂ 2).boundary S, f q = 0) ∧
      (∀ q ∉ O, f =ᶠ[𝓝 q] 0) ∧ f p = 0 ∧ ∀ v, mvfderiv (𝓡∂ 2) f p v = l v := by
  let t (q : S) : ℝ := l (extChartAt (𝓡∂ 2) p q - extChartAt (𝓡∂ 2) p p)
  have ht : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ t (chartAt (EuclideanHalfSpace 2) p).source :=
    l.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.sub contMDiffOn_const)
  have h1 : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → p ∈ (𝓡∂ 2).boundary S := by
    by_cases hp : p ∈ (𝓡∂ 2).boundary S
    · exact .of_forall fun _ _ => hp
    · filter_upwards [((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isOpen_compl.mem_nhds hp]
        with q hq h using absurd h hq
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) p).mem_iff.1 (h1.and hO)
  refine ⟨fun q => χ q • t q, χ.contMDiff_smul ht, fun q hq => ?_, fun q hq => ?_, ?_, fun v => ?_⟩
  · by_cases h : q ∈ tsupport χ
    · have hp := (hχ h).1 hq
      have h2 : t q = 0 := hl hp _ (by
        rw [PiLp.sub_apply, extChartAt_apply_zero_of_mem_boundary
          (χ.tsupport_subset_chartAt_source h) hq,
          extChartAt_apply_zero_of_mem_boundary (mem_chart_source _ p) hp, sub_zero])
      exact (congrArg (χ q • ·) h2).trans (smul_zero _)
    · exact (congrArg (· • t q) (image_eq_zero_of_notMem_tsupport h)).trans (zero_smul ℝ _)
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hq (hχ h).2] with r hr
    rw [hr]
    exact zero_smul ℝ _
  · simp [t]
  · have h2 : (fun q => χ q • t q) =ᶠ[𝓝 p] t :=
      χ.eventuallyEq_one.mono fun q hq => (congrArg (· • t q) hq).trans (one_smul ℝ _)
    have h3 : HasFDerivAt (fun y => l (y - extChartAt (𝓡∂ 2) p p)) l (extChartAt (𝓡∂ 2) p p) :=
      l.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)
    have h4 := ((h3.hasMFDerivAt.comp p (mdifferentiableAt_extChartAt (I := 𝓡∂ 2)
      (mem_chart_source _ p)).hasMFDerivAt).congr_of_eventuallyEq h2).mfderiv
    rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange (mem_chart_source _ p)] at h4
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) h4).trans
      (congrArg l (tangentCoordChange_self (mem_extChartAt_source p)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {u : S → X} {ξ W : S → E}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The derivative of a field, changed by a field with a zero. -/
private theorem alongDeriv_add_smul {f : S → ℝ} {p : S} (hξ : IsSmoothAlong u ξ)
    (hW : IsSmoothAlong u W) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ f) (hp : f p = 0)
    (v : EuclideanSpace ℝ (Fin 2)) : alongDeriv u (ξ + fun q => f q • W q) p v =
      alongDeriv u ξ p v + mvfderiv (𝓡∂ 2) f p v • W p := by
  rw [alongDeriv_add hξ (isSmoothAlong_smul hf hW), add_apply]
  have h1 := alongDeriv_clm_apply (B := fun q => ContinuousLinearMap.toSpanSingleton ℝ (W q))
    (fun c => contMDiff_field_smul c hW) (hf.mdifferentiable (by simp) p) v
  have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v) (alongDeriv_smul hW 0 p)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, hp] at h1
  exact congrArg (_ + ·) (h1.trans ((congrArg (_ + ·) (h2.trans (by simp))).trans (add_zero _)))

/-- Each field along a curve that is tangent to the threefold at the boundary agrees at finitely
many points, with its derivatives in one direction, with a field that solves the linearised equation
there. -/
theorem exists_field_linearisedEquation_eq_zero [T2Space S] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {J : S → EndoField E X}
    (hJ : ∀ p, IsAlmostComplexStructure (J p)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hh : ∀ p v, curveDeriv u p (turn v) = structureAt (J p) (u p) (curveDeriv u p v))
    {Q : Set S} (hQ : Q.Finite) {c : S → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ p ∈ (𝓡∂ 2).boundary S, c p 0 = 0) (hξ : ξ ∈ bundleSections i u fun _ => .id ℝ E) :
    ∃ ξ' ∈ bundleSections i u fun _ => .id ℝ E, ∀ q ∈ Q, linearisedEquation (J q) u ξ' q = 0 ∧
      ξ' q = ξ q ∧ alongDeriv u ξ' q (c q) = alongDeriv u ξ q (c q) := by
  suffices h : ∃ ξ' ∈ bundleSections i u fun _ => .id ℝ E, (∀ q ∈ Q, ξ' q = ξ q ∧
      alongDeriv u ξ' q (c q) = alongDeriv u ξ q (c q)) ∧
        ∀ q ∈ Q, linearisedEquation (J q) u ξ' q = 0 by
    obtain ⟨ξ', h1, h2, h3⟩ := h
    exact ⟨ξ', h1, fun q hq => ⟨h3 q hq, h2 q hq⟩⟩
  refine Finite.induction_on_subset (motive := fun T _ => ∃ ξ' ∈ bundleSections i u fun _ =>
    .id ℝ E, (∀ q ∈ Q, ξ' q = ξ q ∧ alongDeriv u ξ' q (c q) = alongDeriv u ξ q (c q)) ∧
      ∀ q ∈ T, linearisedEquation (J q) u ξ' q = 0) Q hQ ⟨ξ, hξ, by simp, by simp⟩ ?_
  rintro a T ha hT haT ⟨ξ', hξ', h1, h2⟩
  obtain ⟨k, hk0, hkb, r, hkr⟩ : ∃ k : EuclideanSpace ℝ (Fin 2), k ≠ 0 ∧
      (a ∈ (𝓡∂ 2).boundary S → k 0 = 0) ∧ ∃ r : ℝ, c a = r • k := by
    by_cases h : c a = 0
    · exact ⟨EuclideanSpace.single 1 1, by simp, by simp, 0, by simp [h]⟩
    · exact ⟨c a, h, hc a, 1, (one_smul ℝ _).symm⟩
  have hk : k 0 ^ 2 + k 1 ^ 2 ≠ 0 := by
    have h := EuclideanSpace.real_norm_sq_eq k
    rw [Fin.sum_univ_two] at h
    exact h ▸ pow_ne_zero 2 (norm_ne_zero_iff.2 hk0)
  let l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (k 0 ^ 2 + k 1 ^ 2)⁻¹ •
    (k 1 • EuclideanSpace.proj 0 - k 0 • EuclideanSpace.proj 1)
  have hl (v : EuclideanSpace ℝ (Fin 2)) :
      l v = (k 0 ^ 2 + k 1 ^ 2)⁻¹ * (k 1 * v 0 - k 0 * v 1) := rfl
  have hlk : l k = 0 := by rw [hl, mul_comm (k 1), sub_self, mul_zero]
  have hlt : l (turn k) = 1 := by
    rw [hl]
    simp [turn]
    field_simp
    ring
  obtain ⟨f, hf, hfb, hfO, hfa, hfl⟩ := exists_mvfderiv_eq a (l := l) (O := (Q \ {a})ᶜ)
    (fun ha v hv => by rw [hl, hv, hkb ha]; ring)
    ((hQ.sdiff (t := {a})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨W, hW, hWa⟩ := exists_isSmoothAlong hu a
    (structureAt (J a) (u a) (linearisedEquation (J a) u ξ' a k))
  obtain ⟨D, hD⟩ : ∃ D : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, D = fun q => mvfderiv (𝓡∂ 2) f q :=
    ⟨_, rfl⟩
  have hDa : D a = l := by
    rw [hD]
    exact ContinuousLinearMap.ext hfl
  have hf0 (q : S) (hq : q ∈ Q) : f q = 0 ∧ (q ≠ a → D q = 0) := by
    obtain rfl | hqa := eq_or_ne q a
    · exact ⟨hfa, fun h => absurd rfl h⟩
    · have h3 := hfO q fun h => h ⟨hq, hqa⟩
      refine ⟨h3.self_of_nhds, fun _ => ?_⟩
      rw [hD]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L)
        (h3.mfderiv_eq.trans mfderiv_const)
  refine ⟨ξ' + fun q => f q • W q, ⟨contMDiff_field_add hξ'.1 (isSmoothAlong_smul hf hW),
    fun p => rfl, fun p hp => ?_⟩, fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨m, hm, v, hv⟩ := hξ'.2.2 p hp
    exact ⟨m, hm, v, by simpa [hfb p hp] using hv⟩
  · have h3 : alongDeriv u (ξ' + fun q => f q • W q) q (c q) =
        alongDeriv u ξ' q (c q) + D q (c q) • W q := by
      rw [hD]
      exact alongDeriv_add_smul hξ'.1 hW hf (hf0 q hq).1 _
    have h4 : D q (c q) = 0 := by
      obtain rfl | hqa := eq_or_ne q a
      · rw [hDa, hkr, map_smul, hlk, smul_zero]
      · rw [(hf0 q hq).2 hqa, zero_apply]
    refine ⟨by simpa [(hf0 q hq).1] using (h1 q hq).1, ?_⟩
    rw [h3, h4, zero_smul, add_zero]
    exact (h1 q hq).2
  · have hqQ : q ∈ Q := by
      obtain rfl | hq := hq
      exacts [ha, hT hq]
    have h3 (v : EuclideanSpace ℝ (Fin 2)) :
        linearisedEquation (J q) u (ξ' + fun q => f q • W q) q v =
          linearisedEquation (J q) u ξ' q v +
            (D q v • W q + D q (turn v) • structureAt (J q) (u q) (W q)) := by
      rw [linearisedEquation_add hξ'.1 (isSmoothAlong_smul hf hW), add_apply,
        linearisedEquation_smul_apply hf hW, (hf0 q hqQ).1, zero_smul, zero_add, hD]
      rfl
    obtain rfl | hq := hq
    · have h4 : W q = structureAt (J q) (u q) (linearisedEquation (J q) u ξ' q k) :=
        hWa.self_of_nhds.trans (tangentCoordChange_self (mem_extChartAt_source _))
      have h5 : linearisedEquation (J q) u (ξ' + fun q => f q • W q) q k = 0 := by
        rw [h3, hDa, hlk, hlt, h4, zero_smul, one_smul, zero_add, structureAt_structureAt (hJ q),
          add_neg_cancel]
      ext v
      obtain ⟨s, t, rfl⟩ := exists_eq_smul_add_smul_turn hk0 v
      rw [map_add, map_smul, map_smul, linearisedEquation_turn (hJ q) (hh q), h5]
      simp
    · ext v
      rw [h3, (hf0 q hqQ).2 fun h => haT (h ▸ hq), h2 q hq]
      simp

end BareCurves
