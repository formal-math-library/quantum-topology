/-
Two equivariant functions without a common zero.
-/
import Canon.Lemmas.CassonGordon.Section.EquivariantSection
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Two equivariant functions without a common zero

A finite commutative group acts freely on a closed 3-manifold.  There are two smooth complex
functions transforming by a given character of the group, the first with regular zeros and the
second with no zero on the zeros of the first: these form a closed 1-manifold, whose images under
smooth functions have dense complements in the plane.

## Main results

* `Manifold.dense_compl_image_zeroSet`: the image of the zeros has dense complement.
* `Manifold.exists_equivariant_pair`: the two functions.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The real and imaginary parts of a complex function. -/
def reImParts (s : M → ℂ) : Fin 2 → M → ℝ := ![fun x => (s x).re, fun x => (s x).im]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M] in
/-- The zeros of the two parts are the zeros of the function. -/
theorem mem_zeroSet_reImParts {s : M → ℂ} {x : M} : x ∈ zeroSet (reImParts s) ↔ s x = 0 := by
  simp [zeroSet, reImParts, Fin.forall_fin_two, Complex.ext_iff]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- Regular zeros of a complex function on a 3-manifold form a regular zero set. -/
theorem isRegularZeroSet_reImParts {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (hreg : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x)) :
    IsRegularZeroSet (𝓡 3) 1 (reImParts s) where
  contMDiff := Fin.forall_fin_two.2
    ⟨Complex.reCLM.contMDiff.comp hs, Complex.imCLM.contMDiff.comp hs⟩
  isInteriorPoint _ _ := BoundarylessManifold.isInteriorPoint
  finrank_eq := finrank_euclideanSpace_fin
  surjective x hx w := by
    obtain ⟨v, hv⟩ := hreg x (mem_zeroSet_reImParts.1 hx) (show ℂ from ⟨w 0, w 1⟩)
    refine ⟨v, fun l => ?_⟩
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) s x := hs.mdifferentiableAt (by simp)
    fin_cases l
    · have h := (Complex.reCLM.hasFDerivAt.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv
      refine (congrArg (fun L => L v) h).trans ((congrArg Complex.reCLM hv).trans ?_)
      rfl
    · have h := (Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv
      refine (congrArg (fun L => L v) h).trans ((congrArg Complex.imCLM hv).trans ?_)
      rfl

omit [T2Space M] in
/-- **The image of regular zeros under a smooth function has dense complement.** -/
theorem dense_compl_image_zeroSet {s f : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (hreg : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) : Dense (f '' {x | s x = 0})ᶜ := by
  have h := isRegularZeroSet_reImParts hs hreg
  let _ := h.chartedSpace
  have := h.isManifold
  have hc : CompactSpace (zeroSet (reImParts s)) :=
    isCompact_iff_compactSpace.1 h.isClosed.isCompact
  have hr : ∀ z : zeroSet (reImParts s), ∃ r > 0, Metric.closedBall
      (chartAt (EuclideanSpace ℝ (Fin 1)) z z) r ⊆
        (chartAt (EuclideanSpace ℝ (Fin 1)) z).target := fun z =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((chartAt _ z).open_target.mem_nhds
      ((chartAt _ z).map_source (mem_chart_source _ z)))
  choose r hr0 hrt using hr
  let K : zeroSet (reImParts s) → Set (zeroSet (reImParts s)) := fun z =>
    (chartAt (EuclideanSpace ℝ (Fin 1)) z).symm '' Metric.closedBall
      (chartAt (EuclideanSpace ℝ (Fin 1)) z z) (r z)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover K fun z => by
    rw [mem_nhds_iff]
    refine ⟨(chartAt _ z).source ∩ chartAt _ z ⁻¹'
      Metric.ball (chartAt (EuclideanSpace ℝ (Fin 1)) z z) (r z), fun y hy =>
        ⟨_, Metric.ball_subset_closedBall hy.2, (chartAt _ z).left_inv hy.1⟩,
      (chartAt _ z).isOpen_inter_preimage Metric.isOpen_ball,
      mem_chart_source _ z, Metric.mem_ball_self (hr0 z)⟩
  let g : zeroSet (reImParts s) → EuclideanSpace ℝ (Fin 1) → ℂ := fun z u =>
    f ((chartAt (EuclideanSpace ℝ (Fin 1)) z).symm u).1
  have hg : ∀ z, ContDiffOn ℝ 1 (g z) (Metric.closedBall
      (chartAt (EuclideanSpace ℝ (Fin 1)) z z) (r z)) := fun z =>
    ((((hf.comp h.contMDiff_val).comp_contMDiffOn
      (contMDiffOn_chart_symm (n := ∞) (x := z))).contDiffOn).mono (hrt z)).of_le (by simp)
  let A : zeroSet (reImParts s) → Set ℂ := fun z => g z '' Metric.closedBall
    (chartAt (EuclideanSpace ℝ (Fin 1)) z z) (r z)
  have hAc : ∀ z, IsClosed (A z) := fun z =>
    ((isCompact_closedBall _ _).image_of_continuousOn (hg z).continuousOn).isClosed
  have hAd : ∀ z, Dense (A z)ᶜ := fun z =>
    (hg z).dense_compl_image_of_dimH_lt_finrank (convex_closedBall _ _) Subset.rfl
      ((dimH_mono (subset_univ _)).trans_lt (by
        rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin, Complex.finrank_real_complex]
        norm_num))
  have hD : Dense (⋂ z : t, (A z)ᶜ) :=
    dense_iInter_of_isOpen (fun z => (hAc z).isOpen_compl) fun z => hAd z
  refine hD.mono fun c hc => ?_
  rintro ⟨x, hx, rfl⟩
  have hxz : x ∈ zeroSet (reImParts s) := mem_zeroSet_reImParts.2 hx
  obtain ⟨z, hz, u, hu, hux⟩ := mem_iUnion₂.1
    (ht.ge (mem_univ (⟨x, hxz⟩ : zeroSet (reImParts s))))
  exact mem_iInter.1 hc ⟨z, hz⟩ ⟨u, hu, congrArg (fun y => f (y : zeroSet (reImParts s)).1) hux⟩

variable {G : Type*} [CommGroup G] [Fintype G] (χ : G →* Circle) [MulAction G M]

/-- **Two equivariant functions without a common zero.** -/
theorem exists_equivariant_pair (hsm : ∀ g : G, ContMDiff (𝓡 3) (𝓡 3) ∞ (g • · : M → M))
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) :
    ∃ s ψ : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ ∧
      (∀ g x, s (g • x) = χ g * s x) ∧ (∀ g x, ψ (g • x) = χ g * ψ x) ∧
      (∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x)) ∧
      ∀ x, s x = 0 → ψ x ≠ 0 := by
  classical
  have : ContinuousConstSMul G M := ⟨fun g => (hsm g).continuous⟩
  obtain ⟨s, hseq, hssm, -, -, hsreg⟩ := exists_equivariant_regular_zeros (N := M) χ hfree
    (C := ∅) (UC := ∅) isClosed_empty (by simp) isOpen_empty (by simp) (by simp) hsm
    (e := id) Topology.IsOpenEmbedding.id (fun _ _ => rfl) (by simp)
  simp only [Function.comp_id, id] at hssm hsreg
  choose φ D U T hφsm hφeq hDc hφ0 hφle hUo hφU hT hTc hTU using
    fun y : M => exists_equivariant_bump χ hsm (fun g => hfree g y)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover T hT
  suffices key : ∀ S : Finset M, ∃ ψ : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ ∧
      (∀ g x, ψ (g • x) = χ g * ψ x) ∧ ∀ y ∈ S, ∀ x ∈ T y, s x = 0 → ψ x ≠ 0 by
    obtain ⟨ψ, hψ, hψeq, hψne⟩ := key t
    refine ⟨s, ψ, hssm, hψ, hseq, hψeq, hsreg, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht.ge (mem_univ x))
    exact hψne y hy x hxy hx
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, contMDiff_const, fun _ _ => (mul_zero _).symm,
      fun y hy => absurd hy (Finset.notMem_empty y)⟩
  | insert a S _ ih =>
    obtain ⟨ψ, hψ, hψeq, hψne⟩ := ih
    let Q : Set M := (⋃ y ∈ S, T y) ∩ {x | s x = 0}
    have hQ : IsCompact Q := (S.isCompact_biUnion fun y _ => hTc y).inter_right
      (isClosed_eq hssm.continuous continuous_const)
    obtain ⟨μ, hμ, hμψ⟩ : ∃ μ > 0, ∀ x ∈ Q, μ ≤ ‖ψ x‖ := by
      rcases Q.eq_empty_or_nonempty with hQe | hQne
      · exact ⟨1, one_pos, by simp [hQe]⟩
      · obtain ⟨x₀, hx₀, hmin⟩ := hQ.exists_isMinOn hQne hψ.continuous.norm.continuousOn
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx₀.1
        exact ⟨_, norm_pos_iff.2 (hψne y hy x₀ hxy hx₀.2), fun x hx => hmin hx⟩
    obtain ⟨v, hv, hvball⟩ := (dense_compl_image_zeroSet hssm hsreg hψ).exists_mem_open
      Metric.isOpen_ball (Metric.nonempty_ball.2
        (div_pos hμ (show (0 : ℝ) < Fintype.card G + 1 by positivity)) :
        (Metric.ball (0 : ℂ) (μ / (Fintype.card G + 1))).Nonempty)
    refine ⟨fun x => ψ x - v * φ a x, hψ.sub
      ((ContinuousLinearMap.mul ℝ ℂ v).contMDiff.comp (hφsm a)), fun g x => ?_,
      fun y hy x hxy hsx h0 => ?_⟩
    · show ψ (g • x) - v * φ a (g • x) = χ g * (ψ x - v * φ a x)
      rw [hψeq, hφeq]
      ring
    rw [sub_eq_zero] at h0
    rcases Finset.mem_insert.1 hy with rfl | hyS
    · rw [hφU y x (hTU y hxy), mul_one] at h0
      exact hv ⟨x, hsx, h0⟩
    · have h1 := hμψ x ⟨mem_iUnion₂.2 ⟨y, hyS, hxy⟩, hsx⟩
      rw [h0, norm_mul] at h1
      have h2 : ‖v‖ < μ / (Fintype.card G + 1) := mem_ball_zero_iff.1 hvball
      rw [lt_div_iff₀ (by positivity)] at h2
      nlinarith [mul_le_mul_of_nonneg_left (hφle a x) (norm_nonneg v), norm_nonneg v]

end Manifold
