/-
The Chern–Simons invariant of a hyperbolic 3-manifold in terms of its Riemannian metric alone.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.ClosedMetric
import Canon.Lemmas.Checks.Hyperbolic.CompleteMetricForm
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Reversal

/-!
# The Chern–Simons invariant of a hyperbolic metric

`Hyperbolic.IsChernSimonsInvariant` is defined with the orbit spaces of hyperbolic space that are
homeomorphic to the manifold.  A complete metric of curvature `-1` comes from such an orbit space,
which can be chosen to be positive for a given orientation, and so the invariant is the one of the
metric.

## Main results

* `Hyperbolic.exists_isPositive_isDevelopingCover`: the orbit space of a hyperbolic metric.
* `Hyperbolic.isChernSimonsInvariant_iff_of_hasConstantCurvature`: closed manifolds.
* `Hyperbolic.isChernSimonsInvariant_iff_of_isComplete`: manifolds with cusps.
-/

open Set Manifold Bundle Checks.ChernSimonsMetric
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Hyperbolic

open HyperboloidCoord (IsModel)

/-- A developing cover after an isometry of the model is a developing cover. -/
theorem IsDevelopingCover.comp_isometryEquiv {n : ℕ} [NeZero n] {X : Type*} [MetricSpace X]
    {c : X → EuclideanSpace ℝ (Fin n)} {hm : IsModel c} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {Φ Ψ : EuclideanSpace ℝ (Fin n) → M}
    (hΦ : IsDevelopingCover hm g Φ) (γ : X ≃ᵢ X) (hΨ : ∀ x, Ψ (c x) = Φ (c (γ x))) :
    IsDevelopingCover hm g Ψ := by
  obtain ⟨F, hF, hFc, hFm⟩ := hm.exists_contDiff_apply γ
  obtain ⟨G, hG, hGc, -⟩ := hm.exists_contDiff_apply γ.symm
  have hGF : ∀ v, G (F v) = v := hm.surjective.forall.2 fun x => by
    rw [hFc, hGc, γ.symm_apply_apply]
  have hFG : ∀ v, F (G v) = v := hm.surjective.forall.2 fun x => by
    rw [hGc, hFc, γ.apply_symm_apply]
  obtain rfl : Ψ = Φ ∘ F := funext <| hm.surjective.forall.2 fun x => by
    rw [hΨ, Function.comp_apply, hFc]
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    ⟨⟨F, G, hGF, hFG⟩, hF.continuous, hG.continuous⟩
  refine ⟨hΦ.isCoveringMap.comp_homeomorph e, hΦ.surjective.comp e.surjective,
    hΦ.contMDiff.comp hF.contMDiff, fun v => ?_, fun v a b => ?_, fun p q hpq => ?_⟩
  · obtain ⟨s, hs, hsv⟩ := hΦ.exists_localInverse (F v)
    refine ⟨G ∘ s, hG.contMDiff.contMDiffAt.comp _ hs, ?_⟩
    filter_upwards [hF.continuous.continuousAt.eventually hsv] with w hw
    rw [Function.comp_apply, Function.comp_apply, hw, hGF]
  · have h1 : ∀ u, mfderiv (𝓡 n) (𝓡 n) (Φ ∘ F) v u =
        mfderiv (𝓡 n) (𝓡 n) Φ (F v) (fderiv ℝ F v u) := fun u => by
      rw [mfderiv_comp v (hΦ.contMDiff.mdifferentiable (by simp) _)
        (hF.contMDiff.mdifferentiable (by simp) v), mfderiv_eq_fderiv]
      rfl
    exact (congrArg₂ (fun x y => g.inner (Φ (F v)) x y) (h1 a) (h1 b)).trans
      ((hΦ.metric_eq _ _ _).trans (hFm v a b))
  · simp only [Function.comp_apply, hFc] at hpq ⊢
    obtain ⟨δ, hδ, hδΦ⟩ := hΦ.exists_deck _ _ hpq
    refine ⟨(γ.trans δ).trans γ.symm, ?_, fun x => ?_⟩
    · simp [hδ]
    · simp [hδΦ]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [ConnectedSpace M]
  {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- **Every complete metric of curvature `-1` is the metric of a quotient of hyperbolic space** that
is positive for a given orientation. -/
theorem exists_isPositive_isDevelopingCover (o : Manifold.Orientation (𝓡 3) M)
    (hc : Riemannian.IsComplete h) (hh : Riemannian.HasConstantCurvature h (-1)) :
    ∃ S : CompleteStructure M, S.IsPositive o ∧
      IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint) := by
  obtain ⟨S, -, hΦ⟩ := CompleteStructure.exists_smooth_of_hasConstantCurvature h hc hh
  obtain hS | hS := isPositive_or_isPositive_neg o hΦ
  · exact ⟨S, hS, hΦ⟩
  · refine ⟨VolumeConjecture.Expansion.reflectStructure S,
      Manifold.Orientation.neg_neg o ▸ VolumeConjecture.Expansion.isPositive_reflect hS,
      hΦ.comp_isometryEquiv reflection fun x => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, upperHalfSpacePoint_coord,
      upperHalfSpacePoint_coord, VolumeConjecture.Expansion.reflectStructure_proj]

/-- **The Chern–Simons invariant of a closed hyperbolic 3-manifold is that of its metric**: modulo
`π²` it is `-π²` times the integral `(1/8π²) ∫ tr (A ∧ dA + (2/3) A ∧ A ∧ A)` of the Levi-Civita
connection in any framing. -/
theorem isChernSimonsInvariant_iff_of_hasConstantCurvature [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (hh : Riemannian.HasConstantCurvature h (-1))
    {f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {r : ℝ}
    (hr : IsGravitationalChernSimons o h f r) (c : ℝ) :
    IsChernSimonsInvariant o c ↔ ∃ n : ℤ, c = n * π ^ 2 - π ^ 2 * r := by
  obtain ⟨S, hS, hΦ⟩ :=
    exists_isPositive_isDevelopingCover o (Riemannian.IsComplete.of_compactSpace h) hh
  exact isChernSimonsInvariant_iff_of_isGravitationalChernSimons hS hΦ hr c

/-- **The Chern–Simons invariant of a hyperbolic 3-manifold of finite volume is that of its
metric**: the values are `-1/8 ∫ tr (A ∧ dA + (2/3) A ∧ A ∧ A)` modulo `π²`, where `A` is the
Levi-Civita connection in an orthonormal frame whose third vector points into the cusps. The cusps
are read in a positive quotient of hyperbolic space with the given metric. -/
theorem isChernSimonsInvariant_iff_of_isComplete [SigmaCompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (hc : Riemannian.IsComplete h)
    (hh : Riemannian.HasConstantCurvature h (-1)) (hvol : Riemannian.volume h ≠ ⊤) {c : ℝ} :
    IsChernSimonsInvariant o c ↔
      ∃ S : CompleteStructure M, S.IsPositive o ∧
        IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint) ∧
        ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
          (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
          (∀ x i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
          (∀ B, S.IsCuspHoroball B → ∃ T : ℝ, ∀ z,
            IsMIntegralCurveOn (fun s => S.proj (moebius B (verticalLine z s))) (e 2) (Ioi T)) ∧
          ∃ n : ℤ, c = n * π ^ 2 -
            1 / 8 * integral (𝓡 3) o (matrixChernSimonsForm (frameConnectionEntry he)) := by
  constructor
  · intro hcs
    obtain ⟨S, hS, hΦ⟩ := exists_isPositive_isDevelopingCover o hc hh
    exact ⟨S, hS, hΦ, (isChernSimonsInvariant_iff_exists_orthonormal hS
      (S.riemannianVolume_eq hΦ ▸ hvol) hΦ).1 hcs⟩
  · rintro ⟨S, hS, hΦ, he⟩
    exact (isChernSimonsInvariant_iff_exists_orthonormal hS
      (S.riemannianVolume_eq hΦ ▸ hvol) hΦ).2 he

end Hyperbolic

end
