/-
Immersed tubes follow chains of implants in their cores.
-/
import Canon.Lemmas.DiscEmbedding.Dual.RegularHomotopy
import Canon.Lemmas.DiscEmbedding.Dual.TubeImplant
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Tubes follow chains of implants

A chain of implants in the core of an immersed tube in the interior of a manifold is covered by
immersed tubes in the interior.  Off a compact part of the piece in which the implants are made
the new tube is the old one, shrunk along each ray of the fibre.

## Main results

* `DiscEmbedding.exists_tube_of_isImplantChain`: the tube over the end of a chain.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  {HY : Type*} [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [T2Space Y]
  [LocallyCompactSpace Y]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Tubes follow chains.** The end of a chain of implants in the core of an immersed tube is
the core of an immersed tube; away from a compact part of `O` this is the first tube precomposed
with an immersion of the fibre which moves each point along its ray. -/
theorem exists_tube_of_isImplantChain
    (hdim : Module.finrank ℝ EY + Module.finrank ℝ F = Module.finrank ℝ EM)
    {G : Y × F → M} (hG : ContMDiff (J.prod 𝓘(ℝ, F)) I ∞ G)
    (hGb : ∀ p, Bijective (mfderiv (J.prod 𝓘(ℝ, F)) I G p))
    (hGi : ∀ p, G p ∈ I.interior M) {O : Set Y} {f' : Y → M}
    (h : IsImplantChain E I O (fun y => G (y, 0)) f') :
    ∃ (G' : Y × F → M) (σ : F → F) (L : Set Y), IsCompact L ∧ L ⊆ O ∧ ContDiff ℝ ∞ σ ∧
      (∀ v, Injective (fderiv ℝ σ v)) ∧ (∀ v, ∃ a : ℝ, 0 < a ∧ σ v = a • v) ∧
      ContMDiff (J.prod 𝓘(ℝ, F)) I ∞ G' ∧ (∀ p, Bijective (mfderiv (J.prod 𝓘(ℝ, F)) I G' p)) ∧
      (∀ p, G' p ∈ I.interior M) ∧ (∀ y, G' (y, 0) = f' y) ∧
      ∀ y ∉ L, ∀ v, G' (y, v) = G (y, σ v) := by
  induction h with
  | refl =>
    exact ⟨G, id, ∅, isCompact_empty, empty_subset _, contDiff_id,
      fun v => by rw [fderiv_id]; exact fun a b hab => hab,
      fun v => ⟨1, one_pos, (one_smul ℝ v).symm⟩, hG, hGb, hGi, fun y => rfl, fun y _ v => rfl⟩
  | @tail g g' _ hstep ih =>
    obtain ⟨G₁, σ, L, hL, hLO, hσ, hσi, hσr, hG₁, hG₁b, hG₁i, hG₁0, hG₁L⟩ := ih
    obtain ⟨q, N, C, Θ, U, K, ι, hN, hq, hC, hΘ, h0, hadd, hfix, hι, hK, hKU, hUO, hfixE, rfl⟩ :=
      hstep
    obtain rfl : g = fun y => G₁ (y, 0) := funext fun y => (hG₁0 y).symm
    obtain ⟨G₂, c, L', hc, hL', hL'U, hG₂, hG₂b, hG₂0, hrange, hG₂L⟩ :=
      exists_tube_implant hdim hN hq hG₁ hG₁b hι hK hKU hC hΘ h0 hadd hfix hfixE
    set φ : F → F := fun v => c • OpenPartialHomeomorph.univUnitBall v with hφ
    have hφs : ContDiff ℝ ∞ φ := (OpenPartialHomeomorph.contDiff_univUnitBall).const_smul c
    set ψ : F → F := fun w => OpenPartialHomeomorph.univUnitBall.symm (c⁻¹ • w)
    have hφi : ∀ v, Injective (fderiv ℝ φ v) := fun v => by
      have hmem : c⁻¹ • φ v ∈ Metric.ball (0 : F) 1 := by
        simp only [φ, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
        exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ v)
      have hψ : DifferentiableAt ℝ ψ (φ v) :=
        ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := (⊤ : ℕ∞)).contDiffAt
          (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)).comp _
            (differentiableAt_id.const_smul c⁻¹)
      have hid : ψ ∘ φ = id := funext fun u => by
        simp only [ψ, φ, comp_apply, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, id_eq]
        exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _)
      have h := fderiv_comp v hψ (hφs.differentiable (by simp) v)
      rw [hid, fderiv_id] at h
      exact LeftInverse.injective (g := fderiv ℝ ψ (φ v)) fun w =>
        (congrArg (fun T : F →L[ℝ] F => T w) h).symm
    have hφr : ∀ v, ∃ a : ℝ, 0 < a ∧ φ v = a • v := fun v =>
      ⟨c * (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹, by positivity, by
        simp [φ, OpenPartialHomeomorph.univUnitBall_apply, smul_smul]⟩
    refine ⟨G₂, σ ∘ φ, L ∪ L', hL.union hL', union_subset hLO (hL'U.trans hUO), hσ.comp hφs,
      fun v => ?_, fun v => ?_, hG₂, hG₂b, fun p => ?_, hG₂0, fun y hy v => ?_⟩
    · rw [fderiv_comp v (hσ.differentiable (by simp) _) (hφs.differentiable (by simp) v)]
      exact (hσi _).comp (hφi v)
    · obtain ⟨a, ha, hav⟩ := hφr v
      obtain ⟨b, hb, hbv⟩ := hσr (φ v)
      exact ⟨b * a, mul_pos hb ha, by rw [comp_apply, hbv, hav, smul_smul]⟩
    · rcases hrange p with ⟨z, hz, hzp⟩ | ⟨r, hr⟩
      · rw [← hzp]
        exact ((hq z hz).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
      · exact hr ▸ hG₁i r
    · rw [hG₂L y (fun h => hy (Or.inr h)) v, hG₁L y fun h => hy (Or.inl h)]
      rfl

end DiscEmbedding
