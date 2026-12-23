/-
The real blow-up of a manifold along a submanifold is unique.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.SmoothLift

/-!
# The uniqueness of real blow-ups

Two real blow-ups of a Hausdorff manifold along the same submanifold are diffeomorphic, by exactly
one diffeomorphism over the manifold.

## Main result

* `Manifold.RealBlowUp.existsUnique_diffeomorph`: the uniqueness of the blow-up.
-/

open Set Filter ComplementaryLemmas.RealBlowUp
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.RealBlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold K ∞ Y] {ι : Y → X} [T2Space X]
  (B : RealBlowUp I I₁ K ι) (B' : RealBlowUp I I₂ K ι)

/-- There is a smooth map over the manifold from a real blow-up to each other one. -/
theorem exists_contMDiff : ∃ f : B.carrier → B'.carrier, ContMDiff I₁ I₂ ∞ f ∧
    ∀ b, B'.blowDown (f b) = B.blowDown b := by
  refine B'.exists_contMDiff_of_local B.dense_notMem_range fun b => ?_
  by_cases hb : B.blowDown b ∈ range ι
  swap
  · exact B'.exists_contMDiffAt_of_notMem_range (B.contMDiff_blowDown b) hb
  obtain ⟨k, Φ, θ, h, -⟩ := B.exists_isPolarAt hb
  obtain ⟨g, -, hg, hgb⟩ := B'.exists_lift h.isNormalAt (θ b).2.2
  have hθ : θ b = ((θ b).1, (0 : EuclideanHalfSpace 1), (θ b).2.2) :=
    Prod.ext rfl (Prod.ext (halfLine_ext h.radius) rfl)
  rw [← hθ] at hg hgb
  refine ⟨g ∘ θ, hg.comp b h.isLocalDiffeomorphAt.contMDiffAt, ?_⟩
  filter_upwards [h.isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually hgb, h.eventually_eq]
    with c hc hc' using hc.trans hc'.symm

/-- Continuous maps to a real blow-up agree if they do over the manifold and their common values are
dense off the submanifold. -/
theorem eq_of_blowDown_eq {f g : B.carrier → B'.carrier} (hf : Continuous f) (hg : Continuous g)
    (hfb : ∀ b, B'.blowDown (f b) = B.blowDown b) (hgb : ∀ b, B'.blowDown (g b) = B.blowDown b) :
    f = g := by
  have := B'.t2Space
  refine hf.ext_on B.dense_notMem_range hg fun b hb => ?_
  exact B'.bijOn_blowDown.injOn (show B'.blowDown (f b) ∉ range ι from hfb b ▸ hb)
    (show B'.blowDown (g b) ∉ range ι from hgb b ▸ hb) ((hfb b).trans (hgb b).symm)

/-- **The real blow-up is unique**: there is exactly one diffeomorphism over the manifold between
two real blow-ups along the same submanifold. -/
theorem existsUnique_diffeomorph : ∃! f : B.carrier ≃ₘ^∞⟮I₁, I₂⟯ B'.carrier,
    ∀ b, B'.blowDown (f b) = B.blowDown b := by
  obtain ⟨f, hf, hfb⟩ := B.exists_contMDiff B'
  obtain ⟨g, hg, hgb⟩ := B'.exists_contMDiff B
  have h1 : g ∘ f = id := B.eq_of_blowDown_eq B (hg.continuous.comp hf.continuous) continuous_id
    (fun b => (hgb _).trans (hfb b)) fun _ => rfl
  have h2 : f ∘ g = id := B'.eq_of_blowDown_eq B' (hf.continuous.comp hg.continuous) continuous_id
    (fun b => (hfb _).trans (hgb b)) fun _ => rfl
  refine ⟨⟨⟨f, g, congrFun h1, congrFun h2⟩, hf, hg⟩, hfb, fun f' hf' => ?_⟩
  exact Diffeomorph.ext fun b => congrFun (B.eq_of_blowDown_eq B' f'.continuous hf.continuous hf'
    hfb) b

end Manifold.RealBlowUp

end
