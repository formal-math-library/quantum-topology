/-
Circles of a surface and simple closed curves of a punctured copy of it.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.CutJoined

/-!
# Circles and simple closed curves

A smoothly embedded circle is a simple closed curve in the sense of cut systems and conversely;
circles carried through an open part of a surface by a diffeomorphism stay smoothly embedded.

This is bookkeeping of the proof.

## Main results

* `FloerAnalysis.MOV.exists_simpleClosedCurve`, `FloerAnalysis.MOV.exists_circle`.
* `FloerAnalysis.MOV.isSmoothEmbedding_pull`, `FloerAnalysis.MOV.exists_push`.
-/

noncomputable section

open Set Function Topology Canon
open scoped Manifold ContDiff Real

namespace FloerAnalysis.MOV

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] in
/-- A smoothly embedded circle as a simple closed curve. -/
theorem exists_simpleClosedCurve {g : Circle → F}
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ g) :
    ∃ z : SimpleClosedCurve (𝓡 2) F, z.range = range g := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  let z : SimpleClosedCurve (𝓡 2) F :=
    { toFun := fun t => g (Circle.exp (2 * π * t))
      contMDiff_toFun := hg.contMDiff.comp
        (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)
      periodic := fun t => by simp [mul_add, Circle.exp_add]
      injective_mod := fun s t h => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hg.isEmbedding.injective h)
        exact ⟨-m, mul_left_cancel₀ h2π (by push_cast; linarith)⟩
      immersion := fun t h => by
        set q : ℝ → Circle := fun t => Circle.exp (2 * π * t)
        have hq := Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) h2π t
        have hq' : Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t) := hq.bijective_mfderiv (by simp)
        have hgd : MDifferentiableAt (𝓡 1) (𝓡 2) g (q t) :=
          hg.contMDiff.mdifferentiableAt (by simp)
        rw [show (fun t => g (Circle.exp (2 * π * t))) = g ∘ q from rfl,
          mfderiv_comp t hgd (hq.mdifferentiableAt (by simp))] at h
        have hinj : Injective ((mfderiv (𝓡 1) (𝓡 2) g (q t)).comp
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t)) :=
          (hg.isImmersion.injective_mfderiv (by simp) _).comp hq'.1
        exact one_ne_zero (α := ℝ) (hinj (h.trans (map_zero _).symm)) }
  refine ⟨z, (?_ : Surjective fun t : ℝ => Circle.exp (2 * π * t)).range_comp g⟩
  intro u
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  exact ⟨s / (2 * π), congrArg Circle.exp (mul_div_cancel₀ _ h2π)⟩

/-- A simple closed curve as a smoothly embedded circle. -/
theorem exists_circle (z : SimpleClosedCurve (𝓡 2) F) :
    ∃ g : Circle → F, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ g ∧ range g = z.range := by
  set γ : ℝ → F := fun θ => z.toFun (θ / (2 * π)) with hγd
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hq : ContDiff ℝ ∞ fun θ : ℝ => θ / (2 * π) := contDiff_id.div_const _
  have hper : Periodic γ (2 * π) := fun θ => by
    simp only [hγd, add_div, div_self h2π, z.periodic (θ / (2 * π))]
  refine ⟨Manifold.circleDescent γ, Manifold.isSmoothEmbedding_circleDescent (by simp)
    (z.contMDiff_toFun.comp hq.contMDiff) hper (fun θ h => ?_) (fun s t h => ?_), ?_⟩
  · have hd : HasFDerivAt (fun θ : ℝ => θ / (2 * π))
        (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * π))) θ :=
      ((hasDerivAt_id θ).div_const _).hasFDerivAt
    have hc : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (z.toFun ∘ fun θ : ℝ => θ / (2 * π)) θ (2 * π : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) z.toFun (θ / (2 * π))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => θ / (2 * π)) θ (2 * π : ℝ)) :=
      mfderiv_comp_apply θ (z.contMDiff_toFun.mdifferentiableAt (by simp))
        hd.hasMFDerivAt.mdifferentiableAt _
    rw [hd.hasMFDerivAt.mfderiv] at hc
    refine z.immersion (θ / (2 * π)) (Eq.trans ?_ (hc.symm.trans ?_))
    · congr 1
      show (1 : ℝ) = (2 * π) • (1 / (2 * π))
      rw [smul_eq_mul, mul_one_div, div_self h2π]
    · rw [show (z.toFun ∘ fun θ : ℝ => θ / (2 * π)) = γ from rfl, h]
      rfl
  · obtain ⟨k, hk⟩ := z.injective_mod _ _ h
    refine ⟨-k, ?_⟩
    field_simp at hk
    push_cast
    linarith
  · rw [Manifold.range_circleDescent hper, SimpleClosedCurve.range]
    exact (Surjective.range_comp (fun t => ⟨2 * π * t, mul_div_cancel_left₀ t h2π⟩) z.toFun)

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℝ, ℂ) ∞ X] {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ S) (U : TopologicalSpace.Opens S)

omit [T2Space S] in
/-- Circles of an open part of the surface, pulled back, are smoothly embedded. -/
theorem isSmoothEmbedding_pull {g : Circle → U}
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ g) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u => d.symm (g u : S) := by
  have hval : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → S) := contMDiff_subtype_val
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
    (d.symm.contMDiff.comp (hval.comp hg.contMDiff))
    (fun u v h => hg.isEmbedding.injective (Subtype.ext (d.symm.injective h))) fun u => ?_
  have hgd : MDifferentiableAt (𝓡 1) (𝓡 2) g u := hg.contMDiff.mdifferentiableAt (by simp)
  rw [show (fun u => d.symm (g u : S)) = d.symm ∘ ((Subtype.val : U → S) ∘ g) from rfl,
    mfderiv_comp u (d.symm.mdifferentiable (by simp) _)
      ((hval.comp hg.contMDiff).mdifferentiableAt (by simp)),
    mfderiv_comp u (hval.mdifferentiableAt (by simp)) hgd]
  exact ((d.symm.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
    (((U.isLocalDiffeomorph_val _).bijective_mfderiv (n := ∞) (by simp)).1.comp
      (hg.isImmersion.injective_mfderiv (by simp) u))

omit [T2Space X] in
/-- A circle of the surface which the diffeomorphism carries into the open part, as a circle of
that part. -/
theorem exists_push {c : Circle → X} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (h : ∀ u, d (c u) ∈ U) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ fun u => (⟨d (c u), h u⟩ : U) := by
  set g : Circle → U := fun u => ⟨d (c u), h u⟩
  have hsm : ContMDiff (𝓡 1) (𝓡 2) ∞ fun u => d (c u) := d.contMDiff.comp hc.contMDiff
  have hgs : ContMDiff (𝓡 1) (𝓡 2) ∞ g := fun u =>
    (U.isLocalDiffeomorph_val (g u)).contMDiffAt_of_comp_o
      (hsm.continuous.subtype_mk _).continuousAt (hsm u)
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hgs
    (fun u v huv => hc.isEmbedding.injective (d.injective (congrArg Subtype.val huv)))
    fun u => ?_
  refine Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 2) (Subtype.val : U → S) (g u)) ?_
  have hval : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → S) := contMDiff_subtype_val
  have h1 := mfderiv_comp u (hval.mdifferentiableAt (by simp) (x := g u))
    (hgs.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp u (d.mdifferentiable (by simp) (c u))
    (hc.contMDiff.mdifferentiableAt (by simp))
  rw [show (Subtype.val : U → S) ∘ g = d ∘ c from rfl, h2] at h1
  rw [← ContinuousLinearMap.coe_comp, ← h1]
  exact ((d.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
    (hc.isImmersion.injective_mfderiv (by simp) u)

end FloerAnalysis.MOV

end
