/-
Short steps, and chains of them, as smooth isotopies of circles.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.FloerAnalysis.MOV.Systems

/-!
# Short steps as isotopies

In the bands of a short step the graphs of the multiples `t r sin` lead from the old circles to
the new ones through disjoint circles off the avoided set.  So a chain of short steps is an
isotopy of the circles off that set.

## Main results

* `FloerAnalysis.Isotopy.IsShortStep.isSmoothCircleIsotopy`
* `FloerAnalysis.Isotopy.isSmoothCircleIsotopy_of_shortSteps`
-/

noncomputable section

namespace FloerAnalysis

namespace Isotopy

open Set Function
open scoped Topology Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A smooth family of periodic curves descends to a smooth family of closed curves. -/
theorem contMDiff_circleDescent_family {c : ℝ × ℝ → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ c) (hper : ∀ t, Periodic (fun θ => c (t, θ)) (2 * π)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Circle => Manifold.circleDescent (fun θ => c (p.1, θ)) p.2 := by
  intro p
  have h : (fun q : ℝ × Circle => Manifold.circleDescent (fun θ => c (q.1, θ)) q.2) =
      fun q => c (q.1, Manifold.circleSection p.2 q.2) := funext fun q =>
    congrFun (Manifold.circleDescent_eq_comp_circleSection (hper q.1) p.2) q.2
  rw [h]
  exact (hc _).comp p (contMDiffAt_fst.prodMk_space
    ((Manifold.contMDiffAt_circleSection p.2).comp p contMDiffAt_snd))

variable [RiemannSurface S] {K : Set S} {r : ℝ} {m : Type*} {α : m → ℝ → S} {d : ℕ}
  {β β' : Fin d → ℝ → S}

/-- **A short step is an isotopy.** -/
theorem IsShortStep.isSmoothCircleIsotopy (h : IsShortStep K r α β β') (hr : |r| < 1) :
    IsSmoothCircleIsotopy K (fun i => Manifold.circleDescent (β i))
      fun i => Manifold.circleDescent (β' i) := by
  obtain ⟨G, hG, h0, h1, -⟩ := h.exists_bands
  set c : Fin d → ℝ × ℝ → S := fun i p => G i (p.2, p.1 * (r * Real.sin p.2))
  have hper : ∀ i t, Periodic (fun θ => c i (t, θ)) (2 * π) := fun i t θ => by
    simp only [c, Real.sin_add_two_pi, (hG.isBand i).periodic]
  refine ⟨fun i p => Manifold.circleDescent (fun θ => c i (p.1, θ)) p.2,
    fun i => contMDiff_circleDescent_family ((hG.isBand i).contMDiff.comp
      (contDiff_snd.prodMk (contDiff_fst.mul (contDiff_const.mul
        (Real.contDiff_sin.comp contDiff_snd)))).contMDiff) (hper i), ?_, ?_, fun t ht => ?_⟩
  · refine congrArg range (funext fun i => ?_)
    show range (Manifold.circleDescent fun θ => c i (0, θ)) = range (Manifold.circleDescent (β i))
    rw [Manifold.range_circleDescent (hper i 0),
      Manifold.range_circleDescent (h.system_left.periodic i), h0 i]
    simp [c]
  · refine congrArg range (funext fun i => ?_)
    show range (Manifold.circleDescent fun θ => c i (1, θ)) =
      range (Manifold.circleDescent (β' i))
    rw [Manifold.range_circleDescent (hper i 1),
      Manifold.range_circleDescent (h.system_right.periodic i), h1 i]
    simp [c]
  · have hb : ∀ θ, |t * (r * Real.sin θ)| < 1 := fun θ => by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
      calc t * (|r| * |Real.sin θ|) ≤ 1 * (|r| * 1) := mul_le_mul ht.2
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg r))
            (by positivity) zero_le_one
        _ < 1 := by simpa using hr
    have hs : IsCircleSystem K fun i θ => c i (t, θ) := by
      refine hG.isCircleSystem le_rfl fun i => ⟨id, fun θ => t * (r * Real.sin θ), contDiff_id,
        fun θ => by simp, fun θ => rfl, contDiff_const.mul (contDiff_const.mul Real.contDiff_sin),
        fun θ => by simp, hb, fun θ => ?_, fun θ => rfl⟩
      rw [(((Real.hasDerivAt_sin θ).const_mul r).const_mul t).deriv, abs_mul, abs_mul,
        abs_of_nonneg ht.1]
      calc t * (|r| * |Real.cos θ|) ≤ 1 * (|r| * 1) := mul_le_mul ht.2
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r))
            (by positivity) zero_le_one
        _ < 1 := by simpa using hr
    exact ⟨fun i => ⟨hs.isSmoothEmbedding_circleDescent i, by
        rw [Manifold.range_circleDescent (hper i t)]
        exact disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hs.notMem i θ⟩,
      fun i j hij => by
        simpa only [Manifold.range_circleDescent (hper _ t)] using hs.disjoint hij⟩

omit [RiemannSurface S] in
/-- A chain of short steps from a system keeps systems. -/
theorem isCircleSystem_of_shortSteps (h : Relation.ReflTransGen (IsShortStep K r α) β β')
    (hβ : IsCircleSystem K β) : IsCircleSystem K β' := by
  induction h with
  | refl => exact hβ
  | tail _ hs _ => exact hs.system_right

omit [RiemannSurface S] in
/-- A chain of short steps from transverse circles keeps transversality. -/
theorem isTransverse_of_shortSteps (h : Relation.ReflTransGen (IsShortStep K r α) β β')
    (hβ : IsTransverse α β) : IsTransverse α β' := by
  induction h with
  | refl => exact hβ
  | tail _ hs _ => exact hs.transverse_right

/-- **A chain of short steps is an isotopy.** -/
theorem isSmoothCircleIsotopy_of_shortSteps (h : Relation.ReflTransGen (IsShortStep K r α) β β')
    (hβ : IsCircleSystem K β) (hr : |r| < 1) :
    IsSmoothCircleIsotopy K (fun i => Manifold.circleDescent (β i))
      fun i => Manifold.circleDescent (β' i) := by
  induction h with
  | refl =>
    refine ⟨fun i p => Manifold.circleDescent (β i) p.2, fun i =>
      (hβ.isSmoothEmbedding_circleDescent i).contMDiff.comp contMDiff_snd, rfl, rfl,
      fun t _ => ⟨fun i => ⟨hβ.isSmoothEmbedding_circleDescent i, ?_⟩, fun i j hij => ?_⟩⟩
    · show Disjoint (range (Manifold.circleDescent (β i))) K
      rw [Manifold.range_circleDescent (hβ.periodic i)]
      exact disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hβ.notMem i θ
    · show Disjoint (range (Manifold.circleDescent (β i))) (range (Manifold.circleDescent (β j)))
      simpa only [Manifold.range_circleDescent (hβ.periodic _)] using hβ.disjoint hij
  | tail _ hs ih => exact MOV.isSmoothCircleIsotopy_trans ih (hs.isSmoothCircleIsotopy hr)

end Isotopy

end FloerAnalysis
