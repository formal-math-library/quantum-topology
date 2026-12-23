import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.Lemmas.Manifold.EmbeddingExtension
import Canon.Lemmas.Manifold.WeightedSeries
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Sums of countably many forms

Countably many smooth forms on a compact surface, multiplied by small weights, have a smooth family
of sums over the square summable sequences.

## Main result

* `BareCurves.exists_weights`: the weights and the sums.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}
  [BorderedRiemannSurface S] [CompactSpace S]

/-- **Countably many smooth forms**, multiplied by small weights, have a smooth family of sums. -/
theorem exists_weights (f : ℕ → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ))
    (hf : ∀ k, ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, Fin n → ℂ) ∞
      fun v : TangentBundle (𝓡∂ 2) S => f k v.1 v.2) :
    ∃ (w : ℕ → ℝ)
      (F : lp (fun _ : ℕ => ℝ) 2 → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)),
      (∀ k, 0 < w k) ∧ ContMDiff (𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2).prod (𝓡∂ 2).tangent)
        𝓘(ℝ, Fin n → ℂ) ∞
        (fun x : lp (fun _ : ℕ => ℝ) 2 × TangentBundle (𝓡∂ 2) S => F x.1 x.2.1 x.2.2) ∧
      ∀ k (s : ℝ) p, F (s • lp.single 2 k (1 : ℝ)) p = (s * w k) • f k p := by
  have := Manifold.sigmaCompactSpace_tangentBundle_of_compactSpace (I := 𝓡∂ 2) (M := S)
  let e (k : ℕ) : (Fin n → ℂ) →L[ℝ] lp (fun _ : ℕ => ℝ) 2 →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.smulRightL ℝ _ _ (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k)
  obtain ⟨w, hw, hs, hsum⟩ := Manifold.exists_pos_contMDiff_tsum
    (f := fun k (v : TangentBundle (𝓡∂ 2) S) => e k (f k v.1 v.2))
    fun k => (e k).contMDiff.comp (hf k)
  let F (t : lp (fun _ : ℕ => ℝ) 2) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => (∑' k, w k • e k (f k p v)) t
        map_add' := fun v v' => by
          rw [← add_apply, ← (hsum ⟨p, v⟩).tsum_add (hsum ⟨p, v'⟩)]
          simp only [map_add, smul_add]
        map_smul' := fun c v => by
          rw [RingHom.id_apply, ← smul_apply, ← (hsum ⟨p, v⟩).tsum_const_smul]
          simp only [map_smul, smul_comm c] }
  refine ⟨w, F, hw, (hs.comp contMDiff_snd).clm_apply contMDiff_fst, fun k s p =>
    ContinuousLinearMap.ext fun v => ?_⟩
  have h (j : ℕ) : lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j (lp.single 2 k (1 : ℝ)) =
      if j = k then 1 else 0 :=
    (lp.single_apply (E := fun _ : ℕ => ℝ) 2 k 1 j).trans (Pi.single_apply k 1 j)
  refine ((ContinuousLinearMap.apply ℝ _ (s • lp.single 2 k (1 : ℝ))).map_tsum
    (hsum ⟨p, v⟩)).trans ((tsum_eq_single k fun j hj => ?_).trans ?_)
  · simp [e, h, hj]
  · simp [e, h, smul_smul, mul_comm]

end BareCurves
