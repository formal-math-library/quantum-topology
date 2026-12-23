/-
The almost complex structure along a closed orbit, in a frame that is standard there.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Canon.Lemmas.EmbeddedContact.Flat.PathBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# The structure on the axis of a tube

If a frame of the tangent bundle is the standard one of a tube along its axis, then the almost
complex structure of the frame is the multiplication by `i` in the discs normal to the axis.

## Main result

* `EmbeddedContact.Flat.IsContactTube.apply_mfderiv`
-/

open Complex FarFloer.Taubes Manifold3 Set SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}
  {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

/-- **The structure on the axis** of a tube, in a frame that is standard there. -/
theorem IsContactTube.apply_mfderiv (hΨ : IsContactTube α T ρ Ψ H) (h : IsReebFrame o he α v)
    (hX : leftMul he v = complexStructure α J) {t : ℝ}
    (he0 : e 0 (Ψ (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (1, 0) ∧
      e 1 (Ψ (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, 1) ∧
      e 2 (Ψ (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I)) (w : ℂ) :
    J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w) := by
  have hv := (hΨ.eq_axis h.isSmoothForm h one_pos (C := 0) (fun p _ w => by simp) he0).1
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0)
  let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ (Ψ (t, 0)))
  have hB (c : Fin 3 → ℝ) (hc : c 0 = 0) : ∑ k, c k • e k (Ψ (t, 0)) = D (0, c 1 + c 2 * I) := by
    rw [Fin.sum_univ_three, hc, he0.2.1, he0.2.2]
    refine Eq.trans (b := c 1 • D (0, 1) + c 2 • D (0, I)) (by simp; rfl) ?_
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h1 : ⇑(B.repr (D (0, w))) = ![0, w.re, w.im] := by
    rw [← B.repr_sum_self ![0, w.re, w.im]]
    congr 2
    refine Eq.trans ?_ ((hB ![0, w.re, w.im] rfl).symm.trans (Finset.sum_congr rfl fun k _ =>
      congrArg _ (he.toBasisAt_coe (mem_univ (Ψ (t, 0))) k).symm))
    simp
  have h2 := congrArg Prod.snd
    (congrFun (congrArg DFunLike.coe (congrFun hX (Ψ (t, 0)))) (0, D (0, w)))
  rw [leftMul_apply] at h2
  have h3 : (complexStructure α J (Ψ (t, 0)) (0, D (0, w))).2 = J (Ψ (t, 0)) (D (0, w)) := by
    change (0 : ℝ) • reebVector α (Ψ (t, 0)) + _ = _
    rw [zero_smul, zero_add]
    rfl
  have h4 : v (Ψ (t, 0)) ⨯₃ ![0, w.re, w.im] = ![0, -w.im, w.re] := by
    rw [hv, cross_apply]
    simp
  refine h3.symm.trans (h2.symm.trans ?_)
  change ∑ k, ((0 : ℝ) * v (Ψ (t, 0)) k + (v (Ψ (t, 0)) ⨯₃ ⇑(B.repr (D (0, w)))) k) •
    e k (Ψ (t, 0)) = _
  rw [h1, h4]
  simp only [zero_mul, zero_add]
  refine (hB ![0, -w.im, w.re] rfl).trans (congrArg (fun w => D (0, w)) ?_)
  apply Complex.ext <;> simp

end EmbeddedContact.Flat
