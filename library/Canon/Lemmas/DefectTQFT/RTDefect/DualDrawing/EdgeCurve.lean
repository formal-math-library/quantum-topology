/-
The curve of an edge of the dual graph, read in charts at the middles of its two triangles.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.Signs
import Canon.Lemmas.Triangulation.DualEdgeCurve

/-!
# The curve of an edge in two charts

The curve dual to an edge can be chosen so that its velocities at both ends have, in given charts
there, the signs of those of the straight segments to the middle of the edge.

## Main results

* `FieldTheoryResults.RTDefect.exists_edgeCurve`: the curve.
-/

open Set Filter Topology DefectTQFT.RTDefect TriangulationB
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] {T : TriangulationB M}
  {i j k k' : Fin T.numVertices}

omit [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] in
/-- A map out of a manifold embedded with a smooth retraction, along curves and along a triangle,
is differentiated through the retraction. -/
theorem exists_readThrough {N : ℕ} {ι : M → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin N))} {r : EuclideanSpace ℝ (Fin N) → M}
    (hι : ContMDiff (𝓡 2) (𝓡 N) ∞ ι) (hU : IsOpen U) (hr : ContMDiffOn (𝓡 N) (𝓡 2) ∞ r U)
    (hmem : ∀ x, ι x ∈ U) (hinv : ∀ x, r (ι x) = x) {f : M → EuclideanSpace ℝ (Fin 2)} {x : M}
    (hf : ContMDiffAt (𝓡 2) (𝓡 2) ∞ f x) :
    ∃ Φ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ (γ : ℝ → M) (s : ℝ), ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ → γ s = x →
        HasDerivAt (fun u => f (γ u)) (Φ (deriv (ι ∘ γ) s)) s) ∧
      ∀ (P : EuclideanSpace ℝ (Fin 2) → M) (q : EuclideanSpace ℝ (Fin 2))
        (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N)), P q = x →
        HasFDerivAt (ι ∘ P) L q → HasFDerivAt (f ∘ P) (Φ.comp L) q := by
  have hrd : ContMDiffAt (𝓡 N) (𝓡 2) ∞ r (ι x) := hr.contMDiffAt (hU.mem_nhds (hmem x))
  have hfr : ContDiffAt ℝ ∞ (f ∘ r) (ι x) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ (by rwa [hinv]) hrd)
  have hd := (hfr.differentiableAt (by simp)).hasFDerivAt
  refine ⟨fderiv ℝ (f ∘ r) (ι x), fun γ s hγ hs => ?_, fun P q L hq hL => ?_⟩
  · have h1 : HasDerivAt (ι ∘ γ) (deriv (ι ∘ γ) s) s :=
      ((contMDiff_iff_contDiff.1 (hι.comp hγ)).differentiable (by simp) s).hasDerivAt
    subst hs
    exact (hd.comp_hasDerivAt s h1).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp [hinv])
  · subst hq
    exact (hd.comp q hL).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp [hinv])

/-- **The curve of an edge in two charts.** -/
theorem exists_edgeCurve (hT : T.IsOfClass (𝓡 2) 1) (ht : T.IsTriangle i j k)
    (ht' : T.IsTriangle i j k') (hne : k ≠ k') {f f' : M → EuclideanSpace ℝ (Fin 2)}
    (hf : ContMDiffAt (𝓡 2) (𝓡 2) ∞ f (T.triangleMap i j k !₂[1 / 3, 1 / 3]))
    (hf' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ f' (T.triangleMap i j k' !₂[1 / 3, 1 / 3]))
    {D D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hd : HasFDerivAt (f ∘ T.triangleMap i j k) D !₂[1 / 3, 1 / 3])
    (hd' : HasFDerivAt (f' ∘ T.triangleMap i j k') D' !₂[1 / 3, 1 / 3])
    (hy : 0 < D !₂[1 / 3, -(2 / 3)] 1) (hy' : D' !₂[1 / 3, -(2 / 3)] 1 < 0) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ ∧ InjOn γ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 2) γ s (1 : ℝ) ≠ 0) ∧
      γ 0 = T.triangleMap i j k !₂[1 / 3, 1 / 3] ∧ γ (1 / 2) = T.triangleMap i j k !₂[1 / 2, 0] ∧
      γ 1 = T.triangleMap i j k' !₂[1 / 3, 1 / 3] ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ T.edgeRegion i j) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 / 2 → ∃ u, u ≠ i ∧ u ≠ j ∧ 0 < T.coord (γ s) u) ∧
      0 < deriv (fun u => f (γ u) 1) 0 ∧
      (D !₂[1 / 3, -(2 / 3)] 0 ≠ 0 →
        0 < D !₂[1 / 3, -(2 / 3)] 0 * deriv (fun u => f (γ u) 0) 0) ∧
      0 < deriv (fun u => f' (γ u) 1) 1 ∧
      (D' !₂[1 / 3, -(2 / 3)] 0 ≠ 0 →
        D' !₂[1 / 3, -(2 / 3)] 0 * deriv (fun u => f' (γ u) 0) 1 < 0) := by
  have : Nonempty M := ⟨T.triangleMap i j k !₂[1 / 3, 1 / 3]⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction (n := 2) (M := M)
  have hι1 : ContMDiff (𝓡 2) (𝓡 N) 1 ι := hι.of_le (by simp)
  have hdι := injective_mfderiv_of_retraction hι hU hr hmem hinv
  obtain ⟨Dι, hDc, hDι⟩ := exists_triangleDifferential hT ht hι1 hdι
  obtain ⟨Dι', hDc', hDι'⟩ := exists_triangleDifferential hT ht' hι1 hdι
  obtain ⟨Φ, hΦ, hΦP⟩ := exists_readThrough hι hU hr hmem hinv hf
  obtain ⟨Φ', hΦ', hΦP'⟩ := exists_readThrough hι hU hr hmem hinv hf'
  have hn : cornerTriangle ∈ 𝓝 (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) :=
    cornerTriangle_mem_nhds (by norm_num) (by norm_num) (by norm_num)
  have hq := mem_of_mem_nhds hn
  have eD : D = Φ.comp (Dι !₂[1 / 3, 1 / 3]) :=
    hd.unique (hΦP _ _ _ rfl ((hDι _ hq).1.hasFDerivAt hn))
  have eD' : D' = Φ'.comp (Dι' !₂[1 / 3, 1 / 3]) :=
    hd'.unique (hΦP' _ _ _ rfl ((hDι' _ hq).1.hasFDerivAt hn))
  obtain ⟨l, hl, hcurve⟩ := exists_dualEdgeCurve hT hι hU hr hmem hinv ht ht' hne hDc hDc'
    (fun q h => ⟨(hDι q h).1, (hDι q h).2.1⟩) (fun q h => ⟨(hDι' q h).1, (hDι' q h).2.1⟩)
  set w : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, -(2 / 3)] with hw
  have hcont : ∀ (Ψ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (a : Fin 2),
      Continuous fun v => Ψ v a := fun Ψ a => (PiLp.continuous_apply 2 _ a).comp Ψ.continuous
  have hhead : (l • !₂[-(1 / 6), 1 / 3] : EuclideanSpace ℝ (Fin 2)) = (-(l / 2)) • w := by
    refine PiLp.ext fun a => ?_
    fin_cases a <;> simp [hw] <;> ring
  have hW : IsOpen {v | 0 < Φ v 1 ∧ (D w 0 ≠ 0 → 0 < D w 0 * Φ v 0)} := by
    by_cases h0 : D w 0 = 0
    · simpa [h0] using isOpen_lt continuous_const (hcont Φ 1)
    · simpa [h0, Set.ofPred_and] using (isOpen_lt continuous_const (hcont Φ 1)).inter
        (isOpen_lt continuous_const (continuous_const.mul (hcont Φ 0)))
  have hW' : IsOpen {v | 0 < Φ' v 1 ∧ (D' w 0 ≠ 0 → D' w 0 * Φ' v 0 < 0)} := by
    by_cases h0 : D' w 0 = 0
    · simpa [h0] using isOpen_lt continuous_const (hcont Φ' 1)
    · simpa [h0, Set.ofPred_and] using (isOpen_lt continuous_const (hcont Φ' 1)).inter
        (isOpen_lt (continuous_const.mul (hcont Φ' 0)) continuous_const)
  obtain ⟨γ, hγ, hinj, hreg, h0, hh, h1, hv0, hv1, hregion, hpos⟩ := hcurve _
    (hW.mem_nhds (x := Dι !₂[1 / 3, 1 / 3] w) ⟨by simpa [eD] using hy, fun hne0 => by
      have e : Φ (Dι !₂[1 / 3, 1 / 3] w) = D w := by rw [eD]; rfl
      rw [e]
      exact mul_self_pos.2 hne0⟩) _
    (hW'.mem_nhds (x := Dι' !₂[1 / 3, 1 / 3] (l • !₂[-(1 / 6), 1 / 3])) (by
      have e : Φ' (Dι' !₂[1 / 3, 1 / 3] (l • !₂[-(1 / 6), 1 / 3])) = (-(l / 2)) • D' w := by
        rw [hhead, map_smul, map_smul, eD']
        rfl
      rw [mem_ofPred_eq, e]
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith, fun hne0 => by nlinarith [mul_self_pos.2 hne0]⟩))
  have hcoord : ∀ {g : M → EuclideanSpace ℝ (Fin 2)} {s : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
      (a : Fin 2), HasDerivAt (fun u => g (γ u)) v s → deriv (fun u => g (γ u) a) s = v a :=
    fun a h => ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) a :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ h).deriv
  refine ⟨γ, hγ, hinj, fun s hs hz => hreg s hs ?_, h0, hh, h1, hregion, hpos, ?_, ?_, ?_, ?_⟩
  · have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓡 2) (I'' := 𝓡 N) s (g := ι) (f := γ)
      (hι.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
    have h2 := (DFunLike.congr_fun hc (1 : ℝ)).trans
      ((congrArg (mfderiv (𝓡 2) (𝓡 N) ι (γ s)) hz).trans (map_zero _))
    rw [mfderiv_eq_fderiv] at h2
    exact h2
  · rw [hcoord 1 (hΦ γ 0 hγ h0)]
    exact hv0.1
  · rw [hcoord 0 (hΦ γ 0 hγ h0)]
    exact hv0.2
  · rw [hcoord 1 (hΦ' γ 1 hγ h1)]
    exact hv1.1
  · rw [hcoord 0 (hΦ' γ 1 hγ h1)]
    exact hv1.2

end FieldTheoryResults.RTDefect

end
