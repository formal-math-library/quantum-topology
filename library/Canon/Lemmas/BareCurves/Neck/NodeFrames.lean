/-
Positive frames near a node are given by their coordinates.
-/
import Canon.Lemmas.BareCurves.Linear.ThreefoldFrames
import Canon.Lemmas.BareCurves.Neck.FlatParts
import Canon.Lemmas.BareCurves.Node.ChartInverse

/-!
# Positive frames near a node

Let flat coordinates be positive at a point of the threefold.  Near this point the positive frames
are given by the time, the coordinates of the point, and those of the vectors, which are a matrix
with positive determinant.

## Main result

* `BareCurves.IsFlatChart.exists_coordinateFrames`: the frames.
-/

open Manifold Metric Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M}

/-- A matrix with positive determinant carries positive frames to positive frames. -/
private theorem exists_frame_sum_smul (F : OrientedFrameBundle o) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : 0 < A.det) : ∃ F' : OrientedFrameBundle o, F'.1.1 = F.1.1 ∧
      ∀ k, frameVector (E := E) i F' k = ∑ j, A k j • frameVector i F j := by
  obtain ⟨⟨m, w⟩, b, hb, hw⟩ := F
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have hA' : 0 < (A.transpose.submatrix e e).det := by
    rwa [Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
  refine ⟨⟨_, OrientedFrameBundle.isOrientedFrame_sum_smul b hb hA'⟩, rfl, fun k => ?_⟩
  have h1 (j : Fin 3) : frameVector (E := E) i ⟨(m, w), b, hb, hw⟩ j =
      threefoldDeriv i m (b (e.symm j)) :=
    congrArg (fun t : TangentBundle (𝓡 3) M =>
      threefoldDeriv (E := E) i m (t.2 : EuclideanSpace ℝ (Fin 3))) (hw (e.symm j))
  refine ((map_sum (threefoldDeriv (E := E) i m) _ _).trans
    (Finset.sum_congr rfl fun j _ => map_smul (threefoldDeriv (E := E) i m) _ _)).trans
      ((e.symm.sum_comp _).symm.trans (Finset.sum_congr rfl fun j _ => ?_))
  rw [h1]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ X] {J₀ : ℝ → EndoField E X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {x : X}

/-- Near a point at which flat coordinates are positive the positive frames are given by their
coordinates: the time, the point, and the vectors. -/
theorem IsFlatChart.exists_coordinateFrames (h : IsFlatChart J₀ i φ U)
    (hE : Module.finrank ℝ E = 6) (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hx : ((0 : ℝ), x) ∈ U) (h0 : φ 0 x = 0) (hp : IsPositiveAt (E := E) o i (φ 0) x) :
    ∃ δ > 0, ∃ F : C({q : ℝ × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ // |q.1| < δ ∧ ‖q.2.1‖ < δ ∧
        0 < q.2.2.det}, OrientedFrameBundle o),
      ∀ q, (q.1.1, i (F q).1.1) ∈ U ∧ φ q.1.1 (i (F q).1.1) = (fun j => (q.1.2.1 j : ℂ)) ∧
        ∀ k, chartVector (E := E) (φ q.1.1) (i (F q).1.1) (frameVector i (F q) k) =
          fun j => (q.1.2.2 k j : ℂ) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : Nonempty X := ⟨x⟩
  obtain ⟨Z, ψ, hZ, hψ, h1, h2⟩ := h.exists_inverse hE
  let ρ : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℂ :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  -- points and vectors with given coordinates
  let b (q : ℝ × (Fin 3 → ℝ)) : X := ψ q.1 (ρ q.2)
  let w (q : ℝ × (Fin 3 → ℝ)) : (Fin 3 → ℝ) →L[ℝ] E :=
    (chartVector (E := E) (φ q.1) (b q)).inverse.comp ρ
  obtain ⟨δ, hδ, h3⟩ : ∃ δ > 0, ∀ q ∈ ball (0 : ℝ × (Fin 3 → ℝ)) δ, (q.1, ρ q.2) ∈ Z := by
    have h3 : Continuous fun q : ℝ × (Fin 3 → ℝ) => (q.1, ρ q.2) := by fun_prop
    refine Metric.mem_nhds_iff.1 (h3.continuousAt.preimage_mem_nhds (hZ.mem_nhds ?_))
    simpa [h0] using (h2 _ hx).1
  have hb {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ ball 0 δ) := h1 _ (h3 q hq)
  have hc {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ ball 0 δ) (v : Fin 3 → ℝ) :
      chartVector (E := E) (φ q.1) (b q) (w q v) = ρ v :=
    (h.isInvertible_chartVector hE (hb hq).1).self_apply_inverse _
  have hT {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ ball 0 δ) :
      ∃ m, i m = b q ∧ ∀ v, w q v ∈ range (threefoldDeriv (E := E) i m) := by
    obtain ⟨m, hm⟩ := (h.mem_range_iff _ (hb hq).1).2 fun j => by
      rw [(hb hq).2]
      exact Complex.ofReal_im _
    refine ⟨m, hm, fun v => ?_⟩
    obtain ⟨a, ha⟩ := h.exists_threefoldDeriv_eq (m := m) (by rw [hm]; exact (hb hq).1)
      (hi.contMDiff.mdifferentiable (by simp) m) (injective_threefoldDeriv hi m) (z := ρ v)
      fun k => Complex.ofReal_im _
    exact ⟨a, h.injective_mfderiv _ (hb hq).1 ((congrArg (fun x =>
      chartVector (E := E) (φ q.1) x (threefoldDeriv i m a)) hm).symm.trans
        (ha.trans (hc hq v).symm))⟩
  have hw {Y : Type} [TopologicalSpace Y] {q : Y → ℝ × (Fin 3 → ℝ)} {v : Y → Fin 3 → ℝ}
      (hq : Continuous q) (hv : Continuous v) (hqδ : ∀ y, q y ∈ ball 0 δ) :
      Continuous fun y => (⟨b (q y), w (q y) (v y)⟩ : TangentBundle 𝓘(ℝ, E) X) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have h4 : ContMDiffAt 𝓘(ℝ, (ℝ × (Fin 3 → ℝ)) × (Fin 3 → ℝ)) 𝓘(ℝ, E) ∞
        (fun q : (ℝ × (Fin 3 → ℝ)) × (Fin 3 → ℝ) => b q.1) (q y, v y) :=
      ContMDiffAt.comp (g := fun q : ℝ × (Fin 3 → ℂ) => ψ q.1 q.2)
        (f := fun q : (ℝ × (Fin 3 → ℝ)) × (Fin 3 → ℝ) => (q.1.1, ρ q.1.2)) (q y, v y)
        (hψ.contMDiffAt (hZ.mem_nhds (h3 _ (hqδ y))))
        (contDiff_fst.fst.prodMk (ρ.contDiff.comp contDiff_fst.snd)).contMDiff.contMDiffAt
    have h5 := h.contMDiffAt_inverse_family (hb (hqδ y)).1
      (e := fun q : (ℝ × (Fin 3 → ℝ)) × (Fin 3 → ℝ) => q.1.1) (q₀ := (q y, v y))
      (ContDiff.contMDiff (by fun_prop)).contMDiffAt hE h4 (z := fun q => ρ q.2)
      (ContDiff.contMDiff (by fun_prop)).contMDiffAt
    exact h5.continuousAt.comp (f := fun y => (q y, v y)) (hq.prodMk hv).continuousAt
  have hB : PreconnectedSpace (ball (0 : ℝ × (Fin 3 → ℝ)) δ) :=
    Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  have hF := exists_frame_of_preconnectedSpace (o := o) hi
    (b := fun q : ball (0 : ℝ × (Fin 3 → ℝ)) δ => b q) (w := fun k q => w q (Pi.single k 1))
    (fun k => hw continuous_subtype_val continuous_const Subtype.property)
    (fun q => (hT q.2).imp fun m hm => ⟨hm.1, fun k => hm.2 _⟩) (fun q => ?_)
    (y₀ := ⟨0, mem_ball_self hδ⟩) ?_
  rotate_left
  · refine .of_comp (chartVector (E := E) (φ q.1.1) (b q)).toLinearMap ?_
    refine Fintype.linearIndependent_iff.2 fun g hg k => ?_
    have h4 : ∑ k, g k • ρ (Pi.single k 1) = 0 := by
      simpa [hc q.2] using hg
    have h5 := congrFun h4 k
    simpa [ρ, Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)] using h5
  · obtain ⟨m, a, hm, ha, c₀, hc₀, hdet⟩ := hp
    obtain ⟨c, hc1, hc2⟩ := c₀.exists_basis_of_det_pos (by simpa using hdet)
    have h4 : b 0 = x := by simpa [b, h0] using (h2 _ hx).2
    refine ⟨⟨(m, fun k => ⟨m, c k⟩), c, hc1.trans hc₀, fun _ => rfl⟩, hm.trans h4.symm, fun k => ?_⟩
    have h5 : frameVector (E := E) i (⟨(m, fun k => ⟨m, c k⟩), c, hc1.trans hc₀, fun _ => rfl⟩ :
        OrientedFrameBundle o) k = threefoldDeriv i m (a k) := by
      refine congrArg (threefoldDeriv (E := E) i m) ((congrFun hc2 _).trans ?_)
      fin_cases k <;> rfl
    rw [h5]
    refine h.injective_mfderiv _ hx ((ha k).trans (Eq.trans ?_
      ((hc (mem_ball_self hδ) _).symm.trans (congrArg (fun y =>
        chartVector (E := E) (φ 0) y (w 0 (Pi.single k 1))) h4))))
    ext j
    simp [ρ, Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)]
  let Y := {q : ℝ × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ // |q.1| < δ ∧ ‖q.2.1‖ < δ ∧
    0 < q.2.2.det}
  have hy (y : Y) : (y.1.1, y.1.2.1) ∈ ball (0 : ℝ × (Fin 3 → ℝ)) δ := by
    simpa [Prod.norm_def] using ⟨y.2.1, y.2.2.1⟩
  obtain ⟨f, hf⟩ := exists_frameMap (o := o) hi (b := fun y : Y => b (y.1.1, y.1.2.1))
    (w := fun k y => w (y.1.1, y.1.2.1) (y.1.2.2 k)) (fun k => hw (by fun_prop) (by fun_prop) hy)
    fun y => by
      obtain ⟨F, hF, hFv⟩ := hF ⟨_, hy y⟩
      obtain ⟨F', hF', hFv'⟩ := exists_frame_sum_smul (E := E) (i := i) F y.2.2.2
      refine ⟨F', (congrArg i hF').trans hF, fun k => (hFv' k).trans ?_⟩
      simp only [hFv, ← map_smul, ← map_sum]
      refine congrArg _ (funext fun j => ?_)
      simp [Pi.single_apply]
  refine ⟨δ, hδ, f, fun q => ?_⟩
  rw [(hf q).1]
  exact ⟨(hb (hy q)).1, (hb (hy q)).2, fun k => by rw [(hf q).2 k, hc (hy q)]; rfl⟩

end BareCurves
