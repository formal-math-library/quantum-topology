/-
Limits of surface curves in a chart and a coordinate of the strip.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.ChartCoefficients
import Canon.Lemmas.BorderedFloer.CurveBootstrap.PlanarLimit
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Limits in a chart

Maps of an open piece of the strip into one oriented chart that follow convergent paths of
positive structures along convergent strip coordinates and converge at every point converge with
all derivatives, to a map that follows the limit path.

## Main results

* `BorderedFloer.CurveBootstrap.tendsto_derivs_chart`.
-/

open Set Metric Filter FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace BorderedFloer.CurveBootstrap

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) S} {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) S}
  {φ : OpenPartialHomeomorph S ℂ} {R : ℝ} {σ : ℕ → ℝ × ℝ → ℝ} {σ₀ : ℝ × ℝ → ℝ}
  {D : Set (ℝ × ℝ)} {f : ℕ → ℝ × ℝ → S} {g : ℝ × ℝ → S}

/-- **The limit in a chart.**  See the description of the file. -/
theorem tendsto_derivs_chart (hP : Tendsto P atTop (𝓝 P₀))
    (hac : ∀ n, IsAlmostComplexPath 𝓘(ℝ, ℂ) (P n)) (hac₀ : IsAlmostComplexPath 𝓘(ℝ, ℂ) P₀)
    (hpos : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : S) (v : ℂ), 0 ≤ area v (P n t a v))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) (hR : 0 < R)
    (hsub : closedBall 0 R ⊆ φ.target)
    (hdet : ∀ y ∈ closedBall (0 : ℂ) R,
      0 ≤ CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm y)))
    (hσ : HasUniformDerivBounds ⊤ σ (Icc (0 : ℝ) 1 ×ˢ Icc (-6 : ℝ) 6))
    (hσ01 : ∀ n, MapsTo (σ n) (Icc (0 : ℝ) 1 ×ˢ Icc (-6 : ℝ) 6) (Icc 0 1))
    (hσlim : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-6 : ℝ) 6, Tendsto (fun n => σ n q) atTop (𝓝 (σ₀ q)))
    (hD : IsOpen D) (hD1 : D ⊆ Iio 1 ×ˢ Icc (-1) 1)
    (hf : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (f n) (D ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hval : ∀ n, ∀ q ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      f n q ∈ φ.symm '' closedBall 0 (R / 2))
    (heq : ∀ n, ∀ q ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (f n) q (0, 1) =
        P n (σ n q) (f n q) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (f n) q (1, 0)))
    (hedge : ∀ n, ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → (φ (f n (0, t))).im = 0)
    (hconv : ∀ q ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, Tendsto (fun n => f n q) atTop (𝓝 (g q))) :
    MapsTo g (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) (φ.symm '' closedBall 0 (R / 2)) ∧
      ContDiffOn ℝ ∞ (φ ∘ g) (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ q ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) g q (0, 1) =
        P₀ (σ₀ q) (g q) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) g q (1, 0))) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDerivWithin ℝ k (φ ∘ f n) (Icc (0 : ℝ) 1 ×ˢ univ))
        (iteratedFDerivWithin ℝ k (φ ∘ g) (Icc (0 : ℝ) 1 ×ˢ univ)) atTop
        (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
  set St : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hSt
  have hsub2 : closedBall (0 : ℂ) (R / 2) ⊆ φ.target :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hV : IsClosed (φ.symm '' closedBall 0 (R / 2)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hsub2)).isClosed
  have hVmem : ∀ a ∈ φ.symm '' closedBall 0 (R / 2), a ∈ φ.source ∧ ‖φ a‖ ≤ R / 2 := by
    rintro a ⟨y, hy, rfl⟩
    exact ⟨φ.map_target (hsub2 hy),
      by rw [φ.right_inv (hsub2 hy)]; exact mem_closedBall_zero_iff.1 hy⟩
  have hg : MapsTo g (D ∩ St) (φ.symm '' closedBall 0 (R / 2)) := fun q hq =>
    hV.mem_of_tendsto (hconv q hq) (Eventually.of_forall fun n => hval n q hq)
  have hDR : ∀ q ∈ D ∩ St, q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-6 : ℝ) 6 := fun q hq =>
    ⟨hq.2.1, by linarith [(hD1 hq.1).2.1], by linarith [(hD1 hq.1).2.2]⟩
  have hin : ∀ q ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, q ∈ D ∩ St := fun q hq =>
    ⟨hq.1, Ioo_subset_Icc_self hq.2.1, trivial⟩
  have hσ₀01 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-6 : ℝ) 6, σ₀ q ∈ Icc (0 : ℝ) 1 := fun q hq =>
    isClosed_Icc.mem_of_tendsto (hσlim q hq) (Eventually.of_forall fun n => hσ01 n hq)
  -- the structures
  set Q : OnePoint ℕ → EndomorphismPath 𝓘(ℝ, ℂ) S := fun i => Option.elim i P₀ P with hQ
  have hQc : Continuous Q := (OnePoint.continuous_iff_from_nat Q).2 hP
  have hQac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, ℂ) (Q i) := fun i => by
    cases i
    exacts [hac₀, hac _]
  have hA₀ : ∀ q ∈ box 6 R, Tendsto (fun n => chartAlong φ (P n) (σ n) q) atTop
      (𝓝 (chartAlong φ P₀ σ₀ q)) := fun q hq => by
    have he : ∀ i, pathFamily (fun _ : Unit => Q i) () = pathFamily Q i := fun i => rfl
    have hc := ((continuousOn_chartCoeff_pathFamily hQc hQac hφ 0)
      ((OnePoint.infty : OnePoint ℕ), (σ₀ q.1, q.2))
      ⟨trivial, hσ₀01 _ hq.1, hsub hq.2⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨((OnePoint.continuous_iff_from_nat id).1 continuous_id).prodMk_nhds
        ((hσlim _ hq.1).prodMk_nhds tendsto_const_nhds),
        Eventually.of_forall fun n => ⟨trivial, hσ01 n hq.1, hsub hq.2⟩⟩)
    simp only [Function.comp_def, id_eq, ← he] at hc
    exact hc
  have hmd : ∀ (u : ℝ × ℝ → S), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ u (D ∩ St) →
      ∀ q ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) u q :=
    fun u hu q hq => ((hu.mono hin).contMDiffAt
      ((hD.inter (isOpen_Ioo.prod isOpen_univ)).mem_nhds hq)).mdifferentiableAt (by simp)
  have hA : HasUniformDerivBounds ⊤ (fun n => chartAlong φ (P n) (σ n)) (box 6 R) := by
    have h := hasUniformDerivBounds_chartAlong (κ := ℕ) (σ := σ) hQc hQac hφ hR hsub
      (by norm_num : (0 : ℝ) < 6) hσ hσ01 (fun n => (n : OnePoint ℕ))
    exact h
  obtain ⟨hgs, hgeq, -, hgd⟩ := tendsto_derivs_planar
    (A := fun n => chartAlong φ (P n) (σ n)) (A₀ := chartAlong φ P₀ σ₀)
    (f := fun n => φ ∘ f n) (g := φ ∘ g) hR hA
    (fun n q hq w => chartAlong_sq (hac n) hφ (hsub hq.2) (hσ01 n hq.1) w)
    (fun n q hq w => chartAlong_pos hφ (hsub hq.2) (hdet _ hq.2)
      (fun v => hpos n _ (hσ01 n hq.1) _ v) w)
    hA₀ hD hD1
    (fun n => contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_of_mem_maximalAtlas hφ).comp (hf n) fun q hq => (hVmem _ (hval n q hq)).1))
    (fun n q hq => planar_equation (hac n) hφ (hmd _ (hf n) q hq)
      (hVmem _ (hval n q (hin q hq))).1 (hσ01 n (hDR q (hin q hq))) (heq n q hq))
    hedge (fun n q hq => (hVmem _ (hval n q hq)).2)
    (fun q hq => (φ.continuousAt (hVmem _ (hg hq)).1).tendsto.comp (hconv q hq))
  have hgm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ g (D ∩ St) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp hgs.contMDiffOn
      fun q hq => φ.map_source (hVmem _ (hg hq)).1).congr
        fun q hq => (φ.left_inv (hVmem _ (hg hq)).1).symm
  exact ⟨hg, hgs, fun q hq => surface_equation hac₀ hφ (hmd _ hgm q hq)
    (hVmem _ (hg (hin q hq))).1 (hσ₀01 q (hDR q (hin q hq))) (hgeq q hq), hgd⟩

end BorderedFloer.CurveBootstrap
