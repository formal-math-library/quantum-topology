/-
Limits of solutions in a disc of the plane.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.PlanarBounds
import Canon.Lemmas.FloerAnalysis.CPT.SmoothAscoli

/-!
# Pointwise limits of solutions are limits with all derivatives

If solutions with values in a fixed disc converge at every point and so do their complex
structures, with bounded derivatives on a box, then the limit is smooth up to the edge, real on
it, solves the limit equation, and every derivative converges locally uniformly.  The bounds of
`PlanarBounds` give convergent subsequences, and the pointwise limit leaves one possible limit.

## Main results

* `BorderedFloer.CurveBootstrap.tendsto_derivs_planar`.
-/

open Set Metric Filter FloerAnalysis
open scoped ContDiff Topology

noncomputable section

namespace BorderedFloer.CurveBootstrap

variable {A : ℕ → (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ} {A₀ : (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ} {R : ℝ}
  {D : Set (ℝ × ℝ)} {f : ℕ → ℝ × ℝ → ℂ} {g : ℝ × ℝ → ℂ}

/-- **The limit.**  See the description of the file. -/
theorem tendsto_derivs_planar (hR : 0 < R) (hA : HasUniformDerivBounds ⊤ A (box 6 R))
    (hsq : ∀ n, ∀ q ∈ box 6 R, ∀ w, A n q (A n q w) = -w)
    (hpos : ∀ n, ∀ q ∈ box 6 R, ∀ w, 0 ≤ area w (A n q w))
    (hA₀ : ∀ q ∈ box 6 R, Tendsto (fun n => A n q) atTop (𝓝 (A₀ q)))
    (hD : IsOpen D) (hD1 : D ⊆ Iio 1 ×ˢ Icc (-1) 1)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (D ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (heq : ∀ n, ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      fderiv ℝ (f n) z (1, 0) + A n (z, f n z) (fderiv ℝ (f n) z (0, 1)) = 0)
    (hedge : ∀ n, ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → (f n (0, t)).im = 0)
    (hval : ∀ n, ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ‖f n z‖ ≤ R / 2)
    (hconv : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    ContDiffOn ℝ ∞ g (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        fderiv ℝ g z (1, 0) + A₀ (z, g z) (fderiv ℝ g z (0, 1)) = 0) ∧
      (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → (g (0, t)).im = 0) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDerivWithin ℝ k (f n) (Icc (0 : ℝ) 1 ×ˢ univ))
        (iteratedFDerivWithin ℝ k g (Icc (0 : ℝ) 1 ×ˢ univ)) atTop
        (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hSc : Convex ℝ S := (convex_Icc _ _).prod convex_univ
  -- near one point every subsequence has a subsequence converging with all derivatives
  have hloc : ∀ z₀ ∈ D ∩ S, ∃ ρ > 0, ball z₀ ρ ⊆ D ∧ ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ContDiffOn ℝ ∞ g (ball z₀ ρ ∩ S) ∧
        ∀ k : ℕ, TendstoLocallyUniformlyOn
          (fun n => iteratedFDerivWithin ℝ k (f (ψ (φ n))) S)
          (iteratedFDerivWithin ℝ k g S) atTop (ball z₀ ρ ∩ S) := by
    intro z₀ hz₀
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD z₀ hz₀.1
    refine ⟨r / 3, by positivity, (ball_subset_ball (by linarith)).trans hrD, fun ψ hψ => ?_⟩
    set s := ball z₀ (r / 3) ∩ S with hs
    have hsu : UniqueDiffOn ℝ s := by
      rw [hs, inter_comm]
      exact hSu.inter isOpen_ball
    have hiter : ∀ (k : ℕ) (h : ℝ × ℝ → ℂ), EqOn (iteratedFDerivWithin ℝ k h s)
        (iteratedFDerivWithin ℝ k h S) s := fun k h p hp => by
      rw [hs, inter_comm, iteratedFDerivWithin_inter_open isOpen_ball hp.1]
    have hsub : s ⊆ D ∩ S := fun p hp => ⟨hrD (ball_subset_ball (by linarith) hp.1), hp.2⟩
    obtain ⟨φ, g', hφ, hg', hlim, hders⟩ := exists_subseq_contDiffOn_tendsto
      (f := fun n => f (ψ n)) ((convex_ball _ _).inter hSc) hsu fun x hx => by
        refine ⟨1, one_pos, Eventually.of_forall fun n => (hf (ψ n)).mono
          (inter_subset_left.trans hsub), fun k => ?_⟩
        obtain ⟨C, hC⟩ := exists_deriv_bound_planar hR (A := A) hA hsq hpos (D := fun _ => D)
          (fun _ => hD) (fun _ => hD1) hf heq hedge hval (r := r / 3) (by positivity) k
        refine ⟨C, Eventually.of_forall fun n p hp => ?_⟩
        rw [hiter k _ hp.1]
        refine hC (ψ n) p hp.1.2 fun q hq => hrD (mem_ball.2 ?_)
        have h1 := mem_closedBall.1 hq
        have h2 := mem_ball.1 hp.1.1
        linarith [dist_triangle q p z₀]
    have hgg : EqOn g g' s := fun p hp => tendsto_nhds_unique
      ((hconv p (hsub hp)).comp ((hψ.comp hφ).tendsto_atTop)) (hlim.tendsto_at hp)
    refine ⟨φ, hφ, hg'.congr hgg, fun k => ?_⟩
    refine ((hders k).congr_right fun p hp => ?_).congr fun n p hp => hiter k _ hp
    rw [← hiter k g hp]
    exact (iteratedFDerivWithin_congr hgg hp k).symm
  have hsmooth : ContDiffOn ℝ ∞ g (D ∩ S) := fun z hz => by
    obtain ⟨ρ, hρ, -, h⟩ := hloc z hz
    obtain ⟨-, -, hg, -⟩ := h id strictMono_id
    exact (hg z ⟨mem_ball_self hρ, hz.2⟩).mono_of_mem_nhdsWithin
      (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds z hρ))
        (mem_of_superset self_mem_nhdsWithin inter_subset_right))
  have hall : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (f n) S) (iteratedFDerivWithin ℝ k g S) atTop
      (D ∩ S) := by
    intro k
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨ρ, hρ, -, h⟩ := hloc z hz
    refine ⟨closedBall z (ρ / 2) ∩ S, inter_mem (nhdsWithin_le_nhds (closedBall_mem_nhds z
      (half_pos hρ))) (mem_of_superset self_mem_nhdsWithin inter_subset_right), ?_⟩
    by_contra hcon
    obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    obtain ⟨φ, hφ, -, hders⟩ := h ψ hψ
    have hsub : closedBall z (ρ / 2) ∩ S ⊆ ball z ρ ∩ S :=
      inter_subset_inter_left _ (closedBall_subset_ball (half_lt_self hρ))
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      ((isCompact_closedBall z (ρ / 2)).inter_right
        (isClosed_Icc.prod isClosed_univ))).1 ((hders k).mono hsub)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu ε hε)
    exact hbad (φ N) fun y hy => hN N le_rfl y hy
  refine ⟨hsmooth, fun z hz => ?_, fun t ht => ?_, hall⟩
  · have hzS : z ∈ D ∩ S := ⟨hz.1, Ioo_subset_Icc_self hz.2.1, trivial⟩
    have hn : S ∈ 𝓝 z := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz.2)
      (prod_mono Ioo_subset_Icc_self subset_rfl)
    have hd : ∀ v : ℝ × ℝ, Tendsto (fun n => fderiv ℝ (f n) z v) atTop
        (𝓝 (fderiv ℝ g z v)) := fun v => by
      have h1 := ((continuous_eval_const (F := ContinuousMultilinearMap ℝ
        (fun _ : Fin 1 => ℝ × ℝ) ℂ) (fun _ => v)).tendsto _).comp ((hall 1).tendsto_at hzS)
      simp only [Function.comp_def, iteratedFDerivWithin_one_apply (hSu z hzS.2),
        fderivWithin_of_mem_nhds hn] at h1
      exact h1
    have hT : z.2 ∈ Icc (-6 : ℝ) 6 := by
      have := (hD1 hz.1).2
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hgR : ‖g z‖ ≤ R / 2 := le_of_tendsto ((hconv z hzS).norm)
      (Eventually.of_forall fun n => hval n z hzS)
    have hmem : ∀ y : ℂ, ‖y‖ ≤ R / 2 → (z, y) ∈ box 6 R := fun y hy =>
      ⟨⟨hzS.2.1, hT⟩, mem_closedBall_zero_iff.2 (by linarith)⟩
    obtain ⟨C, hC0, hC⟩ := hA.exists_lipschitz (uniqueDiffOn_box (by norm_num) hR)
      (((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_closedBall _ _))
    have hco : Tendsto (fun n => A n (z, f n z)) atTop (𝓝 (A₀ (z, g z))) := by
      have h0 : Tendsto (fun n => A n (z, f n z) - A n (z, g z)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => hC n _ (hmem _ (hval n z hzS)) _ (hmem _ hgR)) ?_
        have h1 : Tendsto (fun n => ((z, f n z) : (ℝ × ℝ) × ℂ) - (z, g z)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := z)).prodMk_nhds (hconv z hzS) |>.sub_const (z, g z)
        simpa using h1.norm.const_mul C
      simpa using h0.add (hA₀ _ (hmem _ hgR))
    refine tendsto_nhds_unique ((hd (1, 0)).add
      ((isBoundedBilinearMap_apply.continuous.tendsto (A₀ (z, g z), fderiv ℝ g z (0, 1))).comp
        (hco.prodMk_nhds (hd (0, 1))))) (tendsto_const_nhds.congr fun n => ?_)
    exact (heq n z hz).symm
  · refine tendsto_nhds_unique
      ((Complex.continuous_im.tendsto _).comp (hconv (0, t) ⟨ht, by simp, trivial⟩))
      (tendsto_const_nhds.congr fun n => ?_)
    exact (hedge n t ht).symm

end BorderedFloer.CurveBootstrap
