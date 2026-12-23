/-
A ball that holds some components of a link and misses the others splits it.
-/
import Canon.Knot.SplitLink
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.StereographicEquivalence

/-!
# Links split by smooth balls

If some of the components of a link lie in an open smooth ball and the others miss it, those in
the ball shrink towards its centre without meeting the others, and are then inside a small round
ball that the others avoid: the link is split.

## Main results

* `Knot.Link.isSplitLink_of_smooth_ball`: in three-space;
* `Knot.Link.isSplitLink_of_sphere_ball`: in the 3-sphere, for a ball that misses the pole.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Knot.Link

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ}

/-- A link is split when an open smooth ball holds some of its components and misses all the
others, there being some of each kind. -/
theorem isSplitLink_of_smooth_ball (L : Link (𝓡 3) E3 n) (J : OpenPartialHomeomorph E3 E3)
    (hb : ball (0 : E3) 1 ⊆ J.source) (hJ : ContDiffOn ℝ ∞ J J.source)
    (hJ' : ContDiffOn ℝ ∞ J.symm J.target) {S : Set (Fin n)} (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) (hin : ∀ i ∈ S, ∀ t, L i t ∈ J '' ball 0 1)
    (hout : ∀ i ∉ S, ∀ t, L i t ∉ J '' ball 0 1) : L.IsSplitLink := by
  classical
  have hopen : IsOpen (J '' ball 0 1) := J.isOpen_image_of_subset_source isOpen_ball hb
  obtain ⟨r, hr, hrsub⟩ :=
    Metric.isOpen_iff.1 hopen (J 0) (mem_image_of_mem J (mem_ball_self one_pos))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1
    ((J.continuousAt (hb (mem_ball_self one_pos))).preimage_mem_nhds
      (ball_mem_nhds (J 0) (half_pos hr)))
  -- the shrinking factor
  obtain ⟨c, hc, hcδ⟩ : ∃ c : ℝ, 0 ≤ c ∧ Real.exp (-c) < δ := by
    refine ⟨max 0 (1 - Real.log δ), le_max_left _ _, ?_⟩
    rw [← Real.lt_log_iff_exp_lt hδ]
    linarith [le_max_right 0 (1 - Real.log δ)]
  let g : ℝ → ℝ := fun u => Real.exp (-(c * u ^ 2))
  have hg : ContDiff ℝ ∞ g := (contDiff_const.mul (contDiff_id.pow 2)).neg.exp
  have hg0 : ∀ u, 0 < g u := fun u => Real.exp_pos _
  have hg1 : ∀ u, g u ≤ 1 := fun u =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc (sq_nonneg u)))
  have hsymm : ∀ i ∈ S, ∀ t, J.symm (L i t) ∈ ball (0 : E3) 1 ∧ L i t ∈ J.target := fun i hi t => by
    obtain ⟨x, hx, hxe⟩ := hin i hi t
    rw [← hxe, J.left_inv (hb hx)]
    exact ⟨hx, J.map_source (hb hx)⟩
  have hball : ∀ i ∈ S, ∀ u t, g u • J.symm (L i t) ∈ ball (0 : E3) 1 := fun i hi u t => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hg0 u).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg1 u)).trans_lt
      (mem_ball_zero_iff.1 (hsymm i hi t).1)
  let Γ : ℝ → Fin n → ℝ → E3 := fun u i t =>
    if i ∈ S then J (g u • J.symm (L i t)) else L i t
  have hγ : ∀ i ∈ S, ContDiff ℝ ∞ fun t => J.symm (L i t) := fun i hi =>
    hJ'.comp_contDiff (L.contDiff i) fun t => (hsymm i hi t).2
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [Γ, if_pos hi]
      exact hJ.comp_contDiff ((hg.comp contDiff_fst).smul ((hγ i hi).comp contDiff_snd))
        fun q => hb (hball i hi _ _)
    · simp only [Γ, if_neg hi]
      exact (L.contDiff i).comp contDiff_snd
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := fun u i t => by
    simp only [Γ, L.periodic i t]
  have hderiv : ∀ u i t, deriv (Γ u i) t ≠ 0 := by
    intro u i t h0
    by_cases hi : i ∈ S
    · simp only [Γ, if_pos hi] at h0
      -- the shrunk curve in the chart has velocity zero
      have hx : g u • J.symm (L i t) ∈ J.source := hb (hball i hi u t)
      have hd : DifferentiableAt ℝ (fun s => J (g u • J.symm (L i s))) t :=
        ((hJ.comp_contDiff (f := fun s => g u • J.symm (L i s)) ((hγ i hi).const_smul (g u))
          fun s => hb (hball i hi u s)).differentiable (by simp)).differentiableAt
      have hJ's : DifferentiableAt ℝ J.symm (J (g u • J.symm (L i t))) :=
        (hJ'.contDiffAt (J.open_target.mem_nhds (J.map_source hx))).differentiableAt (by simp)
      have h1 : HasDerivAt (fun s => g u • J.symm (L i s)) 0 t := by
        have h := hJ's.hasFDerivAt.comp_hasDerivAt t (h0 ▸ hd.hasDerivAt)
        rw [map_zero] at h
        exact h.congr_of_eventuallyEq
          (.of_forall fun s => (J.left_inv (hb (hball i hi u s))).symm)
      have h2 : HasDerivAt (fun s => J.symm (L i s)) 0 t := by
        simpa [Pi.smul_def, smul_smul, inv_mul_cancel₀ (hg0 u).ne'] using h1.const_smul (g u)⁻¹
      have h3 : HasDerivAt (fun s => J (J.symm (L i s))) 0 t := by
        have h := ((hJ.contDiffAt (J.open_source.mem_nhds (hb (hsymm i hi t).1))).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt t h2
        rwa [map_zero] at h
      refine L.deriv_ne_zero i t ?_
      exact (h3.congr_of_eventuallyEq
        (.of_forall fun s => (J.right_inv (hsymm i hi s).2).symm)).deriv
    · simp only [Γ, if_neg hi] at h0
      exact L.deriv_ne_zero i t h0
  have hinj : ∀ u, ∀ i j s t, Γ u i s = Γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u i j s t h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [Γ, if_pos hi, if_pos hj] at h
      have h' := smul_right_injective E3 (hg0 u).ne'
        (J.injOn (hb (hball i hi u s)) (hb (hball j hj u t)) h)
      exact L.injective ((J.right_inv (hsymm i hi s).2).symm.trans
        ((congrArg J h').trans (J.right_inv (hsymm j hj t).2)))
    · simp only [Γ, if_pos hi, if_neg hj] at h
      exact absurd ⟨_, hball i hi u s, h⟩ (hout j hj t)
    · simp only [Γ, if_neg hi, if_pos hj] at h
      exact absurd ⟨_, hball j hj u t, h.symm⟩ (hout i hi s)
    · simp only [Γ, if_neg hi, if_neg hj] at h
      exact L.injective h
  let L' : Link (𝓡 3) E3 n :=
    ofContDiff (Γ 1) (fun i => (hsmooth i).comp (contDiff_const.prodMk contDiff_id)) (hper 1)
      (hderiv 1) (hinj 1)
  refine ⟨L', J 0, r / 2, S, isotopic_of_curveFamily L L' Γ hsmooth (fun u _ => hper u)
    (fun u _ => hderiv u) (fun u _ => hinj u) (fun i t => ?_) (fun i t => rfl), hS, hS',
    fun i hi t => ?_, fun i hi t => ?_⟩
  · by_cases hi : i ∈ S
    · simp [Γ, g, hi, J.right_inv (hsymm i hi t).2]
    · simp [Γ, hi]
  · show dist (Γ 1 i t) (J 0) < r / 2
    simp only [Γ, if_pos hi]
    refine mem_ball.1 (hδsub (mem_ball_zero_iff.2 ?_))
    rw [norm_smul, Real.norm_of_nonneg (hg0 1).le]
    calc g 1 * ‖J.symm (L i t)‖ ≤ g 1 * 1 :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 (hsymm i hi t).1).le (hg0 1).le
      _ < δ := by simpa [g] using hcδ
  · show r / 2 < dist (Γ 1 i t) (J 0)
    simp only [Γ, if_neg hi]
    refine (half_lt_self hr).trans_le (not_lt.1 fun hlt => hout i hi t (hrsub ?_))
    exact mem_ball.2 hlt

/-- A link of three-space is split when, seen in the 3-sphere, an open smooth ball that misses
the pole holds some of its components and misses all the others, there being some of each
kind. -/
theorem isSplitLink_of_sphere_ball (L : Link (𝓡 3) E3 n) (Φ : OpenPartialHomeomorph S3 E3)
    (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target) (ht : Φ.target = univ)
    (hp : spherePole ∉ Φ.symm '' ball 0 1) {S : Set (Fin n)} (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) (hin : ∀ i ∈ S, ∀ t, L.toSphere i t ∈ Φ.symm '' ball 0 1)
    (hout : ∀ i ∉ S, ∀ t, L.toSphere i t ∉ Φ.symm '' ball 0 1) : L.IsSplitLink := by
  let e := isOpenEmbedding_stereoInv.toOpenPartialHomeomorph stereoInv
  have het : e.target = {spherePole}ᶜ := by
    simp [e, range_stereoInv_eq_compl_pole]
  have hes : ∀ y ∈ e.target, e.symm y = stereoProj y := fun y hy => by
    refine stereoInv_injective ?_
    rw [stereoInv_stereoProj_of_ne_spherePole (het.subset hy)]
    exact e.right_inv hy
  let J : OpenPartialHomeomorph E3 E3 := Φ.symm.trans e.symm
  have hJb : ball (0 : E3) 1 ⊆ J.source := fun x hx => by
    refine ⟨by simp [ht], show Φ.symm x ∈ e.target from het ▸ fun h => hp ⟨x, hx, h⟩⟩
  have heq : ∀ x ∈ J.source, stereoInv (J x) = Φ.symm x := fun x hx => e.right_inv hx.2
  refine L.isSplitLink_of_smooth_ball J hJb ?_ ?_ hS hS' (fun i hi t => ?_) fun i hi t => ?_
  · refine contMDiffOn_iff_contDiffOn.1 ?_
    exact (contMDiffOn_stereoProj_coe.comp (hΦ'.mono fun x hx => hx.1)
      fun x hx => het.subset hx.2).congr fun x hx => hes _ hx.2
  · refine contMDiffOn_iff_contDiffOn.1 ?_
    exact hΦ.comp contMDiff_stereoInv.contMDiffOn fun y hy => hy.2
  · obtain ⟨x, hx, hxe⟩ := hin i hi t
    exact ⟨x, hx, stereoInv_injective ((heq x (hJb hx)).trans hxe)⟩
  · rintro ⟨x, hx, hxe⟩
    exact hout i hi t ⟨x, hx, (heq x (hJb hx)).symm.trans (congrArg stereoInv hxe)⟩

end Knot.Link

end
