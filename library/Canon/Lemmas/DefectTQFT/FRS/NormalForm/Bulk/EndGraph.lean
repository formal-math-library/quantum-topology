/-
Plane curves near an end where they climb.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Canon.Lemmas.Analysis.Seeley.Rectangle

/-!
# Ends of plane curves as graphs

Near an end where its height has a derivative of the right sign a smooth curve of the plane is the
part on one side of the graph of a smooth function of the height.

## Main results

* `DefectTQFT.FRS.exists_graph_of_last`, `DefectTQFT.FRS.exists_graph_of_first`: the graphs.
-/

open Set Metric
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- **The last end of a climbing curve** is the lower part of a graph over the height. -/
theorem exists_graph_of_last {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) (hv : 0 < (derivWithin γ (Icc a b) b).2) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ G (γ b).2 = (γ b).1 ∧ ∃ a' ∈ Ico a b,
      ∀ᶠ q in 𝓝 (γ b), q ∈ γ '' Icc a' b ↔ q.2 ≤ (γ b).2 ∧ q.1 = G q.2 := by
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := PUnit.{1}) (S := univ) convex_univ (by rw [interior_univ]; exact univ_nonempty)
    isClosed_univ hab (f := fun x => γ x.2)
    (hγ.comp contDiff_snd.contDiffOn fun x hx => hx.2)
  rw [univ_prod_univ, contDiffOn_univ] at hg
  set Γ : ℝ → ℝ × ℝ := fun t => g (PUnit.unit, t)
  have hΓ : ContDiff ℝ ∞ Γ := hg.comp (by fun_prop)
  have hΓγ : ∀ t ∈ Icc a b, Γ t = γ t := fun t ht => hgf PUnit.unit (mem_univ _) t ht
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  set Y : ℝ → ℝ := fun t => (Γ t).2
  have hY : ContDiff ℝ ∞ Y := contDiff_snd.comp hΓ
  have hd : ∀ t, HasDerivAt Y (deriv Y t) t := fun t => (hY.differentiable (by simp) t).hasDerivAt
  have hpos : 0 < deriv Y b := by
    have h := ((hΓ.differentiable (by simp) b).hasDerivAt.hasDerivWithinAt (s := Icc a b)).congr
      (fun t ht => (hΓγ t ht).symm) (hΓγ b hb).symm
    rw [h.derivWithin (uniqueDiffOn_Icc hab b hb)] at hv
    have h2 : HasDerivAt Y (deriv Γ b).2 b := (hΓ.differentiable (by simp) b).hasDerivAt.snd
    rwa [h2.deriv]
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hpos.ne')
  have hf' : HasFDerivAt Y (f' : ℝ →L[ℝ] ℝ) b := by
    refine (hd b).hasFDerivAt.congr_fderiv ?_
    ext
    simp [f']
  set e := (hY.contDiffAt (x := b)).toOpenPartialHomeomorph _ hf' (by simp)
  have hbsrc : b ∈ e.source :=
    (hY.contDiffAt (x := b)).mem_toOpenPartialHomeomorph_source hf' (by simp)
  have hee : ∀ t, e t = Y t := fun t => rfl
  have hpos' : IsOpen {t | 0 < deriv Y t} :=
    isOpen_lt continuous_const (hY.continuous_deriv (by simp))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (e.open_source.inter hpos') b ⟨hbsrc, hpos⟩
  set J : Set ℝ := ball b ε
  have hJm : StrictMonoOn Y J := strictMonoOn_of_deriv_pos (convex_ball b ε)
    hY.continuous.continuousOn
    fun t ht => (hball (interior_subset ht)).2
  have hJimg : Y '' J ∈ 𝓝 (Y b) := by
    rw [← hee b, show Y '' J = e '' J from rfl]
    exact (e.isOpen_image_of_subset_source isOpen_ball (subset_inter_iff.1 hball).1).mem_nhds
      (mem_image_of_mem _ (mem_ball_self hε))
  obtain ⟨r, hr, hrJ⟩ := Metric.mem_nhds_iff.1 hJimg
  let φ : ContDiffBump (Y b) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hsymm : ∀ y ∈ ball (Y b) r, e.symm y ∈ J ∧ Y (e.symm y) = y := fun y hy => by
    obtain ⟨t, ht, rfl⟩ := hrJ hy
    have : e.symm (Y t) = t := e.left_inv (hball ht).1
    exact ⟨by rwa [this], by rw [this]⟩
  have hsm : ∀ y ∈ ball (Y b) r, ContDiffAt ℝ ∞ (fun y => (Γ (e.symm y)).1) y := fun y hy => by
    obtain ⟨hJ', hYy⟩ := hsymm y hy
    have htgt : y ∈ e.target := by
      rw [← hYy, ← hee]
      exact e.map_source (hball hJ').1
    exact (contDiff_fst.comp hΓ).contDiffAt.comp y (e.contDiffAt_symm_deriv
      (hball hJ').2.ne' htgt (hd _) hY.contDiffAt)
  set G : ℝ → ℝ := fun y => φ y * (Γ (e.symm y)).1
  have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ ball (Y b) r
    · exact φ.contDiff.contDiffAt.mul (hsm y hy)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hy' : y ∈ (closedBall (Y b) (r / 2))ᶜ := fun h =>
        hy (mem_ball.2 ((mem_closedBall.1 h).trans_lt (half_lt_self hr)))
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy'] with z hz
      rw [mem_compl_iff, mem_closedBall, not_le] at hz
      simp [G, φ.zero_of_le_dist (x := z) hz.le]
  set a' := max a (b - ε / 2)
  have ha' : a' ∈ Ico a b := ⟨le_max_left _ _, max_lt hab (by linarith)⟩
  have hIJ : Icc a' b ⊆ J := fun t ht => by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, le_max_right a (b - ε / 2)]
  have hGY : ∀ t ∈ J, |Y t - Y b| ≤ r / 4 → G (Y t) = (Γ t).1 := fun t ht hr' => by
    have h1 : φ (Y t) = 1 := φ.one_of_mem_closedBall (mem_closedBall.2 (by rwa [Real.dist_eq]))
    have h2 : e.symm (Y t) = t := e.left_inv (hball ht).1
    simp [G, h1, h2]
  have hγb : γ b = Γ b := (hΓγ b hb).symm
  refine ⟨G, hG, ?_, a', ha', ?_⟩
  · rw [hγb]
    exact hGY b (mem_ball_self hε) (by rw [sub_self, abs_zero]; linarith)
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (γ b), q.2 ∈ ball (Y b) (r / 4) ∧
      q.2 ∈ Y '' Ioo (b - ε / 2) (b + ε / 2) ∧
      Y a' < q.2 := by
    have h1 : Y '' Ioo (b - ε / 2) (b + ε / 2) ∈ 𝓝 (Y b) :=
      (e.isOpen_image_of_subset_source isOpen_Ioo fun t ht => (hball (show t ∈ J by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])).1).mem_nhds
          ⟨b, ⟨by linarith, by linarith⟩, rfl⟩
    have h2 : Y a' < Y b := hJm (hIJ ⟨le_rfl, ha'.2.le⟩) (mem_ball_self hε) ha'.2
    rw [hγb]
    have h3 : ∀ᶠ y in 𝓝 (Y b), y ∈ ball (Y b) (r / 4) ∧
        y ∈ Y '' Ioo (b - ε / 2) (b + ε / 2) ∧ Y a' < y := by
      filter_upwards [ball_mem_nhds (Y b) (show 0 < r / 4 by linarith), h1, lt_mem_nhds h2]
        with y h4 h5 h6 using ⟨h4, h5, h6⟩
    exact (continuous_snd.tendsto (Γ b)).eventually h3
  filter_upwards [hnear] with q ⟨hq1, ⟨t, ht, htq⟩, hq3⟩
  have htJ : t ∈ J := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hr' : |Y t - Y b| ≤ r / 4 := by
    rw [htq, ← Real.dist_eq]
    exact (mem_ball.1 hq1).le
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' : γ s = Γ s := (hΓγ s ⟨ha'.1.trans hs.1, hs.2⟩).symm
    rw [hs'] at htq ⊢
    have hts : t = s := hJm.injOn htJ (hIJ hs) htq
    subst hts
    exact ⟨by rw [hγb]; exact hJm.monotoneOn htJ (mem_ball_self hε) hs.2, (hGY t htJ hr').symm⟩
  · rintro ⟨hle, hx⟩
    rw [hγb, ← htq] at hle
    have htb : t ≤ b := (hJm.le_iff_le htJ (mem_ball_self hε)).1 hle
    have hta : a' ≤ t := by
      by_contra h
      have := hJm htJ (hIJ ⟨le_rfl, ha'.2.le⟩) (not_le.1 h)
      linarith
    refine ⟨t, ⟨hta, htb⟩, ?_⟩
    rw [← hΓγ t ⟨ha'.1.trans hta, htb⟩]
    exact Prod.ext (by rw [hx, ← htq, hGY t htJ hr']) htq

/-- **The first end of a climbing curve** is the upper part of a graph over the height. -/
theorem exists_graph_of_first {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) (hv : 0 < (derivWithin γ (Icc a b) a).2) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ G (γ a).2 = (γ a).1 ∧ ∃ b' ∈ Ioc a b,
      ∀ᶠ q in 𝓝 (γ a), q ∈ γ '' Icc a b' ↔ (γ a).2 ≤ q.2 ∧ q.1 = G q.2 := by
  set γ' : ℝ → ℝ × ℝ := fun t => ((γ (-t)).1, -(γ (-t)).2)
  have hneg : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hγ' : ContDiffOn ℝ ∞ γ' (Icc (-b) (-a)) := by
    have h := hγ.comp contDiff_neg.contDiffOn hneg
    exact h.fst.prodMk h.snd.neg
  have hv' : 0 < (derivWithin γ' (Icc (-b) (-a)) (-a)).2 := by
    have hmem : (-a) ∈ Icc (-b) (-a) := right_mem_Icc.2 (by linarith)
    have h0 := ((hγ.differentiableOn (by simp)) a (left_mem_Icc.2 hab.le)).hasDerivWithinAt
    have h1 : HasDerivWithinAt (fun t => γ (-t)) (-(derivWithin γ (Icc a b) a))
        (Icc (-b) (-a)) (-a) := by
      have h := h0.scomp_of_eq (-a) ((hasDerivAt_neg (-a)).hasDerivWithinAt) hneg (neg_neg a).symm
      rw [neg_one_smul] at h
      exact h
    have h2 : HasDerivWithinAt γ' (-(derivWithin γ (Icc a b) a).1,
        -(-(derivWithin γ (Icc a b) a).2)) (Icc (-b) (-a)) (-a) :=
    by simpa [γ'] using (h1.hasFDerivWithinAt.fst.prodMk
      h1.hasFDerivWithinAt.snd.neg).hasDerivWithinAt
    rw [h2.derivWithin (uniqueDiffOn_Icc (by linarith) _ hmem)]
    simpa using hv
  obtain ⟨G, hG, hG0, a', ha', hev⟩ := exists_graph_of_last (neg_lt_neg hab) hγ' hv'
  refine ⟨fun y => G (-y), hG.comp contDiff_neg, by simpa [γ'] using hG0, -a',
    ⟨by linarith [ha'.2], by linarith [ha'.1]⟩, ?_⟩
  have hγa : γ' (-a) = ((γ a).1, -(γ a).2) := by simp [γ']
  rw [hγa] at hev
  have hc : Continuous fun q : ℝ × ℝ => ((q.1, -q.2) : ℝ × ℝ) := by fun_prop
  filter_upwards [(hc.tendsto (γ a)).eventually hev] with q hq
  have hiff : q ∈ γ '' Icc a (-a') ↔ ((q.1, -q.2) : ℝ × ℝ) ∈ γ' '' Icc a' (-a) := by
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp [γ']⟩
    · rintro ⟨s, hs, e⟩
      refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      simp only [γ', Prod.mk.injEq, neg_inj] at e
      exact Prod.ext e.1 e.2
  rw [hiff, hq, neg_le_neg_iff]

end DefectTQFT.FRS

end
