/-
Coordinates round a square with given normals near points of it.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.LegGraph

/-!
# Coordinates round a square with given normals

## Main results

* `DefectTQFT.exists_plaqueTube_of_normals`: an immersed square of space has coordinates in which it
  is the standard square, and whose first direction is a given vector field near given points.
-/

open RibbonGraphB Set Filter Function
open scoped ContDiff Topology Manifold

noncomputable section

namespace DefectTQFT

/-- A smooth vector field across an immersed square, with given values near given points. -/
theorem exists_normalField {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ)
    (himm : ∀ q ∈ unitSquare, Injective (fderiv ℝ κ q)) {ι : Type*} [Finite ι] {b : ι → ℝ × ℝ}
    (hb : Injective b) {ν : ι → ℝ × ℝ → ℝ × ℝ × ℝ} (hν : ∀ i, ContDiff ℝ ∞ (ν i))
    (hpos : ∀ i, 0 < det3 (fderiv ℝ κ (b i) (1, 0)) (fderiv ℝ κ (b i) (0, 1)) (ν i (b i))) :
    ∃ N : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ N ∧
      (∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1)) (N q)) ∧
      ∀ i, N =ᶠ[𝓝 (b i)] ν i := by
  have hd : ∀ w, ContDiff ℝ ∞ fun q => fderiv ℝ κ q w := fun w =>
    (hκ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdet : ∀ i, Continuous fun q => det3 (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1)) (ν i q) :=
    fun i => by
      have := (hd (1, 0)).continuous
      have := (hd (0, 1)).continuous
      have := (hν i).continuous
      simp only [det3]
      fun_prop
  -- disjoint neighbourhoods of the points
  obtain ⟨δ, hδ, hδd, hδp⟩ : ∃ δ > 0, (∀ i j, i ≠ j → 3 * δ < dist (b i) (b j)) ∧
      ∀ i, ∀ q ∈ Metric.ball (b i) (2 * δ),
        0 < det3 (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1)) (ν i q) := by
    have h1 : ∀ i j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), i ≠ j → 3 * δ < dist (b i) (b j) := fun i j => by
      by_cases h : i = j
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact ((((continuous_const_mul (3 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left
          nhdsWithin_le_nhds).eventually_lt_const (dist_pos.2 (hb.ne h))).mono fun _ h _ => h
    have h2 : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Metric.ball (b i) (2 * δ),
        0 < det3 (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1)) (ν i q) := fun i => by
      obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1
        ((hdet i).continuousAt.eventually_const_lt (hpos i))
      filter_upwards [(((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds).eventually_lt_const hε] with δ hδ q hq
      exact h q (Metric.ball_subset_ball hδ.le hq)
    obtain ⟨δ, h, hδ⟩ := ((eventually_all.2 fun i => eventually_all.2 (h1 i)).and
      (eventually_all.2 h2) |>.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, h⟩
  let t (q : ℝ × ℝ) : Set (ℝ × ℝ × ℝ) := {w |
    (q ∈ unitSquare → 0 < det3 (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1)) w) ∧
      ∀ i, q ∈ Metric.closedBall (b i) δ → w = ν i q}
  have ht : ∃ N : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ × ℝ), ℝ × ℝ × ℝ⟯, ∀ q, N q ∈ t q := by
    refine exists_contMDiffMap_forall_mem_convex_of_local _ (fun q => ?_) fun q => ?_
    · rintro w ⟨h1, h2⟩ w' ⟨h1', h2'⟩ s s' hs hs' hss
      refine ⟨fun hq => ?_, fun i hi => ?_⟩
      · have e : det3 (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1)) (s • w + s' • w') =
            s * det3 (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1)) w +
              s' * det3 (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1)) w' := by
          simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [e]
        rcases hs.eq_or_lt with rfl | hs
        · rw [zero_mul, zero_add, (zero_add s').symm.trans hss, one_mul]
          exact h1' hq
        · exact add_pos_of_pos_of_nonneg (mul_pos hs (h1 hq)) (mul_nonneg hs' (h1' hq).le)
      · rw [h2 i hi, h2' i hi, ← add_smul, hss, one_smul]
    · by_cases h : ∃ i, q ∈ Metric.closedBall (b i) δ
      · obtain ⟨i, hi⟩ := h
        refine ⟨Metric.ball (b i) (2 * δ), Metric.isOpen_ball.mem_nhds
          (Metric.closedBall_subset_ball (by linarith) hi), ν i, (hν i).contMDiff.contMDiffOn,
          fun p hp => ⟨fun _ => hδp i p hp, fun j hj => ?_⟩⟩
        obtain rfl : j = i := by
          by_contra hne
          have := hδd j i hne
          have := dist_triangle_left (b j) (b i) p
          rw [Metric.mem_ball] at hp
          rw [Metric.mem_closedBall] at hj
          linarith
        rfl
      · refine ⟨(⋃ i, Metric.closedBall (b i) δ)ᶜ, (isClosed_iUnion_of_finite fun i =>
          Metric.isClosed_closedBall).isOpen_compl.mem_nhds fun h' => h (mem_iUnion.1 h'),
          chartNormal κ, ContDiff.contMDiff ?_ |>.contMDiffOn, fun p hp => ⟨fun hp' =>
            det3_cross3_pos (linearIndependent_partials (himm p hp')), fun i hi =>
            absurd (mem_iUnion.2 ⟨i, hi⟩) hp⟩⟩
        have a := hd (1, 0)
        have b := hd (0, 1)
        exact ((a.snd.fst.mul b.snd.snd).sub (a.snd.snd.mul b.snd.fst)).prodMk
          (((a.snd.snd.mul b.fst).sub (a.fst.mul b.snd.snd)).prodMk
            ((a.fst.mul b.snd.fst).sub (a.snd.fst.mul b.fst)))
  obtain ⟨N, hN⟩ := ht
  exact ⟨N, N.contMDiff.contDiff, fun q hq => (hN q).1 hq, fun i =>
    eventually_of_mem (Metric.closedBall_mem_nhds _ hδ) fun q hq => (hN q).2 i hq⟩

/-- **Coordinates round an immersed square** in which it is the standard square and whose first
direction is given near some of its points. -/
theorem exists_plaqueTube_of_normals {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ)
    (himm : ∀ q ∈ unitSquare, Injective (fderiv ℝ κ q)) {ι : Type*} [Finite ι] {b : ι → ℝ × ℝ}
    (hb : Injective b) {ν : ι → ℝ × ℝ → ℝ × ℝ × ℝ} (hν : ∀ i, ContDiff ℝ ∞ (ν i))
    (hpos : ∀ i, 0 < det3 (fderiv ℝ κ (b i) (1, 0)) (fderiv ℝ κ (b i) (0, 1)) (ν i (b i))) :
    ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Φ ∧ (∀ q, Φ (RibbonDiagramB.square q) = κ q) ∧
      (∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ Φ (RibbonDiagramB.square q) (1, 0, 0))
        (fderiv ℝ Φ (RibbonDiagramB.square q) (0, 1, 0))
        (fderiv ℝ Φ (RibbonDiagramB.square q) (0, 0, 1))) ∧
      ∀ i, ∀ᶠ q in 𝓝 (b i), fderiv ℝ Φ (RibbonDiagramB.square q) (1, 0, 0) = ν i q := by
  obtain ⟨N, hN, hNpos, hNν⟩ := exists_normalField hκ himm hb hν hpos
  set π : ℝ × ℝ × ℝ → ℝ × ℝ := fun v => (2 * (v.2.1 - 1 / 4), 3 * (v.2.2 - 1 / 3)) with hπ
  have hπc : ContDiff ℝ ∞ π := by rw [hπ]; fun_prop
  have hplane : ∀ q, π (RibbonDiagramB.square q) = q := fun q => by
    refine Prod.ext ?_ ?_ <;> simp only [hπ, RibbonDiagramB.square] <;> ring
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v => κ (π v) + (v.1 - 1 / 2) • N (π v)
  have hd : ∀ q v, fderiv ℝ Φ (RibbonDiagramB.square q) v =
      fderiv ℝ κ q (2 * v.2.1, 3 * v.2.2) + v.1 • N q := fun q v => by
    have hπd : HasFDerivAt π
        ((2 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (3 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (RibbonDiagramB.square q) :=
      (((hasFDerivAt_fst.comp _ hasFDerivAt_snd).sub_const (1 / 4 : ℝ)).const_mul 2).prodMk
        (((hasFDerivAt_snd.comp _ hasFDerivAt_snd).sub_const (1 / 3 : ℝ)).const_mul 3)
          |>.congr_fderiv (by ext <;> simp)
    have h := (((hκ.differentiable (by simp)) _).hasFDerivAt.comp _ hπd).add
      ((hasFDerivAt_fst.sub_const (1 / 2 : ℝ)).smul
        (((hN.differentiable (by simp)) _).hasFDerivAt.comp _ hπd))
    rw [show fderiv ℝ Φ (RibbonDiagramB.square q) = _ from h.fderiv, hplane,
      show (RibbonDiagramB.square q).1 - 1 / 2 = 0 from sub_self _]
    simp [hplane]
  refine ⟨Φ, (hκ.comp hπc).add ((contDiff_fst.sub contDiff_const).smul (hN.comp hπc)), fun q => ?_,
    fun q hq => ?_, fun i => (hNν i).mono fun q hq => ?_⟩
  · show κ (π _) + ((RibbonDiagramB.square q).1 - 1 / 2) • _ = _
    rw [hplane, show (RibbonDiagramB.square q).1 - 1 / 2 = 0 from sub_self _, zero_smul, add_zero]
  · have h := hNpos q hq
    have e2 : ((2 : ℝ), (0 : ℝ)) = (2 : ℝ) • ((1 : ℝ), (0 : ℝ)) := by simp
    have e3 : ((0 : ℝ), (3 : ℝ)) = (3 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by simp
    simp only [hd, mul_zero, mul_one, zero_smul, add_zero, one_smul, e2, e3, map_smul]
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, zero_add]
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
    linarith
  · rw [hd, hq]
    simp only [mul_zero, one_smul]
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, zero_add]

end DefectTQFT

end
