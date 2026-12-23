/-
Isotopies of the plane with given germs along small rectangles.
-/
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Scalings and linearisations in the plane

A scaling of a compact set and, near the origin, a smooth map whose differential there is
triangular with positive diagonal are ends of isotopies with small support.  All their stages fix
the origin and keep the direction of the second axis there.

## Main results

* `DefectTQFT.FRS.exists_scaleIsotopy`, `DefectTQFT.FRS.exists_triangularIsotopy`.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The map fixes the origin and keeps the direction of the second axis there. -/
def KeepsAxis (f : ℝ × ℝ → ℝ × ℝ) : Prop :=
  f (0, 0) = (0, 0) ∧ ∃ c > (0 : ℝ), fderiv ℝ f (0, 0) (0, 1) = c • (0, 1)

/-- A germ of a family of maps along a compact set is that of an isotopy supported nearby. -/
theorem exists_isotopy_extending {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K W O : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {f : ℝ → E → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W)) (h0 : ∀ y ∈ W, f 0 y = y)
    (hO : IsOpen O) (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) K)
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Bijective (fderiv ℝ (f s) y))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, f s y ∈ O) :
    ∃ (ψ : Clasper.SupportedIsotopy 𝓘(ℝ, E) E) (τ : ℝ → ℝ), ψ.support ⊆ O ∧ τ 1 = 1 ∧
      (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧ ∀ᶠ y in 𝓝ˢ K, ∀ t, ψ.toFun t y = f (τ t) y := by
  obtain ⟨Θ, τ, ⟨hs, hΘ0, ⟨Θ', hs', hinv⟩, C, hC, hCO, hout⟩, -, -, -, hτ1, hτ, he⟩ :=
    Manifold.exists_supportedFamily_extending hK hW hKW hf h0 hO isOpen_empty
      (fun _ _ h => h.1.elim) hinj hder fun s hs y hy => Or.inl (hmaps s hs y hy)
  have hsm : ∀ {g : ℝ → E → E}, ContDiff ℝ ∞ (uncurry g) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × E => g p.1 p.2 := fun h => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact h.contMDiff
  exact ⟨⟨Θ, Θ', C, fun t x => (hinv t x).1, fun t x => (hinv t x).2, hsm hs, hsm hs', hΘ0, hC,
    fun x _ => BoundarylessManifold.isInteriorPoint, hout⟩, τ, hCO, hτ1, hτ, he⟩

/-- **A scaling of a compact set**, inside an open set which holds the intermediate scalings. -/
theorem exists_scaleIsotopy {K O : Set (ℝ × ℝ)} (hK : IsCompact K) (h0K : (0, 0) ∈ K)
    (hO : IsOpen O) {k : ℝ} (hk : 0 < k)
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, (1 + r * (k - 1)) • y ∈ O) :
    ∃ ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), ψ.support ⊆ O ∧
      (∀ᶠ y in 𝓝ˢ K, ψ.toFun 1 y = k • y) ∧ ∀ t, KeepsAxis (ψ.toFun t) := by
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < 1 + r * (k - 1) := fun r hr => by
    nlinarith [mul_nonneg hr.1 hk.le, hr.2]
  obtain ⟨ψ, τ, hψ, hτ1, hτ, he⟩ := exists_isotopy_extending (W := univ) hK isOpen_univ
    (subset_univ _) (f := fun r y => (1 + r * (k - 1)) • y)
    (((contDiff_const.add (contDiff_fst.mul contDiff_const)).smul contDiff_snd).contDiffOn)
    (fun y _ => by simp) hO (fun r hr _ _ _ _ h => smul_right_injective _ (hpos r hr).ne' h)
    (fun r hr y _ => by
      have hd : HasFDerivAt (fun y : ℝ × ℝ => (1 + r * (k - 1)) • y)
          ((1 + r * (k - 1)) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) y :=
        ((1 + r * (k - 1)) • ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt
      rw [hd.fderiv]
      exact MulAction.bijective₀ (hpos r hr).ne')
    hmaps
  refine ⟨ψ, hψ, he.mono fun y hy => by rw [hy 1, hτ1]; ring_nf, fun t => ?_⟩
  have e : ψ.toFun t =ᶠ[𝓝 (0, 0)] fun y => (1 + τ t * (k - 1)) • y :=
    (he.filter_mono (nhds_le_nhdsSet h0K)).mono fun y hy => hy t
  refine ⟨by rw [e.self_of_nhds]; simp, _, hpos _ (hτ t), ?_⟩
  have hd : HasFDerivAt (fun y : ℝ × ℝ => (1 + τ t * (k - 1)) • y)
      ((1 + τ t * (k - 1)) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, 0) :=
    ((1 + τ t * (k - 1)) • ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt
  rw [e.fderiv_eq, hd.fderiv]
  simp

/-- A bound from below for the triangular maps between the identity and one with positive
diagonal. -/
theorem exists_triangularBound {p q e : ℝ} (hp : 0 < p) (he : 0 < e) :
    ∃ B > (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ,
      ‖v‖ ≤ B * ‖((1 - r) * v.1 + r * (p * v.1), (1 - r) * v.2 + r * (q * v.1 + e * v.2))‖ := by
  obtain ⟨c, hc, hcr⟩ : ∃ c > (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1,
      c ≤ 1 - r + r * p ∧ c ≤ 1 - r + r * e := by
    refine ⟨min 1 (min p e), lt_min one_pos (lt_min hp he), fun r hr => ?_⟩
    have h1 := min_le_left (1 : ℝ) (min p e)
    have h2 := min_le_right (1 : ℝ) (min p e)
    have h3 := min_le_left p e
    have h4 := min_le_right p e
    constructor <;> nlinarith [hr.1, hr.2]
  refine ⟨1 / c + (1 + |q| / c) / c, by positivity, fun r hr v => ?_⟩
  obtain ⟨hc1, hc2⟩ := hcr r hr
  set w1 := (1 - r) * v.1 + r * (p * v.1) with hw1
  set w2 := (1 - r) * v.2 + r * (q * v.1 + e * v.2) with hw2
  set n := ‖(w1, w2)‖
  have hn1 : |w1| ≤ n := norm_fst_le (w1, w2)
  have hn2 : |w2| ≤ n := norm_snd_le (w1, w2)
  have hn : 0 ≤ n := norm_nonneg _
  have a1 : |v.1| ≤ n / c := by
    rw [le_div_iff₀ hc]
    calc |v.1| * c ≤ |v.1| * (1 - r + r * p) := by gcongr
      _ = |w1| := by
        rw [hw1, ← abs_of_pos (show 0 < 1 - r + r * p by linarith), ← abs_mul]
        ring_nf
      _ ≤ n := hn1
  have a2 : |v.2| ≤ (1 + |q| / c) / c * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    calc |v.2| * c ≤ |v.2| * (1 - r + r * e) := by gcongr
      _ = |w2 - r * q * v.1| := by
        rw [hw2, ← abs_of_pos (show 0 < 1 - r + r * e by linarith), ← abs_mul]
        ring_nf
      _ ≤ |w2| + |r * q * v.1| := abs_sub _ _
      _ ≤ n + 1 * |q| * (n / c) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr.1]
        gcongr
        exact hr.2
      _ = (1 + |q| / c) * n := by ring
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, one_div_mul_eq_div]
  have : 0 ≤ (1 + |q| / c) / c * n := by positivity
  exact max_le (by linarith) (by linarith [div_nonneg hn hc.le])

/-- The triangular linear map of the plane. -/
def triangularMap (p q e : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (q • ContinuousLinearMap.fst ℝ ℝ ℝ + e • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- **A map with triangular differential at the origin is the end of a small isotopy** along small
sets. -/
theorem exists_triangularIsotopy {O W : Set (ℝ × ℝ)} (hO : IsOpen O) (h0O : (0, 0) ∈ O)
    (hW : IsOpen W) (h0W : (0, 0) ∈ W) {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiffOn ℝ ∞ g W)
    (hg0 : g (0, 0) = (0, 0)) {p q e : ℝ} (hp : 0 < p) (he : 0 < e)
    (hd : HasFDerivAt g (triangularMap p q e) (0, 0)) :
    ∃ R > (0 : ℝ), ∀ K : Set (ℝ × ℝ), IsCompact K → (0, 0) ∈ K → K ⊆ Metric.ball (0, 0) R →
      ∃ ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), ψ.support ⊆ O ∧
        (∀ᶠ y in 𝓝ˢ K, ψ.toFun 1 y = g y) ∧ ∀ t, KeepsAxis (ψ.toFun t) := by
  obtain ⟨B, hB, hbound⟩ := exists_triangularBound (q := q) hp he
  set L := triangularMap p q e
  -- the maps between the identity and the linear one
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun r y => (1 - r) • y + r • g y
  let Lr : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun r =>
    (1 - r) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + r • L
  have hLr : ∀ r ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ B * ‖Lr r v‖ := fun r hr v => by
    convert hbound r hr v using 3
    simp [Lr, L, triangularMap, Prod.ext_iff]
  -- a ball on which the differential is near the linear one
  set η := 1 / (2 * B)
  have hη : 0 < η := by positivity
  obtain ⟨R₀, hR₀, hball⟩ : ∃ R₀ > 0, ∀ y ∈ Metric.ball ((0, 0) : ℝ × ℝ) R₀,
      y ∈ W ∧ ‖fderiv ℝ g y - L‖ ≤ η := by
    have hc := (hg.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds h0W)
    obtain ⟨R₀, hR₀, hR⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hW.mem_nhds h0W)
      (hc.preimage_mem_nhds (Metric.closedBall_mem_nhds (fderiv ℝ g (0, 0)) hη)))
    refine ⟨R₀, hR₀, fun y hy => ⟨(hR hy).1, ?_⟩⟩
    have := (hR hy).2
    rw [mem_preimage, Metric.mem_closedBall, hd.fderiv, dist_eq_norm] at this
    exact this
  have hgd : ∀ y ∈ Metric.ball ((0, 0) : ℝ × ℝ) R₀, HasFDerivAt g (fderiv ℝ g y) y := fun y hy =>
    ((hg.contDiffAt (hW.mem_nhds (hball y hy).1)).differentiableAt (by simp)).hasFDerivAt
  have hfd : ∀ r, ∀ y ∈ Metric.ball ((0, 0) : ℝ × ℝ) R₀, HasFDerivAt (f r)
      (Lr r + r • (fderiv ℝ g y - L)) y := fun r y hy => by
    refine (((hasFDerivAt_id y).const_smul (1 - r)).add ((hgd y hy).const_smul r)).congr_fderiv ?_
    simp only [Lr]
    module
  have hlip : ∀ y ∈ Metric.ball ((0, 0) : ℝ × ℝ) R₀, ∀ z ∈ Metric.ball ((0, 0) : ℝ × ℝ) R₀,
      ‖(g y - L y) - (g z - L z)‖ ≤ η * ‖y - z‖ := fun y hy z hz =>
    (convex_ball _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y => g y - L y)
      (fun x hx => ((hgd x hx).sub L.hasFDerivAt).hasFDerivWithinAt) (fun x hx => (hball x hx).2)
      hz hy
  -- the bound on the images
  set Q := 1 + ‖L‖ + η
  have hQ : 0 < Q := by positivity
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds h0O)
  refine ⟨min R₀ (ε / Q), lt_min hR₀ (div_pos hε hQ), fun K hK h0K hKR => ?_⟩
  have hKR₀ : K ⊆ Metric.ball (0, 0) R₀ :=
    hKR.trans (Metric.ball_subset_ball (min_le_left _ _))
  have hsep : ∀ r ∈ Icc (0 : ℝ) 1, ∀ v w : ℝ × ℝ, ‖w‖ ≤ η * ‖v‖ → Lr r v + r • w = 0 → v = 0 :=
    fun r hr v w hw hvw => by
      have h1 : ‖Lr r v‖ ≤ η * ‖v‖ := by
        rw [eq_neg_of_add_eq_zero_left hvw, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (norm_nonneg w) hr.2).trans hw
      have h2 : ‖v‖ ≤ B * (η * ‖v‖) := (hLr r hr v).trans (mul_le_mul_of_nonneg_left h1 hB.le)
      rw [← mul_assoc, show B * η = 1 / 2 from by simp [η]; field_simp] at h2
      exact norm_le_zero_iff.1 (by linarith)
  obtain ⟨ψ, τ, hψ, hτ1, hτ, hev⟩ := exists_isotopy_extending (W := Metric.ball (0, 0) R₀) hK
    Metric.isOpen_ball hKR₀ (f := f)
    (((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
      (contDiff_fst.contDiffOn.smul ((hg.mono fun y hy => (hball y hy).1).comp
        contDiff_snd.contDiffOn fun x hx => hx.2)))
    (fun y _ => by simp [f]) hO
    (fun r hr y hy z hz hyz => sub_eq_zero.1 (hsep r hr (y - z) _
      (hlip y (hKR₀ hy) z (hKR₀ hz)) (by
        simp only [f] at hyz
        calc Lr r (y - z) + r • ((g y - L y) - (g z - L z))
            = ((1 - r) • y + r • g y) - ((1 - r) • z + r • g z) := by
              simp [Lr]; module
          _ = 0 := by rw [hyz, sub_self])))
    (fun r hr y hy => by
      rw [(hfd r y (hKR₀ hy)).fderiv]
      have hi : Injective ⇑(Lr r + r • (fderiv ℝ g y - L)) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => hsep r hr v _ ?_ hv
        exact ((fderiv ℝ g y - L).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hball y (hKR₀ hy)).2 (norm_nonneg v))
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)
    (fun r hr y hy => by
      refine hεO (mem_ball_iff_norm.2 ?_)
      have h1 : ‖g y‖ ≤ (‖L‖ + η) * ‖y‖ := by
        have := hlip y (hKR₀ hy) (0, 0) (Metric.mem_ball_self hR₀)
        rw [hg0, show L ((0, 0) : ℝ × ℝ) = 0 from map_zero L, sub_zero,
          show (((0, 0) : ℝ × ℝ)) = 0 from rfl, sub_zero, sub_zero] at this
        linarith [norm_le_insert' (g y) (L y), L.le_opNorm y, add_mul ‖L‖ η ‖y‖]
      rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, sub_zero]
      calc ‖f r y‖ ≤ ‖(1 - r) • y‖ + ‖r • g y‖ := norm_add_le _ _
        _ ≤ 1 * ‖y‖ + 1 * ((‖L‖ + η) * ‖y‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.2 hr.2)]
          gcongr
          · linarith [hr.1]
          · exact hr.2
        _ = Q * ‖y‖ := by simp only [Q]; ring
        _ < ε := by
          have := (mem_ball_iff_norm.1 (hKR hy)).trans_le (min_le_right _ _)
          rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, sub_zero, lt_div_iff₀ hQ] at this
          linarith)
  refine ⟨ψ, hψ, hev.mono fun y hy => by rw [hy 1, hτ1]; simp [f], fun t => ?_⟩
  have e' : ψ.toFun t =ᶠ[𝓝 (0, 0)] f (τ t) :=
    (hev.filter_mono (nhds_le_nhdsSet h0K)).mono fun y hy => hy t
  refine ⟨by rw [e'.self_of_nhds]; simp [f, hg0], 1 - τ t + τ t * e, ?_, ?_⟩
  · nlinarith [mul_nonneg (hτ t).1 he.le, (hτ t).2, (hτ t).1]
  · rw [e'.fderiv_eq, (hfd _ _ (Metric.mem_ball_self hR₀)).fderiv, hd.fderiv]
    ext <;> simp [Lr, L, triangularMap]

end DefectTQFT.FRS

end
