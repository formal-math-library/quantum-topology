/-
The intersections of a disc across the cylinder over a closed orbit with an end at this orbit.
-/
import Canon.Lemmas.EmbeddedContact.Index.Additive
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Index.DiscLog
import Canon.Lemmas.EmbeddedContact.Index.EndTurns
import Canon.Lemmas.EmbeddedContact.Index.GenericSection
import Canon.Lemmas.EmbeddedContact.Index.ModelCount
import Canon.Lemmas.EmbeddedContact.Index.TubeChart
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Discs across the cylinder over a closed orbit

An end of a surface at a cover of a closed orbit is homotopic to a cover of the cylinder over the
orbit. So a small disc across this cylinder, far up, meets the end as often as the end runs round
the orbit.

## Main results

* `EmbeddedContact.exists_isOrbitTube_of_isReebOrbit`: coordinates near a closed orbit.
* `EmbeddedContact.IsOrbitTube.hasIntersectionNumber_disc`: the intersection number in coordinates.
* `EmbeddedContact.IsTubeChart.eventually_hasIntersectionNumber`: the intersection number with an
  end.
-/

open Filter Function Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {γ : ℝ → M} {Ψ : ℝ × ℂ → M} {T ρ δ : ℝ}

section Disc

variable {D : Type*} [TopologicalSpace D] [T2Space D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ω D]
  {s : ℝ} {φ : D → ℂ} {U : Set D} {n : ℤ}

/-- The intersection number of a disc across the cylinder over a closed orbit with a cover of this
cylinder. -/
theorem IsOrbitTube.hasIntersectionNumber_cover (h : IsOrbitTube α γ T Ψ)
    (hinj : InjOn (cylinderPoint Ψ) {q | q.1 ≠ 0 ∧ ‖q.2‖ < ρ}) (hδ : 0 < δ) (hδρ : δ < ρ)
    (hφ : IsPuncturedDisc φ U) (hs : n * s < 0) :
    HasIntersectionNumber α (ball 0 1 ×ˢ U) (fun z : ℂ => cylinderPoint Ψ (Real.exp s, δ * z))
      (fun w => cylinderPoint Ψ (φ w ^ n, 0)) n.natAbs := by
  have hn : n ≠ 0 := fun h0 => by simp [h0] at hs
  have hφ0 {w : D} (hw : w ∈ U) : φ w ≠ 0 := (hφ.bijOn.mapsTo hw).1
  have he0 : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  have hcom (r : ℂ × D) (hr : r ∈ ball (0 : ℂ) 1 ×ˢ U) :
      cylinderPoint Ψ (Real.exp s, δ * r.1) = cylinderPoint Ψ (φ r.2 ^ n, 0) ↔
        r.1 = 0 ∧ φ r.2 ^ n = Real.exp s := by
    have h1 : ‖δ * r.1‖ < ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      nlinarith [mem_ball_zero_iff.1 hr.1]
    rw [hinj.eq_iff ⟨he0, h1⟩ ⟨zpow_ne_zero n (hφ0 hr.2), by simpa using hδ.trans hδρ⟩,
      Prod.ext_iff, and_comm, eq_comm (a := (Real.exp s : ℂ))]
    simp [hδ.ne']
  let Z : Set (ℂ × D) := ball (0 : ℂ) 1 ×ˢ U ∩
    {r | cylinderPoint Ψ (Real.exp s, δ * r.1) = cylinderPoint Ψ (φ r.2 ^ n, 0)}
  obtain ⟨S, hS, hmem⟩ := exists_finset_zpow_eq hn he0
  have hj : BijOn (fun r : ℂ × D => φ r.2) Z S := by
    refine ⟨fun r hr => (hmem _).2 ((hcom r hr.1).1 hr.2).2, fun r hr r' hr' h => ?_,
      fun ζ hζ => ?_⟩
    · exact Prod.ext (((hcom r hr.1).1 hr.2).1.trans ((hcom r' hr'.1).1 hr'.2).1.symm)
        (hφ.bijOn.injOn hr.1.2 hr'.1.2 h)
    · have h1 : ζ ^ n = Real.exp s := (hmem ζ).1 hζ
      have h2 : ζ ≠ 0 := by
        rintro rfl
        exact he0 (by rw [← h1, zero_zpow n hn])
      have h3 : n * Real.log ‖ζ‖ = s := by
        rw [← Real.log_zpow, ← norm_zpow, h1, Complex.norm_real, Real.norm_of_nonneg
          (Real.exp_pos s).le, Real.log_exp]
      have h4 : ‖ζ‖ < 1 := by
        by_contra h4
        have h5 := Real.log_nonneg (not_lt.1 h4)
        rw [← h3, ← mul_assoc] at hs
        exact hs.not_ge (mul_nonneg (mul_self_nonneg _) h5)
      obtain ⟨w, hw, rfl⟩ := hφ.bijOn.surjOn ⟨h2, h4⟩
      have h5 : ((0 : ℂ), w) ∈ ball (0 : ℂ) 1 ×ˢ U := ⟨mem_ball_self one_pos, hw⟩
      exact ⟨(0, w), ⟨h5, (hcom _ h5).2 ⟨rfl, h1⟩⟩, rfl⟩
  have hfin : Z.Finite := Finite.of_finite_image (hj.image_eq ▸ S.finite_toSet) hj.injOn
  have hcard : Z.ncard = n.natAbs := by
    rw [← hS, ← ncard_coe_finset, ← hj.image_eq, hj.injOn.ncard_image]
  have hsign (r : ℂ × D) (hr : r ∈ Z) :
      intersectionSign α (fun z : ℂ => cylinderPoint Ψ (Real.exp s, δ * z))
        (fun w => cylinderPoint Ψ (φ w ^ n, 0)) r.1 r.2 = 1 := by
    obtain ⟨h1, h2⟩ := (hcom r hr.1).1 hr.2
    obtain ⟨a, ha, hφa⟩ := hφ.exists_hasMFDerivAt hr.1.2
    have hw := hφ0 hr.1.2
    have e1 : HasFDerivAt (fun x : ℂ => ((x ^ n, 0) : ℂ × ℂ))
        (((n * φ r.2 ^ (n - 1)) • (1 : ℂ →L[ℝ] ℂ)).prod 0) (φ r.2) :=
      (hasDerivAt_zpow n _ (.inl hw)).complexToReal_fderiv.prodMk (hasFDerivAt_const _ _)
    have e2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun w => ((φ w ^ n, 0) : ℂ × ℂ)) r.2
        ((((n * φ r.2 ^ (n - 1)) * a) • ContinuousLinearMap.id ℝ ℂ).prod 0) := by
      refine (e1.hasMFDerivAt.comp r.2 hφa).congr_mfderiv (ContinuousLinearMap.ext fun x => ?_)
      exact Prod.ext (mul_assoc _ _ _).symm rfl
    have e3 : HasFDerivAt (fun z : ℂ => ((Real.exp s, δ * z) : ℂ × ℂ))
        ((0 : ℂ →L[ℝ] ℂ).prod ((δ : ℂ) • ContinuousLinearMap.id ℝ ℂ)) r.1 :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id r.1).const_mul _)
    rw [intersectionSign_comm (g := fun z : ℂ => cylinderPoint Ψ (Real.exp s, δ * z))
      (g' := fun w => cylinderPoint Ψ (φ w ^ n, 0)) hr.2]
    refine (h.intersectionSign_eq (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hn)
      (zpow_ne_zero _ hw)) ha) e2 e3.hasMFDerivAt (Prod.ext h2 (by simp [h1])) (zpow_ne_zero n hw)
        rfl).trans ?_
    simp [hδ]
  have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z : ℂ =>
      cylinderPoint Ψ (Real.exp s, δ * z) := fun z => by
    let f (z : ℂ) : ℂ × ℂ := (Real.exp s, δ * z)
    exact (contMDiffAt_cylinderPoint h.contMDiff h.map_add_one (q := f z) he0).comp (f := f) z
      ((by fun_prop : ContDiff ℝ ∞ f).contMDiff z)
  have hE : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun w => cylinderPoint Ψ (φ w ^ n, 0)) U :=
    fun w hw => by
      have h1 : AnalyticAt ℂ (fun x : ℂ => x ^ n) (φ w) := analyticAt_id.fun_zpow (hφ0 hw)
      have h2 : ContDiffAt ℝ ∞ (fun x : ℂ => ((x ^ n, 0) : ℂ × ℂ)) (φ w) :=
        (h1.contDiffAt.restrict_scalars ℝ).prodMk contDiffAt_const
      exact ((contMDiffAt_cylinderPoint h.contMDiff h.map_add_one
        (q := (φ w ^ n, 0)) (zpow_ne_zero n (hφ0 hw))).comp w (h2.contMDiffAt.comp w
          (hφ.contMDiffOn.contMDiffAt (hφ.isOpen.mem_nhds hw)))).contMDiffWithinAt
  have h1 : intersectionCount α (fun z : ℂ => cylinderPoint Ψ (Real.exp s, δ * z))
      (fun w => cylinderPoint Ψ (φ w ^ n, 0)) (ball 0 1 ×ˢ U) = n.natAbs := by
    rw [intersectionCount, finsum_mem_congr rfl hsign, finsum_mem_eq_finite_toFinset_sum _ hfin,
      Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, hcard, nsmul_one]
  rw [← h1]
  refine hasIntersectionNumber_of_transverse (isOpen_ball.prod hφ.isOpen)
    ((hD.continuous.comp continuous_fst).continuousOn.prodMk
      (hE.continuousOn.comp continuousOn_snd fun r hr => hr.2)) hfin.isCompact
    (fun r hr _ => ⟨.of_forall hD, ?_⟩) fun r hr h0 => by
      rw [hsign r ⟨hr, h0⟩]
      exact one_ne_zero
  filter_upwards [hφ.isOpen.mem_nhds hr.2] with w hw
  exact hE.contMDiffAt (hφ.isOpen.mem_nhds hw)

/-- **The intersection number of a disc across the cylinder** over a closed orbit with an end at
this orbit. -/
theorem IsOrbitTube.hasIntersectionNumber_disc [T2Space M] (h : IsOrbitTube α γ T Ψ)
    (hinj : InjOn (cylinderPoint Ψ) {q | q.1 ≠ 0 ∧ ‖q.2‖ < ρ}) (hδ : 0 < δ) (hδρ : δ < ρ)
    (hφ : IsPuncturedDisc φ U) {x b : D → ℂ} (hx : ContinuousOn x U) (hb : ContinuousOn b U)
    (hbδ : ∀ w ∈ U, ‖b w‖ ≤ δ / 2) (hlim : ∃ r > 0, ∀ w ∈ U, ‖φ w‖ < r →
      n * (n * Real.log ‖φ w‖ + (x w).re) < n * s) (hs : n * s < -(n * n))
    (hs' : ∀ w ∈ U, 1 / 2 ≤ ‖φ w‖ → n * s < n * (n * Real.log ‖φ w‖ + (x w).re)) :
    HasIntersectionNumber α (ball 0 1 ×ˢ U) (fun z : ℂ => cylinderPoint Ψ (Real.exp s, δ * z))
      (fun w => cylinderPoint Ψ (φ w ^ n * Complex.exp (x w), b w)) n.natAbs := by
  have hφ0 {w : D} (hw : w ∈ U) : φ w ≠ 0 := (hφ.bijOn.mapsTo hw).1
  have he0 : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  have hnn : (0 : ℝ) ≤ n * n := mul_self_nonneg _
  have hns : n * s < 0 := by linarith
  have hn2 : (0 : ℝ) < n * n := by
    refine hnn.lt_of_ne fun h0 => ?_
    have h1 : (n : ℝ) = 0 := mul_self_eq_zero.1 h0.symm
    simp [h1] at hns
  let H (t : ℝ) (w : D) : ℂ × ℂ := (φ w ^ n * Complex.exp (t * x w), t * b w)
  have hH0 (t : ℝ) {w : D} (hw : w ∈ U) : (H t w).1 ≠ 0 :=
    mul_ne_zero (zpow_ne_zero n (hφ0 hw)) (Complex.exp_ne_zero _)
  have hcom {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {w : D} (hw : w ∈ U)
      (he : cylinderPoint Ψ (Real.exp s, δ * z) = cylinderPoint Ψ (H t w)) : ‖z‖ ≤ 1 / 2 ∧
        t * (n * (n * Real.log ‖φ w‖ + (x w).re)) + (1 - t) * (n * n * Real.log ‖φ w‖) = n * s := by
    have h1 : ‖δ * z‖ < ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      nlinarith [mem_ball_zero_iff.1 hz]
    have h2 : ‖t * b w‖ ≤ δ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hbδ w hw)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hinj ⟨he0, h1⟩ ⟨hH0 t hw, by
      change ‖t * b w‖ < ρ
      linarith⟩ he)
    constructor
    · have h5 : δ * ‖z‖ ≤ δ / 2 := by
        rw [← show (δ : ℂ) * z = t * b w from h4, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ.le] at h2
        exact h2
      nlinarith
    · have h5 := congrArg (fun ξ : ℂ => Real.log ‖ξ‖) h3
      simp only [H, norm_mul, norm_zpow, Complex.norm_exp, Complex.re_ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos s).le, Real.log_exp] at h5
      rw [Real.log_mul (zpow_ne_zero n (norm_ne_zero_iff.2 (hφ0 hw))) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_zpow] at h5
      linear_combination -n * h5
  obtain ⟨r, hr, hrs⟩ := hlim
  let r₁ := min r (Real.exp (n * s / (n * n)))
  let K : Set (ℝ × ℂ × D) := Icc 0 1 ×ˢ closedBall 0 (1 / 2) ×ˢ
    {w ∈ U | r₁ ≤ ‖φ w‖ ∧ ‖φ w‖ ≤ 1 / 2}
  have hK : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    (hφ.isCompact (lt_min hr (Real.exp_pos _)) one_half_lt_one))
  have hcomK {q : ℝ × ℂ × D} (ht : q.1 ∈ Icc (0 : ℝ) 1) (hq : q.2 ∈ ball (0 : ℂ) 1 ×ˢ U)
      (he : cylinderPoint Ψ (Real.exp s, δ * q.2.1) = cylinderPoint Ψ (H q.1 q.2.2)) : q ∈ K := by
    obtain ⟨h1, h2⟩ := hcom ht hq.1 hq.2 he
    have h0 := norm_pos_iff.2 (hφ0 hq.2)
    refine ⟨ht, mem_closedBall_zero_iff.2 h1, hq.2, ?_, ?_⟩
    · by_contra h4
      have h5 := hrs _ hq.2 ((not_le.1 h4).trans_le (min_le_left _ _))
      have h6 := (not_le.1 h4).trans_le (min_le_right _ _)
      rw [← Real.log_lt_iff_lt_exp h0, lt_div_iff₀' hn2] at h6
      exact (convex_Iio (n * s) h5 h6 ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel _ _)).ne h2
    · by_contra h4
      have h5 := hs' _ hq.2 (not_le.1 h4).le
      have h6 : n * s < n * n * Real.log ‖φ q.2.2‖ := by
        have h7 : -1 < Real.log ‖φ q.2.2‖ := by
          rw [Real.lt_log_iff_exp_lt h0]
          exact (Real.exp_neg_one_lt_half).trans (not_le.1 h4)
        nlinarith
      exact (convex_Ioi (n * s) h5 h6 ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel _ _)).ne' h2
  have hG : ContinuousOn (fun q : ℝ × ℂ => cylinderPoint Ψ (Real.exp s, δ * q.2))
      (Icc 0 1 ×ˢ ball 0 1) :=
    continuousOn_cylinderPoint h.contMDiff h.map_add_one (by fun_prop) fun _ _ => he0
  have hHc : ContinuousOn (fun q : ℝ × D => cylinderPoint Ψ (H q.1 q.2)) (Icc 0 1 ×ˢ U) := by
    have h1 {f : D → ℂ} (hf : ContinuousOn f U) :
        ContinuousOn (fun q : ℝ × D => f q.2) (Icc 0 1 ×ˢ U) :=
      hf.comp continuousOn_snd fun q hq => hq.2
    have h2 : ContinuousOn (fun q : ℝ × D => (q.1 : ℂ)) (Icc 0 1 ×ˢ U) := by fun_prop
    exact continuousOn_cylinderPoint h.contMDiff h.map_add_one
      (((h1 (hφ.contMDiffOn.continuousOn.zpow₀ n fun z hz => .inl (hφ0 hz))).mul
        (h2.mul (h1 hx)).cexp).prodMk (h2.mul (h1 hb))) fun q hq => hH0 q.1 hq.2
  have h1 := (h.hasIntersectionNumber_cover hinj hδ hδρ hφ hns).congr (f := fun z : ℂ =>
    cylinderPoint Ψ (Real.exp s, δ * z)) (f' := fun w => cylinderPoint Ψ (H 0 w)) (fun _ _ => rfl)
    fun r _ => by simp [H]
  have h2 := h1.of_homotopy (isOpen_ball.prod hφ.isOpen) subset_rfl
    (G := fun _ z => cylinderPoint Ψ (Real.exp s, δ * z)) (H := fun t w => cylinderPoint Ψ (H t w))
    hG hHc ?_
  · exact h2.congr (fun _ _ => rfl) fun r _ => by simp [H]
  · have h2 := hK.isClosed.isClosed_eq
      (hG.comp (f := fun q : ℝ × ℂ × D => (q.1, q.2.1)) (by fun_prop) fun q hq =>
        ⟨hq.1, closedBall_subset_ball one_half_lt_one hq.2.1⟩)
      (hHc.comp (f := fun q : ℝ × ℂ × D => (q.1, q.2.2)) (by fun_prop) fun q hq =>
        ⟨hq.1, hq.2.2.1⟩)
    convert hK.of_isClosed_subset h2 fun q hq => hq.1 using 1
    ext q
    exact ⟨fun hq => ⟨hcomK hq.1 hq.2.1 hq.2.2, hq.2.2⟩, fun hq => ⟨hq.1.1,
      ⟨closedBall_subset_ball one_half_lt_one hq.1.2.1, hq.1.2.2.1⟩, hq.2⟩⟩

end Disc

variable {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M} {p : u.Domain} {σ : ℤˣ} {k : ℕ}
  {N : Set M} {κ η : M → ℂ}

/-- **Every closed orbit** has coordinates near it. -/
theorem exists_isOrbitTube_of_isReebOrbit [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hγ : IsReebOrbit α γ T) : ∃ Ψ, IsOrbitTube α γ T Ψ := by
  obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
  obtain ⟨ψ, hψ, hψα, hψ0⟩ := exists_section_ne_zero hα (countable_singleton (range γ))
    (singleton_subset_iff.2 ⟨γ, T, hγ, rfl⟩)
  obtain ⟨P, hP, hP0, hPc, -⟩ := Manifold.exists_contMDiff_flow hψ (K := univ) isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hM : IsMotion P ψ := ⟨hP, hP0, fun x => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (show EuclideanSpace ℝ (Fin 3) from ψ (P 0 x))) := hPc x 0
    rwa [hP0] at h1⟩
  obtain ⟨Ψ, hΨ, -⟩ := exists_isOrbitTube hα hJ hM hγ fun y hy => ⟨hψα y, hψ0 _ rfl y hy⟩
  exact ⟨Ψ, hΨ⟩

/-- **A disc across the cylinder** over a closed orbit, far up, meets an end at this orbit as often
as the end runs round it. -/
theorem IsTubeChart.eventually_hasIntersectionNumber [T2Space M] [T2Space u.Domain]
    [IsManifold 𝓘(ℂ) ω u.Domain] (h : IsTubeChart γ Ψ ρ N κ η) (hα : IsContactForm o α)
    (hΨ : IsOrbitTube α γ T Ψ) (hγ : IsReebOrbit α γ T) (hδ : 0 < δ) (hδρ : δ < ρ)
    (hu : ContinuousOn u.map u.interior) (hp : u.IsEnd α p σ (range γ) k) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ᶠ a : ℝ in atTop, HasIntersectionNumber α
      (ball 0 1 ×ˢ puncturedDisc p R) (fun z : ℂ => ((σ : ℤ) * a, Ψ (0, δ * z))) u.map k := by
  have hup : ∀ᶠ z in 𝓝[≠] p, z ∈ u.interior ∧ (u.map z).2 ∈ N ∧ ‖η (u.map z).2‖ < δ / 2 := by
    have h1 : {y ∈ N | ‖η y‖ < δ / 2} ∈ 𝓝ˢ (range γ) := by
      refine mem_nhdsSet_iff_forall.2 ?_
      rintro _ ⟨t, rfl⟩
      have h2 := h.range_subset (mem_range_self t)
      filter_upwards [h.isOpen.mem_nhds h2, (h.continuousOn.continuousAt
        (h.isOpen.mem_nhds h2)).norm.eventually_lt continuousAt_const (by
          rw [(h.map_orbit hΨ.map_zero hγ.1 t).2, norm_zero]
          exact half_pos hδ)] with y hy hy' using ⟨hy, hy'⟩
    filter_upwards [nhdsNE_le_cofinite p u.punctures.finite_toSet.compl_mem_cofinite,
      (hp.tendsToEnd hα).near h1] with z hz hz'
    exact ⟨hz, hz' 0 (left_mem_Icc.2 zero_le_one)⟩
  filter_upwards [self_mem_nhdsWithin, eventually_isPuncturedDisc p,
    tendsto_two_mul.eventually (eventually_isPuncturedDisc p),
    tendsto_two_mul.eventually (eventually_forall_puncturedDisc hup)] with R hR hφ hφ2 hU2
  have hR0 : 0 < R := hR
  have hsub {z : u.Domain} (hz : z ∈ puncturedDisc p R) : z ∈ puncturedDisc p (2 * R) :=
    ⟨hz.1, hz.2.1, hz.2.2.trans (by linarith)⟩
  have hU {z : u.Domain} (hz : z ∈ puncturedDisc p R) := hU2 z (hsub hz)
  obtain ⟨H, hH⟩ : ∃ H : ℝ, ∀ z ∈ puncturedDisc p R, 1 / 2 ≤ ‖discCoordinate p R z‖ →
      |(u.map z).1| ≤ H := by
    obtain ⟨H, hH⟩ := ((hφ2.isCompact (r := 1 / 4) (s := 1 / 2) (by norm_num)
      one_half_lt_one).image_of_continuousOn (f := fun z => |(u.map z).1|)
        ((continuous_fst.abs.comp_continuousOn hu).mono fun z hz => (hU2 z hz.1).1)).bddAbove
    refine ⟨H, fun z hz hz' => hH ⟨z, ⟨hsub hz, ?_⟩, rfl⟩⟩
    have h1 : discCoordinate p (2 * R) z = discCoordinate p R z / 2 := by
      simp only [discCoordinate]
      push_cast
      rw [mul_comm, div_mul_eq_div_div]
    have h2 := (hφ.bijOn.mapsTo hz).2
    rw [h1, norm_div, Complex.norm_ofNat]
    constructor <;> linarith
  have huc : ContinuousOn u.map (puncturedDisc p R) := hu.mono fun z hz => (hU hz).1
  obtain ⟨n, x, hn, hx, hXx⟩ := hφ.exists_exp hR0 (X := fun z => κ (u.map z).2)
    (h.continuousOn_angle.comp huc.snd fun z hz => (hU hz).2.1) fun z hz => h.ne_zero (hU hz).2.1
  obtain rfl := hp.order_eq hα (q := κ) (fun y hy => h.continuousOn_angle.continuousAt
    (h.isOpen.mem_nhds (h.range_subset hy))) hγ rfl (d := 1) (by
      have h1 (t : ℝ) := (h.map_orbit hΨ.map_zero hγ.1 t).1
      refine ⟨fun t => h.ne_zero (h.range_subset (mem_range_self t)), fun t => t / T, by fun_prop,
        fun t => ?_, by simp [div_self hγ.1.ne']⟩
      simp only [h1, Complex.norm_exp]
      simp) (K := fun z => κ (u.map z).2) (by
      filter_upwards [eventually_mem_puncturedDisc p hR0] with z hz
      exact ⟨(h.continuousOn_angle.comp huc.snd fun z hz => (hU hz).2.1).continuousAt
        (hφ.isOpen.mem_nhds hz), rfl⟩) hn
  have hσ : ((σ : ℤ) : ℝ) * σ = 1 := by
    rcases Int.units_eq_one_or σ with h1 | h1 <;> simp [h1]
  have hk : (0 : ℝ) < k := by exact_mod_cast hp.1
  have hnσ (y : ℝ) : ((-(σ * (k * 1)) : ℤ) : ℝ) * y = -(k * ((σ : ℤ) * y)) := by
    push_cast
    ring
  -- the points of the end in coordinates
  have hcoord {z : u.Domain} (hz : z ∈ puncturedDisc p R) :
      ((-(σ * (k * 1)) : ℤ) : ℝ) * Real.log ‖discCoordinate p R z‖ + (x z + (u.map z).1).re =
        (u.map z).1 ∧ u.map z = cylinderPoint Ψ (discCoordinate p R z ^ (-(σ * (k * 1)) : ℤ) *
          Complex.exp (x z + (u.map z).1), η (u.map z).2) := by
    have h0 := (hφ.bijOn.mapsTo hz).1
    have h1 := h.cylinderPoint_eq (hU hz).2.1 (u.map z).1
    have h2 : (Real.exp (u.map z).1 : ℂ) * κ (u.map z).2 =
        discCoordinate p R z ^ (-(σ * (k * 1)) : ℤ) * Complex.exp (x z + (u.map z).1) := by
      rw [hXx z hz, Complex.exp_add, Complex.ofReal_exp]
      ring
    rw [h2] at h1
    refine ⟨?_, h1.symm⟩
    have h3 := (Complex.log_re _).symm.trans (congrArg Prod.fst h1)
    rwa [norm_mul, norm_zpow, Complex.norm_exp, Real.log_mul (zpow_ne_zero _
      (norm_ne_zero_iff.2 h0)) (Real.exp_pos _).ne', Real.log_exp, Real.log_zpow] at h3
  filter_upwards [eventually_gt_atTop H, eventually_gt_atTop (k : ℝ)] with a haH hak
  obtain ⟨r, hr, hra⟩ := exists_forall_norm_le hR0 ((hp.tendsToEnd hα).height a)
  have h1 := hΨ.hasIntersectionNumber_disc h.injOn hδ hδρ hφ (n := -(σ * (k * 1)))
    (s := (σ : ℤ) * a) (x := fun z => x z + (u.map z).1) (b := fun z => η (u.map z).2)
    (hx.add (Complex.continuous_ofReal.comp_continuousOn huc.fst))
    (h.continuousOn.comp huc.snd fun z hz => (hU hz).2.1) (fun z hz => (hU hz).2.2.le)
    ⟨r, hr, fun z hz hzr => ?_⟩ ?_ fun z hz hz1 => ?_
  · have h2 : (-((σ : ℤ) * (k * 1))).natAbs = k := by
      rw [mul_one, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast,
        Int.isUnit_iff_natAbs_eq.1 σ.isUnit, one_mul]
    rw [h2] at h1
    refine h1.congr (fun r _ => ?_) fun r hr => (hcoord hr.2).2.symm
    rw [Complex.ofReal_exp, cylinderPoint_exp hΨ.map_add_one, logPoint]
    simp
  · rw [(hcoord hz).1, hnσ, hnσ, ← mul_assoc ((σ : ℤ) : ℝ), hσ, one_mul]
    have h2 := hra z hz hzr.le 0 (left_mem_Icc.2 zero_le_one)
    nlinarith
  · have h2 : ((-(σ * (k * 1)) : ℤ) : ℝ) * ((-(σ * (k * 1)) : ℤ) : ℝ) = k * k := by
      push_cast
      linear_combination k * k * hσ
    rw [h2, hnσ, ← mul_assoc ((σ : ℤ) : ℝ), hσ, one_mul]
    nlinarith
  · rw [(hcoord hz).1, hnσ, hnσ, ← mul_assoc ((σ : ℤ) : ℝ), hσ, one_mul]
    have h2 := hH z hz hz1
    have h3 : (σ : ℤ) * (u.map z).1 ≤ |(u.map z).1| := by
      rcases Int.units_eq_one_or σ with h4 | h4 <;> simp [h4, le_abs_self, neg_le_abs]
    nlinarith

end EmbeddedContact
