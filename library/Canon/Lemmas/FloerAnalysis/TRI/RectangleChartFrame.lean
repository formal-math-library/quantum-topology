/-
A frame of a chart family along a rectangle that is constant in the ends.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFrame
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFrame

/-!
# A frame of a chart family along a rectangle

The multiplication by `i` read in a chart family along a rectangle depends only on the abscissa
far out in the four ends, and there the inverse of the fibre derivative at the zero section
carries `i` to it.  So it has a frame that becomes in each end that inverse times a fixed complex
linear map, and that on the edges preserves real vectors at real vectors as at the zero section.

## Main results

* `FloerAnalysis.IsRectangleChart.endEquiv_static`: the family on a class of an end.
* `FloerAnalysis.exists_rectangle_chart_frame`: the frame.
-/

open Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

open Gauge GLUB IndexBridge

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R r : ℝ}

/-- Deep in an end the family, its fibre derivative and the multiplication by `i` read in it
depend only on the class of the point in the end. -/
theorem IsRectangleChart.endEquiv_static (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    {R' : ℝ} (hR : R < R') {p p' : ℝ × ℝ} (hp : p ∈ rectangleStrip h)
    (hp' : p' ∈ rectangleStrip h) (he : RectangleEndEquiv h R' p p')
    {w : Fin d → ℂ} (hw : w ∈ ball (0 : Fin d → ℂ) ρ) :
    Φ (p, w) = Φ (p', w) ∧ fibreDeriv Φ (p, w) = fibreDeriv Φ (p', w) ∧
      chartI Φ (p, w) = chartI Φ (p', w) := by
  have key : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, w) = Φ (p', w) := fun w hw => by
    have hq : (p, w) ∈ V := H.subset_source (mk_mem_prod hp hw)
    have hcc : ∀ c : ℝ, holoMap (cornerMap c) = cornerCoordAt c :=
      fun c => funext fun a => (cornerCoordAt_eq c a).symm
    rcases he with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
    · have := (H.static_pos (p, w) p'.2 hq (by simp only; linarith) (by linarith)).2
      simpa only [h3, Prod.mk.eta] using this
    · have := (H.static_neg (p, w) p'.2 hq (by simp only; linarith) (by linarith)).2
      simpa only [h3, Prod.mk.eta] using this
    · exact (H.static_puncture 0 (by simp) (p, w) p' hq hp hp'
        (by simp only [hcc, cornerCoordAt_zero]; linarith)
        (by simp only [hcc, cornerCoordAt_zero]; linarith)
        (by simp only [hcc, cornerCoordAt_zero]; exact h3)).2
    · exact (H.static_puncture h (by simp) (p, w) p' hq hp hp'
        (by simp only [hcc]; linarith) (by simp only [hcc]; linarith)
        (by simp only [hcc]; exact h3)).2
  have hd : ∀ a ∈ rectangleStrip h,
      flatDeriv (E := Fin d → ℂ) (fun u => Φ (a, u)) w = fibreDeriv Φ (a, w) := fun a ha =>
    (flatDeriv_slice (mdifferentiableAt_of_contMDiffOn H.isOpen_source H.contMDiffOn
      (H.subset_source (mk_mem_prod ha hw)))).2
  have hD : fibreDeriv Φ (p, w) = fibreDeriv Φ (p', w) := by
    rw [← hd p hp, ← hd p' hp']
    exact Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds hw) key)
  refine ⟨key w hw, hD, ?_⟩
  rw [chartI_eq, chartI_eq, hD]

/-- Deep in the end at a vertex the zero section is that vertex. -/
theorem IsRectangleChart.zero_end (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) (k : Fin 4) (hk : (rectangleEndCoord h k p).2 < -R) :
    Φ (p, 0) = ![x, y, z, v] k := by
  fin_cases k <;> simp [rectangleEndCoord] at hk ⊢
  · exact H.zero_neg _ (H.zero_mem hp) hk
  · exact H.zero_origin p hp (by rwa [← cornerCoordAt_eq, cornerCoordAt_zero])
  · exact H.zero_height p hp (by rwa [← cornerCoordAt_eq])
  · exact H.zero_pos _ (H.zero_mem hp) hk

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **The frame of a chart family along a rectangle.** For `r < ρ` a smooth frame of `chartI` on
the closed `r`-ball that depends only on the abscissa far out in each end, whose product with the
fibre derivative at the zero section is constant there, and that sends vectors to real ones at a
real vector of an edge exactly as at the zero section. -/
theorem exists_rectangle_chart_frame (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    (hr0 : 0 ≤ r) (hr : r < ρ)
    (hedge : ∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      (∀ k, (w k).im = 0) → IsUnit (edgeMap (chartI Φ (p, w)))) :
    ∃ (Θ : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (T : ℝ) (K : Fin 4 → RealLinearMaps d),
      R + 1 ≤ T ∧ h + 1 ≤ T ∧
      ContDiffOn ℝ ∞ Θ (rectangleStrip h ×ˢ closedBall 0 r) ∧
      (∀ z ∈ rectangleStrip h ×ˢ closedBall (0 : Fin d → ℂ) r,
        IsUnit (Θ z) ∧ Θ z * mulI d = chartI Φ z * Θ z) ∧
      (∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
        ∀ w, Θ (p, w) = Θ (p', w)) ∧
      (∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        (∀ k, (w k).im = 0) → ∀ u,
          (∀ k, (Θ (p, w) u k).im = 0) ↔ ∀ k, (Θ (p, 0) u k).im = 0) ∧
      (∀ p ∈ rectangleStrip h, IsUnit (fibreDeriv Φ (p, 0) * Θ (p, 0)) ∧
        Commute (fibreDeriv Φ (p, 0) * Θ (p, 0)) (mulI d)) ∧
      (∀ k, IsUnit (K k) ∧ Commute (K k) (mulI d)) ∧
      ∀ k, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h k p).2 ≤ -T →
        fibreDeriv Φ (p, 0) * Θ (p, 0) = K k := by
  have hh := H.height_pos
  have hR := H.time_nonneg
  set B₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)) := rectangleStrip h ×ˢ closedBall 0 r with hB₀
  have hball : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, w ∈ ball (0 : Fin d → ℂ) ρ := fun w hw =>
    closedBall_subset_ball hr hw
  have hV : ∀ z ∈ B₀, z ∈ V := fun z hz => H.subset_source (mk_mem_prod hz.1 (hball _ hz.2))
  have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_self H.radius_pos
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ → RealLinearMaps d, ∀ p, D p = fibreDeriv Φ (p, 0) :=
    ⟨_, fun _ => rfl⟩
  have hDu : ∀ p ∈ rectangleStrip h, IsUnit (D p) := fun p hp => hD p ▸
    isUnit_of_isInvertible (H.isInvertible _ (H.zero_mem hp))
  have hDI : ∀ p ∈ rectangleStrip h, Ring.inverse (D p) * mulI d =
      chartI Φ (p, 0) * Ring.inverse (D p) := fun p hp =>
    (mul_ringInverse_of_intertwines (hDu p hp)
      (by rw [hD]; exact (fibreDeriv_mul_chartI (H.isInvertible _ (H.zero_mem hp))).1)).symm
  have hIs : ContDiffOn ℝ ∞ (chartI Φ) B₀ :=
    ((contDiffOn_chartA_and_chartB H.isOpen_source H.contMDiffOn H.isInvertible
      (J := fun _ _ => mulI d) ComplexStructurePath.isAlmostComplexPath_smul_I).1).mono fun z hz =>
          ⟨hV z hz, hz.1.1.1⟩
  have hI2 : ∀ z ∈ B₀, chartI Φ z * chartI Φ z = -1 := fun z hz =>
    (fibreDeriv_mul_chartI (H.isInvertible _ (hV z hz))).2
  have hstat : ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h,
      RectangleEndEquiv h (R + 1) p p' →
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r, chartI Φ (p, w) = chartI Φ (p', w) :=
    fun p hp p' hp' he w hw => (H.endEquiv_static (lt_add_one R) hp hp' he (hball w hw)).2.2
  obtain ⟨R₀, hR₀, hpt, -, -⟩ := exists_rectangleEndPoint hh (ε := 1) one_pos
  set b := max (R + 1) R₀ with hb
  have hbR : R + 1 ≤ b := le_max_left _ _
  have hb₀ : R₀ ≤ b := le_max_right _ _
  have hP : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, rectangleEndPoint h k (s, -b) ∈ rectangleStrip h ∧
      rectangleEndCoord h k (rectangleEndPoint h k (s, -b)) = (s, -b) ∧
      ContDiffAt ℝ ∞ (rectangleEndPoint h k) (s, -b) :=
    fun k s hs => hpt k s hs (-b) (by linarith)
  have hclass : ∀ k, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h k p).2 ≤ -b →
      RectangleEndEquiv h (R + 1) p (rectangleEndPoint h k ((rectangleEndCoord h k p).1, -b)) :=
    fun k p hp hk => by
      obtain ⟨-, he, -⟩ := hP k _ (rectangleEndCoord_fst_mem hp k)
      exact rectangleEndEquiv_iff.2
        ⟨k, by linarith, by rw [he]; simp only; linarith, by rw [he]⟩
  obtain ⟨Dk, hDk⟩ : ∃ Dk : Fin 4 → ℝ → RealLinearMaps d,
      ∀ k s, Dk k s = Ring.inverse (D (rectangleEndPoint h k (s, -b))) :=
    ⟨_, fun _ _ => rfl⟩
  have hDks : ∀ k, ContDiffOn ℝ ∞ (Dk k) (Icc 0 1) := fun k => by
    refine ContDiffOn.congr ?_ fun s _ => hDk k s
    simp only [hD]
    refine contDiffOn_ringInverse
      (contDiffOn_fibreDeriv_of_const (z := ![x, y, z, v] k) H.isOpen_source H.contMDiffOn
        (fun s hs => (ContDiffAt.comp (g := rectangleEndPoint h k) (f := fun s : ℝ => (s, -b)) s
          (hP k s hs).2.2 (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt)
        (fun s hs => H.zero_mem (hP k s hs).1)
        fun s hs => H.zero_end (hP k s hs).1 k (by rw [(hP k s hs).2.1]; simp only; linarith))
      fun s hs => isUnit_of_isInvertible (H.isInvertible _ (H.zero_mem (hP k s hs).1))
  obtain ⟨Θ₁, T₁, K, hT₁, hΘ₁s, hΘ₁, hΘ₁T, hK, hend⟩ :=
    exists_rectangle_frame hh hr0 (R := b) hIs hI2
      (fun p hp p' hp' he => hstat p hp p' hp' (he.mono hbR)) hDks fun k p hp hk => by
        have hm := (hP k _ (rectangleEndCoord_fst_mem hp k)).1
        rw [hDk, hstat p hp _ hm (hclass k p hp hk) 0 (mem_closedBall_self hr0)]
        exact ⟨(hDu _ hm).ringInverse, hDI _ hm⟩
  obtain ⟨Θ, T, hT, hΘs, hΘ, hΘT, hΘ0, hΘe⟩ :=
    exists_rectangle_edge_frame hh hr0 hI2 hΘ₁s hΘ₁ hΘ₁T hedge
  refine ⟨Θ, T, K, by linarith, by linarith, hΘs, hΘ, hΘT, hΘe, fun p hp => ?_, hK,
    fun k p hp hk => ?_⟩
  · obtain ⟨hu, hi⟩ := hΘ (p, 0) (mk_mem_prod hp (mem_closedBall_self hr0))
    refine ⟨(isUnit_of_isInvertible (H.isInvertible _ (H.zero_mem hp))).mul hu, ?_⟩
    simp only [Commute, SemiconjBy, mul_assoc, hi]
    rw [← mul_assoc, (fibreDeriv_mul_chartI (H.isInvertible _ (H.zero_mem hp))).1, mul_assoc]
  · have hm := (hP k _ (rectangleEndCoord_fst_mem hp k)).1
    rw [← hD, hΘ0 p hp, hend k p hp (by linarith), hDk, hD p,
      (H.endEquiv_static (lt_add_one R) hp hm (hclass k p hp (by linarith)) h0).2.1, ← hD,
      ← mul_assoc, Ring.mul_inverse_cancel _ (hDu _ hm), one_mul]

end FloerAnalysis
