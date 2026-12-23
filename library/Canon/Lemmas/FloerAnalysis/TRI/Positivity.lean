/-
Positivity of the multiplicities of holomorphic maps of the disc with arbitrary boundary
conditions.
-/
import Canon.Lemmas.HeegaardFloer.Positivity

/-!
# Positivity for holomorphic polygons

A polygon is a map of the closed disc into the symmetric product whose boundary lies in several
tori.  The structures for which it is holomorphic may depend on the point of the disc in any
way; all that the positivity of its multiplicity at a point `w` needs is that near the divisor
of `w` they are the complex structure, and that the boundary of the polygon avoids the divisor.
So the lemmas of this file serve triangles, rectangles and strips with moving structures alike.

## Main results

* `FloerAnalysis.Polygon.finite_and_ncard_le_of_local_factor`: the points on the divisor where
  the section factors near each.
* `FloerAnalysis.Polygon.finite_and_ncard_le_of_hasWinding`: the points on the divisor are at
  most as many as the turns of its section along the boundary.
* `FloerAnalysis.Polygon.nonneg_of_hasWinding`: the winding of the section of the divisor along
  the boundary is not negative, and vanishes only if the map misses the divisor.
* `FloerAnalysis.Polygon.exists_section_hasWinding_of_homotopicWith`: this winding is the
  multiplicity of any map that is homotopic to the given one through maps whose boundary avoids
  the divisor.
* `FloerAnalysis.Polygon.nonneg_of_homotopicWith`: the two together.
-/

noncomputable section

namespace FloerAnalysis

namespace Polygon

open HeegaardFloer HeegaardFloer.DivisorLift HeegaardFloer.ModelDisk
open Complex Metric Set Filter
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {w : S}

section Zero

variable {g : ℂ → ℂ}

/-- A function on the closed disc without zeros on the circle, whose zeros inside the disc are
either isolated or interior points of the zero set, has isolated zeros only. -/
theorem eventually_ne_zero_of_dichotomy (hg : ContinuousOn g (closedBall 0 1))
    (hbd : ∀ z : ℂ, ‖z‖ = 1 → g z ≠ 0)
    (hdi : ∀ z ∈ ball (0 : ℂ) 1, g z = 0 →
      (∀ᶠ v in 𝓝 z, g v = 0) ∨ ∀ᶠ v in 𝓝[≠] z, g v ≠ 0)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (h0 : g z = 0) : ∀ᶠ v in 𝓝[≠] z, g v ≠ 0 := by
  set U : Set ℂ := {z | ∀ᶠ v in 𝓝 z, g v = 0} with hU
  have hzb : z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e => hbd z e h0)
  refine (hdi z hzb h0).resolve_left fun hzU => hbd 1 (by simp) ?_
  have hnot : ∀ y ∈ ball (0 : ℂ) 1, y ∉ U → ∀ᶠ v in 𝓝 y, v ∉ U := by
    intro y hy hyU
    by_cases hy0 : g y = 0
    · have hne := eventually_nhdsWithin_iff.1 ((hdi y hy hy0).resolve_left hyU)
      filter_upwards [hne] with v hv hvU
      rcases eq_or_ne v y with rfl | hvy
      · exact hyU hvU
      · exact hv hvy (show ∀ᶠ _ in 𝓝 v, _ from hvU).self_of_nhds
    · filter_upwards [(hg.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hy)
        ball_subset_closedBall)).eventually_ne hy0] with v hv hvU
      exact hv (show ∀ᶠ _ in 𝓝 v, _ from hvU).self_of_nhds
  have hball : ball (0 : ℂ) 1 ⊆ U := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
      isOpen_setOfPred_eventually_nhds ⟨z, hzb, hzU⟩ ?_
    rintro y ⟨hycl, hyb⟩
    by_contra hyU
    obtain ⟨v, hv, hvU⟩ := mem_closure_iff_nhds.1 hycl _ (hnot y hyb hyU)
    exact hv hvU
  exact Set.EqOn.of_subset_closure (g := fun _ => (0 : ℂ))
    (fun v hv => (show ∀ᶠ _ in 𝓝 v, _ from hball hv).self_of_nhds) hg continuousOn_const
    ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
    (mem_closedBall_zero_iff.2 (by simp))

end Zero

variable [RiemannSurface S] [Nonempty S]
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {O : Set (SymmetricProductSpace S d)} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- Near a point that a holomorphic map sends into the divisor, the section is a holomorphic
function times a function without zeros.  The statement for disks gives it after the
neighbourhood of the point has been scaled to the unit disc. -/
theorem exists_analytic_factor (hO : IsOpen O)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ O, ∀ v : Fin d → ℂ, J z x v = Complex.I • v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1, diskExtension u z ∈ O →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
        J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    {G : ℂ → Fin (d + 1) → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, SymmetricProductSpace.mk p = diskExtension u z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (h0 : G z₀ 0 = 0) (hzO : diskExtension u z₀ ∈ O) :
    ∃ h c : ℂ → ℂ, AnalyticAt ℂ h z₀ ∧ h z₀ = 0 ∧ ContinuousAt c z₀ ∧ c z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, G z 0 = h z * c z := by
  -- a small disc around the point, inside the disc and sent into `O`
  have hcu : ContinuousAt (diskExtension u) z₀ :=
    (MultiplicityUnique.continuousOn_diskExtension u).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz₀) ball_subset_closedBall)
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (isOpen_ball.mem_nhds hz₀) (hcu.preimage_mem_nhds (hO.mem_nhds hzO)))
  set a : ℂ → ℂ := fun z => z₀ + (r : ℂ) * z with ha
  have har : ∀ z ∈ closedBall (0 : ℂ) 1,
      a z ∈ ball (0 : ℂ) 1 ∧ diskExtension u (a z) ∈ O := fun z hz => by
    refine hrsub (mem_closedBall_iff_norm.2 ?_)
    rw [ha, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
  have hac : Continuous a := by fun_prop
  set v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun z => u ⟨a z, ball_subset_closedBall (har z z.2).1⟩,
      u.continuous.comp ((hac.comp continuous_subtype_val).subtype_mk _)⟩ with hv
  have hvu : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension v z = diskExtension u (a z) := by
    intro z hz
    simp only [diskExtension, dif_pos hz, dif_pos (ball_subset_closedBall (har z hz).1), hv,
      ContinuousMap.coe_mk]
  -- the scaled map is holomorphic for multiplication by `i`
  have hvhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI v := by
    refine StandardDisk.isHolomorphicDisk_of_differentiableAt fun z hz => ?_
    have hev : ∀ᶠ y in 𝓝 z, y ∈ ball (0 : ℂ) 1 ∧
        diskExtension u (a y) ∈ (chartAt (Fin d → ℂ) (diskExtension v z)).source := by
      refine (isOpen_ball.eventually_mem hz).and ?_
      rw [hvu z (ball_subset_closedBall hz)]
      exact (ContinuousAt.comp (f := a)
        ((MultiplicityUnique.continuousOn_diskExtension u).continuousAt
          (mem_of_superset (isOpen_ball.mem_nhds (har z (ball_subset_closedBall hz)).1)
            ball_subset_closedBall)) hac.continuousAt).eventually
          ((chartAt (Fin d → ℂ) _).open_source.mem_nhds (mem_chart_source _ _))
    filter_upwards [hev.eventually_nhds] with y hy
    obtain ⟨hy1, hy2⟩ := hy.self_of_nhds
    obtain ⟨hab, haO⟩ := har y (ball_subset_closedBall hy1)
    -- complex differentiability of `u` in the chart at `a y`
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) (a y) :=
      ((hsm _ hab).contMDiffAt (isOpen_ball.mem_nhds hab)).mdifferentiableAt (by simp)
    set L : ℂ →L[ℝ] (Fin d → ℂ) :=
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) (a y) with hL
    have hd := StandardDisk.hasFDerivAt_chartAt_comp hmd hL
    have hCR : L Complex.I = Complex.I • L 1 := (hhol _ hab haO).trans (hJ _ hab _ haO _)
    have hg : DifferentiableAt ℂ
        (fun t => chartAt (Fin d → ℂ) (diskExtension u (a y)) (diskExtension u t)) (a y) :=
      differentiableAt_complex_iff_differentiableAt_real.2
        ⟨hd.differentiableAt, by rw [hd.fderiv]; exact hCR⟩
    have hsrc : ∀ᶠ t in 𝓝 (a y), diskExtension u t ∈
        (chartAt (Fin d → ℂ) (diskExtension u (a y))).source :=
      hmd.continuousAt.eventually
        ((chartAt (Fin d → ℂ) _).open_source.mem_nhds (mem_chart_source _ _))
    have hu : DifferentiableAt ℂ
        (fun t => chartAt (Fin d → ℂ) (diskExtension v z) (diskExtension u t)) (a y) := by
      refine ((ComplexStructurePath.differentiableAt_chartAt_comp_symm hy2).comp
        (a y) hg).congr_of_eventuallyEq ?_
      filter_upwards [hsrc] with t ht
      simp only [Function.comp_apply, (chartAt (Fin d → ℂ) _).left_inv ht]
    refine (hu.comp y (by fun_prop)).congr_of_eventuallyEq ?_
    filter_upwards [hy] with t ht
    simp only [Function.comp_apply, hvu t (ball_subset_closedBall ht.1)]
  obtain ⟨h, c, han, hh0, hc, hc0, heq⟩ := Positivity.exists_differentiable_factor
    (w := w) hO (fun _ _ _ _ _ => rfl) hvhol (G := fun z => G (a z))
    (hG.comp hac.continuousOn fun z hz => ball_subset_closedBall (har z hz).1)
    (fun z hz p hp => hGl _ (ball_subset_closedBall (har z hz).1) p (hp.trans (hvu z hz)))
    (mem_ball_self one_pos) (by simpa [ha] using h0)
    (by rw [hvu 0 (mem_closedBall_self zero_le_one)]; simpa [ha] using hzO)
  -- undo the scaling
  set b : ℂ → ℂ := fun z => (z - z₀) / (r : ℂ) with hb
  have hbz : b z₀ = 0 := by simp [hb]
  have hab : ∀ z, a (b z) = z := fun z => by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [ha, hb]
    field_simp
    ring
  have hban : AnalyticAt ℂ b z₀ := (analyticAt_id.sub analyticAt_const).div_const
  refine ⟨h ∘ b, c ∘ b, han.comp_of_eq hban hbz, by simp [hbz, hh0],
    hc.comp_of_eq hban.continuousAt hbz, by simpa [hbz] using hc0, ?_⟩
  have hbt : Tendsto b (𝓝 z₀) (𝓝 0) := hbz ▸ hban.continuousAt.tendsto
  filter_upwards [hbt.eventually heq] with z hz
  simpa [hab] using hz

/-- **The zeros of the section are at most its turns, local form.**  If near each zero of the
section in the disc it is a holomorphic function times a function without zeros, and the boundary
of the map avoids the divisor of `w`, then the map meets the divisor at finitely many points, no
more than the section winds along the boundary. -/
theorem finite_and_ncard_le_of_local_factor
    (hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      u z ∉ SymmetricProductSpace.mk '' {p | ∃ k, p k = w})
    {G : ℂ → Fin (d + 1) → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, SymmetricProductSpace.mk p = diskExtension u z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p)
    (hfac : ∀ z ∈ ball (0 : ℂ) 1, G z 0 = 0 → w ∈ SymmetricProductSpace.points (diskExtension u z) →
      ∃ h c : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z = 0 ∧
        ContinuousAt c z ∧ c z ≠ 0 ∧ ∀ᶠ y in 𝓝 z, G y 0 = h y * c y)
    {n : ℤ} (hn : HasWinding (fun z => G z 0) n) :
    {z ∈ ball (0 : ℂ) 1 | w ∈ SymmetricProductSpace.points (diskExtension u z)}.Finite ∧
      ({z ∈ ball (0 : ℂ) 1 |
        w ∈ SymmetricProductSpace.points (diskExtension u z)}.ncard : ℤ) ≤ n := by
  have hzero : ∀ z, ∀ hz : z ∈ closedBall (0 : ℂ) 1, G z 0 = 0 ↔
      u ⟨z, hz⟩ ∈ SymmetricProductSpace.mk '' {p | ∃ k, p k = w} := fun z hz => by
    rw [apply_zero_eq_zero_iff w SymmetricProductSpace.mk_surjective (hGl z hz),
      diskExtension, dif_pos hz]
    exact ⟨fun ⟨p, hp, hk⟩ => ⟨p, hk, hp⟩, fun ⟨p, hk, hp⟩ => ⟨p, hp, hk⟩⟩
  have hgbd : ∀ z : ℂ, ‖z‖ = 1 → G z 0 ≠ 0 := fun z hz h =>
    hbd ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz ((hzero z _).1 h)
  have hgc : ContinuousOn (fun z => G z 0) (closedBall 0 1) :=
    (continuous_apply 0).comp_continuousOn hG
  replace hfac : ∀ z ∈ ball (0 : ℂ) 1, G z 0 = 0 → ∃ h c : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z = 0 ∧
      ContinuousAt c z ∧ c z ≠ 0 ∧ ∀ᶠ y in 𝓝 z, G y 0 = h y * c y := fun z hz h => by
    refine hfac z hz h ?_
    rw [diskExtension, dif_pos (ball_subset_closedBall hz)]
    obtain ⟨p, ⟨k, hk⟩, hp⟩ := (hzero z _).1 h
    exact hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩
  have hisol : ∀ z ∈ closedBall (0 : ℂ) 1, G z 0 = 0 → ∀ᶠ y in 𝓝[≠] z, G y 0 ≠ 0 := by
    intro z hz h
    refine eventually_ne_zero_of_dichotomy (g := fun y => G y 0) hgc hgbd (fun y hy hy0 => ?_)
      hz h
    obtain ⟨h', c, han, -, hc, hc0, heq⟩ := hfac y hy hy0
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · left
      filter_upwards [h1, heq] with t ht ht'
      rw [ht', ht, zero_mul]
    · right
      filter_upwards [h1, heq.filter_mono nhdsWithin_le_nhds,
        (hc.eventually_ne hc0).filter_mono nhdsWithin_le_nhds] with t ht ht' hct
      rw [ht']
      exact mul_ne_zero ht hct
  have hfin : {z ∈ closedBall (0 : ℂ) 1 | G z 0 = 0}.Finite := by
    refine ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hgc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      inter_subset_left).finite ?_
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    rintro z ⟨hzc, hz⟩
    rw [inf_principal_eq_bot]
    filter_upwards [hisol z hzc hz] with t ht hmem
    exact ht hmem.2
  have hcard : (hfin.toFinset.card : ℤ) ≤ n := by
    refine ModelDisk.card_le_of_hasWinding (G := fun z => G z 0) hgc
      (fun z hz => by simp [mem_closedBall_zero_iff.1 hz]) (fun z hz => ?_) hn
    obtain ⟨hzc, hz0⟩ := hfin.mem_toFinset.1 hz
    have hlt : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hzc).lt_of_ne fun e => hgbd z e hz0
    obtain ⟨h', c, han, hh0, hc, hc0, heq⟩ := hfac z (mem_ball_zero_iff.2 hlt) hz0
    refine ⟨hlt, ?_⟩
    have hord : ¬ ∀ᶠ t in 𝓝 z, h' t = 0 := fun h1 => by
      obtain ⟨t, ht, ht', htne⟩ := ((h1.filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))).and
        ((heq.filter_mono nhdsWithin_le_nhds).and (hisol z hzc hz0))).exists
      exact htne (by rw [ht', ht, zero_mul])
    obtain ⟨k, e, he, he0, hpow⟩ := han.exists_eventuallyEq_pow_smul_nonzero_iff.2 hord
    refine ⟨k, fun t => e t * c t, ?_, he.continuousAt.mul hc, mul_ne_zero he0 hc0, ?_⟩
    · refine Nat.pos_of_ne_zero fun hk => he0 ?_
      simpa [hk, hh0] using hpow.self_of_nhds.symm
    · filter_upwards [hpow, heq] with t ht ht'
      rw [ht', ht, smul_eq_mul, mul_assoc]
  have heq : {z ∈ ball (0 : ℂ) 1 | w ∈ SymmetricProductSpace.points (diskExtension u z)} =
      {z ∈ closedBall (0 : ℂ) 1 | G z 0 = 0} := by
    ext z
    have hiff : ∀ hz : z ∈ closedBall (0 : ℂ) 1,
        w ∈ SymmetricProductSpace.points (diskExtension u z) ↔ G z 0 = 0 := fun hz => by
      rw [hzero z hz, diskExtension, dif_pos hz]
      obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (u ⟨z, hz⟩)
      refine ⟨fun h => ⟨p, SymmetricProductSpace.mem_points_mk.1 (hp.symm ▸ h), hp⟩, ?_⟩
      rintro ⟨q, hq, hqu⟩
      exact hqu ▸ SymmetricProductSpace.mem_points_mk.2 hq
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨ball_subset_closedBall hz, (hiff (ball_subset_closedBall hz)).1 h⟩
    · rintro ⟨hz, h⟩
      exact ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e => hgbd z e h),
        (hiff hz).2 h⟩
  rw [heq, Set.ncard_eq_toFinset_card _ hfin]
  exact ⟨hfin, hcard⟩

/-- **The zeros of the section are at most its turns.**  Let a continuous map of the closed disc
into the symmetric product be smooth inside and holomorphic, for structures that may vary with
the point of the disc, where it takes values in an open set `O` on which they are the complex
structure; let `O` contain the divisor of `w` and the boundary avoid the divisor.  Then the map
meets the divisor at finitely many points, no more than the section of the divisor winds along
the boundary. -/
theorem finite_and_ncard_le_of_hasWinding (hO : IsOpen O)
    (hsub : SymmetricProductSpace.mk '' {p | ∃ k, p k = w} ⊆ O)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ O, ∀ v : Fin d → ℂ, J z x v = Complex.I • v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1, diskExtension u z ∈ O →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
        J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      u z ∉ SymmetricProductSpace.mk '' {p | ∃ k, p k = w})
    {G : ℂ → Fin (d + 1) → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, SymmetricProductSpace.mk p = diskExtension u z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p)
    {n : ℤ} (hn : HasWinding (fun z => G z 0) n) :
    {z ∈ ball (0 : ℂ) 1 | w ∈ SymmetricProductSpace.points (diskExtension u z)}.Finite ∧
      ({z ∈ ball (0 : ℂ) 1 |
        w ∈ SymmetricProductSpace.points (diskExtension u z)}.ncard : ℤ) ≤ n :=
  finite_and_ncard_le_of_local_factor hbd hG hGl (fun z hz h hw => by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (diskExtension u z)
    exact exists_analytic_factor hO hJ hsm hhol hG hGl hz h
      (hsub ⟨p, SymmetricProductSpace.mem_points_mk.1 (hp ▸ hw), hp⟩)) hn

/-- **Positivity along a holomorphic polygon.**  Let a continuous map of the closed disc into
the symmetric product be smooth inside and holomorphic, for structures that may vary with the
point of the disc, where it takes values in an open set `O` on which they are the complex
structure; let `O` contain the divisor of `w` and the boundary avoid the divisor.  Then the
section of the divisor winds a non-negative number of times along the boundary, and if it does
not wind the map misses the divisor. -/
theorem nonneg_of_hasWinding (hO : IsOpen O)
    (hsub : SymmetricProductSpace.mk '' {p | ∃ k, p k = w} ⊆ O)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ O, ∀ v : Fin d → ℂ, J z x v = Complex.I • v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1, diskExtension u z ∈ O →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
        J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      u z ∉ SymmetricProductSpace.mk '' {p | ∃ k, p k = w})
    {G : ℂ → Fin (d + 1) → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, SymmetricProductSpace.mk p = diskExtension u z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p)
    {n : ℤ} (hn : HasWinding (fun z => G z 0) n) :
    0 ≤ n ∧ (n = 0 → ∀ z, u z ∉ SymmetricProductSpace.mk '' {p | ∃ k, p k = w}) := by
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_le_of_hasWinding hO hsub hJ hsm hhol hbd hG hGl hn
  refine ⟨(Int.natCast_nonneg _).trans hcard, fun h0 z hz => ?_⟩
  obtain ⟨p, ⟨k, hk⟩, hp⟩ := hz
  have hzb : (z : ℂ) ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 z.2).lt_of_ne fun e =>
      hbd z e ⟨p, ⟨k, hk⟩, hp⟩)
  have hmem : (z : ℂ) ∈
      {z ∈ ball (0 : ℂ) 1 | w ∈ SymmetricProductSpace.points (diskExtension u z)} := by
    refine ⟨hzb, ?_⟩
    rw [diskExtension, dif_pos z.2, Subtype.coe_eta, ← hp]
    exact SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩
  have := (ncard_pos hfin).2 ⟨_, hmem⟩
  omega

omit [Nonempty S] in
/-- If two maps of the closed disc are homotopic through maps with the property `P`, which
makes the boundary avoid the divisor of `w`, then along the second there is a section of the
divisor that winds as often as the multiplicity of the first. -/
theorem exists_section_hasWinding_of_homotopicWith
    {P : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → Prop}
    (hP : ∀ f, P f → ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      f z ∉ SymmetricProductSpace.mk '' {p | ∃ k, p k = w})
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hvu : ContinuousMap.HomotopicWith v u P) {n : ℤ}
    (hn : HasMultiplicity SymmetricProductSpace.mk w v n) :
    ∃ G : ℂ → Fin (d + 1) → ℂ, ContinuousOn G (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, SymmetricProductSpace.mk p = diskExtension u z →
        ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p) ∧
      HasWinding (fun z => G z 0) n := by
  obtain ⟨H⟩ := hvu
  set K : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1
  set f : ℝ × ℂ → SymmetricProductSpace S d :=
    fun a => diskExtension (H.toHomotopy.curry (projIcc 0 1 zero_le_one a.1)) a.2 with hf
  have hfeq : ∀ a : ℝ × ℂ, ∀ h : a.2 ∈ closedBall (0 : ℂ) 1,
      f a = H (projIcc 0 1 zero_le_one a.1, ⟨a.2, h⟩) := fun a h => by
    simp only [hf, diskExtension, dif_pos h]
    rfl
  have hfc : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (H.continuous.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun a => a.2.2))).congr
      fun a => ?_
    exact (hfeq a.1 a.2.2).symm
  have hray : ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ K := fun y hy t ht =>
    (Convex.starConvex ((convex_Icc (0 : ℝ) 1).prod (convex_closedBall (0 : ℂ) 1))
      (show (0 : ℝ × ℂ) ∈ K from ⟨left_mem_Icc.2 zero_le_one, mem_closedBall_self zero_le_one⟩)
      ).smul_mem hy ht.1 ht.2
  obtain ⟨G, hGc, hGl⟩ := exists_lift w SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (isCompact_Icc.prod (isCompact_closedBall 0 1)) hray hfc
  have hGs : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun z => G (s, z)) (closedBall 0 1) :=
    fun s hs => hGc.comp (by fun_prop) fun z hz => ⟨hs, hz⟩
  have h0 : ∀ z ∈ closedBall (0 : ℂ) 1, f (0, z) = diskExtension v z := fun z hz => by
    rw [hfeq (0, z) hz, projIcc_left, diskExtension, dif_pos hz]
    exact H.apply_zero _
  have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, f (1, z) = diskExtension u z := fun z hz => by
    rw [hfeq (1, z) hz, projIcc_right, diskExtension, dif_pos hz]
    exact H.apply_one _
  have hwind := ClassMultiplicity.hasWinding_of_hasMultiplicity
    SymmetricProductSpace.isQuotientMap_mk SymmetricProductSpace.mk_eq_mk_iff hn
    (hGs 0 (left_mem_Icc.2 zero_le_one))
    fun z hz p hp => hGl (0, z) ⟨left_mem_Icc.2 zero_le_one, hz⟩ p (hp.trans (h0 z hz).symm)
  refine ⟨fun z => G (1, z), hGs 1 (right_mem_Icc.2 zero_le_one),
    fun z hz p hp => hGl (1, z) ⟨right_mem_Icc.2 zero_le_one, hz⟩ p (hp.trans (h1 z hz).symm),
    MultiplicityUnique.hasWinding_of_homotopy (F := fun s z => G (s, z) 0)
      ((continuous_apply 0).comp_continuousOn
        (hGc.mono (prod_mono_right sphere_subset_closedBall))) ?_ hwind⟩
  intro s hs z hz hG0
  have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  rw [apply_zero_eq_zero_iff w SymmetricProductSpace.mk_surjective (hGl (s, z) ⟨hs, hzb⟩),
    hfeq (s, z) hzb] at hG0
  obtain ⟨p, hp, hk⟩ := hG0
  exact hP _ (H.prop (projIcc 0 1 zero_le_one s)) ⟨z, hzb⟩ hz ⟨p, hk, hp⟩

/-- **Positivity of multiplicities of polygons.**  If a map of the closed disc whose boundary
avoids the divisor of `w` through a homotopy ends at a holomorphic map, for structures that are
the complex structure near the divisor, then its multiplicity at `w` is not negative, and when
it vanishes the holomorphic map misses the divisor. -/
theorem nonneg_of_homotopicWith (hO : IsOpen O)
    (hsub : SymmetricProductSpace.mk '' {p | ∃ k, p k = w} ⊆ O)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ O, ∀ v : Fin d → ℂ, J z x v = Complex.I • v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1, diskExtension u z ∈ O →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
        J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    {P : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → Prop}
    (hP : ∀ f, P f → ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      f z ∉ SymmetricProductSpace.mk '' {p | ∃ k, p k = w})
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hvu : ContinuousMap.HomotopicWith v u P) {n : ℤ}
    (hn : HasMultiplicity SymmetricProductSpace.mk w v n) :
    0 ≤ n ∧ (n = 0 → ∀ z, u z ∉ SymmetricProductSpace.mk '' {p | ∃ k, p k = w}) := by
  have hPu : P u := by
    obtain ⟨H⟩ := hvu
    have h1 : H.toHomotopy.curry 1 = u := ContinuousMap.ext fun z => H.apply_one z
    exact h1 ▸ H.prop 1
  obtain ⟨G, hG, hGl, hw⟩ := exists_section_hasWinding_of_homotopicWith hP hvu hn
  exact nonneg_of_hasWinding hO hsub hJ hsm hhol (hP u hPu) hG hGl hw

end Polygon

end FloerAnalysis
