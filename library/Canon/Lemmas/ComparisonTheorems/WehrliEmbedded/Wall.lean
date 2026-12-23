/-
A neat surface near the side wall of the solid cylinder.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.WallLocal
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A cobordism near the side wall

Near the side wall of the solid cylinder a cobordism consists of one strip for each end point of
its curves.  The strip is a smooth graph: the angle is a function of the radius and of the level
which vanishes on the wall.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_sector`: points of the circle with small angles from the end
  points have only one such angle.
* `ComparisonTheorems.WehrliEmbedded.exists_wall_graphs`: the strips.
-/

open Set Metric Filter Topology BarNatan.CylinderCobordism
open scoped ContDiff Manifold

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- Around finitely many points of the unit circle there are disjoint sectors, in which a point is
known by its angle. -/
theorem exists_sector {B : Set ℂ} (hB : B.Finite) (hB1 : ∀ p ∈ B, ‖p‖ = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ B, ∀ q ∈ B, ∀ u v : ℝ, |u| < ε → |v| < ε →
      p * Complex.exp (u * Complex.I) = q * Complex.exp (v * Complex.I) → p = q ∧ u = v := by
  have h1 : ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ a ∈ B ×ˢ B,
      a.1 * Complex.exp (x.1 * Complex.I) = a.2 * Complex.exp (x.2 * Complex.I) → a.1 = a.2 := by
    refine ((hB.prod hB).eventually_all).2 fun a _ => ?_
    by_cases h : a.1 = a.2
    · exact Eventually.of_forall fun _ _ => h
    have hc : ContinuousAt (fun x : ℝ × ℝ => a.1 * Complex.exp (x.1 * Complex.I) -
        a.2 * Complex.exp (x.2 * Complex.I)) ((0 : ℝ), (0 : ℝ)) := by fun_prop
    have h0 : (fun x : ℝ × ℝ => a.1 * Complex.exp (x.1 * Complex.I) -
        a.2 * Complex.exp (x.2 * Complex.I)) ((0 : ℝ), (0 : ℝ)) ≠ 0 := by
      simpa [sub_eq_zero] using h
    exact (hc.eventually_ne h0).mono fun x hx h' => absurd (sub_eq_zero.2 h') hx
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨min ε Real.pi, lt_min hε Real.pi_pos, fun p hp q hq u v hu hv h => ?_⟩
  have hmem : (u, v) ∈ ball ((0 : ℝ), (0 : ℝ)) ε := by
    rw [← ball_prod_same]
    exact ⟨by simpa using hu.trans_le (min_le_left _ _),
      by simpa using hv.trans_le (min_le_left _ _)⟩
  have hpq : p = q := h2 _ hmem (p, q) ⟨hp, hq⟩ h
  refine ⟨hpq, ?_⟩
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hB1 p hp]; exact one_ne_zero)
  rw [← hpq] at h
  have h3 := mul_left_cancel₀ hp0 h
  have h4 : ∀ {w : ℝ}, |w| < min ε Real.pi → Complex.arg (Complex.exp (w * Complex.I)) = w :=
    fun {w} hw => by
      have h5 := abs_lt.1 (hw.trans_le (min_le_right _ _))
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨h5.1, by linarith [h5.2]⟩
  rw [← h4 hu, ← h4 hv, h3]

/-- **A cobordism near the side wall.**  Near the wall a cobordism consists of the strips
`r p exp(i f(r, t))`, where `p` is one of the end points of the curves, and `f` a smooth function of
the radius `r` and the level `t` that vanishes on the wall and is as small as one wishes. -/
theorem exists_wall_graphs {B T₀ T₁ : Set ℂ} {C : Set (ℂ × ℝ)} (hC : IsCobordism B T₀ T₁ C) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (δ : ℝ) (f : ℂ → ℝ × ℝ → ℝ), 0 < δ ∧ δ < 1 ∧ (∀ p ∈ B, ContDiff ℝ ∞ (f p)) ∧
      (∀ p ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, f p (1, t) = 0) ∧
      (∀ p ∈ B, ∀ r ∈ Icc (1 - δ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f p (r, t)| < ε) ∧
      ∀ r ∈ Icc (1 - δ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ = 1 →
        (((r : ℂ) * w, t) ∈ C ↔ ∃ p ∈ B, w = p * Complex.exp (f p (r, t) * Complex.I)) := by
  obtain ⟨⟨hBf, -, -, -, hB⟩, -, hCc, -, -, -, -, hw⟩ := id hC
  have hBn : ∀ p ∈ B, ‖p‖ = 1 := fun p hp => mem_sphere_zero_iff_norm.1 (hB.symm.subset hp).2
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨ε₀, hε₀, hsec⟩ := exists_sector hBf hBn
  -- a point of a strip is known by its radius and its level
  have h1 : ∀ p ∈ B, ∀ᶠ x in 𝓝 ((1 : ℝ), (0 : ℝ), (0 : ℝ)), ∀ t ∈ Icc (0 : ℝ) 1,
      t ∈ Icc (0 : ℝ) 1 → x.1 ≤ 1 → polar p ((x.1, t), x.2.1) ∈ C →
        polar p ((x.1, t), x.2.2) ∈ C → x.2.1 = x.2.2 :=
    fun p hp => hK.eventually_forall_of_forall_eventually fun t₀ ht₀ => by
      obtain ⟨ψ, -, -, h⟩ := exists_local_graph hC hp ht₀
      have c1 : Tendsto (fun z : (ℝ × ℝ × ℝ) × ℝ => ((z.1.1, z.2), z.1.2.1))
          (𝓝 (((1 : ℝ), (0 : ℝ), (0 : ℝ)), t₀)) (𝓝 ((1, t₀), 0)) :=
        Continuous.tendsto (by fun_prop) _
      have c2 : Tendsto (fun z : (ℝ × ℝ × ℝ) × ℝ => ((z.1.1, z.2), z.1.2.2))
          (𝓝 (((1 : ℝ), (0 : ℝ), (0 : ℝ)), t₀)) (𝓝 ((1, t₀), 0)) :=
        Continuous.tendsto (by fun_prop) _
      filter_upwards [c1.eventually h, c2.eventually h] with z h2 h3 ht hr h4 h5
      exact ((h2 hr ht).1 h4).symm.trans ((h3 hr ht).1 h5)
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1 ((hBf.eventually_all).2 h1)
  set ρ : ℝ := min (min ε ε₀) η with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hε hε₀) hη
  have hρε : ρ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hρη : ρ ≤ η := min_le_right _ _
  have huniq : ∀ p ∈ B, ∀ r t u v : ℝ, |r - 1| < η → r ≤ 1 → t ∈ Icc (0 : ℝ) 1 → |u| < ρ →
      |v| < ρ → polar p ((r, t), u) ∈ C → polar p ((r, t), v) ∈ C → u = v := by
    intro p hp r t u v hr hr1 ht hu hv h2 h3
    refine h1 (r, u, v) ?_ p hp t ht ht hr1 h2 h3
    rw [← ball_prod_same, ← ball_prod_same]
    exact ⟨by rwa [mem_ball, Real.dist_eq], by simpa using hu.trans_le hρη,
      by simpa using hv.trans_le hρη⟩
  -- the local graphs
  have h2 : ∀ p ∈ B, ∀ᶠ r in 𝓝 (1 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∃ ψ : ℝ × ℝ → ℝ,
      ∀ᶠ y in 𝓝 (r, t), ContDiffAt ℝ ∞ ψ y ∧ |ψ y| < ρ ∧
        (y.1 ≤ 1 → y.2 ∈ Icc (0 : ℝ) 1 → polar p (y, ψ y) ∈ C) :=
    fun p hp => hK.eventually_forall_of_forall_eventually fun t₀ ht₀ => by
      obtain ⟨ψ, h0, hs, h⟩ := exists_local_graph hC hp ht₀
      have hψ : ContinuousAt ψ ((1 : ℝ), t₀) := hs.self_of_nhds.continuousAt
      have h3 : ∀ᶠ y in 𝓝 ((1 : ℝ), t₀), |ψ y| < ρ :=
        hψ.abs.eventually_lt continuousAt_const (by rw [h0, abs_zero]; exact hρ0)
      have h4 : Tendsto (fun y => (y, ψ y)) (𝓝 ((1 : ℝ), t₀)) (𝓝 ((1, t₀), 0)) := by
        have := continuousAt_id.prodMk hψ
        rwa [ContinuousAt, h0] at this
      have h5 : ∀ᶠ y in 𝓝 ((1 : ℝ), t₀), ContDiffAt ℝ ∞ ψ y ∧ |ψ y| < ρ ∧
          (y.1 ≤ 1 → y.2 ∈ Icc (0 : ℝ) 1 → polar p (y, ψ y) ∈ C) := by
        filter_upwards [hs, h3, h4.eventually h] with y a b c
        exact ⟨a, b, fun d e => (c d e).2 rfl⟩
      exact h5.eventually_nhds.mono fun y hy => ⟨ψ, hy⟩
  -- there is nothing else near the wall
  have h3 : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), ∀ a ∈ sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1,
      a.1 ∈ sphere (0 : ℂ) 1 → ((r : ℂ) * a.1, a.2) ∈ C →
        ∃ p ∈ B, ∃ u : ℝ, |u| < ρ ∧ a.1 = p * Complex.exp (u * Complex.I) := by
    refine ((isCompact_sphere (0 : ℂ) 1).prod hK).eventually_forall_of_forall_eventually
      fun a ha => ?_
    have han : ‖a.1‖ = 1 := mem_sphere_zero_iff_norm.1 ha.1
    by_cases haB : a.1 ∈ B
    · have ha0 : a.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [han]; exact one_ne_zero)
      have h4 : ContinuousAt (fun z : ℝ × ℂ × ℝ => |Complex.arg (z.2.1 / a.1)|) (1, a) := by
        refine ContinuousAt.abs (ContinuousAt.comp (g := Complex.arg)
          (f := fun z : ℝ × ℂ × ℝ => z.2.1 / a.1) ?_ (by fun_prop))
        refine Complex.continuousAt_arg ?_
        show a.1 / a.1 ∈ Complex.slitPlane
        rw [div_self ha0]
        exact Complex.one_mem_slitPlane
      have h5 : ∀ᶠ z in 𝓝 ((1 : ℝ), a), |Complex.arg (z.2.1 / a.1)| < ρ :=
        h4.eventually_lt continuousAt_const (by
          show |Complex.arg (a.1 / a.1)| < ρ
          rw [div_self ha0]
          simpa using hρ0)
      filter_upwards [h5] with z h6 h7 _
      refine ⟨a.1, haB, _, h6, ?_⟩
      have h8 := Complex.norm_mul_exp_arg_mul_I (z.2.1 / a.1)
      rw [norm_div, mem_sphere_zero_iff_norm.1 h7, han, div_one, Complex.ofReal_one, one_mul] at h8
      rw [h8, mul_div_cancel₀ _ ha0]
    · have h4 : a ∉ C := fun h => haB ((hw a.1 a.2 han).1 h).1
      have h5 : ContinuousAt (fun z : ℝ × ℂ × ℝ => ((z.1 : ℂ) * z.2.1, z.2.2)) (1, a) := by fun_prop
      have h6 : ∀ᶠ z in 𝓝 ((1 : ℝ), a), ((z.1 : ℂ) * z.2.1, z.2.2) ∈ Cᶜ :=
        h5.eventually_mem (hCc.isClosed.isOpen_compl.mem_nhds (by simpa using h4))
      exact h6.mono fun z h7 _ h8 => absurd h8 h7
  -- the collar
  obtain ⟨δ₀, hδ₀, h4⟩ := Metric.eventually_nhds_iff.1 (((hBf.eventually_all).2 h2).and h3)
  set δ : ℝ := min (min δ₀ η) 1 / 2 with hδ
  have hδ0 : 0 < min (min δ₀ η) 1 := lt_min (lt_min hδ₀ hη) one_pos
  have hδ1 : δ < 1 := by linarith [min_le_right (min δ₀ η) 1]
  have hδ2 : δ < δ₀ := by linarith [(min_le_left (min δ₀ η) 1).trans (min_le_left δ₀ η)]
  have hδ3 : δ < η := by linarith [(min_le_left (min δ₀ η) 1).trans (min_le_right δ₀ η)]
  have hr' : ∀ {r : ℝ}, r ∈ Icc (1 - δ) 1 → |r - 1| ≤ δ := fun {r} hr => by
    rw [abs_le]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h5 : ∀ p ∈ B, ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ r ∈ Icc (1 - δ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |F (r, t)| < ρ ∧ polar p ((r, t), F (r, t)) ∈ C := by
    intro p hp
    let T : ℝ × ℝ → Set ℝ := fun x => {u | x.1 ∈ Icc (1 - δ) 1 → x.2 ∈ Icc (0 : ℝ) 1 →
      |u| < ρ ∧ polar p (x, u) ∈ C}
    have hT : ∀ x, Convex ℝ (T x) := fun x => by
      by_cases hx : x.1 ∈ Icc (1 - δ) 1 ∧ x.2 ∈ Icc (0 : ℝ) 1
      · refine Set.Subsingleton.convex fun u hu v hv => ?_
        exact huniq p hp x.1 x.2 u v ((hr' hx.1).trans_lt hδ3) hx.1.2 hx.2 (hu hx.1 hx.2).1
          (hv hx.1 hx.2).1 (hu hx.1 hx.2).2 (hv hx.1 hx.2).2
      · rw [show T x = univ from eq_univ_of_forall fun u h6 h7 => absurd ⟨h6, h7⟩ hx]
        exact convex_univ
    have hloc : ∀ x, ∃ U ∈ 𝓝 x, ∃ g : ℝ × ℝ → ℝ,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ g U ∧ ∀ y ∈ U, g y ∈ T y := fun x => by
      by_cases hx : x ∈ Icc (1 - δ) 1 ×ˢ Icc (0 : ℝ) 1
      · obtain ⟨ψ, hψ⟩ := (h4 (by rw [Real.dist_eq]; exact (hr' hx.1).trans_lt hδ2)).1 p hp x.2 hx.2
        refine ⟨_, hψ, ψ, fun y hy => ?_, fun y hy h6 h7 => ⟨hy.2.1, hy.2.2 h6.2 h7⟩⟩
        exact hy.1.contMDiffAt.contMDiffWithinAt
      · exact ⟨_, (isClosed_Icc.prod isClosed_Icc).isOpen_compl.mem_nhds hx, fun _ => 0,
          contMDiffOn_const, fun y hy h6 h7 => absurd ⟨h6, h7⟩ hy⟩
    obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℝ × ℝ) hT hloc
    exact ⟨F, F.contMDiff.contDiff, fun r hr t ht => hF (r, t) hr ht⟩
  choose! f hf hfC using h5
  refine ⟨δ, f, half_pos hδ0, hδ1, hf, fun p hp t ht => ?_, fun p hp r hr t ht =>
    (hfC p hp r hr t ht).1.trans_le hρε, fun r hr t ht w hwn => ⟨fun h => ?_, ?_⟩⟩
  · have h6 : (1 : ℝ) ∈ Icc (1 - δ) 1 := ⟨by linarith [half_pos hδ0], le_rfl⟩
    refine huniq p hp 1 t _ 0 (by simpa using hη) le_rfl ht (hfC p hp 1 h6 t ht).1
      (by simpa using hρ0) (hfC p hp 1 h6 t ht).2 ?_
    have e : polar p ((1, t), 0) = (p, t) := by simp [polar]
    rw [e]
    exact (hw p t (hBn p hp)).2 ⟨hp, ht⟩
  · obtain ⟨p, hp, u, hu, rfl⟩ := (h4 (by rw [Real.dist_eq]; exact (hr' hr).trans_lt hδ2)).2
      (w, t) ⟨mem_sphere_zero_iff_norm.2 hwn, ht⟩ (mem_sphere_zero_iff_norm.2 hwn) h
    refine ⟨p, hp, ?_⟩
    rw [huniq p hp r t u _ ((hr' hr).trans_lt hδ3) hr.2 ht hu (hfC p hp r hr t ht).1 h
      (hfC p hp r hr t ht).2]
  · rintro ⟨p, hp, rfl⟩
    exact (hfC p hp r hr t ht).2

end ComparisonTheorems.WehrliEmbedded
