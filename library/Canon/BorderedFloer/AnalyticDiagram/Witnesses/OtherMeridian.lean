/-
The diagram of the solid torus with the wrong meridian.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Boundary
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.Manifold3.CrossingDiscs
import Canon.Lemmas.Manifold3.SphereCircleEquator

/-!
# The solid torus does not belong to the other meridian

The standard diagram of the solid torus has the two coordinate circles as arcs and a parallel of the
first as `β`.  With a parallel of the second as `β` it no longer represents the solid torus with the
same parametrisation of the boundary: `β` would bound a disc, and so would the second arc with the
core of its handle, so the projection to the circle would have degree zero on that core, closed up
in the marked disc, which is a longitude.

## Main results

* `BorderedFloer.AnalyticDiagramTest.not_represents_otherMeridian`.
-/

namespace BorderedFloer.AnalyticDiagramTest

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer
open BorderedFloer.SolidModel (boundaryMap orientation atAngles radius)
open Manifold3.SolidTorus (exists_angle exists_angle_on_disc angle_sub_eq)

/-- The diagram with the arcs of the solid torus whose circle `β` is parallel to the other arc. -/
noncomputable def otherMeridian : AnalyticBorderedDiagram torusCircle where
  Surface := AngleTorus
  alphaCount := 0
  genus_spec := torus_genus_one
  puncture := AngleTorus.mk 1 1
  endChart := endChart (AngleTorus.mk 1 1)
  endChart_spec := endChart_spec _
  angle := directions
  angle_spec := solidTorus.angle_spec
  beta _ := vertical (Circle.exp π)
  alpha i := i.elim0
  arc := coordinateCircle
  circle_spec := ⟨fun _ => ⟨(isSmoothEmbedding_circles _).2, Set.disjoint_left.2 fun q hq hs =>
      (endChart_disjoint hs (by linarith [Real.pi_gt_three]) le_rfl).1 (by
        rw [range_vertical] at hq
        exact hq.trans (one_mul _).symm)⟩,
    fun i => i.elim0, fun i j h => absurd (Fin.ext (by omega)) h, fun i => i.elim0⟩
  arc_spec := solidTorus.arc_spec
  arc_rays := coordinate_rays
  transverse := ⟨fun i => i.elim0, fun i _ s t h => by
    rw [(velocity_circles _ t).2]
    fin_cases i
    · change ((starRingEnd ℂ) (velocity (horizontal 1) s) * Complex.I).im ≠ 0
      rw [(velocity_circles 1 s).1]
      simp
    · exact absurd (congrArg Prod.fst h).symm exp_pi_ne_one⟩
  connected := ⟨coordinate_complement _, by
    rw [iUnion_const, range_vertical]
    exact isConnected_compl_vertical π _ Real.pi_pos (by linarith [Real.pi_pos]) _ (by
      change (1 : Circle) = Circle.exp π * Circle.exp π
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi])⟩

/-- A map of the solid torus to the circle that has degree one on the core and is one about the
marked disc: the circle coordinate `e^{iθ}` goes to `e^{i(θ - arcsin (sin θ))}`, which stays at one
where `cos θ ≥ 0` and runs once around the circle on the other half. -/
noncomputable def wind (y : SolidModel) : Circle :=
  SolidModel.angle y * Circle.exp (-Real.arcsin (SolidModel.coe y).2.im)

/-- The map is continuous. -/
theorem continuous_wind : Continuous wind := by
  have h : Continuous fun y : SolidModel => (SolidModel.coe y).2 :=
    continuous_snd.comp SolidModel.continuous_coe
  exact (Circle.isEmbedding_coe.continuous_iff.2 h).mul
    (Circle.exp.continuous.comp (Real.continuous_arcsin.comp (Complex.continuous_im.comp h)).neg)

/-- Its value at given angles. -/
theorem wind_atAngles (z : ℂ) :
    wind (atAngles 1 z) = Circle.exp (z.im - Real.arcsin (Real.sin z.im)) := by
  have h : (SolidModel.coe (atAngles 1 z)).2 = Complex.exp ((z.im : ℂ) * Complex.I) :=
    congrArg Prod.snd (SolidModel.coe_atAngles (by simp) z)
  rw [wind, h, Complex.exp_ofReal_mul_I_im, sub_eq_add_neg, Circle.exp_add]
  exact congrArg (· * _) (Circle.ext (h.trans (Circle.coe_exp _).symm))

/-- Its value on the marked circle. -/
theorem wind_markedCircle (t : ℝ) :
    wind (boundaryMap (PointedMatchedCircle.Surface.markedCircle torusCircle t)) = 1 := by
  rw [SolidModel.boundaryMap_markedCircle, wind_atAngles, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]
  have h := abs_le.1 (Real.abs_sin_le_one (π / 4 - 2 * π * t))
  obtain ⟨h0, h1⟩ := SolidModel.radius_mem
  have := Real.pi_gt_three
  rw [Real.arcsin_sin (by nlinarith) (by nlinarith), sub_self, Circle.exp_zero]

open Classical in
/-- The map of the punctured surface into the solid torus, followed by the circle coordinate turned
back, extends to the puncture. -/
theorem continuous_wind_comp {e : AngleTorus → SolidModel} {turn : ℝ → ℝ}
    (he : ∀ x, x ≠ AngleTorus.mk 1 1 → ContinuousAt e x) (ht : ContinuousOn turn (Icc 0 1))
    (ht0 : turn 0 = 0) (ht1 : turn 1 = -(2 * π))
    (hG : ContinuousOn (fun v : ℝ × ℝ => if v.2 = 0 then
        boundaryMap (PointedMatchedCircle.Surface.markedCircle torusCircle v.1)
      else e ((endChart (AngleTorus.mk 1 1)).symm
        ((v.2 : ℂ) * Complex.exp ((turn v.1 : ℂ) * Complex.I)))) (Icc 0 1 ×ˢ Ico 0 1)) :
    Continuous fun x => if x = AngleTorus.mk 1 1 then (1 : Circle) else wind (e x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = AngleTorus.mk 1 1
  · obtain ⟨hp, h0, htar, -, -⟩ := endChart_spec (AngleTorus.mk 1 1)
    rw [hx, ContinuousAt, if_pos rfl]
    intro V hV
    have hP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ v : ℝ × ℝ in 𝓝 (0, t),
        v.2 ∈ Icc (0 : ℝ) 1 → v.1 ∈ Ioo (0 : ℝ) 1 → wind (e ((endChart (AngleTorus.mk 1 1)).symm
          ((v.1 : ℂ) * Complex.exp ((turn v.2 : ℂ) * Complex.I)))) ∈ V := by
      intro t ht
      have h := continuous_wind.continuousAt.comp_continuousWithinAt
        (hG (t, 0) ⟨ht, left_mem_Ico.2 one_pos⟩)
      have h' := eventually_nhdsWithin_iff.1
        (h.eventually (show V ∈ 𝓝 _ by simpa [wind_markedCircle] using hV))
      refine ((continuous_swap.tendsto ((0 : ℝ), t)).eventually h').mono fun v hv h2 h1 => ?_
      have := hv ⟨h2, h1.1.le, h1.2⟩
      simp only [Function.comp, Prod.swap, if_neg h1.1.ne'] at this
      exact this
    have hK := isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun r t => t ∈ Icc (0 : ℝ) 1 → r ∈ Ioo (0 : ℝ) 1 →
        wind (e ((endChart (AngleTorus.mk 1 1)).symm
          ((r : ℂ) * Complex.exp ((turn t : ℂ) * Complex.I)))) ∈ V) hP
    have hn : Tendsto (fun q => ‖endChart (AngleTorus.mk 1 1) q‖)
        (𝓝 (AngleTorus.mk 1 1)) (𝓝 0) := by
      have := ((endChart (AngleTorus.mk 1 1)).continuousAt hp).norm
      rwa [ContinuousAt, h0, norm_zero] at this
    rw [mem_map]
    filter_upwards [(endChart (AngleTorus.mk 1 1)).open_source.mem_nhds hp, hn.eventually hK]
      with q hq hV'
    by_cases hqp : q = AngleTorus.mk 1 1
    · rw [mem_preimage, if_pos hqp]
      exact mem_of_mem_nhds hV
    rw [mem_preimage, if_neg hqp]
    set z := endChart (AngleTorus.mk 1 1) q with hz
    have hz0 : z ≠ 0 := fun h => hqp ((endChart (AngleTorus.mk 1 1)).injOn hq hp (h.trans h0.symm))
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (htar ▸ (endChart (AngleTorus.mk 1 1)).map_source hq)
    obtain ⟨t, ht', htz⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
        (‖z‖ : ℂ) * Complex.exp ((turn t : ℂ) * Complex.I) = z := by
      have hiv := intermediate_value_Icc' zero_le_one ht
      rw [ht0, ht1] at hiv
      have h1 := Complex.neg_pi_lt_arg z
      have h2 := Complex.arg_le_pi z
      rcases le_total z.arg 0 with h | h
      · obtain ⟨t, h3, h4⟩ := hiv (show z.arg ∈ Icc (-(2 * π)) 0 from ⟨by linarith, h⟩)
        exact ⟨t, h3, by rw [h4, Complex.norm_mul_exp_arg_mul_I]⟩
      · obtain ⟨t, h3, h4⟩ := hiv (show z.arg - 2 * π ∈ Icc (-(2 * π)) 0 from
          ⟨by linarith, by linarith⟩)
        refine ⟨t, h3, ?_⟩
        rw [h4, show ((z.arg - 2 * π : ℝ) : ℂ) * Complex.I =
          z.arg * Complex.I - 2 * π * Complex.I by push_cast; ring, Complex.exp_sub,
          Complex.exp_two_pi_mul_I, div_one, Complex.norm_mul_exp_arg_mul_I]
    have := hV' t ht' ht' ⟨norm_pos_iff.2 hz0, hz1⟩
    rwa [htz, hz, (endChart (AngleTorus.mk 1 1)).left_inv hq] at this
  · refine (continuous_wind.continuousAt.comp (he x hx)).congr ?_
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
    exact (if_neg hy).symm

/-- The diagram with the other circle `β` does not represent the solid torus with the same
parametrisation: its `β` would be a longitude that bounds a disc. -/
theorem not_represents_otherMeridian : ¬ otherMeridian.Represents orientation boundaryMap := by
  classical
  rintro ⟨-, e, Hα, Hβ, turn, he, -, hturn, hG, -, -, -, -, -, hβ, -, harc, -⟩
  have hc : ∀ x, x ≠ AngleTorus.mk 1 1 → ContinuousAt e x := fun x hx => (he x hx).2.1.continuousAt
  have hg := continuous_wind_comp hc hturn.1 hturn.2.2.1 hturn.2.2.2.1 hG
  set g : AngleTorus → Circle := fun x => if x = AngleTorus.mk 1 1 then (1 : Circle) else wind (e x)
    with hgdef
  have hexp : Continuous fun v : ℝ × ℝ => AngleTorus.mk (Circle.exp v.1) (Circle.exp v.2) :=
    continuous_mk (Circle.exp.continuous.comp continuous_fst)
      (Circle.exp.continuous.comp continuous_snd)
  obtain ⟨L, hL, hLg⟩ := exists_angle (hg.comp hexp)
  -- the circle `β` bounds a disc
  have hβ0 : L (0, 2 * π) = L (0, 0) := by
    obtain ⟨F, hF, -, -, hFb⟩ := hβ 0
    obtain ⟨A, hA, hAg⟩ := exists_angle_on_disc hF continuous_wind.continuousOn
    have hne : ∀ y : ℝ, vertical (Circle.exp π) (Circle.exp y) ≠ AngleTorus.mk 1 1 := fun y h =>
      exp_pi_ne_one (congrArg Prod.fst h)
    have hbF : ∀ y : ℝ, e (vertical (Circle.exp π) (Circle.exp y)) ∈ range F := fun y =>
      image_subset_range _ _ (hFb.superset ⟨_, ⟨Circle.exp y, rfl⟩, rfl⟩)
    have hbc : Continuous fun y : ℝ => e (vertical (Circle.exp π) (Circle.exp y)) :=
      continuous_iff_continuousAt.2 fun y => ContinuousAt.comp
        (f := fun y : ℝ => vertical (Circle.exp π) (Circle.exp y)) (hc _ (hne y))
        ((isEmbedding_circles _).2.continuous.comp Circle.exp.continuous).continuousAt
    have h1 := angle_sub_eq isPreconnected_univ (a := fun y => L (π, y))
      (b := fun y => A (e (vertical (Circle.exp π) (Circle.exp y))))
      (hL.comp (Continuous.prodMk_right π)).continuousOn
      (hA.comp_continuous hbc hbF).continuousOn (fun y _ => ?_) (mem_univ 0) (mem_univ (2 * π))
    · have h2 := angle_sub_eq isPreconnected_univ (a := fun x => L (x, 2 * π))
        (b := fun x => L (x, 0)) (hL.comp (Continuous.prodMk_left _)).continuousOn
        (hL.comp (Continuous.prodMk_left _)).continuousOn (fun y _ => ?_) (mem_univ 0) (mem_univ π)
      · simp only [Circle.exp_two_pi, Circle.exp_zero, sub_self] at h1 h2
        linarith
      · rw [hLg, hLg]
        simp
    · rw [hLg, hAg _ (hbF y)]
      exact if_neg (hne y)
  -- the second arc and the core of its handle bound a disc
  obtain ⟨F, hF, -, -, hFb⟩ := harc 1
  obtain ⟨A, hA, hAg⟩ := exists_angle_on_disc hF continuous_wind.continuousOn
  obtain ⟨hr0, hr1⟩ := SolidModel.radius_mem
  have hπ := Real.pi_gt_three
  let P : ℝ → SolidModel := fun a => atAngles 1 ((a : ℂ) * Complex.I)
  have hP : Continuous P := continuousOn_univ.1 (SolidModel.continuousOn_point
    (Continuous.continuousOn (by fun_prop)) fun a _ => by
      simp [Complex.norm_exp_ofReal_mul_I])
  have hP2 : ∀ a, P (a - 2 * π) = P a := fun a =>
    (SolidModel.atAngles_eq_iff one_pos le_rfl one_pos le_rfl _ _).2 ⟨rfl, by simp, by
      simp [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I]⟩
  have hPF : ∀ a, radius ≤ |a| → |a| ≤ π → P a ∈ range F := fun a h1 h2 =>
    image_subset_range _ _ (hFb.superset (Or.inr ((SolidModel.image_handleCore 1).superset
      ⟨a, h1, h2, by simp [P, SolidModel.axis]⟩)))
  have hcore : A (P (-radius)) - A (P radius) = 2 * π := by
    have hm : ∀ a ∈ Icc radius (2 * π - radius), P a ∈ range F := fun a ha => by
      rcases le_total a π with h | h
      · exact hPF a (ha.1.trans (le_abs_self a)) (by rwa [abs_of_pos (hr0.trans_le ha.1)])
      · rw [← hP2]
        refine hPF _ ?_ ?_ <;> rw [abs_of_nonpos (by linarith [ha.2])] <;> linarith [ha.2]
    have h := angle_sub_eq isPreconnected_Icc (a := fun a => A (P a))
      (b := fun a => a - Real.arcsin (Real.sin a)) (hA.comp hP.continuousOn hm)
      (Continuous.continuousOn (by fun_prop)) (fun a ha => ?_)
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    · have h1 := hP2 (2 * π - radius)
      rw [sub_sub_cancel_left] at h1
      rw [Real.sin_two_pi_sub, Real.arcsin_neg, Real.arcsin_sin (by linarith) (by linarith)] at h
      rw [h1, h]
      ring
    · rw [hAg _ (hm a ha), wind_atAngles]
      simp
  have harcF : ∀ y ∈ Ioo 0 (2 * π), Circle.exp y ≠ 1 ∧ e (vertical 1 (Circle.exp y)) ∈ range F := by
    intro y hy
    have hne : Circle.exp y ≠ 1 := fun h => Manifold3.SphereCircle.exp_ne_exp hy.1
      (by linarith [hy.2]) (Circle.exp_zero.trans h.symm)
    exact ⟨hne, image_subset_range _ _ (hFb.superset (Or.inl
      ⟨_, ⟨⟨Circle.exp y, rfl⟩, fun h => hne (congrArg Prod.snd h)⟩, rfl⟩))⟩
  have hend : ∀ q : Fin 4, Tendsto (fun r : ℝ => e ((endChart (AngleTorus.mk 1 1)).symm
      ((r : ℂ) * Complex.exp ((directions q : ℂ) * Complex.I)))) (𝓝[>] 0)
      (𝓝 (boundaryMap (PointedMatchedCircle.Surface.markedCircle torusCircle
        (((q : ℝ) + 1 / 2) / (4 * 1 : ℕ))))) := by
    intro q
    set t := ((q : ℝ) + 1 / 2) / (4 * 1 : ℕ) with ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      have : (q : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ q.2
      rw [ht]
      constructor
      · positivity
      · rw [div_le_one (by norm_num)]
        push_cast
        linarith
    have hq : turn t = directions q := hturn.2.2.2.2 q
    have h := (hG (t, 0) ⟨ht', left_mem_Ico.2 one_pos⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨((Continuous.prodMk_right t).tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds, eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun r hr =>
          ⟨ht', hr.1.le, hr.2⟩⟩)
    rw [if_pos rfl] at h
    refine h.congr' (eventually_of_mem self_mem_nhdsWithin fun r hr => ?_)
    simp only [Function.comp, if_neg (ne_of_gt (mem_Ioi.1 hr)), hq]
    rfl
  have hray : ∀ (q : Fin 4) (r a : ℝ), (r : ℂ) * ![1, -Complex.I, -1, Complex.I] q = a * Complex.I →
      (endChart (AngleTorus.mk 1 1)).symm ((r : ℂ) * Complex.exp ((directions q : ℂ) * Complex.I)) =
        vertical 1 (Circle.exp a) := fun q r a h => by
    rw [turned_direction]
    change (AngleTorus.chart (AngleTorus.mk 1 1)).symm (rotation.symm ((r : ℂ) * rotation _)) = _
    rw [show ∀ w : ℂ, (r : ℂ) * rotation w = rotation ((r : ℂ) * w) from
      fun w => mul_left_comm _ _ _, rotation.symm_apply_apply, h, AngleTorus.chart_symm_apply]
    refine Prod.ext ?_ ?_
    · change (1 : Circle) * Circle.exp ((a : ℂ) * Complex.I).re = 1
      simp
    · change (1 : Circle) * Circle.exp ((a : ℂ) * Complex.I).im = Circle.exp a
      simp
  have hl3 : Tendsto (fun r : ℝ => e (vertical 1 (Circle.exp r))) (𝓝[>] 0) (𝓝 (P radius)) := by
    have h := (hend 3).congr fun r => congrArg e (hray 3 r r (by simp))
    have e3 : π / 4 - 2 * π * ((((3 : Fin 4) : ℕ) + 1 / 2) / (4 * 1 : ℕ)) = π / 2 - 2 * π := by
      rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]
      push_cast
      ring
    rw [SolidModel.boundaryMap_markedCircle, e3, Complex.ofReal_sub, sub_mul, Complex.exp_sub] at h
    simpa [Complex.exp_pi_div_two_mul_I, Complex.exp_two_pi_mul_I] using h
  have hl1 : Tendsto (fun r : ℝ => e (vertical 1 (Circle.exp (-r)))) (𝓝[>] 0)
      (𝓝 (P (-radius))) := by
    have h := (hend 1).congr fun r => congrArg e (hray 1 r (-r) (by simp))
    have e1 : π / 4 - 2 * π * ((((1 : Fin 4) : ℕ) + 1 / 2) / (4 * 1 : ℕ)) = -(π / 2) := by
      rw [show ((1 : Fin 4) : ℕ) = 1 from rfl]
      push_cast
      ring
    rw [SolidModel.boundaryMap_markedCircle, e1, Complex.ofReal_neg, neg_mul, Complex.exp_neg] at h
    simpa [P, Complex.exp_pi_div_two_mul_I] using h
  have hpi : π ∈ Ioo 0 (2 * π) := ⟨Real.pi_pos, by linarith⟩
  have hne : ∀ y ∈ Ioo 0 (2 * π), vertical 1 (Circle.exp y) ≠ AngleTorus.mk 1 1 := fun y hy h =>
    (harcF y hy).1 (congrArg Prod.snd h)
  have hA' : ∀ y ∈ Ioo 0 (2 * π), A (e (vertical 1 (Circle.exp y))) =
      A (e (vertical 1 (Circle.exp π))) + (L (0, y) - L (0, π)) := fun y hy => by
    have h := angle_sub_eq isPreconnected_Ioo (a := fun y => A (e (vertical 1 (Circle.exp y))))
      (b := fun y => L (0, y)) (hA.comp (fun y hy => (ContinuousAt.comp
        (f := fun y : ℝ => vertical 1 (Circle.exp y)) (hc _ (hne y hy))
        ((isEmbedding_circles _).2.continuous.comp Circle.exp.continuous).continuousAt
          ).continuousWithinAt) fun y hy => (harcF y hy).2)
      (hL.comp (Continuous.prodMk_right 0)).continuousOn (fun y hy => ?_) hpi hy
    · linarith
    · rw [hAg _ (harcF y hy).2, hLg]
      simp only [Function.comp, Circle.exp_zero]
      exact (if_neg (hne y hy)).symm
  have hL0 : ∀ {f : ℝ → ℝ} {b : ℝ}, Tendsto f (𝓝[>] 0) (𝓝 b) → Tendsto (fun r =>
      A (e (vertical 1 (Circle.exp π))) + (L (0, f r) - L (0, π))) (𝓝[>] 0)
      (𝓝 (A (e (vertical 1 (Circle.exp π))) + (L (0, b) - L (0, π)))) := fun {f b} hf =>
    ((((hL.comp (Continuous.prodMk_right 0)).tendsto b).comp hf).sub_const _).const_add _
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (2 * π) := Ioo_mem_nhdsGT (by linarith)
  have h3 := tendsto_nhds_unique (((hA _ (hPF radius (le_abs_self _) (by
    rw [abs_of_pos hr0]; linarith))).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hl3, hev.mono fun r hr => (harcF r hr).2⟩)).congr' (hev.mono fun r hr => hA' r hr))
        (hL0 (tendsto_id.mono_left nhdsWithin_le_nhds))
  have hflip : ∀ r ∈ Ioo 0 (2 * π), 2 * π - r ∈ Ioo 0 (2 * π) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hl1' := hl1.congr (f₂ := fun r => e (vertical 1 (Circle.exp (2 * π - r)))) fun r => by
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_two_pi, one_mul]
  have h1 := tendsto_nhds_unique (((hA _ (hPF (-radius) (by rw [abs_neg]; exact le_abs_self _) (by
    rw [abs_neg, abs_of_pos hr0]; linarith))).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hl1', hev.mono fun r hr => (harcF _ (hflip r hr)).2⟩)).congr'
        (hev.mono fun r hr => hA' _ (hflip r hr)))
        (hL0 (f := fun r => 2 * π - r) (b := 2 * π) (by
          have := ((continuous_const.sub continuous_id).tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds (s := Ioi 0)) (f := fun r : ℝ => 2 * π - r)
          simpa using this))
  rw [hβ0] at h1
  linarith

end BorderedFloer.AnalyticDiagramTest
