/-
The turned legs and the coupons of an upright position on the screen.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LayerMates
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.StemLegs

/-!
# The turned legs on the screen

Outside the small ball of a turning a leg stays on its straight ray, short of the face of the
tetrahedron.  So the coupon of a layer, its old leg and its other legs up to `19 / 20` are over the
flat part of the plane, at the threshold of the coupons and clear of the bends of the faces: in the
ray frame they are seen on the screen, in a band of times above the middle one.

## Main results

* `FurtherProofs.Orbifold.layerTime_band`: the band of the times of the screen.
* `FurtherProofs.Orbifold.eventually_turnedLeg`: coupons and legs on the screen.
* `FurtherProofs.Orbifold.eventually_turnedLeg_place`: the old and the fresh legs stay near the
  place of their triangle.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.DualModel (openTetrahedron leg)
open DefectTQFT.SurgeryHQFT.OpenBook hiding leg
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale openHexagon)
open TangleB (spaceEquiv)
open Canon.HandlebodyProfile (edge edge_pos)
open Canon.StandardSurface (sign)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-! ### A turned leg -/

section Turning

variable {above i : Bool} {K r lam : ℝ} {R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- In the open ball of the turning its values are small: where they are not, the coupon would be
the screen of the pole. -/
theorem norm_le_of_lt_ball (h : IsCrossingTwist above i K r lam R) {p : ℝ × ℝ × ℝ}
    (hp : ‖spaceEquiv p‖ < 17 / 40) : ‖R p‖ ≤ r := by
  by_contra! hlt
  set U := {x : ℝ × ℝ × ℝ | ‖spaceEquiv x‖ < 17 / 40 ∧ r < ‖R x‖}
  have hU : IsOpen U :=
    (isOpen_lt spaceEquiv.continuous.norm continuous_const).inter
      (isOpen_lt continuous_const h.contDiff.continuous.norm)
  have hf : ∀ x ∈ U, x.1 ≠ x.2.1 →
      (outward above * (x.1 + x.2.1) - x.2.2) / 2 = outward i * (x.1 + x.2.1) := by
    intro x ⟨hx, hr⟩ hD
    obtain ⟨c, hc, e⟩ := h.radial x hr.le
    have e' := h.coupon x hx.le
    rw [e, map_smul, poleChart_apply, couponChart_apply] at e'
    simp only [poleScreen, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at e'
    obtain ⟨e₁, e₂, -⟩ := e'
    rw [mul_right_cancel₀ (sub_ne_zero.2 hD) e₁] at e₂ hc
    exact mul_left_cancel₀ hc.ne' e₂
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p ⟨hp, hlt⟩
  obtain ⟨s, hs, hsε, hne⟩ : ∃ s, 0 < s ∧ s < ε ∧ p.1 + s ≠ p.2.1 := by
    by_cases h₁ : p.1 + ε / 4 = p.2.1
    · exact ⟨ε / 3, by linarith, by linarith, fun h₂ => by linarith⟩
    · exact ⟨ε / 4, by linarith, by linarith, h₁⟩
  have hmem : ∀ u ∈ Icc 0 (ε / 4), (p.1 + s, p.2.1, p.2.2 + u) ∈ U := fun u hu => hball (by
    simp [dist_eq_norm, Prod.norm_def, abs_of_pos hs, hsε, hε, abs_of_nonneg hu.1]
    linarith [hu.2])
  have h₀ := hf _ (hmem 0 ⟨le_rfl, by linarith⟩) hne
  have h₁ := hf _ (hmem (ε / 4) ⟨by linarith, le_rfl⟩) hne
  simp only at h₀ h₁
  linarith

/-- **A turned leg is small or on its ray.** -/
theorem norm_le_or_on_ray (h : IsUprightTwist above i K r lam R) (j : Fin 4) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖R (leg j t)‖ ≤ r ∨
      1 / 4 < legDistance t ∧ ∃ s : ℝ, 0 < s ∧ R (leg j t) = s • rayDir j := by
  rcases le_or_gt (legDistance t) (3 / 10) with hζ | hζ
  · exact .inl (norm_le_of_lt_ball h.toIsCrossingTwist (norm_leg_lt j ht hζ))
  refine (le_or_gt ‖R (leg j t)‖ r).imp_right fun hr => ⟨by linarith, ?_⟩
  obtain ⟨c, hc, e⟩ := h.radial _ hr.le
  refine ⟨c * legDistance t, mul_pos hc (by linarith), ?_⟩
  rw [e, mul_smul, rayDir, leg_eq_ray j ht (by linarith)]

/-- **On its ray a turned leg is short of the face**, and it is fixed from `19 / 20` on. -/
theorem ray_le (h : IsUprightTwist above i K r lam R) (hR : Injective R) (j : Fin 4) {t : ℝ}
    (hζ : 1 / 4 ≤ legDistance t) (ht : 0 ≤ t) {s : ℝ} (hs : 0 < s)
    (e : R (leg j t) = s • rayDir j) : s ≤ max (legDistance t) (63 / 200) := by
  rcases le_or_gt (89 / 200) ‖spaceEquiv (s • rayDir j)‖ with hf | hf
  · have e' : s • rayDir j = legDistance t • rayDir j :=
      (hR (e.trans (h.fixed _ hf).symm)).symm.trans (leg_eq_ray j ht hζ)
    have hne : rayDir j ≠ 0 := by
      fin_cases j <;> simp [rayDir, DualModel.isUpper, DualModel.side]
    rw [smul_left_injective ℝ hne e']
    exact le_max_left _ _
  · rw [map_smul, norm_smul, norm_rayDir, Real.norm_of_nonneg hs.le] at hf
    have h₂ : 1413 / 1000 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    exact le_max_of_le_right (by nlinarith)

/-- From `19 / 20` on the legs are fixed. -/
theorem eq_leg_of_le (h : IsUprightTwist above i K r lam R) (j : Fin 4) {t : ℝ}
    (ht : 19 / 20 ≤ t) : R (leg j t) = leg j t := by
  have hζ : 383 / 1200 ≤ legDistance t := by simp only [legDistance]; linarith
  refine h.fixed _ ?_
  rw [show leg j t = legDistance t • rayDir j from leg_eq_ray j (by linarith) (by linarith),
    map_smul, norm_smul, norm_rayDir, Real.norm_of_nonneg (by linarith)]
  have h₂ : 1413 / 1000 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  nlinarith

end Turning

variable {g : ℕ}

/-- The directions of the legs of a triangle on its screen. -/
theorem layerScreen_rayDir (x : RegionIndex g) :
    layerScreen (regionAbove x) (rayDir (oldLeg x)) = (outward (regionAbove x), 0, 1 / 4) ∧
      layerScreen (regionAbove x) (rayDir (freshLeg x)) =
        (outward (regionAbove x), 0, -(3 / 4)) ∧
      ∀ right, layerScreen (regionAbove x) (rayDir (sideLeg x right)) =
        (-outward (regionAbove x), outward right, 1 / 4) := by
  have hi : ∀ b : Bool, freshPosition (!b) (poleIdx b) = (bif b then 2 else 1) ∧
      oldPosition (!b) (poleIdx b) = (bif b then 3 else 0) ∧
      ∀ right, liftPosition (poleIdx b) (bif right then leftIdx b else rightIdx b) =
        (bif b then bif right then 0 else 1 else bif right then 2 else 3) := by decide
  simp only [oldLeg, freshLeg, sideLeg, (hi _).1, (hi _).2.1, (hi _).2.2]
  refine ⟨?_, ?_, fun right => ?_⟩ <;> cases regionAbove x <;>
    first
    | (cases right <;>
        simp [layerScreen_apply, rayDir, DualModel.isUpper, DualModel.side, outward] <;>
        norm_num)
    | (simp [layerScreen_apply, rayDir, DualModel.isUpper, DualModel.side, outward] <;> norm_num)

/-- The direction of each leg in the bounds that the screen needs. -/
theorem layerScreen_rayDir_bounds (x : RegionIndex g) (j : Fin 4) :
    let q := layerScreen (regionAbove x) (rayDir j)
    |outward (regionAbove x) * q.1| ≤ 1 ∧ |q.2.1| ≤ 1 ∧ q.2.2 ∈ Icc (-(3 / 4) : ℝ) (1 / 4) ∧
      (q.2.2 = -(3 / 4) ∨ q.2.2 = 1 / 4) ∧
      2 * |q.2.1| ≤ 1 - outward (regionAbove x) * q.1 := by
  obtain ⟨e₁, e₂, e₃⟩ := layerScreen_rayDir x
  rcases leg_old_fresh_or_side x j with rfl | rfl | ⟨right, rfl⟩
  · rw [e₁]; cases regionAbove x <;> norm_num [outward]
  · rw [e₂]; cases regionAbove x <;> norm_num [outward]
  · rw [e₃]; cases regionAbove x <;> cases right <;> norm_num [outward]

variable {N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {A : RegionCollar hδ hK} {Ks ε η r₀ : ℝ}

namespace LayerPosition

variable (P : LayerPosition A N Ks ε η r₀)

/-- **A turned leg on the screen**: small, or a point of its straight ray short of the face. -/
theorem screen_leg (hr : r₀ ≤ 1 / 100) (x : RegionIndex g) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let q := layerScreen (regionAbove x) (P.twist x (leg j t))
    (|q.1| ≤ 1 / 50 ∧ |q.2.1| ≤ 1 / 50 ∧ |q.2.2| ≤ 1 / 50) ∨
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 3 ∧ (t < 1 → s < 1 / 3) ∧ (t ≤ 19 / 20 → s ≤ 383 / 1200) ∧
        q = s • layerScreen (regionAbove x) (rayDir j) := by
  intro q
  rcases norm_le_or_on_ray (P.isTwist x) j ht.1 with h | ⟨hζ, s, hs, e⟩
  · obtain ⟨h₁, h₂, h₃⟩ := abs_layerScreen_le (regionAbove x) (P.twist x (leg j t))
    exact .inl ⟨h₁.trans (by linarith), h₂.trans (by linarith), h₃.trans (by linarith)⟩
  have hb := ray_le (P.isTwist x) (P.twist x).injective j hζ.le ht.1 hs e
  refine .inr ⟨s, hs, ?_, fun h => ?_, fun h => ?_, by simp only [q, e, map_smul]⟩
  all_goals simp only [legDistance] at hb
  · exact hb.trans (max_le (by linarith [ht.2]) (by norm_num))
  · exact hb.trans_lt (max_lt (by linarith) (by norm_num))
  · exact hb.trans (max_le (by linarith) (by norm_num))

/-- **Off the faces the position is the turning in the chart.** -/
theorem eventually_map_chart (x : RegionIndex g) (c : Bool) {p₀ : ℝ × ℝ × ℝ}
    (hp₀ : p₀ ∈ openTetrahedron)
    (h : ‖spaceEquiv p₀‖ < 89 / 200 ∨
      P.straight =ᶠ[𝓝 ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p₀)] id) :
    ∀ᶠ p in 𝓝 p₀, p ∈ openTetrahedron ∧
      P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p) =
        (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) (P.twist x p) := by
  set T := doubleCollar hδ hK
  have hopen := DualModel.isOpen_openTetrahedron.mem_nhds hp₀
  suffices hs : ∀ᶠ p in 𝓝 p₀, P.straight (T.chart (layerTetrahedron hδ hK x c) (P.twist x p)) =
      T.chart (layerTetrahedron hδ hK x c) (P.twist x p) by
    filter_upwards [hs, hopen] with p hp hpo
    have hout : T.chart (layerTetrahedron hδ hK x c) p ∉ roofPart hδ hK := by
      intro hm
      rw [roofPart, ← cellPart_isCollarCore hδ hK] at hm
      exact layerTetrahedron_notCore hδ hK x c (mem_of_chart_mem_cellPart _ hpo hm)
    refine ⟨hpo, ?_⟩
    rw [(P.inner_off _ hout).1,
      P.inner_chart x c _ (TetraSystem.openTetrahedron_mem_stdSimplex hpo), hp]
  rcases lt_or_ge ‖spaceEquiv p₀‖ (89 / 200) with hlt | hge
  · filter_upwards [spaceEquiv.continuous.norm.continuousAt.eventually (eventually_lt_nhds hlt)]
      with p hp using P.straight_twist x c p hp.le
  · have hfix : P.twist x p₀ = p₀ := (P.isTwist x).fixed _ hge
    have hc : ContinuousAt (fun p => T.chart (layerTetrahedron hδ hK x c) (P.twist x p)) p₀ :=
      ((T.continuousOn_chart _).continuousAt (mem_of_superset
        (DualModel.isOpen_openTetrahedron.mem_nhds (P.twist_mem x _ hp₀))
          fun p hp => TetraSystem.openTetrahedron_mem_stdSimplex hp)).comp
        (P.twist x).continuous.continuousAt
    have h' := h.resolve_left hge.not_gt
    rw [ContinuousAt, hfix] at hc
    exact hc.eventually h'

/-- Near a point of the coupon or of a straight part of a leg the position is the turning in the
chart. -/
theorem eventually_map_leg (hη : η ≤ 1 / 25) (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (h : j = oldLeg x ∨ t ≤ 19 / 20) :
    ∀ᶠ p in 𝓝 (leg j t), p ∈ openTetrahedron ∧
      P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p) =
        (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) (P.twist x p) := by
  refine P.eventually_map_chart x c (DualModel.leg_mem_openTetrahedron j ht) (.inr ?_)
  rcases h with rfl | h
  · exact P.straight_coreLeg (layerTetrahedron hδ hK x c, oldLeg x)
      (.inr (mate_oldLeg_freshLeg x c).1) t ⟨ht.1, ht.2.le⟩
  · exact P.straight_legPoint (layerTetrahedron hδ hK x c, j) t
      ⟨ht.1, by linarith [P.legLength_mem.2.1]⟩

/-- The old leg is met at its face straight. -/
theorem legPlace_old_one (hη : η ≤ 1 / 25) (x : RegionIndex g) (c : Bool) :
    P.legPlace (layerTetrahedron hδ hK x c, oldLeg x) 1 =
      (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) (leg (oldLeg x) 1) := by
  set T := doubleCollar hδ hK
  set a := (layerTetrahedron hδ hK x c, oldLeg x)
  have hmaps : MapsTo (leg (oldLeg x)) (Icc (19 / 20) 1)
      {p | DualModel.bary p ∈ stdSimplex ℝ (Fin 4)} := fun s hs => by
    rcases hs.2.lt_or_eq with h | rfl
    · exact TetraSystem.openTetrahedron_mem_stdSimplex
        (DualModel.leg_mem_openTetrahedron _ ⟨by linarith [hs.1], h⟩)
    · exact (TetraSystem.exists_piece_coords (.inr ⟨oldLeg x, rfl⟩)).1
  have hcont : ContinuousOn (T.legPoint a) (Icc (19 / 20) 1) :=
    (T.continuousOn_chart _).comp (DualModel.contDiff_leg _).continuous.continuousOn hmaps
  have heq : EqOn (P.map ∘ T.legPoint a) (T.legPoint a) (Ico (19 / 20) 1) := fun s hs => by
    have h := (P.eventually_map_leg hη x c (oldLeg x) ⟨by linarith [hs.1], hs.2⟩
      (.inl rfl)).self_of_nhds.2
    rwa [eq_leg_of_le (P.isTwist x) _ hs.1] at h
  rw [P.legPlace_of_le a le_rfl]
  exact heq.of_subset_closure (P.map.continuous.comp_continuousOn hcont) hcont Ico_subset_Icc_self
    (closure_Ico (by norm_num)).ge (right_mem_Icc.2 (by norm_num))

end LayerPosition

variable {d w₁ w₂ σ : ℝ}

/-! ### The times -/

/-- A height above the threshold of the coupons goes above one half. -/
theorem LayerSeparation.half_lt_height {P : LayerPosition A N Ks ε η r₀}
    (S : LayerSeparation P d w₁ w₂ σ) (hd : 0 < d) {p : (atomSurface g).surface.carrier}
    (hp : S.threshold p = 5 / 6 - d) {h : ℝ} (hh : h ∈ Icc (5 / 6 : ℝ) 1) :
    1 / 2 < S.height (5 / 6 - d) h ∧ S.height (5 / 6 - d) h ≤ 1 ∧
      (h < 1 → S.height (5 / 6 - d) h < 1) := by
  obtain ⟨-, hpos, hhalf, -, hone⟩ := S.height_smooth p
  rw [hp] at hpos hhalf hone
  have hmono := strictMono_of_deriv_pos hpos
  exact ⟨hhalf ▸ hmono (by linarith [hh.1]), hone ▸ hmono.monotone hh.2,
    fun h₁ => hone ▸ hmono h₁⟩

/-- **The band of the times of the screen**: it is above the time of the height one half, and
short of the end but for the new vertex. -/
theorem layerTime_band {P : LayerPosition A N Ks ε η r₀} (S : LayerSeparation P d w₁ w₂ σ)
    (hd : 0 < d) (hθ : ∃ p, S.threshold p = 5 / 6 - d) {μ : ℝ} {cl : ℝ → ℝ}
    (hc : IsBandLevel g μ cl) (c : Bool) :
    let τ := layerTime (S.height (5 / 6 - d)) cl c
    (∀ W ∈ Icc (-(1 / 4) : ℝ) (1 / 12), ContDiffAt ℝ ∞ τ W ∧ outward c * deriv τ W < 0 ∧
      √(edge - cl (1 / 2)) / (2 * √edge) < sheetTime c (τ W) ∧
      (-(1 / 4) < W → sheetTime c (τ W) < 1 / 2)) ∧
    sheetTime c (τ (-(1 / 4))) = 1 / 2 := by
  intro τ
  obtain ⟨p, hp⟩ := hθ
  obtain ⟨hf, hpos, -, -, hone⟩ := S.height_smooth p
  rw [hp] at hf hpos hone
  set f := S.height (5 / 6 - d)
  have hse : 0 < √edge := Real.sqrt_pos.2 edge_pos
  have hsign : sign c = outward c := by cases c <;> simp [sign, outward]
  have htime : ∀ W, sheetTime c (τ W) = √(edge - cl (f (7 / 8 - W / 2))) / (2 * √edge) :=
      fun W => by
    simp only [sheetTime, τ, layerTime, hsign, add_sub_cancel_left]
    cases c <;> simp [f, outward, neg_div]
  refine ⟨fun W hW => ?_, ?_⟩
  · have harg : 7 / 8 - W / 2 ∈ Icc (5 / 6 : ℝ) 1 := ⟨by linarith [hW.2], by linarith [hW.1]⟩
    obtain ⟨h₁, h₂, h₃⟩ := S.half_lt_height hd hp harg
    have hI : f (7 / 8 - W / 2) ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) h₁.le, h₂⟩
    obtain ⟨D, hD, hneg⟩ := exists_hasDerivAt_layerTime hc c
      ((hf.differentiable (by simp) _).hasDerivAt) (hpos _) hI
    refine ⟨contDiffAt_layerTime hc c hf.contDiffAt hI, by rwa [hD.deriv, ← hsign], ?_,
      fun hW' => ?_⟩
    · rw [htime]
      gcongr
      · exact sub_nonneg.2 (hc.lt_edge ⟨by norm_num, by norm_num⟩).le
      · linarith [hc.strictAntiOn ⟨by norm_num, by norm_num⟩ hI h₁]
    · have hlt : f (7 / 8 - W / 2) < 1 := h₃ (by linarith)
      have hcl : 0 < cl (f (7 / 8 - W / 2)) :=
        hc.one ▸ hc.strictAntiOn hI (right_mem_Icc.2 zero_le_one) hlt
      rw [htime, div_lt_iff₀ (by positivity)]
      have : √(edge - cl (f (7 / 8 - W / 2))) < √edge :=
        Real.sqrt_lt_sqrt (sub_nonneg.2 (hc.lt_edge hI).le) (by linarith)
      linarith
  · rw [htime, show (7 / 8 : ℝ) - -(1 / 4) / 2 = 1 by norm_num, hone, hc.one, sub_zero]
    field_simp

/-! ### Flat screens -/

/-- **Points over the flat part at the threshold of the coupons are on the screen**, for a large
exponent: outwards the depth is between `-8 / 25` and `19 / 50` and not beyond the roofs, and the
ends keep a weight. -/
theorem eventually_frameRead_flat (g : ℕ) :
    ∀ᶠ N in atTop, ∀ {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
        {hδ : IsRegionPattern g δ}
        {hK : IsRegionChart (reference_le g) δ (referenceChart g N)},
      (∀ x q, δ x q = referenceTriangle g N x q) →
      ∀ {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ} {P : LayerPosition A N Ks ε η r₀}
        (S : LayerSeparation P d w₁ w₂ σ), 33 / 50 ≤ w₁ →
      ∀ {R : ℝ → ℝ × ℝ → ℝ × ℝ},
        (∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
          ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w))) →
      ∀ {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) (x : RegionIndex g) (c : Bool)
        (p : ℝ × ℝ × ℝ), DualModel.bary p ∈ stdSimplex ℝ (Fin 4) →
        let D := outward (regionAbove x) * (layerScreen (regionAbove x) p).1;
        -(8 / 25) < D → D < 19 / 50 → D < 1 / 3 + 10 * d →
        |(layerScreen (regionAbove x) p).2.1| < (1 + D) / 2 - 1 / 50 →
        let z := (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p
        S.threshold (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 = 5 / 6 - d ∧
          ((BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move z)).1 : ℝ) =
            S.height (5 / 6 - d) (7 / 8 - (layerScreen (regionAbove x) p).2.2 / 2) ∧
          frameRead N (R 1) hc (S.move z) =
            screenPoint x (layerTime (S.height (5 / 6 - d)) cl c)
              (layerScreen (regionAbove x) p) := by
  filter_upwards [eventually_flat_foot g (show (0 : ℝ) < 1 / 100 by norm_num)] with N hflat δ hδ hK
    hN A Ks ε η r₀ d w₁ w₂ σ P S hw₁ R hR μ cl hc x c p hp D h₁ h₂ h₃ hP z
  obtain ⟨e₁, e₂⟩ := cylinderDiffeomorph_layerChart (T := doubleCollar hδ hK) hδ hK hN
    (cell_layerTetrahedron hδ hK x c) hp
  obtain ⟨hpole, hleft, hright⟩ := collapse_layerScreen (regionAbove x) hp
  have hθ : S.threshold (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 = 5 / 6 - d := by
    refine S.threshold_eq _ (regionAbove x) ?_
    rw [e₂, ← hN, ← doublePattern_tri hδ hK, doublePattern_cornerWeight, if_pos rfl, hpole]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hθ, by rw [S.move_height, hθ, e₁], ?_⟩
  refine S.frameRead_chart hN hR hc x c hp (hflat x p hp (by linarith) h₂.le fun e he => .inl ?_)
    (by linarith) h₂.le hθ
  obtain ⟨hP₁, hP₂⟩ := abs_lt.1 hP
  have hcases : ∀ (b : Bool) (e : Fin 3), e ≠ poleIdx b → e = leftIdx b ∨ e = rightIdx b := by
    decide
  rcases hcases _ e he with rfl | rfl
  · rw [hleft]; linarith
  · rw [hright]; linarith

/-- **Points of the screen near the coupon are at the depth of their layer.** -/
theorem screenPoint_depth (x : RegionIndex g) (τ : ℝ → ℝ) {q : ℝ × ℝ × ℝ}
    (hD : |outward (regionAbove x) * q.1| ≤ 1 / 3) (hP : |q.2.1| ≤ 1) :
    layerSide (layerOf x) * (1 / 2 - (screenPoint x τ q).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) := by
  have hσ : outward (regionAbove x) * outward (regionAbove x) = 1 := by
    cases regionAbove x <;> simp [outward]
  have hss : straightScale (g + 2) ≤ 1 / 8 := by
    rw [straightScale, div_le_div_iff₀ (by linarith [Model.one_lt_peak (g + 2)]) (by norm_num)]
    linarith [Model.one_lt_peak (g + 2)]
  have hsmall : |outward (regionAbove x) * (straightScale (g + 2) * (slitDir.im / 20) * q.2.1)| ≤
      1 / 100 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Coordinates.straightScale_pos (g + 2)),
      show |outward (regionAbove x)| = 1 by cases regionAbove x <;> simp [outward],
      show |slitDir.im / 20| = 10 / 10001 by norm_num [slitDir]]
    nlinarith [abs_nonneg q.2.1, Coordinates.straightScale_pos (g + 2)]
  rw [layerSide_layerOf, screenPoint, show outward (regionAbove x) * (1 / 2 - (1 / 2 -
      outward (regionAbove x) / 16 + q.1 / 16 -
        straightScale (g + 2) * (slitDir.im / 20) * q.2.1)) =
    1 / 16 - outward (regionAbove x) * q.1 / 16 +
      outward (regionAbove x) * (straightScale (g + 2) * (slitDir.im / 20) * q.2.1) by
      linear_combination hσ / 16]
  obtain ⟨a₁, a₂⟩ := abs_le.1 hD
  obtain ⟨b₁, b₂⟩ := abs_le.1 hsmall
  exact ⟨by linarith, by linarith⟩

/-! ### The turned legs -/

/-- **The coupons and the turned legs on the screen.** -/
theorem eventually_turnedLeg (g : ℕ) :
    ∀ᶠ N in atTop, ∀ w₁ w₂ : ℝ, 33 / 50 ≤ w₁ →
      ∀ {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {hδ : IsRegionPattern g δ}
        {hK : IsRegionChart (reference_le g) δ (referenceChart g N)},
        (∀ x q, δ x q = referenceTriangle g N x q) →
      ∀ {A : RegionCollar hδ hK} {Ks ε η r₀ d σ : ℝ} (P : LayerPosition A N Ks ε η r₀),
        η ≤ 1 / 25 → r₀ ≤ 1 / 100 →
      ∀ (S : LayerSeparation P d w₁ w₂ σ), 0 < d →
      ∀ {R : ℝ → ℝ × ℝ → ℝ × ℝ},
        (∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
          ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w))) →
      ∀ {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) (x : RegionIndex g) (c : Bool),
        let Φ := fun p => screenPoint x (layerTime (S.height (5 / 6 - d)) cl c)
          (layerScreen (regionAbove x) (P.twist x p))
        let F := fun p => frameRead N (R 1) hc
          (S.move (P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p)))
        (∀ q ∈ unitSquare, ∀ᶠ p in 𝓝 (DualModel.square q), F p = Φ p) ∧
        (∀ j, ∀ t ∈ Ico (0 : ℝ) 1, j = oldLeg x ∨ t ≤ 19 / 20 →
          (∀ᶠ p in 𝓝 (DualModel.leg j t), F p = Φ p) ∧
          S.legView (R 1) hc (layerTetrahedron hδ hK x c, j) =ᶠ[𝓝 t]
            fun s => Φ (DualModel.leg j s)) ∧
        S.legView (R 1) hc (layerTetrahedron hδ hK x c, oldLeg x) 1 =
          Φ (DualModel.leg (oldLeg x) 1) ∧
        (∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
          let q := layerScreen (regionAbove x) (P.twist x (DualModel.leg j t))
          q.2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) ∧ 0 < 1 + outward (regionAbove x) * q.1 ∧
            |q.2.1| ≤ 1 + outward (regionAbove x) * q.1 ∧
            layerSide (layerOf x) * (1 / 2 - (Φ (DualModel.leg j t)).1) ∈
              Icc (1 / 32 : ℝ) (1 / 10) ∧
            (t ≤ 19 / 20 → q.2.2 ∈ Ioo (-(1 / 4) : ℝ) (1 / 12)) ∧
            (t ≤ 19 / 20 ∨ j = oldLeg x →
              1 / 2 < S.legHeight (layerTetrahedron hδ hK x c, j) t)) ∧
        (∀ t ∈ Icc (19 / 20 : ℝ) 1,
          layerScreen (regionAbove x) (P.twist x (DualModel.leg (oldLeg x) t)) =
            (1 / 20 + 17 / 60 * t) • (outward (regionAbove x), 0, 1 / 4)) ∧
        ∀ right,
          (layerScreen (regionAbove x) (P.twist x (DualModel.leg (sideLeg x right) (19 / 20)))).2 =
            (1 / 20 + 17 / 60 * (19 / 20) : ℝ) • (outward right, (1 / 4 : ℝ)) := by
  filter_upwards [eventually_frameRead_flat g] with N hflat w₁ w₂ hw₁ δ hδ hK hN A Ks ε η r₀ d σ P
    hη hr S hd R hR μ cl hc x c Φ F
  set T := doubleCollar hδ hK
  set b := regionAbove x with hb
  have hσ : |outward b| = 1 := by cases b <;> simp [outward]
  -- the screen of a point of a leg
  have hbox : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      let q := layerScreen b (P.twist x (leg j t))
      |outward b * q.1| ≤ 1 / 3 ∧ |q.2.1| ≤ 1 / 3 ∧ q.2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) ∧
        ((t ≤ 19 / 20 ∨ j = oldLeg x) → -(8 / 25) < outward b * q.1 ∧
          |q.2.1| < (1 + outward b * q.1) / 2 - 1 / 50) ∧
        (t < 1 → q.2.2 ∈ Ioo (-(1 / 4) : ℝ) (1 / 12)) := by
    intro j t ht q
    rcases P.screen_leg hr x j ht with ⟨h₁, h₂, h₃⟩ | ⟨s, hs₀, hs₁, hs₂, hs₃, e⟩
    · have h₁' : |outward b * q.1| ≤ 1 / 50 := by rw [abs_mul, hσ, one_mul]; exact h₁
      have a₁ := abs_le.1 h₁'
      have a₃ : |q.2.2| ≤ 1 / 50 := h₃
      rw [abs_le] at a₃
      exact ⟨h₁'.trans (by norm_num), h₂.trans (by norm_num), ⟨by linarith, by linarith⟩,
        fun _ => ⟨by linarith, h₂.trans_lt (by linarith)⟩, fun _ => ⟨by linarith, by linarith⟩⟩
    · obtain ⟨hD, hP, ⟨hW₁, hW₂⟩, hW, hPD⟩ := layerScreen_rayDir_bounds x j
      set v := layerScreen b (rayDir j)
      have e' : q = s • v := e
      simp only [e', Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_left_comm (outward b),
        abs_mul, abs_of_pos hs₀, mem_Icc, mem_Ioo]
      rw [abs_mul] at hD
      refine ⟨by nlinarith [mul_nonneg (abs_nonneg (outward b)) (abs_nonneg v.1)],
        by nlinarith [abs_nonneg v.2.1], ⟨by nlinarith, by nlinarith⟩,
        fun hjt => ?_, fun h => ?_⟩
      · rcases hjt with h | rfl
        · obtain ⟨d₁, d₂⟩ := abs_le.1 ((abs_mul (outward b) v.1).trans_le hD)
          have := hs₃ h
          exact ⟨by nlinarith, by nlinarith⟩
        · have e₁ : v = (outward b, 0, 1 / 4) := (layerScreen_rayDir x).1
          have : outward b * outward b = 1 := by cases b <;> simp [outward]
          simp only [e₁, abs_zero, mul_zero, this, mul_one]
          exact ⟨by linarith, by linarith⟩
      · have := hs₂ h
        rcases hW with hW | hW <;> rw [hW] <;> constructor <;> linarith
  -- the position near a good point
  have hnear : ∀ p₀, (∀ᶠ p in 𝓝 p₀, p ∈ openTetrahedron ∧
      P.map (T.chart (layerTetrahedron hδ hK x c) p) =
        T.chart (layerTetrahedron hδ hK x c) (P.twist x p)) →
      -(8 / 25) < outward b * (layerScreen b (P.twist x p₀)).1 →
      outward b * (layerScreen b (P.twist x p₀)).1 ≤ 1 / 3 →
      |(layerScreen b (P.twist x p₀)).2.1| <
        (1 + outward b * (layerScreen b (P.twist x p₀)).1) / 2 - 1 / 50 →
      ∀ᶠ p in 𝓝 p₀, F p = Φ p := by
    intro p₀ hmap h₁ h₂ h₃
    have hq : Continuous fun p => layerScreen b (P.twist x p) :=
      (layerScreen b).continuous.comp (P.twist x).continuous
    filter_upwards [hmap,
      (isOpen_lt continuous_const (continuous_const.mul hq.fst)).mem_nhds h₁,
      (isOpen_lt (continuous_const.mul hq.fst) continuous_const).mem_nhds
        (show outward b * (layerScreen b (P.twist x p₀)).1 < min (19 / 50) (1 / 3 + 10 * d) from
          lt_min (by linarith) (by linarith)),
      (isOpen_lt hq.snd.fst.abs (((continuous_const.add (continuous_const.mul hq.fst)).div_const
        _).sub continuous_const)).mem_nhds h₃] with p ⟨hp, e⟩ a₁ a₂ a₃
    obtain ⟨a₂, a₂'⟩ := lt_min_iff.1 a₂
    show frameRead N (R 1) hc (S.move (P.map (T.chart _ p))) = _
    rw [e]
    exact (hflat hN S hw₁ hR hc x c _
      (TetraSystem.openTetrahedron_mem_stdSimplex (P.twist_mem x p hp)) a₁ a₂ a₂' a₃).2.2
  -- the legs off the faces
  have hleg : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, j = oldLeg x ∨ t ≤ 19 / 20 →
      ∀ᶠ p in 𝓝 (leg j t), F p = Φ p := by
    intro j t ht h
    obtain ⟨hD, -, -, hflat', -⟩ := hbox j t ⟨ht.1, ht.2.le⟩
    exact hnear _ (P.eventually_map_leg hη x c j ht h) (hflat' h.symm).1 (abs_le.1 hD).2
      (hflat' h.symm).2
  have hstd : DualModel.bary (leg (oldLeg x) 1) ∈ stdSimplex ℝ (Fin 4) :=
    (TetraSystem.exists_piece_coords (.inr ⟨oldLeg x, rfl⟩)).1
  have hone : P.twist x (leg (oldLeg x) 1) = leg (oldLeg x) 1 :=
    eq_leg_of_le (P.isTwist x) _ (by norm_num)
  have hend := (hbox (oldLeg x) 1 (right_mem_Icc.2 zero_le_one))
  rw [hone] at hend
  have hview := hflat hN S hw₁ hR hc x c _ hstd (hend.2.2.2.1 (.inr rfl)).1
    ((abs_le.1 hend.1).2.trans_lt (by norm_num)) ((abs_le.1 hend.1).2.trans_lt (by linarith))
    (hend.2.2.2.1 (.inr rfl)).2
  refine ⟨fun q hq => ?_, fun j t ht h => ⟨hleg j t ht h, ?_⟩, ?_, fun j t ht => ?_,
    fun t ht => ?_, fun right => ?_⟩
  · obtain ⟨Pq, W, -, -, hP, -, e⟩ := P.twist_square x q hq
    refine hnear _ (P.eventually_map_chart x c (DualModel.square_mem_openTetrahedron hq)
      (.inl ((norm_spaceEquiv_square hq).trans_lt (by norm_num)))) ?_ ?_ ?_ <;> rw [e] <;>
      simp only [mul_zero] <;> linarith
  · have hl := (DualModel.contDiff_leg j).continuous.continuousAt.eventually (hleg j t ht h)
    filter_upwards [hl, Iio_mem_nhds ht.2] with s hs hs₁
    rw [LayerSeparation.legView, P.legPlace_of_le _ hs₁.le]
    exact hs
  · simp only [Φ, hone]
    rw [LayerSeparation.legView, P.legPlace_old_one hη x c]
    exact hview.2.2
  · obtain ⟨hD, hP, hW, hgood, hW'⟩ := hbox j t ht
    have a := (abs_le.1 hD).1
    refine ⟨hW, by linarith, by linarith, screenPoint_depth x _ hD (hP.trans (by norm_num)),
      fun h => hW' (by linarith), fun h => ?_⟩
    rw [LayerSeparation.legHeight]
    rcases ht.2.lt_or_eq with ht' | rfl
    · rw [P.legPlace_of_le _ ht.2, TetraSystem.legPoint,
        (P.eventually_map_leg hη x c j ⟨ht.1, ht'⟩ h.symm).self_of_nhds.2]
      have hv := hflat hN S hw₁ hR hc x c _ (TetraSystem.openTetrahedron_mem_stdSimplex
        (P.twist_mem x _ (DualModel.leg_mem_openTetrahedron j ⟨ht.1, ht'⟩))) (hgood h).1
        ((abs_le.1 hD).2.trans_lt (by norm_num)) ((abs_le.1 hD).2.trans_lt (by linarith))
        (hgood h).2
      rw [hv.2.1]
      exact (S.half_lt_height hd hv.1 ⟨by linarith [hW.2], by linarith [hW.1]⟩).1
    · obtain rfl := h.resolve_left (by norm_num)
      rw [P.legPlace_old_one hη x c, hview.2.1]
      exact (S.half_lt_height hd hview.1
        ⟨by linarith [hend.2.2.1.2], by linarith [hend.2.2.1.1]⟩).1
  · rw [eq_leg_of_le (P.isTwist x) _ ht.1,
      show leg (oldLeg x) t = legDistance t • rayDir (oldLeg x) from
        leg_eq_ray _ (by linarith [ht.1]) (by simp only [legDistance]; linarith [ht.1]),
      map_smul, hb, (layerScreen_rayDir x).1]
    rfl
  · rw [eq_leg_of_le (P.isTwist x) _ le_rfl,
      show leg (sideLeg x right) (19 / 20) = legDistance (19 / 20) • rayDir (sideLeg x right) from
        leg_eq_ray _ (by norm_num) (by norm_num [legDistance]),
      map_smul, hb, (layerScreen_rayDir x).2.2 right]
    rfl

/-- **The old and the fresh legs stay near the place of their triangle.** -/
theorem eventually_turnedLeg_place (above i : Bool) {K ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ {lam : ℝ} {R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ},
      IsUprightTwist above i K r lam R →
      ∀ j, j = oldPosition (!above) (poleIdx above) ∨ j = freshPosition (!above) (poleIdx above) →
        ∀ t ∈ Icc (0 : ℝ) 1, let q := layerScreen above (R (DualModel.leg j t))
          |q.2.1 / (1 + outward above * q.1)| < ρ := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 8) (ρ / 4) by positivity)]
    with r ⟨hr₀, hr⟩ lam R hR j hj t ht q
  obtain ⟨hr₁, hr₂⟩ := lt_min_iff.1 hr
  rcases norm_le_or_on_ray hR j ht.1 with h | ⟨-, s, -, e⟩
  · obtain ⟨h₁, h₂, -⟩ := abs_layerScreen_le above (R (leg j t))
    have hden : 3 / 4 ≤ 1 + outward above * q.1 := by
      have : |outward above * q.1| ≤ 1 / 4 := by
        rw [abs_mul, show |outward above| = 1 by cases above <;> simp [outward], one_mul]
        exact h₁.trans (by linarith)
      linarith [(abs_le.1 this).1]
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + outward above * q.1 by linarith),
      div_lt_iff₀ (by linarith)]
    calc |q.2.1| ≤ 2 * r := h₂.trans (by linarith)
      _ < ρ * (3 / 4) := by linarith
      _ ≤ ρ * (1 + outward above * q.1) := by gcongr
  · have hi : ∀ b : Bool, freshPosition (!b) (poleIdx b) = (bif b then 2 else 1) ∧
        oldPosition (!b) (poleIdx b) = (bif b then 3 else 0) := by decide
    have hzero : q.2.1 = 0 := by
      simp only [q, e, map_smul, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      refine mul_eq_zero_of_right _ ?_
      rcases hj with rfl | rfl <;> simp only [(hi _).1, (hi _).2] <;> cases above <;>
        simp [layerScreen_apply, rayDir, DualModel.isUpper, DualModel.side, outward]
    rw [hzero, zero_div, abs_zero]
    exact hρ

end FurtherProofs.Orbifold

end
