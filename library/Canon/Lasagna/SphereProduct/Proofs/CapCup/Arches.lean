/-
Deaths below births along arches of any profile.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Pictures
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Folds
import Canon.Lemmas.Analysis.ReparamGluing

/-!
# Arches

An arch is an arc in a picture of depth `2` which comes up to both sides from its middle to the
top, with any even profile of levels.  A death along an arch upside down, a birth along an arch
above it and the other parallels standing make a picture, and its map does not depend on the
profiles: the arcs of a layer have parameters in which they agree with the arches near the ends.

## Main definitions and results

* `FoamCat.KirbyColour.IsArch f`: the profile of an arch; `archPlace`, its place.
* `FoamCat.KirbyColour.archCurve i j f`: the death below the birth.
* `FoamCat.KirbyColour.exists_isPlanar_arch`: its map is the birth after the death.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Filter
open Lasagna (copyRadius)
open Lasagna.Shape

noncomputable section

namespace FoamCat.KirbyColour

/-- **A symmetric change of the parameter** with a given germ at `0`. -/
theorem exists_symmetric_parameterChange {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (h0 : a 0 = 0)
    (hd : 0 < deriv a 0) :
    ∃ φ, IsParameterChange φ ∧ (∀ u, φ (1 - u) = 1 - φ u) ∧ φ =ᶠ[𝓝 0] a := by
  have hr : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ u, HasDerivAt (fun v => 1 - g (1 - v))
      (deriv g (1 - u)) u := fun {g} hg u => hasDerivAt_revParam (hg.differentiable (by simp)) u
  obtain ⟨φ, hφ, hpos, e0, e1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    (ψ₀ := a) (ψ₁ := fun u => 1 - a (1 - u)) zero_lt_one
    (Eventually.of_forall fun _ => ha.contDiffAt)
    (Eventually.of_forall fun _ => (contDiff_const.sub
      (ha.comp (contDiff_const.sub contDiff_id))).contDiffAt) (by norm_num [h0]) hd
    (by rw [(hr ha 1).deriv, sub_self]; exact hd)
  have hφ0 : φ 0 = 0 := e0.self_of_nhds.trans h0
  have hφ1 : φ 1 = 1 := e1.self_of_nhds.trans (by norm_num [h0])
  have hd' : ∀ u, HasDerivAt (fun v => (φ v + (1 - φ (1 - v))) / 2)
      ((deriv φ u + deriv φ (1 - u)) / 2) u := fun u =>
    ((hφ.differentiable (by simp) u).hasDerivAt.add (hr hφ u)).div_const 2
  refine ⟨fun u => (φ u + (1 - φ (1 - u))) / 2, ⟨(hφ.add (contDiff_const.sub
    (hφ.comp (contDiff_const.sub contDiff_id)))).div_const 2, fun u => ?_, by norm_num [hφ0, hφ1],
    by norm_num [hφ0, hφ1]⟩, fun u => by simp only [sub_sub_cancel]; ring, ?_⟩
  · rw [(hd' u).deriv]
    exact half_pos (add_pos (hpos _) (hpos _))
  · have ht : Tendsto (fun u : ℝ => 1 - u) (𝓝 0) (𝓝 1) :=
      (continuous_const.sub continuous_id).tendsto' 0 1 (sub_zero 1)
    filter_upwards [e0, ht.eventually e1] with u h h'
    simp only [h, h', sub_sub_cancel, add_self_div_two]

variable {n : ℕ} {m m' : Fin n → ℕ} {i : Fin n} {j : ℕ}

/-- A family of immersed curves with the ends of a plane path is a plane path. -/
theorem IsPlanarPath.congr_ends {κ : Type} {comp : κ → Fin n} {d : ℝ} {c c' : κ → ℝ → ℝ × ℝ}
    (h : IsPlanarPath d m m' comp c) (hs : ∀ α, ContDiff ℝ ∞ (c' α))
    (he : ∀ α, ∀ u : ℝ, u = 0 ∨ u = 1 → c' α =ᶠ[𝓝 u] c α)
    (hI : ∀ α, ∀ u ∈ Ioo (0 : ℝ) 1, (c' α u).1 ∈ Ioo 0 d)
    (hne : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, deriv (c' α) u ≠ 0) : IsPlanarPath d m m' comp c' := by
  have hv : ∀ α, ∀ u : ℝ, u = 0 ∨ u = 1 → c' α u = c α u := fun α u hu => (he α u hu).self_of_nhds
  refine ⟨hs, fun α u hu => ?_, hI, hne, fun α u hu => ?_, fun a => ?_, fun a => ?_⟩
  · by_cases hu' : u = 0 ∨ u = 1
    · rw [hv α u hu']
      exact h.mem_Icc α u hu
    · rw [not_or] at hu'
      exact Ioo_subset_Icc_self (hI α u ⟨hu.1.lt_of_ne' hu'.1, hu.2.lt_of_ne hu'.2⟩)
  · rw [hv α u hu, (he α u hu).deriv_eq]
    exact h.exists_end α u hu
  · obtain ⟨α, u, hu, ha, e⟩ := h.exists_inner a
    exact ⟨α, u, hu, ha, (hv α u hu).trans e⟩
  · obtain ⟨α, u, hu, ha, e⟩ := h.exists_outer a
    exact ⟨α, u, hu, ha, (hv α u hu).trans e⟩

theorem arcParam_eq (j : ℕ) (u : ℝ) : arcParam j u = parallelSign (j + 1) * (2 * u - 1) := by
  rw [arcParam, orient]; ring

/-- **The profile of an arch**: a level, even in the parameter, that rises to `2`. -/
structure IsArch (f : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  even : ∀ w, f (-w) = f w
  pos : 0 < f 0
  map_one : f 1 = 2
  deriv_pos : ∀ w ∈ Ioc (0 : ℝ) 1, 0 < deriv f w

/-- The place along an arch, which rests near its ends. -/
def archPlace (j : ℕ) (w : ℝ) : ℝ :=
  copyRadius j + (copyRadius (j + 1) - copyRadius j) * foldTime false ((1 + w) / 2)

/-- A death and a birth with the profiles `f true` and `f false`, beside standing parallels. -/
def archCurve (i : Fin n) (j : ℕ) (f : Bool → ℝ → ℝ) : Parallel m ⊕ Bool → ℝ → ℝ × ℝ
  | .inl a => straightCurve 2 (newParallel i j a)
  | .inr false => riseCurve j (f false) (archPlace j)
  | .inr true => flipCurve 2 (riseCurve j (f true) (archPlace j))

theorem contDiff_archPlace (j : ℕ) : ContDiff ℝ ∞ (archPlace j) :=
  contDiff_const.add (contDiff_const.mul ((contDiff_foldTime false).comp
    ((contDiff_const.add contDiff_id).div_const 2)))

theorem archPlace_of_le (j : ℕ) {w : ℝ} (hw : w ≤ -(1 / 3)) : archPlace j w = copyRadius j := by
  rw [archPlace, foldTime_of_le false (by linarith)]
  simp

theorem archPlace_of_ge (j : ℕ) {w : ℝ} (hw : 1 / 3 ≤ w) : archPlace j w = copyRadius (j + 1) := by
  rw [archPlace, foldTime_of_ge false (by linarith)]
  simp

theorem archPlace_mem (j : ℕ) (w : ℝ) :
    archPlace j w ∈ Icc (copyRadius j) (copyRadius (j + 1)) := by
  have h := copyRadius_lt_succ j
  obtain ⟨h0, h1⟩ := foldTime_mem false ((1 + w) / 2)
  constructor <;> simp only [archPlace] <;> nlinarith

/-- In its middle an arch moves on to its other end. -/
theorem deriv_archPlace_zero_pos (j : ℕ) : 0 < deriv (archPlace j) 0 := by
  have h := copyRadius_lt_succ j
  have h1 : HasDerivAt (fun w : ℝ => (1 + w) / 2) (1 / 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).div_const 2
  have h2 : HasDerivAt (archPlace j) ((copyRadius (j + 1) - copyRadius j) * (6 * (1 / 2))) 0 :=
    ((HasDerivAt.comp_of_eq (0 : ℝ) (hasDerivAt_foldTime_half false) h1
      (by norm_num)).const_mul _).const_add _
  rw [h2.deriv]
  linarith

namespace IsArch

variable {f : ℝ → ℝ} (hf : IsArch f)

include hf

theorem deriv_neg (w : ℝ) : deriv f (-w) = -deriv f w := by
  have h : f = fun v => f (-v) := funext fun v => (hf.even v).symm
  conv_rhs => rw [h, deriv_comp_neg, neg_neg]

theorem strictMonoOn : StrictMonoOn f (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf.contDiff.continuous.continuousOn fun w hw => by
    rw [interior_Icc] at hw
    exact hf.deriv_pos w ⟨hw.1, hw.2.le⟩

theorem map_abs (w : ℝ) : f |w| = f w := by
  rcases abs_choice w with h | h <;> rw [h]
  exact hf.even w

theorem isUpward_right {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    IsUpward (deriv f w, deriv (archPlace j) w) := by
  rcases hw.1.eq_or_lt with rfl | h
  · refine .inr ⟨?_, deriv_archPlace_zero_pos j⟩
    have := hf.deriv_neg 0
    rw [neg_zero] at this
    show deriv f 0 = 0
    linarith
  · exact .inl (hf.deriv_pos w ⟨h, hw.2⟩)

theorem isUpward_left {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 0) :
    IsUpward (-deriv f w, deriv (archPlace j) w) := by
  rcases hw.2.eq_or_lt with rfl | h
  · simpa [show deriv f 0 = 0 by have := hf.deriv_neg 0; rw [neg_zero] at this; linarith] using
      hf.isUpward_right (j := j) (w := 0) (by simp)
  · have := hf.deriv_pos (-w) ⟨by linarith, by linarith [hw.1]⟩
    rw [hf.deriv_neg] at this
    exact .inl this

theorem level_mem {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) : f w ∈ Ioo (0 : ℝ) 2 := by
  have h1 : |w| < 1 := abs_lt.2 hw
  rw [← hf.map_abs, ← hf.map_one]
  have h2 : |w| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg w, h1.le⟩
  exact ⟨hf.pos.trans_le (hf.strictMonoOn.monotoneOn (by simp) h2 h2.1),
    hf.strictMonoOn h2 (by simp) h1⟩

end IsArch

namespace IsLayer

variable {p : Parallel m → ℝ → ℝ} {l y : ℝ → ℝ} (h : IsLayer m i j p l y)

include h

/-- **The arc of a layer has a parameter in which it is homotopic to an arch**: they agree near the
ends, and the segments between their velocities avoid zero. -/
theorem exists_archChange {f : ℝ → ℝ} (hf : IsArch f) :
    ∃ φ, IsParameterChange φ ∧ (∀ u, φ (1 - u) = 1 - φ u) ∧
      (∀ u : ℝ, u = 0 ∨ u = 1 → riseCurve j f (archPlace j) =ᶠ[𝓝 u]
        fun v => riseCurve j (fun w => 1 + l w) y (φ v)) ∧
      ∀ u : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, u ∈ Icc (0 : ℝ) 1 →
        (1 - s) • deriv (fun v => riseCurve j (fun w => 1 + l w) y (φ v)) u +
          s • deriv (riseCurve j f (archPlace j)) u ≠ 0 := by
  have ha : ∀ u, HasDerivAt (fun v => 1 - f (1 - 2 * v) / 2) (deriv f (1 - 2 * u)) u := fun u => by
    have h1 : HasDerivAt (fun v : ℝ => 1 - 2 * v) (-(2 * 1)) u :=
      ((hasDerivAt_id u).const_mul 2).const_sub 1
    exact ((((hf.contDiff.differentiable (by simp) _).hasDerivAt.comp u h1).div_const 2).const_sub
      1).congr_deriv (by ring)
  obtain ⟨φ, hφ, hs, h0⟩ := exists_symmetric_parameterChange
    (a := fun v => 1 - f (1 - 2 * v) / 2)
    (contDiff_const.sub ((hf.contDiff.comp (contDiff_const.sub (contDiff_const.mul
      contDiff_id))).div_const 2)) (by norm_num [hf.map_one])
    (by rw [(ha 0).deriv]; exact hf.deriv_pos _ (by norm_num))
  have hε := parallelSign_eq_one_or (j + 1)
  have hφ2 : φ (1 / 2) = 1 / 2 := by
    have := hs (1 / 2)
    norm_num at this ⊢
    linarith
  refine ⟨φ, hφ, hs, fun u hu => ?_, fun u s hs' hu e => ?_⟩
  · have hc : ContinuousAt φ u := hφ.contDiff.continuous.continuousAt
    have key : ∀ᶠ v in 𝓝 u, (2 * φ v - 1 = 1 - f (2 * v - 1) ∧ 2 * φ v - 1 < -(15 / 16) ∧
        2 * v - 1 < -(15 / 16)) ∨ (2 * φ v - 1 = f (2 * v - 1) - 1 ∧ 15 / 16 < 2 * φ v - 1 ∧
        15 / 16 < 2 * v - 1) := by
      rcases hu with rfl | rfl
      · filter_upwards [h0, hc.eventually_lt_const (u := 1 / 32) (by rw [hφ.map_zero]; norm_num),
          gt_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num)] with v h1 h2 h3
        refine .inl ⟨?_, by linarith, by linarith⟩
        rw [h1, ← hf.even (2 * v - 1), neg_sub]
        ring
      · have ht : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 0) :=
          (continuous_const.sub continuous_id).tendsto' 1 0 (sub_self 1)
        filter_upwards [ht.eventually h0, hc.eventually_const_lt (u := 31 / 32)
          (by rw [hφ.map_one]; norm_num), lt_mem_nhds (show (31 / 32 : ℝ) < 1 by norm_num)]
          with v h1 h2 h3
        refine .inr ⟨?_, by linarith, by linarith⟩
        rw [hs] at h1
        rw [show 1 - 2 * (1 - v) = 2 * v - 1 by ring] at h1
        linarith
    filter_upwards [key] with v hv
    have hev : ∀ w, f (parallelSign (j + 1) * w) = f w := fun w => by
      rcases hε with t | t <;> simp [t, hf.even]
    have hab : ∀ w, |parallelSign (j + 1) * w| = |w| := fun w => by
      rcases hε with t | t <;> simp [t]
    have hl : 1 + l (arcParam j (φ v)) = f (arcParam j v) := by
      rw [arcParam_eq, arcParam_eq, hev, h.level_eq _ ?_, hab]
      · rcases hv with ⟨e, h1, -⟩ | ⟨e, h1, -⟩
        · rw [abs_of_neg (by linarith), e]
          ring
        · rw [abs_of_pos (by linarith), e]
          ring
      · rw [hab, le_abs]
        rcases hv with ⟨-, h1, -⟩ | ⟨-, h1, -⟩
        exacts [.inr (by linarith), .inl h1.le]
    refine Prod.ext hl.symm ?_
    simp only [riseCurve, arcParam_eq]
    rcases hε with t | t <;> rcases hv with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [t] <;>
      first
      | rw [archPlace_of_le j (by linarith), h.place_left _ (by linarith)]
      | rw [archPlace_of_ge j (by linarith), h.place_right _ (by linarith)]
  · rw [deriv_comp_parameter hφ ((contDiff_riseCurve (contDiff_const.add h.contDiff_level)
      h.contDiff_place).differentiable (by simp)),
      deriv_riseCurve ((contDiff_const.add h.contDiff_level).differentiable (by simp))
        (h.contDiff_place.differentiable (by simp)),
      deriv_riseCurve (hf.contDiff.differentiable (by simp))
        ((contDiff_archPlace j).differentiable (by simp)), deriv_const_add,
      smul_comm (deriv φ u), smul_comm (1 - s), smul_comm s, ← smul_add, smul_eq_zero] at e
    rcases e with e | e
    · rcases hε with t | t <;> norm_num [t] at e
    · have hm := hφ.strictMono.monotone
      have hw : (0 ≤ arcParam j u ∧ 0 ≤ arcParam j (φ u)) ∨
          (arcParam j u ≤ 0 ∧ arcParam j (φ u) ≤ 0) := by
        simp only [arcParam_eq]
        rcases le_total u (1 / 2) with h1 | h1 <;> have h2 := hm h1 <;> rw [hφ2] at h2 <;>
          rcases hε with t | t <;> rw [t] <;>
          first | (left; constructor <;> linarith) | (right; constructor <;> linarith)
      have h1 := abs_le.1 (abs_arcParam_le j hu)
      rcases hw with ⟨hw, hw'⟩ | ⟨hw, hw'⟩
      · exact ((h.isUpward_right hw').smul (hφ.deriv_pos u)).segment_ne_zero
          (hf.isUpward_right ⟨hw, h1.2⟩) hs' e
      · refine segment_ne_zero_of_mirror (v := deriv φ u • (deriv l _, deriv y _))
          (w := (deriv f _, deriv (archPlace j) _)) ?_ (hf.isUpward_left ⟨h1.1, hw⟩) hs' e
        simpa using (h.isUpward_left hw').smul (hφ.deriv_pos u)

end IsLayer

/-- Curves that agree near a parameter do so upside down. -/
theorem flipCurve_eventuallyEq {e e' : ℝ → ℝ × ℝ} {d u : ℝ} (h : e =ᶠ[𝓝 (1 - u)] e') :
    flipCurve d e =ᶠ[𝓝 u] flipCurve d e' := by
  have ht : Tendsto (fun v : ℝ => 1 - v) (𝓝 u) (𝓝 (1 - u)) :=
    (continuous_const.sub continuous_id).tendsto u
  filter_upwards [ht.eventually h] with v hv
  simp only [flipCurve, hv]

/-- The arcs of arches are embedded. -/
theorem IsArch.injOn {f : ℝ → ℝ} (hf : IsArch f) :
    InjOn (fun w => (f w, archPlace j w)) (Icc (-1) 1) := fun v hv w hw e => by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  have h : |v| = |w| := hf.strictMonoOn.injOn ⟨abs_nonneg v, abs_le.2 hv⟩
    ⟨abs_nonneg w, abs_le.2 hw⟩ (by simpa only [hf.map_abs] using e1)
  rcases abs_eq_abs.1 h with h | rfl
  · exact h
  · have hc := copyRadius_lt_succ j
    simp only [archPlace, add_right_inj] at e2
    have := mul_left_cancel₀ (by linarith) e2
    rw [show (1 + -w) / 2 = 1 - (1 + w) / 2 by ring, foldTime_one_sub] at this
    have := foldTime_eq_half_iff.1
      (show foldTime false ((1 + w) / 2) = 1 / 2 by linarith)
    linarith

/-- **A death below a birth** along arches, all other parallels standing, is a picture with the map
of the birth after the death. -/
theorem exists_isPlanar_arch {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {R : Type}
    [CommRing R] {N : ℕ} (A : Lasagna.Theory.{0} R N) (T : Knot.Tube L) (hj : j ≤ m i)
    {f : Bool → ℝ → ℝ} (hf : ∀ b, IsArch (f b)) (hsep : 2 < f false 0 + f true 0) :
    ∃ h : IsPlanar 2 (addPair m i) (addPair m i) (twoPairComp (m := m) i i) (archCurve i j f),
      h.map A T two_pos = birthMap A T hj rfl ∘ₗ deathMap A T hj rfl := by
  have h := isLayer_pane (m := m) hj
  have st := isPlanar_straight (m := addPair m i) (d := 2) two_pos
  choose φ hφ hs he hne using fun b => h.exists_archChange (hf b)
  have hΦ : ∀ α : Parallel m ⊕ Bool, IsParameterChange (Sum.elim (fun _ u => u) φ α) :=
    Sum.forall.2 ⟨fun _ => isParameterChange_id, hφ⟩
  have h0 := (isPlanar_capCup hj).comp_parameter hΦ
  have hflip : (fun v => capCupCurve (m := m) i j (.inr true) (φ true v)) = flipCurve 2
      fun v => riseCurve j (fun w => 1 + paneArcLevel w) (paneArcPlace j) (φ true v) := by
    funext v
    simp only [capCupCurve, flipCurve, hs]
  have hd : ∀ b, ContDiff ℝ ∞ (riseCurve j (f b) (archPlace j)) := fun b =>
    contDiff_riseCurve (hf b).contDiff (contDiff_archPlace j)
  have hd₀ : ∀ b, ContDiff ℝ ∞ fun v =>
      riseCurve j (fun w => 1 + paneArcLevel w) (paneArcPlace j) (φ b v) := fun b =>
    (contDiff_riseCurve (contDiff_const.add h.contDiff_level) h.contDiff_place).comp (hφ b).contDiff
  have hend : ∀ α, ∀ u : ℝ, u = 0 ∨ u = 1 → archCurve (m := m) i j f α =ᶠ[𝓝 u]
      fun v => capCupCurve i j α (Sum.elim (fun _ u => u) φ α v) := by
    rintro (x | ⟨_ | _⟩) u hu
    · exact EventuallyEq.rfl
    · exact he false u hu
    · show _ =ᶠ[𝓝 u] fun v => capCupCurve (m := m) i j (.inr true) (φ true v)
      rw [hflip]
      exact flipCurve_eventuallyEq (he true _ (by rcases hu with rfl | rfl <;> norm_num))
  have hseg : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • deriv (fun v => capCupCurve i j α (Sum.elim (fun _ u => u) φ α v)) u +
        s • deriv (archCurve (m := m) i j f α) u ≠ 0 := by
    rintro (x | ⟨_ | _⟩) u hu s hs'
    · show (1 - s) • deriv (straightCurve 2 (newParallel i j x)) u +
        s • deriv (straightCurve 2 (newParallel i j x)) u ≠ 0
      rw [← add_smul, sub_add_cancel, one_smul]
      exact st.deriv_ne_zero _ u hu
    · exact hne false u s hs' hu
    · show (1 - s) • deriv (fun v => capCupCurve (m := m) i j (.inr true) (φ true v)) u +
        s • deriv (flipCurve 2 _) u ≠ 0
      rw [hflip]
      exact flipCurve_segment_ne_zero ((hd₀ true).differentiable (by simp))
        ((hd true).differentiable (by simp)) (hne true _ s hs' (one_sub_mem hu))
  have hw : ∀ {u}, u ∈ Icc (0 : ℝ) 1 → arcParam j u ∈ Icc (-1 : ℝ) 1 := fun hu =>
    abs_le.1 (abs_arcParam_le j hu)
  have hpath : IsPlanarPath 2 (addPair m i) (addPair m i) (twoPairComp (m := m) i i)
      (archCurve i j f) := by
    refine h0.toIsPlanarPath.congr_ends ?_ hend ?_ fun α u hu => ?_
    · rintro (x | ⟨_ | _⟩)
      exacts [st.contDiff _, hd false, contDiff_flipCurve (hd true)]
    · rintro (x | ⟨_ | _⟩) u hu
      · exact st.mem_Ioo _ u hu
      · exact (hf false).level_mem (abs_lt.1 (abs_arcParam_lt j hu))
      · obtain ⟨h1, h2⟩ := (hf true).level_mem (w := arcParam j (1 - u))
          (abs_lt.1 (abs_arcParam_lt j ⟨by linarith [hu.2], by linarith [hu.1]⟩))
        exact ⟨by simp only [archCurve, flipCurve, riseCurve]; linarith,
          by simp only [archCurve, flipCurve, riseCurve]; linarith⟩
    · simpa using hseg α u hu 1 (by simp)
  have hP : IsPlanar 2 (addPair m i) (addPair m i) (twoPairComp (m := m) i i)
      (archCurve i j f) := by
    have hplace : ∀ (t : Bool) (u : ℝ),
        (archCurve (m := m) i j f (.inr t) u).2 ∈ Icc (copyRadius j) (copyRadius (j + 1)) :=
      fun t u => by cases t <;> exact archPlace_mem j _
    have hinj : ∀ b, InjOn (riseCurve j (f b) (archPlace j)) (Icc 0 1) := fun b u hu v hv e =>
      injective_arcParam j ((hf b).injOn (hw hu) (hw hv) e)
    have hlow : ∀ b, ∀ u ∈ Icc (0 : ℝ) 1, f b 0 ≤ f b (arcParam j u) := fun b u hu => by
      rw [← (hf b).map_abs (arcParam j u)]
      exact (hf b).strictMonoOn.monotoneOn (by simp) ⟨abs_nonneg _, abs_arcParam_le j hu⟩
        (abs_nonneg _)
    have hapart : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        archCurve (m := m) i j f (.inr false) u ≠ archCurve (m := m) i j f (.inr true) v :=
      fun u hu v hv e => by
        have e1 : f false (arcParam j u) = 2 - f true (arcParam j (1 - v)) := (Prod.ext_iff.1 e).1
        linarith [hlow false u hu, hlow true _ (one_sub_mem hv)]
    refine ⟨hpath, ?_⟩
    rintro (x | s) (y | t) u hu v hv hc e
    · obtain ⟨hxy, huv⟩ :=
        st.injective (newParallel i j x) (newParallel i j y) u hu v hv hc e
      exact ⟨congrArg Sum.inl (injective_newParallel hxy), huv⟩
    · refine absurd ?_ (copyRadius_newNumber_notMem (a := x) j
        (hc.trans (by cases t <;> rfl)))
      have h2 := hplace t v
      rwa [← e] at h2
    · refine absurd ?_ (copyRadius_newNumber_notMem (a := y) j
        (hc.symm.trans (by cases s <;> rfl)))
      have h2 := hplace s u
      rwa [e] at h2
    · cases s <;> cases t
      · exact ⟨rfl, hinj false hu hv e⟩
      · exact absurd e (hapart u hu v hv)
      · exact absurd e.symm (hapart v hv u hu)
      · refine ⟨rfl, ?_⟩
        have := hinj true (one_sub_mem hu) (one_sub_mem hv)
          (by simpa only [archCurve, flipCurve_flipCurve, flipCurve, Prod.mk.injEq, sub_right_inj,
            Prod.ext_iff] using e)
        linarith
  refine ⟨hP, ?_⟩
  obtain ⟨δ, hδ, e0⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun α => hend α 0 (.inl rfl))
  obtain ⟨δ', hδ', e1⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun α => hend α 1 (.inr rfl))
  rw [← map_capCup A T hj, ← (isPlanar_capCup hj).map_comp_parameter A T hΦ two_pos]
  refine (PlanarHomotopic.linear h0.toIsPlanarPath hpath (lt_min hδ hδ') (fun α u hu hu' => ?_)
    hseg).map_eq A T h0 hP two_pos
  rcases not_and_or.1 hu' with h' | h' <;> rw [not_le] at h'
  · exact (e0 (by rw [Real.dist_0_eq_abs, abs_of_nonneg hu.1]; exact h'.trans_le (min_le_left _ _))
      α).symm
  · refine (e1 ?_ α).symm
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.2, min_le_right δ δ']

end FoamCat.KirbyColour

end
