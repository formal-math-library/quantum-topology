/-
The model of a bigon or square from an embedded closed disc with its sides on the curves.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.FloerAnalysis.NICE.ModelDomain

/-!
# From an embedded polygon to its model

Let a closed disc be embedded in the surface with its circle split into sides on the curves, and
let a disc chart have the same closed disc and circle.  The sides correspond to arcs in the chart,
in the same or in the reverse cyclic order.  The reverse order would give a holomorphic disc from
`y` to `x` with the corners of a domain from `x` to `y`, and the defect of a domain at a corner
forbids this; so the embedded polygon gives a model from `x` to `y`.

## Main results

* `FloerAnalysis.Cells.CurvePair.dense_off`: the complement of the curves is dense.
* `FloerAnalysis.NICE.exists_circle_angles`: an injective map of the circle into itself.
* `FloerAnalysis.NICE.exists_bigonModel_of_hasDefect`, `FloerAnalysis.NICE.exists_bigonModel`,
  `FloerAnalysis.NICE.exists_squareModel`.
-/

noncomputable section

open Set Metric Complex Filter Topology SymmetricProductSpace HeegaardFloer
open HeegaardFloer.ModelDisk
open scoped Real

namespace FloerAnalysis

namespace NICE

/-! ### Maps of the circle into itself -/

/-- An injective continuous map of the circle into itself has a monotone or antitone angle on a
full turn, which runs through a full turn. -/
theorem exists_circle_angles {h : ℂ → ℂ} (hc : ContinuousOn h (sphere 0 1))
    (hm : MapsTo h (sphere 0 1) (sphere 0 1)) (hi : InjOn h (sphere 0 1)) (t₀ : ℝ) :
    ∃ ψ : ℝ → ℝ, (∀ t ∈ Icc t₀ (t₀ + 2 * π), circlePoint (ψ t) = h (circlePoint t)) ∧
      ((StrictMonoOn ψ (Icc t₀ (t₀ + 2 * π)) ∧ ψ (t₀ + 2 * π) = ψ t₀ + 2 * π) ∨
        (StrictAntiOn ψ (Icc t₀ (t₀ + 2 * π)) ∧ ψ t₀ = ψ (t₀ + 2 * π) + 2 * π)) := by
  have hcp : ∀ t, circlePoint t ∈ sphere (0 : ℂ) 1 := fun t => by simp [norm_circlePoint]
  have hnorm : ∀ t, ‖h (circlePoint t)‖ = 1 := fun t => mem_sphere_zero_iff_norm.1 (hm (hcp t))
  set α := arg (h (circlePoint t₀))
  have hα : circlePoint α = h (circlePoint t₀) := circlePoint_arg (hnorm t₀)
  set w : ℝ → ℂ := fun t => h (circlePoint t) * circlePoint (-(α + π))
  have hwn : ∀ t, ‖w t‖ = 1 := fun t => by rw [norm_mul, hnorm, norm_circlePoint, one_mul]
  set θ : ℝ → ℝ := fun t => α + π + arg (w t)
  have hback : ∀ t, circlePoint (θ t) = h (circlePoint t) := fun t => by
    rw [circlePoint_add, circlePoint_arg (hwn t), mul_left_comm, ← circlePoint_add, add_neg_cancel]
    simp [circlePoint]
  have hslit : ∀ t ∈ Ioo t₀ (t₀ + 2 * π), w t ∈ slitPlane := fun t ht => by
    refine mem_slitPlane_of_norm_eq_one (hwn t) fun h' => ?_
    refine circlePoint_ne ht.1 ht.2 (hi (hcp t₀) (hcp t) ?_)
    rw [← hα, ← hback t]
    show circlePoint α = circlePoint (α + π + arg (w t))
    rw [h', arg_neg_one, show α + π + π = α + 2 * π by ring, circlePoint_add_two_pi]
  have hcont : ContinuousOn θ (Ioo t₀ (t₀ + 2 * π)) := continuousOn_const.add fun t ht =>
    (continuousAt_arg (hslit t ht)).comp_continuousWithinAt
      (((hc.comp_continuous continuous_circlePoint hcp).continuousWithinAt).mul
        continuousWithinAt_const)
  have hinj : InjOn θ (Ioo t₀ (t₀ + 2 * π)) := fun s hs t ht e => by
    have he := hi (hcp s) (hcp t) (by rw [← hback s, ← hback t, e])
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact circlePoint_ne h' (by linarith [hs.1, ht.2]) he
    · exact circlePoint_ne h' (by linarith [ht.1, hs.2]) he.symm
  have hrange : ∀ t ∈ Ioo t₀ (t₀ + 2 * π), α < θ t ∧ θ t < α + 2 * π := fun t ht => by
    have h1 := neg_pi_lt_arg (w t)
    have h2 := (arg_le_pi (w t)).lt_of_ne (mem_slitPlane_iff_arg.1 (hslit t ht)).1
    constructor <;> linarith
  have hend : h (circlePoint (t₀ + 2 * π)) = circlePoint α := by
    rw [circlePoint_add_two_pi, hα]
  have hπ := Real.two_pi_pos
  have key : ∀ lo hi' : ℝ, circlePoint lo = circlePoint α → circlePoint hi' = circlePoint α →
      ∃ ψ : ℝ → ℝ, (∀ t ∈ Icc t₀ (t₀ + 2 * π), circlePoint (ψ t) = h (circlePoint t)) ∧
        ψ t₀ = lo ∧ ψ (t₀ + 2 * π) = hi' ∧
        ∀ t ∈ Icc t₀ (t₀ + 2 * π), t ≠ t₀ → t ≠ t₀ + 2 * π →
          ψ t = θ t ∧ t ∈ Ioo t₀ (t₀ + 2 * π) := by
    intro lo hi' hlo hhi
    refine ⟨fun t => if t = t₀ then lo else if t = t₀ + 2 * π then hi' else θ t,
      fun t _ => ?_, if_pos rfl, ?_, fun t ht h0 h1 => ?_⟩
    · by_cases h0 : t = t₀
      · subst h0
        simp only [if_true, hlo, hα]
      · by_cases h1 : t = t₀ + 2 * π
        · subst h1
          simp only [h0, if_false, if_true, hhi, hend]
        · simp only [h0, h1, if_false, hback]
    · simp only [show t₀ + 2 * π ≠ t₀ by linarith, if_false, if_true]
    · exact ⟨by simp only [h0, h1, if_false], lt_of_le_of_ne ht.1 (Ne.symm h0),
        lt_of_le_of_ne ht.2 h1⟩
  rcases hcont.strictMonoOn_of_injOn_Ioo (by linarith) hinj with hmono | hanti
  · obtain ⟨ψ, hψ, h0, h1, hmid⟩ := key α (α + 2 * π) rfl (circlePoint_add_two_pi α)
    refine ⟨_, hψ, Or.inl ⟨fun s hs t ht hst => ?_, by rw [h0, h1]⟩⟩
    by_cases hs0 : s = t₀
    · subst hs0
      rw [h0]
      by_cases ht1 : t = s + 2 * π
      · rw [ht1, h1]; linarith
      · obtain ⟨e, ht'⟩ := hmid t ht (ne_of_gt hst) ht1
        rw [e]; exact (hrange t ht').1
    · obtain ⟨es, hs'⟩ := hmid s hs hs0 (ne_of_lt (hst.trans_le ht.2))
      rw [es]
      by_cases ht1 : t = t₀ + 2 * π
      · rw [ht1, h1]; exact (hrange s hs').2
      · obtain ⟨e, ht'⟩ := hmid t ht (ne_of_gt (lt_of_le_of_lt hs.1 hst)) ht1
        rw [e]; exact hmono hs' ht' hst
  · obtain ⟨ψ, hψ, h0, h1, hmid⟩ := key (α + 2 * π) α (circlePoint_add_two_pi α) rfl
    refine ⟨_, hψ, Or.inr ⟨fun s hs t ht hst => ?_, by rw [h0, h1]⟩⟩
    by_cases hs0 : s = t₀
    · subst hs0
      rw [h0]
      by_cases ht1 : t = s + 2 * π
      · rw [ht1, h1]; linarith
      · obtain ⟨e, ht'⟩ := hmid t ht (ne_of_gt hst) ht1
        rw [e]; exact (hrange t ht').2
    · obtain ⟨es, hs'⟩ := hmid s hs hs0 (ne_of_lt (hst.trans_le ht.2))
      rw [es]
      by_cases ht1 : t = t₀ + 2 * π
      · rw [ht1, h1]; exact (hrange s hs').1
      · obtain ⟨e, ht'⟩ := hmid t ht (ne_of_gt (lt_of_le_of_lt hs.1 hst)) ht1
        rw [e]; exact hanti hs' ht' hst

/-- A connected part of an arc shorter than a turn that has both its ends is the arc. -/
theorem eq_arc_of_isPreconnected {A B : ℝ} (hlt : B < A + 2 * π) {T : Set ℂ}
    (hT : IsPreconnected T) (hsub : T ⊆ arc A B) (hA : circlePoint A ∈ T)
    (hB : circlePoint B ∈ T) : T = arc A B := by
  refine hsub.antisymm ?_
  rintro _ ⟨t, ht, rfl⟩
  set m := (A + B) / 2 with hm
  have hAB : A ≤ B := ht.1.trans ht.2
  set F : ℂ → ℝ := fun z => m + arg (z * circlePoint (-m))
  have hF : ∀ s ∈ Icc A B, F (circlePoint s) = s := fun s hs => by
    show m + _ = s
    rw [arg_mul_circlePoint_neg (by linarith [hs.1]) (by linarith [hs.2])]
    ring
  have hFc : ContinuousOn F T := continuousOn_const.add fun z hz => by
    obtain ⟨s, hs, rfl⟩ := hsub hz
    refine (continuousAt_arg (mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩)).comp_continuousWithinAt
      (continuousWithinAt_id.mul continuousWithinAt_const)
    · show arg (circlePoint s * circlePoint (-m)) ≠ π
      rw [arg_mul_circlePoint_neg (by linarith [hs.1]) (by linarith [hs.2])]
      intro h'
      linarith [hs.2]
    · show circlePoint s * circlePoint (-m) ≠ 0
      rw [← norm_ne_zero_iff, norm_mul, norm_circlePoint, norm_circlePoint]; norm_num
  obtain ⟨z, hz, hzt⟩ := (hT.image F hFc).Icc_subset ⟨_, hA, hF A (left_mem_Icc.2 hAB)⟩
    ⟨_, hB, hF B (right_mem_Icc.2 hAB)⟩ ht
  obtain ⟨s, hs, rfl⟩ := hsub hz
  rw [hF s hs] at hzt
  exact hzt ▸ hz

/-- An arc is carried onto the arc between the angles of its ends, in increasing order. -/
theorem image_arc_of_mono {h : ℂ → ℂ} (hc : ContinuousOn h (sphere 0 1)) {ψ : ℝ → ℝ} {s t : ℝ}
    (hψ : ∀ u ∈ Icc s t, circlePoint (ψ u) = h (circlePoint u))
    (hmono : MonotoneOn ψ (Icc s t)) (hst : s ≤ t) (hlt : ψ t < ψ s + 2 * π) :
    h '' arc s t = arc (ψ s) (ψ t) := by
  have hsub : arc s t ⊆ sphere (0 : ℂ) 1 := fun z hz =>
    mem_sphere_zero_iff_norm.2 (norm_of_mem_arc hz)
  refine eq_arc_of_isPreconnected hlt
    ((isPreconnected_Icc.image _ continuous_circlePoint.continuousOn).image h (hc.mono hsub))
    ?_ ⟨_, ⟨s, left_mem_Icc.2 hst, rfl⟩, (hψ s (left_mem_Icc.2 hst)).symm⟩
    ⟨_, ⟨t, right_mem_Icc.2 hst, rfl⟩, (hψ t (right_mem_Icc.2 hst)).symm⟩
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨ψ u, ⟨hmono (left_mem_Icc.2 hst) hu hu.1, hmono hu (right_mem_Icc.2 hst) hu.2⟩, hψ u hu⟩

/-- An arc is carried onto the arc between the angles of its ends, in decreasing order. -/
theorem image_arc_of_anti {h : ℂ → ℂ} (hc : ContinuousOn h (sphere 0 1)) {ψ : ℝ → ℝ} {s t : ℝ}
    (hψ : ∀ u ∈ Icc s t, circlePoint (ψ u) = h (circlePoint u))
    (hanti : AntitoneOn ψ (Icc s t)) (hst : s ≤ t) (hlt : ψ s < ψ t + 2 * π) :
    h '' arc s t = arc (ψ t) (ψ s) := by
  have hsub : arc s t ⊆ sphere (0 : ℂ) 1 := fun z hz =>
    mem_sphere_zero_iff_norm.2 (norm_of_mem_arc hz)
  refine eq_arc_of_isPreconnected hlt
    ((isPreconnected_Icc.image _ continuous_circlePoint.continuousOn).image h (hc.mono hsub))
    ?_ ⟨_, ⟨t, right_mem_Icc.2 hst, rfl⟩, (hψ t (right_mem_Icc.2 hst)).symm⟩
    ⟨_, ⟨s, left_mem_Icc.2 hst, rfl⟩, (hψ s (left_mem_Icc.2 hst)).symm⟩
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨ψ u, ⟨hanti hu (right_mem_Icc.2 hst) hu.2, hanti (left_mem_Icc.2 hst) hu hu.1⟩, hψ u hu⟩

/-! ### An embedded disc and a chart of it -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The map `e` embeds the closed disc with the same image and the same circle as the chart. -/
structure IsParametrisationOf (C : DiscChart S) (e : ℂ → S) : Prop where
  continuousOn : ContinuousOn e (closedBall 0 1)
  injOn : InjOn e (closedBall 0 1)
  image_closedBall : C.param '' closedBall 0 1 = e '' closedBall 0 1
  image_sphere : C.param '' sphere 0 1 = e '' sphere 0 1

namespace IsParametrisationOf

variable {C : DiscChart S} {e : ℂ → S}

omit [RiemannSurface S] [Nonempty S] in
/-- The chart takes the coordinate of a point of the embedded disc back to it. -/
theorem param_coord (hp : IsParametrisationOf C e) {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    C.coord (e ζ) ∈ closedBall (0 : ℂ) 1 ∧ C.param (C.coord (e ζ)) = e ζ := by
  obtain ⟨c, hc, hce⟩ := hp.image_closedBall.symm ▸ mem_image_of_mem e hζ
  rw [← hce, C.coord_param c hc]
  exact ⟨hc, rfl⟩

omit [Nonempty S] in
/-- The change to the chart is continuous. -/
theorem continuousOn_coord (hp : IsParametrisationOf C e) :
    ContinuousOn (C.coord ∘ e) (closedBall 0 1) :=
  C.continuousOn_coord.comp hp.continuousOn fun _ hζ =>
    hp.image_closedBall.symm ▸ mem_image_of_mem e hζ

omit [RiemannSurface S] [Nonempty S] in
/-- The change to the chart is injective. -/
theorem injOn_coord (hp : IsParametrisationOf C e) : InjOn (C.coord ∘ e) (closedBall 0 1) :=
  fun ζ hζ ξ hξ h => hp.injOn hζ hξ (by
    rw [← (hp.param_coord hζ).2, ← (hp.param_coord hξ).2]
    exact congrArg C.param h)

omit [RiemannSurface S] [Nonempty S] in
/-- The change to the chart keeps the circle. -/
theorem mapsTo_sphere (hp : IsParametrisationOf C e) :
    MapsTo (C.coord ∘ e) (sphere 0 1) (sphere 0 1) := fun ζ hζ => by
  obtain ⟨c, hc, hce⟩ := hp.image_sphere.symm ▸ mem_image_of_mem e hζ
  rw [Function.comp_apply, ← hce, C.coord_param c (sphere_subset_closedBall hc)]
  exact hc

omit [RiemannSurface S] [Nonempty S] in
/-- The open discs have the same image. -/
theorem image_ball (hp : IsParametrisationOf C e) :
    C.param '' ball 0 1 = e '' ball 0 1 := by
  have h : ball (0 : ℂ) 1 = closedBall 0 1 \ sphere 0 1 := (closedBall_sdiff_sphere).symm
  have hs : closedBall (0 : ℂ) 1 ∩ sphere 0 1 = sphere 0 1 :=
    inter_eq_self_of_subset_right sphere_subset_closedBall
  rw [h, C.injOn.image_sdiff, hp.injOn.image_sdiff, hs, hp.image_closedBall, hp.image_sphere]

omit [RiemannSurface S] [Nonempty S] in
/-- A side of the embedded disc is a side of the chart on the same curve. -/
theorem side (hp : IsParametrisationOf C e) {T : Set ℂ} (hT : T ⊆ closedBall 0 1) {A : Set S}
    (h : ∀ ζ ∈ T, e ζ ∈ A) : ∀ ζ ∈ (C.coord ∘ e) '' T, C.param ζ ∈ A := by
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [Function.comp_apply, (hp.param_coord (hT hζ)).2]
  exact h ζ hζ

omit [Nonempty S] in
/-- A side that is open in its curve stays so in the chart. -/
theorem side_open (hp : IsParametrisationOf C e) {T : Set ℂ} (hT : T ⊆ closedBall 0 1) {A : Set S}
    (hA : IsClosed A) (h : ∀ ζ ∈ T, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ, e ξ ∈ A → ξ ∈ T) :
    ∀ ζ ∈ (C.coord ∘ e) '' T, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
      C.param ξ ∈ A → ξ ∈ (C.coord ∘ e) '' T := by
  rintro _ ⟨z, hz, rfl⟩
  have hE : IsClosed ((C.coord ∘ e) '' ((closedBall (0 : ℂ) 1 ∩ e ⁻¹' A) \ T)) :=
    (((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_sep_diff hp.continuousOn hA h)
      fun ξ hξ => hξ.1.1).image_of_continuousOn
        (hp.continuousOn_coord.mono fun ξ hξ => hξ.1.1)).isClosed
  have hnot : (C.coord ∘ e) z ∉ (C.coord ∘ e) '' ((closedBall (0 : ℂ) 1 ∩ e ⁻¹' A) \ T) := by
    rintro ⟨ξ, hξ, he⟩
    exact hξ.2 (hp.injOn_coord hξ.1.1 (hT hz) he ▸ hz)
  filter_upwards [nhdsWithin_le_nhds (hE.isOpen_compl.mem_nhds hnot), self_mem_nhdsWithin]
    with ξ hξE hξ hξA
  obtain ⟨ξ', hξ', he⟩ := hp.image_closedBall ▸ mem_image_of_mem C.param hξ
  have heq : (C.coord ∘ e) ξ' = ξ := by rw [Function.comp_apply, he, C.coord_param ξ hξ]
  by_contra hne
  exact hξE ⟨ξ', ⟨⟨hξ', show e ξ' ∈ A from he ▸ hξA⟩, fun hT' => hne ⟨ξ', hT', heq⟩⟩, heq⟩

end IsParametrisationOf

end NICE

namespace Cells.CurvePair

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (P : CurvePair S d)

/-- The points off the curves are dense. -/
theorem dense_off : Dense P.off := by
  intro q
  by_cases hq : q ∈ P.off
  · exact subset_closure hq
  have hlim : ∀ v : ℂ, Tendsto (fun u : ℝ => (u : ℂ) * v) (𝓝[>] 0) (𝓝 0) := fun v =>
    tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun u : ℝ => (u : ℂ) * v).tendsto'
      0 0 (by simp))
  have key : ∀ χ : OpenPartialHomeomorph S ℂ, χ.target = ball 0 1 → χ.symm 0 = q → ∀ v : ℂ,
      (∀ u : ℝ, 0 < u → (u : ℂ) * v ∈ ball (0 : ℂ) 1 → χ.symm ((u : ℂ) * v) ∈ P.off) →
      q ∈ closure P.off := by
    intro χ htgt h0 v hv
    have h0' : (0 : ℂ) ∈ χ.target := by rw [htgt]; exact mem_ball_self one_pos
    refine mem_closure_of_tendsto (h0 ▸ (χ.continuousAt_symm h0').tendsto.comp (hlim v)) ?_
    filter_upwards [(hlim v).eventually (isOpen_ball.mem_nhds (mem_ball_self one_pos)),
      self_mem_nhdsWithin] with u hu hu0
    exact hv u hu0 hu
  by_cases hcr : q ∈ P.crossings
  · obtain ⟨F⟩ := P.nonempty_frame ⟨q, hcr⟩
    refine key F.chart F.target_eq F.symm_zero (1 + I) fun u hu hmem => ?_
    obtain ⟨h1, h2⟩ := F.mem_union_iff _ hmem
    rw [P.mem_off_iff, Bool.forall_bool, h1, h2]
    simp [hu.ne']
  · obtain ⟨c, hc⟩ : ∃ c, q ∈ P.union c := by
      by_contra h
      push Not at h
      exact hq (P.mem_off_iff.2 h)
    obtain ⟨i, θ, rfl⟩ := P.exists_path_eq hc
    obtain ⟨χ, -, -, -, htgt, h0, -, hmem⟩ :=
      P.exists_edge_chart (mt P.path_mem_crossings_iff.2 hcr)
    refine key χ htgt h0 I fun u hu hmem' => ?_
    obtain ⟨h1, h2⟩ := hmem _ hmem'
    have h1' : χ.symm ((u : ℂ) * I) ∉ P.union c := fun h => by
      simpa [hu.ne'] using h1.1 h
    rw [P.mem_off_iff]
    intro c'
    cases c <;> cases c' <;> first | exact h1' | exact h2

open Classical in
/-- The function `f` has the corners of a domain from `x` to `y`: at every crossing the values
following the ends of the second family exceed those following the ends of the first by the
number of points of `y` there less that of `x`. -/
def HasDefect (x y : SymmetricProductSpace S d) (f : S → ℤ) : Prop :=
  ∀ p : P.Crossing,
    P.dartValue f (p, 1) + P.dartValue f (p, 3) - P.dartValue f (p, 0) - P.dartValue f (p, 2) =
      ((points y).count (p : S) : ℤ) - (points x).count (p : S)

/-- The domain of a class has the corners of its ends. -/
theorem hasDefect_of_isDomain {x y : SymmetricProductSpace S d} {f : S → ℤ}
    {φ : WhitneyClass (torus (P.circles false)) (torus (P.circles true)) x y}
    (hφ : IsDomain (P.circles false) (P.circles true) φ f) : P.HasDefect x y f := fun p => by
  have : Nonempty S := ⟨(p : S)⟩
  exact P.dartValue_defect hφ p

/-- A function has the corners of both orders of two tuples only when they have every crossing
equally often. -/
theorem count_eq_of_hasDefect_swap [DecidableEq S] {x y : SymmetricProductSpace S d} {f : S → ℤ}
    (hφ : P.HasDefect x y f) (hψ : P.HasDefect y x f) (p : P.Crossing) :
    (points x).count (p : S) = (points y).count (p : S) := by
  have h3 : ((points y).count (p : S) : ℤ) - (points x).count (p : S) =
      (points x).count (p : S) - (points y).count (p : S) := by
    convert (hφ p).symm.trans (hψ p)
  omega

end Cells.CurvePair

namespace NICE

open Cells

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {x y : SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] in
/-- Each family of a crossing pair is disjoint. -/
theorem pairwise_disjoint_circles (P : CurvePair S d) (c : Bool) :
    Pairwise (Function.onFun Disjoint (P.circles c)) :=
  (P.isCurveFamily c).disjoint

omit [Nonempty S] in
/-- The circles of a crossing pair are closed. -/
theorem isClosed_circles (P : CurvePair S d) (c : Bool) (k : Fin d) : IsClosed (P.circles c k) :=
  (isCompact_range ((P.isCurveFamily c).continuous k)).isClosed

/-- **The model of an embedded bigon.** An embedded closed disc with two sides on curves, open in
them, with the corners of `x` and `y`, whose indicator has the corners of a domain from `x` to `y`,
gives a bigon model from `x` to `y` in every chart with the same disc and circle. -/
theorem exists_bigonModel_of_hasDefect (P : CurvePair S d) {C : DiscChart S} {e : ℂ → S}
    (hp : IsParametrisationOf C e) (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true)) {f : S → ℤ}
    (hdef : P.HasDefect x y f)
    (hf₁ : ∀ q ∈ P.off, q ∈ e '' ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ P.off, q ∉ e '' closedBall 0 1 → f q = 0) {t₀ t₁ : ℝ} (h01 : t₀ < t₁)
    (h10 : t₁ < t₀ + 2 * π) {R : Multiset S} (hR : ∀ q ∈ R, q ∉ e '' closedBall 0 1)
    (hx : points x = e (circlePoint t₀) ::ₘ R) (hy : points y = e (circlePoint t₁) ::ₘ R)
    {i j : Fin d} (hi : ∀ ζ ∈ arc t₀ t₁, e ζ ∈ P.circles false i)
    (hj : ∀ ζ ∈ arc t₁ (t₀ + 2 * π), e ζ ∈ P.circles true j)
    (hi' : ∀ ζ ∈ arc t₀ t₁, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
      e ξ ∈ P.circles false i → ξ ∈ arc t₀ t₁)
    (hj' : ∀ ζ ∈ arc t₁ (t₀ + 2 * π), ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
      e ξ ∈ P.circles true j → ξ ∈ arc t₁ (t₀ + 2 * π)) :
    ∃ M : BigonModel (P.circles false) (P.circles true) x y, M.chart = C := by
  classical
  have harc : ∀ {u v : ℝ}, arc u v ⊆ closedBall (0 : ℂ) 1 := fun {u v} z hz =>
    mem_closedBall_zero_iff.2 (norm_of_mem_arc hz).le
  have hc := hp.continuousOn_coord.mono sphere_subset_closedBall
  obtain ⟨ψ, hψ, hcase⟩ := exists_circle_angles hc hp.mapsTo_sphere
    (hp.injOn_coord.mono sphere_subset_closedBall) t₀
  have hm0 : t₀ ∈ Icc t₀ (t₀ + 2 * π) := left_mem_Icc.2 (by linarith [Real.pi_pos])
  have hm1 : t₁ ∈ Icc t₀ (t₀ + 2 * π) := ⟨h01.le, h10.le⟩
  have hm2 : t₀ + 2 * π ∈ Icc t₀ (t₀ + 2 * π) := right_mem_Icc.2 (by linarith [Real.pi_pos])
  have hpt : ∀ t ∈ Icc t₀ (t₀ + 2 * π), C.param (circlePoint (ψ t)) = e (circlePoint t) :=
    fun t ht => by
      rw [hψ t ht]
      exact (hp.param_coord (by simp [norm_circlePoint])).2
  have hR' : ∀ q ∈ R, q ∉ C.param '' closedBall 0 1 := by rwa [hp.image_closedBall]
  have hs := hp.side (harc (u := t₀) (v := t₁)) hi
  have ht := hp.side (harc (u := t₁) (v := t₀ + 2 * π)) hj
  have hs' := hp.side_open (harc (u := t₀) (v := t₁)) (isClosed_circles P false i) hi'
  have ht' := hp.side_open (harc (u := t₁) (v := t₀ + 2 * π)) (isClosed_circles P true j) hj'
  have hsub₀ : Icc t₀ t₁ ⊆ Icc t₀ (t₀ + 2 * π) := Icc_subset_Icc le_rfl h10.le
  have hsub₁ : Icc t₁ (t₀ + 2 * π) ⊆ Icc t₀ (t₀ + 2 * π) := Icc_subset_Icc h01.le le_rfl
  rcases hcase with ⟨hmono, hend⟩ | ⟨hanti, hend⟩
  · have l0 := hmono hm0 hm1 h01
    have l1 := hmono hm1 hm2 h10
    rw [image_arc_of_mono hc (fun u hu => hψ u (hsub₀ hu)) (hmono.monotoneOn.mono hsub₀) h01.le
      (by linarith)] at hs hs'
    rw [image_arc_of_mono hc (fun u hu => hψ u (hsub₁ hu)) (hmono.monotoneOn.mono hsub₁) h10.le
      (by linarith), hend] at ht ht'
    exact ⟨⟨C, ψ t₀, ψ t₁, l0, by linarith, hxT.1, hxT.2, R, hR', by rw [hpt t₀ hm0, hx],
      by rw [hpt t₁ hm1, hy], i, j, hs, ht, hs', ht'⟩, rfl⟩
  · exfalso
    have l0 := hanti hm0 hm1 h01
    have l1 := hanti hm1 hm2 h10
    rw [image_arc_of_anti hc (fun u hu => hψ u (hsub₀ hu)) (hanti.antitoneOn.mono hsub₀) h01.le
      (by linarith)] at hs hs'
    rw [image_arc_of_anti hc (fun u hu => hψ u (hsub₁ hu)) (hanti.antitoneOn.mono hsub₁) h10.le
      (by linarith), ← Corners.arc_add_two_pi, ← hend] at ht ht'
    set M : BigonModel (P.circles false) (P.circles true) y x :=
      ⟨C, ψ t₁, ψ t₀, l0, by linarith, hyT.1, hyT.2, R, hR', by rw [hpt t₁ hm1, hy],
        by rw [hpt t₀ hm0, hx], i, j, hs, ht, hs', ht'⟩
    obtain ⟨u, hW, -, hdom, -⟩ := exists_singleton_bigon M (isClosed_circles P false)
      (isClosed_circles P true) (pairwise_disjoint_circles P false)
      (pairwise_disjoint_circles P true) P.dense_off (f := f)
      (fun q hq h => hf₁ q hq (hp.image_ball ▸ h))
      (fun q hq h => hf₀ q hq (hp.image_closedBall ▸ h))
    have hmem : e (circlePoint t₀) ∈ P.crossings := CurvePair.mem_crossings_of_mem_points hxT
      (hx ▸ Multiset.mem_cons_self _ _)
    have hne : e (circlePoint t₀) ≠ e (circlePoint t₁) := fun h =>
      circlePoint_ne h01 h10 (hp.injOn (by simp [norm_circlePoint]) (by simp [norm_circlePoint]) h)
    have hnR : e (circlePoint t₀) ∉ R := fun h =>
      hR _ h ⟨_, by simp [norm_circlePoint], rfl⟩
    have hcount := P.count_eq_of_hasDefect_swap hdef (P.hasDefect_of_isDomain hdom) ⟨_, hmem⟩
    simp [hx, hy, hne, Multiset.count_eq_zero_of_notMem hnR] at hcount

/-- **The model of an embedded bigon that is the domain of a class.** -/
theorem exists_bigonModel (P : CurvePair S d) {C : DiscChart S} {e : ℂ → S}
    (hp : IsParametrisationOf C e) (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true)) {f : S → ℤ}
    {φ : WhitneyClass (torus (P.circles false)) (torus (P.circles true)) x y}
    (hφ : IsDomain (P.circles false) (P.circles true) φ f)
    (hf₁ : ∀ q ∈ P.off, q ∈ e '' ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ P.off, q ∉ e '' closedBall 0 1 → f q = 0) {t₀ t₁ : ℝ} (h01 : t₀ < t₁)
    (h10 : t₁ < t₀ + 2 * π) {R : Multiset S} (hR : ∀ q ∈ R, q ∉ e '' closedBall 0 1)
    (hx : points x = e (circlePoint t₀) ::ₘ R) (hy : points y = e (circlePoint t₁) ::ₘ R)
    {i j : Fin d} (hi : ∀ ζ ∈ arc t₀ t₁, e ζ ∈ P.circles false i)
    (hj : ∀ ζ ∈ arc t₁ (t₀ + 2 * π), e ζ ∈ P.circles true j)
    (hi' : ∀ ζ ∈ arc t₀ t₁, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
      e ξ ∈ P.circles false i → ξ ∈ arc t₀ t₁)
    (hj' : ∀ ζ ∈ arc t₁ (t₀ + 2 * π), ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
      e ξ ∈ P.circles true j → ξ ∈ arc t₁ (t₀ + 2 * π)) :
    ∃ M : BigonModel (P.circles false) (P.circles true) x y, M.chart = C :=
  exists_bigonModel_of_hasDefect P hp hxT hyT (P.hasDefect_of_isDomain hφ) hf₁ hf₀ h01 h10 hR hx hy
    hi hj hi' hj'

/-- **The model of an embedded square.** An embedded closed disc with four sides alternately on
curves of the two families, open in them, with opposite corners in `x` and in `y`, whose indicator
has the corners of a domain from `x` to `y`, gives a square model from `x` to `y` in every chart with
the same disc and circle. -/
theorem exists_squareModel (P : CurvePair S d) {C : DiscChart S} {e : ℂ → S}
    (hp : IsParametrisationOf C e) (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true)) {f : S → ℤ}
    (hdef : P.HasDefect x y f)
    (hf₁ : ∀ q ∈ P.off, q ∈ e '' ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ P.off, q ∉ e '' closedBall 0 1 → f q = 0) (T : Corners) {R : Multiset S}
    (hR : ∀ q ∈ R, q ∉ e '' closedBall 0 1)
    (hx : points x = e (circlePoint T.θ₀) ::ₘ e (circlePoint T.θ₂) ::ₘ R)
    (hy : points y = e (circlePoint T.θ₁) ::ₘ e (circlePoint T.θ₃) ::ₘ R)
    {i j k l : Fin d} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : ∀ ζ ∈ arc T.θ₀ T.θ₁, e ζ ∈ P.circles false i)
    (hj : ∀ ζ ∈ arc T.θ₂ T.θ₃, e ζ ∈ P.circles false j)
    (hk : ∀ ζ ∈ arc T.θ₁ T.θ₂, e ζ ∈ P.circles true k)
    (hl : ∀ ζ ∈ arc T.θ₃ (T.θ₀ + 2 * π), e ζ ∈ P.circles true l)
    (hi' : ∀ ζ ∈ arc T.θ₀ T.θ₁, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
      e ξ ∈ P.circles false i → ξ ∈ arc T.θ₀ T.θ₁)
    (hj' : ∀ ζ ∈ arc T.θ₂ T.θ₃, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
      e ξ ∈ P.circles false j → ξ ∈ arc T.θ₂ T.θ₃)
    (hk' : ∀ ζ ∈ arc T.θ₁ T.θ₂, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
      e ξ ∈ P.circles true k → ξ ∈ arc T.θ₁ T.θ₂)
    (hl' : ∀ ζ ∈ arc T.θ₃ (T.θ₀ + 2 * π), ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
      e ξ ∈ P.circles true l → ξ ∈ arc T.θ₃ (T.θ₀ + 2 * π)) :
    ∃ M : SquareModel (P.circles false) (P.circles true) x y, M.chart = C := by
  classical
  obtain ⟨t₀, t₁, t₂, t₃, h01, h12, h23, h30⟩ := T
  dsimp only at *
  have harc : ∀ {u v : ℝ}, arc u v ⊆ closedBall (0 : ℂ) 1 := fun {u v} z hz =>
    mem_closedBall_zero_iff.2 (norm_of_mem_arc hz).le
  have hc := hp.continuousOn_coord.mono sphere_subset_closedBall
  obtain ⟨ψ, hψ, hcase⟩ := exists_circle_angles hc hp.mapsTo_sphere
    (hp.injOn_coord.mono sphere_subset_closedBall) t₀
  have hπ := Real.pi_pos
  have hm0 : t₀ ∈ Icc t₀ (t₀ + 2 * π) := left_mem_Icc.2 (by linarith)
  have hm1 : t₁ ∈ Icc t₀ (t₀ + 2 * π) := ⟨by linarith, by linarith⟩
  have hm2 : t₂ ∈ Icc t₀ (t₀ + 2 * π) := ⟨by linarith, by linarith⟩
  have hm3 : t₃ ∈ Icc t₀ (t₀ + 2 * π) := ⟨by linarith, by linarith⟩
  have hm4 : t₀ + 2 * π ∈ Icc t₀ (t₀ + 2 * π) := right_mem_Icc.2 (by linarith)
  have hpt : ∀ t ∈ Icc t₀ (t₀ + 2 * π), C.param (circlePoint (ψ t)) = e (circlePoint t) :=
    fun t ht => by
      rw [hψ t ht]
      exact (hp.param_coord (by simp [norm_circlePoint])).2
  have hR' : ∀ q ∈ R, q ∉ C.param '' closedBall 0 1 := by rwa [hp.image_closedBall]
  have s₀ := hp.side (harc (u := t₀) (v := t₁)) hi
  have s₂ := hp.side (harc (u := t₂) (v := t₃)) hj
  have s₁ := hp.side (harc (u := t₁) (v := t₂)) hk
  have s₃ := hp.side (harc (u := t₃) (v := t₀ + 2 * π)) hl
  have o₀ := hp.side_open (harc (u := t₀) (v := t₁)) (isClosed_circles P false i) hi'
  have o₂ := hp.side_open (harc (u := t₂) (v := t₃)) (isClosed_circles P false j) hj'
  have o₁ := hp.side_open (harc (u := t₁) (v := t₂)) (isClosed_circles P true k) hk'
  have o₃ := hp.side_open (harc (u := t₃) (v := t₀ + 2 * π)) (isClosed_circles P true l) hl'
  have hsub : ∀ {u v : ℝ}, t₀ ≤ u → v ≤ t₀ + 2 * π → Icc u v ⊆ Icc t₀ (t₀ + 2 * π) :=
    fun hu hv => Icc_subset_Icc hu hv
  rcases hcase with ⟨hmono, hend⟩ | ⟨hanti, hend⟩
  · have l0 := hmono hm0 hm1 h01
    have l1 := hmono hm1 hm2 h12
    have l2 := hmono hm2 hm3 h23
    have l3 := hmono hm3 hm4 h30
    have him : ∀ {u v : ℝ}, t₀ ≤ u → v ≤ t₀ + 2 * π → u ≤ v → ψ v < ψ u + 2 * π →
        (C.coord ∘ e) '' arc u v = arc (ψ u) (ψ v) := fun hu hv huv h =>
      image_arc_of_mono hc (fun w hw => hψ w (hsub hu hv hw))
        (hmono.monotoneOn.mono (hsub hu hv)) huv h
    rw [him le_rfl hm1.2 h01.le (by linarith)] at s₀ o₀
    rw [him hm1.1 hm2.2 h12.le (by linarith)] at s₁ o₁
    rw [him hm2.1 hm3.2 h23.le (by linarith)] at s₂ o₂
    rw [him hm3.1 le_rfl h30.le (by linarith), hend] at s₃ o₃
    exact ⟨⟨C, ⟨ψ t₀, ψ t₁, ψ t₂, ψ t₃, l0, l1, l2, by linarith⟩, hxT.1, hxT.2, R, hR',
      by rw [hpt t₀ hm0, hpt t₂ hm2, hx], by rw [hpt t₁ hm1, hpt t₃ hm3, hy], i, j, k, l, hij, hkl,
      s₀, s₂, s₁, s₃, o₀, o₂, o₁, o₃⟩, rfl⟩
  · exfalso
    have l0 := hanti hm0 hm1 h01
    have l1 := hanti hm1 hm2 h12
    have l2 := hanti hm2 hm3 h23
    have l3 := hanti hm3 hm4 h30
    have him : ∀ {u v : ℝ}, t₀ ≤ u → v ≤ t₀ + 2 * π → u ≤ v → ψ u < ψ v + 2 * π →
        (C.coord ∘ e) '' arc u v = arc (ψ v) (ψ u) := fun hu hv huv h =>
      image_arc_of_anti hc (fun w hw => hψ w (hsub hu hv hw))
        (hanti.antitoneOn.mono (hsub hu hv)) huv h
    rw [him le_rfl hm1.2 h01.le (by linarith)] at s₀ o₀
    rw [him hm1.1 hm2.2 h12.le (by linarith)] at s₁ o₁
    rw [him hm2.1 hm3.2 h23.le (by linarith)] at s₂ o₂
    rw [him hm3.1 le_rfl h30.le (by linarith), ← Corners.arc_add_two_pi, ← hend] at s₃ o₃
    set M : SquareModel (P.circles false) (P.circles true) y x :=
      ⟨C, ⟨ψ t₃, ψ t₂, ψ t₁, ψ t₀, l2, l1, l0, by linarith⟩, hyT.1, hyT.2, R, hR',
        by rw [hpt t₃ hm3, hpt t₁ hm1, hy, Multiset.cons_swap],
        by rw [hpt t₂ hm2, hpt t₀ hm0, hx, Multiset.cons_swap],
        j, i, k, l, hij.symm, hkl, s₂, s₀, s₁, s₃, o₂, o₀, o₁, o₃⟩
    obtain ⟨u, hW, -, hdom, -⟩ := exists_singleton_square M (isClosed_circles P false)
      (isClosed_circles P true) (pairwise_disjoint_circles P false)
      (pairwise_disjoint_circles P true) P.dense_off (f := f)
      (fun q hq h => hf₁ q hq (hp.image_ball ▸ h))
      (fun q hq h => hf₀ q hq (hp.image_closedBall ▸ h))
    have hmem : e (circlePoint t₀) ∈ P.crossings := CurvePair.mem_crossings_of_mem_points hxT
      (hx ▸ Multiset.mem_cons_self _ _)
    have hne : ∀ t : ℝ, t₀ < t → t < t₀ + 2 * π → e (circlePoint t₀) ≠ e (circlePoint t) :=
      fun t h1 h2 h => circlePoint_ne h1 h2
        (hp.injOn (by simp [norm_circlePoint]) (by simp [norm_circlePoint]) h)
    have hnR : e (circlePoint t₀) ∉ R := fun h =>
      hR _ h ⟨_, by simp [norm_circlePoint], rfl⟩
    have hcount := P.count_eq_of_hasDefect_swap hdef (P.hasDefect_of_isDomain hdom) ⟨_, hmem⟩
    simp [hx, hy, hne t₁ h01 (by linarith),
      hne t₂ (by linarith) (by linarith), hne t₃ (by linarith) h30,
      Multiset.count_eq_zero_of_notMem hnR] at hcount

end NICE

end FloerAnalysis
