/-
Continuation of agreeing front sides along walls.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Value.Pattern
import Canon.Lemmas.FieldTheoryResults.RTDefect.HalfBalls

/-!
# Front sides that agree continue along the walls

A map between tame walls that respects their points respects the front sides near a point as soon
as it does so near points of the walls arbitrarily close to it, so also along a segment in the
walls at one end of which it does.

## Main results

* `FieldTheoryResults.RTDefect.eventually_mem_front_of_frequently`
* `FieldTheoryResults.RTDefect.eventually_mem_front_of_segment`
-/

open Set Filter Topology CategoryTheory MonoidalCategory
open DefectTQFT.RTDefect

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} [NeZero n]
  {W : WallPattern θ X} {W' : WallPattern θ Y} {U : Set X} {U' : Set Y} {h : X → Y}

/-- **Agreement near points arbitrarily close gives agreement.**  Between tame walls with
corresponding points, front sides that correspond near points of the walls arbitrarily close to a
point correspond near it. -/
theorem eventually_mem_front_of_frequently (hW : W.IsTameOn n U) (hW' : W'.IsTameOn n U')
    (hh : Continuous h) (hsupp : ∀ y, h y ∈ W'.support ↔ y ∈ W.support)
    (hoff : ∀ y ∈ W.support, y ∉ W.front) (hoff' : ∀ y ∈ W'.support, y ∉ W'.front)
    {x : X} (hx : x ∈ W.support ∩ U) (hx' : h x ∈ U')
    (hfr : ∃ᶠ p in 𝓝 x, p ∈ W.support ∧ ∀ᶠ y in 𝓝 p, h y ∈ W'.front ↔ y ∈ W.front) :
    ∀ᶠ y in 𝓝 x, h y ∈ W'.front ↔ y ∈ W.front := by
  obtain ⟨φ, hxφ, hφ⟩ := hW.exists_chart x hx
  obtain ⟨ψ, hxψ, hψ⟩ := hW'.exists_chart (h x) ⟨(hsupp x).2 hx.1, hx'⟩
  set V := φ.source ∩ h ⁻¹' ψ.source with hV
  have hVo : IsOpen V := φ.open_source.inter (ψ.open_source.preimage hh)
  have hVx : V ∈ 𝓝 x := hVo.mem_nhds ⟨hxφ, hxψ⟩
  let f : X → ℝ := fun y => ψ (h y) 0
  let g : X → ℝ := fun y => φ y 0
  have hf : ContinuousOn f V := (PiLp.continuous_apply 2 _ 0).comp_continuousOn
    (ψ.continuousOn.comp hh.continuousOn fun y hy => hy.2)
  have hne : ∀ y ∈ V, g y ≠ 0 → f y ≠ 0 := fun y hy hg hf0 =>
    hg ((hφ y hy.1).1.1 ((hsupp y).1 ((hψ _ hy.2).1.2 hf0)))
  have hiff : ∀ y ∈ V, g y ≠ 0 → (y ∈ W.front ↔ 0 < g y) ∧ (h y ∈ W'.front ↔ 0 < f y) := by
    refine fun y hy hg => ⟨⟨fun hm => ?_, (hφ y hy.1).2.1⟩, fun hm => ?_, (hψ _ hy.2).2.1⟩
    · exact hg.lt_or_gt.resolve_left fun hlt => (hφ y hy.1).2.2 hlt hm
    · exact (hne y hy hg).lt_or_gt.resolve_left fun hlt => (hψ _ hy.2).2.2 hlt hm
  have hag : Agree f g x := by
    refine Agree.of_frequently (φ := φ) (g := g) (fun _ _ => rfl) hxφ hVx hf hne ?_
    refine (hfr.and_eventually hVx).mono ?_
    rintro p ⟨⟨hps, hev⟩, hpV⟩
    refine ⟨(hφ p hpV.1).1.1 hps, ?_⟩
    filter_upwards [hev, hVo.mem_nhds hpV] with y hy hyV hgy
    rw [← (hiff y hyV hgy).2, hy, (hiff y hyV hgy).1]
  filter_upwards [hag, hVx] with y hy hyV
  by_cases hg : g y = 0
  · have hys : y ∈ W.support := (hφ y hyV.1).1.2 hg
    exact iff_of_false (hoff' _ ((hsupp y).2 hys)) (hoff y hys)
  · rw [(hiff y hyV hg).1, (hiff y hyV hg).2, hy hg]

/-- **Agreement continues along a segment in the walls.** -/
theorem eventually_mem_front_of_segment (hW : W.IsTameOn n U) (hW' : W'.IsTameOn n U')
    (hh : Continuous h) (hsupp : ∀ y, h y ∈ W'.support ↔ y ∈ W.support)
    (hoff : ∀ y ∈ W.support, y ∉ W.front) (hoff' : ∀ y ∈ W'.support, y ∉ W'.front)
    {γ : ℝ → X} (hγ : Continuous γ) {a b : ℝ}
    (hseg : ∀ t ∈ Icc a b, γ t ∈ W.support ∩ U ∧ h (γ t) ∈ U')
    (ha : ∀ᶠ y in 𝓝 (γ a), h y ∈ W'.front ↔ y ∈ W.front) :
    ∀ t ∈ Icc a b, ∀ᶠ y in 𝓝 (γ t), h y ∈ W'.front ↔ y ∈ W.front := by
  set A := {t | ∀ᶠ y in 𝓝 (γ t), h y ∈ W'.front ↔ y ∈ W.front}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun t ht =>
    hγ.continuousAt.eventually (eventually_eventually_nhds.2 ht)
  refine IsClosed.Icc_subset_of_forall_exists_gt (s := A) ?_ ha fun t ht y hy => ?_
  · refine isClosed_iff_frequently.2 fun t ht => ?_
    have ht' : t ∈ Icc a b :=
      isClosed_Icc.closure_subset (mem_closure_iff_frequently.2 (ht.mono fun s hs => hs.2))
    exact ⟨eventually_mem_front_of_frequently hW hW' hh hsupp hoff hoff' (hseg t ht').1
      (hseg t ht').2 ((hγ.tendsto t).frequently
        (ht.mono fun s hs => ⟨(hseg s hs.2).1.1, hs.1⟩)), ht'⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA t ht.1
    refine ⟨min y (t + ε / 2), hball ?_, lt_min hy (by linarith), min_le_left _ _⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 (lt_min hy (by linarith)))]
    linarith [min_le_right y (t + ε / 2)]

end FieldTheoryResults.RTDefect

end
