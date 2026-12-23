/-
The middle of a thickened surface as topological walls.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.FlatGraph.Thickened
import Canon.DefectTQFT.Proofs.RTDefect.Value.Pattern
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FieldTheoryResults.RTDefect.HalfBalls

/-!
# The middle of a thickened surface as topological walls

A thickening of a closed surface is injective on a tube around the surface, and its middle,
coloured by one algebra, with the half of the tube towards which the normal points as front side,
is a tame wall.  Tame walls with the same points have the same front side near a point as soon as
they have common points on both sides arbitrarily close to it.

## Main definitions

* `FieldTheoryResults.RTDefect.thickenedMiddle Φ ε A`: the middle as walls.

## Main results

* `FieldTheoryResults.RTDefect.exists_thickenedTube`: a tube exists.
* `FieldTheoryResults.RTDefect.isTameOn_thickenedMiddle`: the middle is tame.
* `FieldTheoryResults.RTDefect.eventually_mem_front_of_sides`: the comparison of front sides.
-/

open Set Filter Topology Function CategoryTheory MonoidalCategory DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

section Middle

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The middle of a tube `Φ` around the surface `Y`, of width `ε`, as walls with the colour `A`
whose front is the half with positive second coordinate. -/
def thickenedMiddle (Φ : Y × ℝ → X) (ε : ℝ) (A : WallAlgebra θ) : WallPattern θ X where
  support := range fun p => Φ (p, 0)
  front := Φ '' ((univ : Set Y) ×ˢ Ioo 0 ε)
  colour _ := A

variable {Φ : Y × ℝ → X} {ε : ℝ} {A : WallAlgebra θ}

omit [TopologicalSpace Y] in
/-- A point of the tube lies on the middle exactly at height zero. -/
theorem mem_support_thickenedMiddle (hε : 0 < ε)
    (hinj : InjOn Φ ((univ : Set Y) ×ˢ Ioo (-ε) ε)) {p : Y} {s : ℝ} (hs : s ∈ Ioo (-ε) ε) :
    Φ (p, s) ∈ (thickenedMiddle Φ ε A).support ↔ s = 0 := by
  refine ⟨?_, fun h => ⟨p, by rw [h]⟩⟩
  rintro ⟨q, hq⟩
  exact (Prod.ext_iff.1 (hinj ⟨mem_univ _, neg_lt_zero.2 hε, hε⟩ ⟨mem_univ _, hs⟩ hq)).2.symm

omit [TopologicalSpace Y] in
/-- A point of the tube lies on the front exactly at positive height. -/
theorem mem_front_thickenedMiddle (hε : 0 < ε)
    (hinj : InjOn Φ ((univ : Set Y) ×ˢ Ioo (-ε) ε)) {p : Y} {s : ℝ} (hs : s ∈ Ioo (-ε) ε) :
    Φ (p, s) ∈ (thickenedMiddle Φ ε A).front ↔ 0 < s := by
  refine ⟨?_, fun h => ⟨(p, s), ⟨mem_univ _, h, hs.2⟩, rfl⟩⟩
  rintro ⟨⟨q, t⟩, ⟨-, ht⟩, hq⟩
  have := (Prod.ext_iff.1
    (hinj ⟨mem_univ _, (neg_lt_zero.2 hε).trans ht.1, ht.2⟩ ⟨mem_univ _, hs⟩ hq)).2
  exact (show t = s from this) ▸ ht.1

omit [TopologicalSpace Y] in
/-- The middle is off the front. -/
theorem notMem_front_thickenedMiddle (hε : 0 < ε)
    (hinj : InjOn Φ ((univ : Set Y) ×ˢ Ioo (-ε) ε)) {x : X}
    (hx : x ∈ (thickenedMiddle Φ ε A).support) : x ∉ (thickenedMiddle Φ ε A).front := by
  obtain ⟨p, rfl⟩ := hx
  exact fun h => ((mem_front_thickenedMiddle hε hinj ⟨neg_lt_zero.2 hε, hε⟩).1 h).false

end Middle

section Sides

variable {X : Type*} [TopologicalSpace X] {n : ℕ} [NeZero n] {W W' : WallPattern θ X} {U : Set X}

/-- **Common points on both sides give the same front side.**  Two tame walls with the same
points, with points arbitrarily close to one of their points that lie on the front of both and
others that lie on the front of neither, have the same front side near it. -/
theorem eventually_mem_front_of_sides (hW : W.IsTameOn n U) (hW' : W'.IsTameOn n U)
    (hsupp : W'.support = W.support) (hoff : ∀ y ∈ W.support, y ∉ W.front)
    (hoff' : ∀ y ∈ W.support, y ∉ W'.front) {x : X} (hx : x ∈ W.support ∩ U)
    (hpos : ∃ᶠ w in 𝓝 x, w ∉ W.support ∧ w ∈ W.front ∧ w ∈ W'.front)
    (hneg : ∃ᶠ w in 𝓝 x, w ∉ W.support ∧ w ∉ W.front ∧ w ∉ W'.front) :
    ∀ᶠ y in 𝓝 x, y ∈ W'.front ↔ y ∈ W.front := by
  obtain ⟨φ, hxφ, hφ⟩ := hW.exists_chart x hx
  obtain ⟨ψ, hxψ, hψ⟩ := hW'.exists_chart x (hsupp ▸ hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds
    (φ.map_source hxφ)) ((φ.continuousAt_symm (φ.map_source hxφ)).preimage_mem_nhds
      (by rw [φ.left_inv hxφ]; exact ψ.open_source.mem_nhds hxψ)))
  set B := Metric.ball (φ x) r
  set V := φ.source ∩ φ ⁻¹' B
  have hV : V ∈ 𝓝 x := inter_mem (φ.open_source.mem_nhds hxφ)
    ((φ.continuousAt hxφ).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  have hVψ : ∀ w ∈ V, w ∈ ψ.source := fun w hw => φ.left_inv hw.1 ▸ (hball hw.2).2
  have hne : ∀ w ∈ V, w ∉ W.support → φ w 0 ≠ 0 ∧ ψ w 0 ≠ 0 := fun w hw h =>
    ⟨fun h0 => h ((hφ w hw.1).1.2 h0), fun h0 => h (hsupp ▸ (hψ w (hVψ w hw)).1.2 h0)⟩
  have hiff : ∀ w ∈ V, w ∉ W.support →
      (w ∈ W.front ↔ 0 < φ w 0) ∧ (w ∈ W'.front ↔ 0 < ψ w 0) := fun w hw h =>
    ⟨⟨fun hm => (hne w hw h).1.lt_or_gt.resolve_left fun hlt => (hφ w hw.1).2.2 hlt hm,
        (hφ w hw.1).2.1⟩,
      ⟨fun hm => (hne w hw h).2.lt_or_gt.resolve_left fun hlt => (hψ w (hVψ w hw)).2.2 hlt hm,
        (hψ w (hVψ w hw)).2.1⟩⟩
  -- the sign is constant on each half of the ball
  have hconst : ∀ σ : ℝ, ∀ w ∈ V, ∀ w₀ ∈ V, 0 < σ * φ w 0 → 0 < σ * φ w₀ 0 →
      0 < σ * ψ w₀ 0 → 0 < σ * ψ w 0 := by
    intro σ w hw w₀ hw₀ h₁ h₀ hf₀
    set H := {v : EuclideanSpace ℝ (Fin n) | v ∈ B ∧ 0 < σ * v 0}
    have hH : IsPreconnected H :=
      ((convex_ball (φ x) r).inter (convex_halfSpace_gt (f := fun v : EuclideanSpace ℝ (Fin n) =>
        σ * v 0) ⟨fun a b => by simp [mul_add], fun c a => by simp; ring⟩ 0)).isPreconnected
    have hcont : ContinuousOn (fun v => σ * ψ (φ.symm v) 0) H :=
      continuousOn_const.mul ((PiLp.continuous_apply 2 _ 0).comp_continuousOn
        (ψ.continuousOn.comp (φ.continuousOn_symm.mono fun v hv => (hball hv.1).1)
          fun v hv => (hball hv.1).2))
    rw [← φ.left_inv hw.1]
    by_contra hneg
    obtain ⟨v, hv, hv0⟩ := hH.intermediate_value (show φ w ∈ H from ⟨hw.2, h₁⟩)
      (show φ w₀ ∈ H from ⟨hw₀.2, h₀⟩) hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hneg, by rw [φ.left_inv hw₀.1]; exact hf₀.le⟩)
    have hvV : φ.symm v ∈ V :=
      ⟨φ.map_target (hball hv.1).1, by rw [mem_preimage, φ.right_inv (hball hv.1).1]; exact hv.1⟩
    rcases mul_eq_zero.1 hv0 with hσ | hz
    · simp [hσ] at hf₀
    · have := hv.2
      rw [← φ.right_inv (hball hv.1).1, (hφ _ hvV.1).1.1 (hsupp ▸ (hψ _ (hVψ _ hvV)).1.2 hz),
        mul_zero] at this
      exact this.false
  obtain ⟨p, ⟨hp, hp₁, hp₂⟩, hpV⟩ := (hpos.and_eventually hV).exists
  obtain ⟨q, ⟨hq, hq₁, hq₂⟩, hqV⟩ := (hneg.and_eventually hV).exists
  filter_upwards [hV] with w hw
  by_cases hws : w ∈ W.support
  · exact iff_of_false (hoff' w hws) (hoff w hws)
  rw [(hiff w hw hws).1, (hiff w hw hws).2]
  rcases (hne w hw hws).1.lt_or_gt with h | h
  · refine iff_of_false (fun h' => ?_) h.asymm
    have hqφ := lt_of_le_of_ne (not_lt.1 fun h0 => hq₁ ((hiff q hqV hq).1.2 h0)) (hne q hqV hq).1
    have hqψ := lt_of_le_of_ne (not_lt.1 fun h0 => hq₂ ((hiff q hqV hq).2.2 h0)) (hne q hqV hq).2
    have := hconst (-1) w hw q hqV (by linarith) (by linarith) (by linarith)
    linarith
  · refine iff_of_true ?_ h
    have := hconst 1 w hw p hpV (by linarith) (by linarith [(hiff p hpV hp).1.1 hp₁])
      (by linarith [(hiff p hpV hp).2.1 hp₂])
    linarith

end Sides

section Tube

variable {F : BordismB.ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {Φ : F.carrier × ℝ → X}

/-- **A tube around a thickened surface**: on a neighbourhood of constant width of the surface
the thickening is an injective local diffeomorphism. -/
theorem exists_thickenedTube (hΦ : IsThickening o Φ) :
    ∃ ε > (0 : ℝ), InjOn Φ ((univ : Set F.carrier) ×ˢ Ioo (-ε) ε) ∧
      ∀ z ∈ (univ : Set F.carrier) ×ˢ Ioo (-ε) ε,
        IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ z := by
  have hloc : ∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ (p, (0 : ℝ)) :=
    fun p => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => hΦ.1.contMDiffAt)
      (bijective_mfderiv_thickening hΦ p)
  set G := {z : F.carrier × ℝ | IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ z}
  have hK : IsCompact ((univ : Set F.carrier) ×ˢ ({0} : Set ℝ)) :=
    isCompact_univ.prod isCompact_singleton
  have hlocinj : ∀ z : F.carrier × ℝ, z ∈ G → ∃ U ∈ 𝓝 z, InjOn Φ U := fun z hz =>
    ⟨_, hz.localInverse.open_target.mem_nhds hz.localInverse_mem_target,
      fun a ha b hb h => by rw [← hz.localInverse_left_inv ha, h, hz.localInverse_left_inv hb]⟩
  have hinj : InjOn Φ ((univ : Set F.carrier) ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨p, s⟩ ⟨-, rfl⟩ ⟨q, t⟩ ⟨-, rfl⟩ h
    rw [hΦ.2.1 h]
  obtain ⟨T, hT, hTi⟩ := hinj.exists_mem_nhdsSet hK (fun z _ => hΦ.1.continuous.continuousAt)
    fun z hz => hlocinj z (by obtain ⟨-, hz⟩ := hz; rw [show z = (z.1, 0) from Prod.ext rfl hz]; exact hloc _)
  have hG : G ∈ 𝓝ˢ ((univ : Set F.carrier) ×ˢ ({0} : Set ℝ)) := by
    refine (mem_nhdsSet_iff_forall).2 fun z ⟨_, hz⟩ => ?_
    rw [show z = (z.1, 0) from Prod.ext rfl hz]
    obtain ⟨e, he, heq⟩ := hloc z.1
    exact mem_of_superset (e.open_source.mem_nhds he) fun w hw => ⟨e, hw, heq⟩
  have hmem := inter_mem hT hG
  rw [isCompact_univ.nhdsSet_prod_eq isCompact_singleton, mem_prod_iff] at hmem
  obtain ⟨P, hP, I, hI, hPI⟩ := hmem
  rw [nhdsSet_singleton] at hI
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.1 hI
  rw [nhdsSet_univ, Filter.mem_top] at hP
  have hsub : (univ : Set F.carrier) ×ˢ Ioo (-ε) ε ⊆ T ∩ G := fun z hz =>
    hPI ⟨hP ▸ mem_univ z.1, hεI (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact hz.2)⟩
  exact ⟨ε, hε, hTi.mono fun z hz => (hsub hz).1, fun z hz => (hsub hz).2⟩

/-- The line and the plane make space. -/
private def heightFirst : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[v.2, v.1 0, v.1 1]
  invFun w := (!₂[w 1, w 2], w 0)
  left_inv v := by
    refine Prod.ext ?_ rfl
    ext l
    fin_cases l <;> rfl
  right_inv w := by
    ext l
    fin_cases l <;> rfl
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  continuous_invFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)).prodMk (by fun_prop)

variable {ε : ℝ} {A : WallAlgebra θ}

omit [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
/-- **The middle of a tube is tame.** -/
theorem isTameOn_thickenedMiddle (hε : 0 < ε) (hc : Continuous Φ)
    (hinj : InjOn Φ ((univ : Set F.carrier) ×ˢ Ioo (-ε) ε))
    (hloc : ∀ z ∈ (univ : Set F.carrier) ×ˢ Ioo (-ε) ε,
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ z) :
    (thickenedMiddle Φ ε A).IsTameOn 3 univ where
  isClosed := (isCompact_range (hc.comp (Continuous.prodMk_left 0))).isClosed
  exists_chart := by
    rintro x ⟨⟨p, rfl⟩, -⟩
    have : Nonempty (F.carrier × ℝ) := ⟨(p, 0)⟩
    have hopen : IsOpen ((univ : Set F.carrier) ×ˢ Ioo (-ε) ε) := isOpen_univ.prod isOpen_Ioo
    obtain ⟨e, he, heΦ⟩ : ∃ e : OpenPartialHomeomorph (F.carrier × ℝ) X,
        e.source = (univ : Set F.carrier) ×ˢ Ioo (-ε) ε ∧ ⇑e = Φ := by
      refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
        (InjOn.toPartialEquiv Φ _ hinj) hc.continuousOn ?_ hopen, rfl, rfl⟩
      refine IsOpenMap.of_nhds_le fun z => ?_
      show 𝓝 (Φ z.1) ≤ map (Φ ∘ Subtype.val) (𝓝 z)
      rw [← map_map, map_nhds_subtype_val]
      erw [hopen.nhdsWithin_eq z.2]
      obtain ⟨d, hd, hdeq⟩ := hloc _ z.2
      have h := d.toOpenPartialHomeomorph.map_nhds_eq hd
      change map (d : F.carrier × ℝ → X) _ = 𝓝 (d z.1) at h
      rw [hdeq hd, ← h, map_congr (hdeq.eventuallyEq_of_mem (d.open_source.mem_nhds hd))]
    set χ := chartAt (EuclideanSpace ℝ (Fin 2)) p
    refine ⟨e.symm.trans ((χ.prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph heightFirst),
      ?_, ?_⟩
    · have hp : (p, (0 : ℝ)) ∈ e.source := by rw [he]; exact ⟨mem_univ _, neg_lt_zero.2 hε, hε⟩
      refine ⟨?_, ?_⟩
      · show Φ (p, 0) ∈ e.target
        rw [← heΦ]
        exact e.map_source hp
      · simp only [mem_preimage, ← heΦ]
        erw [e.left_inv hp]
        exact ⟨mem_chart_source _ p, trivial⟩
    · rintro y ⟨hy, -⟩
      obtain ⟨⟨q, s⟩, hqs, rfl⟩ : ∃ z ∈ e.source, e z = y :=
        ⟨_, e.map_target hy, e.right_inv hy⟩
      have hs : s ∈ Ioo (-ε) ε := (he ▸ hqs : (q, s) ∈ (univ : Set F.carrier) ×ˢ Ioo (-ε) ε).2
      have h0 : (e.symm.trans ((χ.prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph
          heightFirst)) (e (q, s)) 0 = s := by
        show heightFirst (Prod.map χ id (e.symm (e (q, s)))) 0 = s
        rw [e.left_inv hqs]
        rfl
      rw [h0, heΦ, mem_support_thickenedMiddle hε hinj hs, mem_front_thickenedMiddle hε hinj hs]
      exact ⟨Iff.rfl, id, fun h => h.asymm⟩
  eventually_colour_eq _ := Eventually.of_forall fun _ => rfl

end Tube

end FieldTheoryResults.RTDefect

end
