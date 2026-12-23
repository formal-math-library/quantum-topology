/-
The sides of an embedded polygon with coefficient one.
-/
import Canon.Lemmas.FloerAnalysis.NICE.PolygonLocal

/-!
# The sides of an embedded polygon

Let a function constant on regions take the values zero and one, let no crossing have three
quarters of value one, and let a closed disc be embedded onto the closure of the regions of value
one.  A crossing on the circle has one quarter or two neighbouring quarters of value one, two
opposite ones would disconnect the disc there.  So the circle is cut by the corners into sides;
each side lies on one curve and is open in it, and the families alternate at the corners.

## Main results

* `FloerAnalysis.Cells.CurvePair.IsPolygonDisc.exists_side`: a side lies on one curve.
* `FloerAnalysis.Cells.CurvePair.IsPolygonDisc.family_ne`: the families alternate.
* `FloerAnalysis.Cells.CurvePair.IsPolygonDisc.side_open`: a side is open in its curve.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer
open scoped ComplexConjugate Real

namespace FloerAnalysis

open NICE (circlePoint arc norm_circlePoint circlePoint_ne continuous_circlePoint circlePoint_add
  circlePoint_add_two_pi arg_mul_circlePoint_neg norm_of_mem_arc)

namespace NICE

/-- Near a point of the circle the circle is a short arc. -/
theorem eventually_exists_angle {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∀ᶠ ξ in 𝓝 (circlePoint b), ‖ξ‖ = 1 → ∃ s ∈ Ioo a c, circlePoint s = ξ := by
  set F : ℂ → ℝ := fun z => b + Complex.arg (z * circlePoint (-b))
  have h1 : circlePoint b * circlePoint (-b) = 1 := by
    rw [← circlePoint_add, add_neg_cancel]
    simp [circlePoint]
  have hF : ContinuousAt F (circlePoint b) := continuousAt_const.add
    ((Complex.continuousAt_arg (by rw [h1]; exact Complex.one_mem_slitPlane)).comp
      (continuous_mul_const _).continuousAt)
  filter_upwards [hF.preimage_mem_nhds (Ioo_mem_nhds
    (show a < F (circlePoint b) by simpa [F, h1] using hab)
    (show F (circlePoint b) < c by simpa [F, h1] using hbc))] with ξ hξ hn
  refine ⟨F ξ, hξ, ?_⟩
  have h2 : circlePoint (Complex.arg (ξ * circlePoint (-b))) = ξ * circlePoint (-b) :=
    circlePoint_arg (by rw [norm_mul, hn, norm_circlePoint, one_mul])
  rw [circlePoint_add, h2, mul_left_comm, h1, mul_one]

end NICE

namespace Cells.CurvePair

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (P : CurvePair S d)

/-- The map `e` embeds the closed disc onto the closure of the regions of value one of a function
with values zero and one and without crossings of three quarters of value one. -/
structure IsPolygonDisc (f : S → ℤ) (e : ℂ → S) : Prop where
  const : P.IsRegionConstant f
  zero_or_one : ∀ q ∈ P.off, f q = 0 ∨ f q = 1
  no_three : ∀ p : P.Crossing,
    ¬ ∃ j, P.dartValue f (p, j) ≠ 1 ∧ ∀ k, k ≠ j → P.dartValue f (p, k) = 1
  continuousOn : ContinuousOn e (closedBall 0 1)
  injOn : InjOn e (closedBall 0 1)
  image_closedBall : e '' closedBall 0 1 = P.polygonSet f
  image_sphere : e '' sphere 0 1 = frontier (P.polygonSet f)

/-- A crossing with exactly one quarter of value one. -/
def IsCorner (f : S → ℤ) (p : P.Crossing) : Prop :=
  ∃ j, P.dartValue f (p, j) = 1 ∧ ∀ k, k ≠ j → P.dartValue f (p, k) ≠ 1

/-- The point of the angle `t` goes to a corner. -/
def IsCornerAt (f : S → ℤ) (e : ℂ → S) (t : ℝ) : Prop :=
  ∃ p : P.Crossing, P.IsCorner f p ∧ e (circlePoint t) = p

/-- Near a point there is no other crossing. -/
theorem eventually_eq_of_mem_crossings (q : S) :
    ∀ᶠ x in 𝓝 q, x ∈ P.crossings → x = q := by
  have h : IsClosed (P.crossings \ {q}) :=
    (P.finite_crossings_set.subset sdiff_subset).isClosed
  filter_upwards [h.isOpen_compl.mem_nhds (fun hq => hq.2 rfl : q ∈ (P.crossings \ {q})ᶜ)]
    with x hx hxc
  by_contra hne
  exact hx ⟨hxc, hne⟩

namespace IsPolygonDisc

variable {P} {f : S → ℤ} {e : ℂ → S}

/-- The points of the circle go to the boundary. -/
theorem mem_frontier (h : P.IsPolygonDisc f e) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    e ζ ∈ frontier (P.polygonSet f) :=
  h.image_sphere ▸ mem_image_of_mem e hζ

/-- Only the points of the circle go to the boundary. -/
theorem mem_sphere (h : P.IsPolygonDisc f e) {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1)
    (hq : e ζ ∈ frontier (P.polygonSet f)) : ζ ∈ sphere (0 : ℂ) 1 := by
  obtain ⟨ξ, hξ, he⟩ := h.image_sphere.symm ▸ hq
  exact h.injOn (sphere_subset_closedBall hξ) hζ he ▸ hξ

/-- The open disc goes to the inside. -/
theorem mem_interior (h : P.IsPolygonDisc f e) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    e ζ ∈ interior (P.polygonSet f) := by
  by_contra hi
  have hK : e ζ ∈ P.polygonSet f :=
    h.image_closedBall ▸ mem_image_of_mem e (ball_subset_closedBall hζ)
  have := h.mem_sphere (ball_subset_closedBall hζ) ⟨subset_closure hK, hi⟩
  rw [mem_ball] at hζ
  exact hζ.ne this

/-- Points of the polygon near an image come from nearby points. -/
theorem eventually_exists (h : P.IsPolygonDisc f e) {ζ : ℂ}
    (hζ : ζ ∈ closedBall (0 : ℂ) 1) {N : Set ℂ} (hN : N ∈ 𝓝 ζ) :
    ∀ᶠ x in 𝓝 (e ζ), x ∈ P.polygonSet f → ∃ ξ ∈ closedBall (0 : ℂ) 1, ξ ∈ N ∧ e ξ = x := by
  obtain ⟨U, hUN, hU, hζU⟩ := _root_.mem_nhds_iff.1 hN
  have hc : IsClosed (e '' (closedBall (0 : ℂ) 1 \ U)) :=
    (((isCompact_closedBall (0 : ℂ) 1).inter_right hU.isClosed_compl).image_of_continuousOn
      (h.continuousOn.mono sdiff_subset)).isClosed
  have hn : e ζ ∉ e '' (closedBall (0 : ℂ) 1 \ U) := by
    rintro ⟨ξ, hξ, he⟩
    exact hξ.2 (h.injOn hξ.1 hζ he ▸ hζU)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with x hx hxK
  obtain ⟨ξ, hξ, rfl⟩ := h.image_closedBall.symm ▸ hxK
  exact ⟨ξ, hξ, hUN (by_contra fun hξU => hx ⟨ξ, ⟨hξ, hξU⟩, rfl⟩), rfl⟩

/-- No crossing of the boundary has two opposite quarters of value one: the open disc would be
disconnected near it. -/
theorem not_hasOppositeQuarters (h : P.IsPolygonDisc f e) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (p : P.Crossing) (hp : e ζ = p) :
    ¬ P.HasOppositeQuarters f p := by
  rintro ⟨j, hj, hj1, hj2, hj3⟩
  set F := P.frame p
  have hW : F.chart.symm '' ball 0 1 ∈ 𝓝 (e ζ) :=
    (F.chart.isOpen_image_symm_of_subset_target isOpen_ball F.target_eq.ge).mem_nhds
      ⟨0, mem_ball_self one_pos, F.symm_zero.trans hp.symm⟩
  have hζ' := sphere_subset_closedBall hζ
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhdsWithin_iff.1
    ((h.continuousOn ζ hζ').preimage_mem_nhdsWithin hW)
  set A := ball (0 : ℂ) 1 ∩ ball ζ δ
  have hA : IsPreconnected (e '' A) := ((convex_ball 0 1).inter (convex_ball ζ δ)).isPreconnected
    |>.image e (h.continuousOn.mono fun z hz => ball_subset_closedBall hz.1)
  have hop : ∀ k, IsOpen (P.quarter (p, k)) := fun k => by
    refine F.chart.isOpen_image_symm_of_subset_target ?_
      (fun z hz => F.target_eq ▸ Manifold3.sector_subset_ball k hz)
    rw [show sector (p, k).2 = {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
        0 < (conj (dir k) * z).re ∧ 0 < (conj (dir k) * z).im} from
      Set.ext fun _ => mem_sector_iff_dir]
    exact isOpen_ball.inter ((isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_const_mul _))).inter (isOpen_lt continuous_const
      (Complex.continuous_im.comp (continuous_const_mul _))))
  have hdisj : Disjoint (P.quarter (p, j)) (P.quarter (p, j + 2)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have : w = z := F.chart.symm.injOn
      (F.target_eq ▸ Manifold3.sector_subset_ball _ hw : w ∈ F.chart.target)
      (F.target_eq ▸ Manifold3.sector_subset_ball _ hz : z ∈ F.chart.target) hwz
    exact (show ∀ a : ZMod 4, a + 2 ≠ a by decide) j (Manifold3.sector_eq_of_mem (this ▸ hw) hz)
  have hsub : e '' A ⊆ P.quarter (p, j) ∪ P.quarter (p, j + 2) := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have hint := h.mem_interior hξ.1
    obtain ⟨z, hz, hze⟩ := hδW ⟨hξ.2, ball_subset_closedBall hξ.1⟩
    by_cases hoff : e ξ ∈ P.off
    · obtain ⟨h1, h2⟩ := F.mem_union_iff z hz
      rw [P.mem_off_iff, Bool.forall_bool] at hoff
      obtain ⟨k, hk⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz)
        (fun h0 => hoff.2 (hze ▸ h2.2 h0)) (fun h0 => hoff.1 (hze ▸ h1.2 h0))
      have hq : e ξ ∈ P.quarter (p, k) := ⟨z, hk, hze⟩
      have hk1 : P.dartValue f (p, k) = 1 := by
        by_contra hne
        refine P.notMem_interior_of_mem_closure h.const ?_ hint
        exact subset_closure ⟨P.quarter_subset_off _ hq,
          (P.eq_dartValue_of_mem_quarter h.const hq).trans_ne hne⟩
      rcases (show ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3 by decide) j k
        with rfl | rfl | rfl | rfl
      · exact Or.inl hq
      · exact absurd hk1 hj1
      · exact Or.inr hq
      · exact absurd hk1 hj3
    · exfalso
      obtain ⟨h1, h2⟩ := F.mem_union_iff z hz
      by_cases h0 : z = 0
      · have hξp : e ξ = e ζ := by rw [hp, ← F.symm_zero, ← hze, h0]
        have := h.injOn (ball_subset_closedBall hξ.1) hζ' hξp
        exact ne_of_lt (mem_ball.1 hξ.1) (this ▸ Metric.mem_sphere.1 hζ)
      · rw [P.mem_off_iff, Bool.forall_bool, ← hze, h1, h2, not_and_or, not_not, not_not] at hoff
        obtain ⟨k, s, hs, hs1, rfl⟩ := exists_eq_mul_dir hz h0 hoff
        refine (P.axis_spec h.const p k hs hs1).2.2.2 ?_ (hze ▸ hint)
        rcases (show ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3 by decide) j k
          with rfl | rfl | rfl | rfl
        · exact Or.inr ((show ∀ a : ZMod 4, a - 1 = a + 3 by decide) k ▸ hj3)
        · exact Or.inl hj1
        · exact Or.inr ((show ∀ a : ZMod 4, a + 2 - 1 = a + 1 by decide) j ▸ hj1)
        · exact Or.inl hj3
  have hmeet : ∀ k, P.dartValue f (p, k) = 1 → (e '' A ∩ P.quarter (p, k)).Nonempty := by
    intro k hk
    have hcl : e ζ ∈ closure (P.quarter (p, k)) := by
      have := P.axis_mem_closure_quarter p k k (Or.inl rfl) le_rfl one_pos
      rwa [Complex.ofReal_zero, zero_mul, F.symm_zero, ← hp] at this
    obtain ⟨x, hx, hxq⟩ := mem_closure_iff_nhds.1 hcl _
      (h.eventually_exists hζ' (ball_mem_nhds ζ hδ))
    have hint : x ∈ interior (P.polygonSet f) := P.mem_interior_polygonSet h.const
      (P.quarter_subset_off _ hxq) ((P.eq_dartValue_of_mem_quarter h.const hxq).trans hk)
    obtain ⟨ξ, hξ, hξδ, rfl⟩ := hx (interior_subset hint)
    refine ⟨e ξ, mem_image_of_mem e ⟨?_, hξδ⟩, hxq⟩
    rcases (mem_closedBall.1 hξ).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd hint (h.mem_frontier heq).2
  obtain ⟨x, hxA, hx⟩ := hA _ _ (hop j) (hop (j + 2)) hsub (hmeet j hj) (hmeet (j + 2) hj2)
  exact Set.disjoint_left.1 hdisj hx.1 hx.2

/-- **The shape of the boundary**: away from the corners it follows one family. -/
theorem exists_family (h : P.IsPolygonDisc f e) {t : ℝ}
    (ht : ¬ P.IsCornerAt f e t) :
    ∃ c, ∀ᶠ x in 𝓝 (e (circlePoint t)), (x ∈ frontier (P.polygonSet f) → x ∈ P.union c) ∧
      (x ∈ P.union c → x ∈ P.polygonSet f → x ∈ frontier (P.polygonSet f)) := by
  have hs : circlePoint t ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (norm_circlePoint t)
  have hfr := h.mem_frontier hs
  by_cases hcr : e (circlePoint t) ∈ P.crossings
  · rcases P.mem_frontier_or_oppositeQuarters h.const ⟨_, hcr⟩ hfr with hc | hc | hc | hc
    · exact absurd ⟨_, hc, rfl⟩ ht
    · exact hc
    · exact absurd hc (h.not_hasOppositeQuarters hs ⟨_, hcr⟩ rfl)
    · exact absurd hc (h.no_three _)
  · have hoff := P.notMem_off_of_mem_frontier h.const hfr
    rw [P.mem_off_iff] at hoff
    push Not at hoff
    obtain ⟨c, hc⟩ := hoff
    obtain ⟨i, θ, hθ⟩ := P.exists_path_eq hc
    rw [← hθ] at hcr hfr ⊢
    exact ⟨c, P.eventually_frontier_of_not_mem_crossings h.const hcr hfr⟩

/-- The circle is continuous into the surface. -/
theorem continuous_circle (h : P.IsPolygonDisc f e) : Continuous fun s => e (circlePoint s) :=
  h.continuousOn.comp_continuous continuous_circlePoint fun s =>
    mem_closedBall_zero_iff.2 (norm_circlePoint s).le

/-- Nearby angles give different points. -/
theorem eventually_ne (h : P.IsPolygonDisc f e) (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, e (circlePoint s) ≠ e (circlePoint t) := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds
    (show t - π < t by linarith [Real.pi_pos]) (show t < t + π by linarith [Real.pi_pos]))]
    with s hne hs heq
  have hn : ∀ u, circlePoint u ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 (norm_circlePoint u).le
  have := h.injOn (hn s) (hn t) heq
  rcases lt_or_gt_of_ne (show s ≠ t from hne) with hlt | hgt
  · exact circlePoint_ne hlt (by linarith [hs.1, Real.pi_pos]) this
  · exact circlePoint_ne hgt (by linarith [hs.2, Real.pi_pos]) this.symm

/-- Nearby angles give no crossings. -/
theorem eventually_notMem_crossings (h : P.IsPolygonDisc f e) (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, e (circlePoint s) ∉ P.crossings := by
  filter_upwards [h.eventually_ne t, nhdsWithin_le_nhds
    ((h.continuous_circle.tendsto t).eventually (P.eventually_eq_of_mem_crossings _))]
    with s hs hcr hmem
  exact hs (hcr hmem)

/-- Nearby angles give no corners. -/
theorem eventually_not_isCornerAt (h : P.IsPolygonDisc f e) (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, ¬ P.IsCornerAt f e s := by
  filter_upwards [h.eventually_notMem_crossings t] with s hs
  rintro ⟨p, -, hp⟩
  exact hs (hp ▸ p.2)

/-- **A side** between corners lies on one curve. -/
theorem exists_side (h : P.IsPolygonDisc f e) {A B : ℝ} (hAB : A < B)
    (hno : ∀ t ∈ Ioo A B, ¬ P.IsCornerAt f e t) :
    ∃ c i, ∀ ζ ∈ arc A B, e ζ ∈ P.circles c i := by
  set g := fun s => e (circlePoint s)
  set U : Bool → Set ℝ := fun c => {t | ∀ᶠ s in 𝓝 t, g s ∈ P.union c}
  have hUo : ∀ c, IsOpen (U c) := fun c => isOpen_setOfPred_eventually_nhds
  have hcov : Ioo A B ⊆ U false ∪ U true := fun t ht => by
    obtain ⟨c, hc⟩ := h.exists_family (hno t ht)
    have hc' : t ∈ U c := ((h.continuous_circle.tendsto t).eventually hc).mono fun s hs =>
      hs.1 (h.mem_frontier (mem_sphere_zero_iff_norm.2 (norm_circlePoint s)))
    cases c
    exacts [Or.inl hc', Or.inr hc']
  have hdisj : ∀ t, t ∈ U false → t ∈ U true → False := fun t h1 h2 => by
    obtain ⟨s, hs, hs'⟩ := (((Filter.Eventually.and h1 h2).filter_mono nhdsWithin_le_nhds).and
      (h.eventually_notMem_crossings t)).exists
    exact hs' ⟨hs.1, hs.2⟩
  obtain ⟨c, hc⟩ : ∃ c, ∀ t ∈ Ioo A B, g t ∈ P.union c := by
    by_contra hne
    push Not at hne
    obtain ⟨t₁, ht₁, h1⟩ := hne false
    obtain ⟨t₂, ht₂, h2⟩ := hne true
    have h1' : t₁ ∈ U true := (hcov ht₁).resolve_left fun h => h1 h.self_of_nhds
    have h2' : t₂ ∈ U false := (hcov ht₂).resolve_right fun h => h2 h.self_of_nhds
    obtain ⟨t, -, hf, ht⟩ := isPreconnected_Ioo _ _ (hUo false) (hUo true) hcov
      ⟨t₂, ht₂, h2'⟩ ⟨t₁, ht₁, h1'⟩
    exact hdisj t hf ht
  obtain ⟨m, hm⟩ : (Ioo A B).Nonempty := nonempty_Ioo.2 hAB
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hc m hm)
  refine ⟨c, i, ?_⟩
  have hcl : ∀ k, IsClosed (P.circles c k) := fun k =>
    (isCompact_range ((P.isCurveFamily c).continuous k)).isClosed
  have hsub : Ioo A B ⊆ g ⁻¹' P.circles c i := by
    intro t ht
    by_contra hti
    set V := ⋃ k ∈ {k | k ≠ i}, P.circles c k
    have hV : IsClosed V := (Set.toFinite _).isClosed_biUnion fun k _ => hcl k
    obtain ⟨x, -, hx1, hx2⟩ := (isPreconnected_closed_iff.1 isPreconnected_Ioo
      (g ⁻¹' P.circles c i) (g ⁻¹' V) ((hcl i).preimage h.continuous_circle)
      (hV.preimage h.continuous_circle) (fun s hs => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hc s hs)
        by_cases hki : k = i
        · exact Or.inl (hki ▸ hk)
        · exact Or.inr (mem_iUnion₂.2 ⟨k, hki, hk⟩)) ⟨m, hm, hi⟩ ⟨t, ht, by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hc t ht)
        exact mem_iUnion₂.2 ⟨k, fun hki => hti (hki ▸ hk), hk⟩⟩)
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx2
    exact Set.disjoint_left.1 ((P.isCurveFamily c).disjoint hk) hxk hx1
  rintro _ ⟨t, ht, rfl⟩
  exact closure_minimal hsub ((hcl i).preimage h.continuous_circle) (closure_Ioo hAB.ne ▸ ht)

/-- **The families alternate** at a corner. -/
theorem family_ne (h : P.IsPolygonDisc f e) {A B C : ℝ} (hAB : A < B) (hBC : B < C)
    (hB : P.IsCornerAt f e B) {c c' : Bool} (hl : ∀ ζ ∈ arc A B, e ζ ∈ P.union c)
    (hr : ∀ ζ ∈ arc B C, e ζ ∈ P.union c') : c' = !c := by
  by_contra hne
  obtain rfl : c' = c := by revert hne; cases c <;> cases c' <;> simp
  obtain ⟨p, ⟨j, hj, hj'⟩, hp⟩ := hB
  have hcl := (P.frontier_of_corner h.const p hj hj').2.2 (!c')
  rw [← hp] at hcl
  obtain ⟨x, ⟨⟨hx, hxc⟩, ⟨hxfr, hxu⟩, hxne⟩⟩ := mem_closure_iff_nhds.1 hcl _
    ((h.eventually_exists (mem_closedBall_zero_iff.2 (norm_circlePoint B).le)
      (NICE.eventually_exists_angle hAB hBC)).and (P.eventually_eq_of_mem_crossings _))
  obtain ⟨ξ, hξ, hξN, rfl⟩ := hx (isClosed_closure.frontier_subset hxfr)
  obtain ⟨s, hs, rfl⟩ := hξN (mem_sphere_zero_iff_norm.1 (h.mem_sphere hξ hxfr))
  have hu : e (circlePoint s) ∈ P.union c' := by
    rcases le_total s B with hsB | hsB
    · exact hl _ ⟨s, ⟨hs.1.le, hsB⟩, rfl⟩
    · exact hr _ ⟨s, ⟨hsB, hs.2.le⟩, rfl⟩
  refine hxne (hxc ?_)
  cases c'
  exacts [⟨hu, hxu⟩, ⟨hxu, hu⟩]

/-- Just after an angle the boundary follows one curve. -/
theorem exists_side_after (h : P.IsPolygonDisc f e) (A : ℝ) :
    ∃ B > A, ∃ c i, ∀ ζ ∈ arc A B, e ζ ∈ P.circles c i := by
  obtain ⟨B, hB, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (((h.eventually_not_isCornerAt A).filter_mono (nhdsWithin_mono _ fun s hs => hs.ne')))
  exact ⟨B, hB, h.exists_side hB fun t ht => hsub ht⟩

/-- Just before an angle the boundary follows one curve. -/
theorem exists_side_before (h : P.IsPolygonDisc f e) (B : ℝ) :
    ∃ A < B, ∃ c i, ∀ ζ ∈ arc A B, e ζ ∈ P.circles c i := by
  obtain ⟨A, hA, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (((h.eventually_not_isCornerAt B).filter_mono (nhdsWithin_mono _ fun s hs => hs.ne)))
  exact ⟨A, hA, h.exists_side hA fun t ht => hsub ht⟩

omit [RiemannSurface S] in
/-- The points of a circle are on its family. -/
theorem mem_union_of_mem_circles {c : Bool} {i : Fin d} {q : S} (hq : q ∈ P.circles c i) :
    q ∈ P.union c :=
  mem_iUnion.2 ⟨i, hq⟩

/-- **A side is open in its curve.** -/
theorem side_open (h : P.IsPolygonDisc f e) {A B : ℝ} (hAB : A < B)
    (hA : P.IsCornerAt f e A) (hB : P.IsCornerAt f e B)
    (hno : ∀ t ∈ Ioo A B, ¬ P.IsCornerAt f e t) {c : Bool} {i : Fin d}
    (hside : ∀ ζ ∈ arc A B, e ζ ∈ P.circles c i) :
    ∀ ζ ∈ arc A B, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ, e ξ ∈ P.circles c i → ξ ∈ arc A B := by
  rintro _ ⟨t, ht, rfl⟩
  have hmem : circlePoint t ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (norm_circlePoint t).le
  have htend : Tendsto e (𝓝[closedBall 0 1] circlePoint t) (𝓝 (e (circlePoint t))) :=
    h.continuousOn _ hmem
  have hK : ∀ {ξ}, ξ ∈ closedBall (0 : ℂ) 1 → e ξ ∈ P.polygonSet f := fun hξ =>
    h.image_closedBall ▸ mem_image_of_mem e hξ
  have hu : ∀ ζ ∈ arc A B, e ζ ∈ P.union c := fun ζ hζ => mem_union_of_mem_circles (hside ζ hζ)
  -- at a corner the curve meets the polygon in the boundary only
  have hcorner : ∀ {s}, s ∈ Icc A B → P.IsCornerAt f e s → ∀ A' C', A' < s → s < C' →
      (∀ u ∈ Ioo A' C', u ∉ Icc A B → e (circlePoint u) ∈ P.union (!c)) →
      ∀ᶠ ξ in 𝓝[closedBall 0 1] circlePoint s, e ξ ∈ P.circles c i → ξ ∈ arc A B := by
    rintro s hs ⟨p, ⟨j, hj, hj'⟩, hp⟩ A' C' hA' hC' hout
    have hcs : Tendsto e (𝓝[closedBall 0 1] circlePoint s) (𝓝 (e (circlePoint s))) :=
      h.continuousOn _ (mem_closedBall_zero_iff.2 (norm_circlePoint s).le)
    have hfr := (P.frontier_of_corner h.const p hj hj').2.1
    rw [← hp] at hfr
    filter_upwards [hcs.eventually (hfr.and (P.eventually_eq_of_mem_crossings _)),
      self_mem_nhdsWithin, nhdsWithin_le_nhds (NICE.eventually_exists_angle hA' hC')]
      with ξ ⟨hξfr, hξcr⟩ hξ hξN hξi
    have hξu := mem_union_of_mem_circles hξi
    have hoff : e ξ ∉ P.off := fun h0 => P.mem_off_iff.1 h0 c hξu
    obtain ⟨u, hu', rfl⟩ := hξN
      (mem_sphere_zero_iff_norm.1 (h.mem_sphere hξ (hξfr hoff (hK hξ))))
    by_cases huAB : u ∈ Icc A B
    · exact mem_image_of_mem _ huAB
    · have h2 := hout u hu' huAB
      have heq : e (circlePoint u) = e (circlePoint s) := hξcr (by
        cases c
        exacts [⟨hξu, h2⟩, ⟨h2, hξu⟩])
      rw [h.injOn hξ (mem_closedBall_zero_iff.2 (norm_circlePoint s).le) heq]
      exact mem_image_of_mem _ hs
  rcases eq_or_lt_of_le ht.1 with rfl | h1
  · obtain ⟨A', hA', c', i', hs'⟩ := h.exists_side_before A
    have hc' : c = !c' := h.family_ne hA' hAB hA
      (fun ζ hζ => mem_union_of_mem_circles (hs' ζ hζ)) hu
    refine hcorner (left_mem_Icc.2 hAB.le) hA A' B hA' hAB fun u hu' hn => ?_
    have : u < A := lt_of_not_ge fun h0 => hn ⟨h0, hu'.2.le⟩
    rw [hc', Bool.not_not]
    exact mem_union_of_mem_circles (hs' _ ⟨u, ⟨hu'.1.le, this.le⟩, rfl⟩)
  rcases eq_or_lt_of_le ht.2 with rfl | h2
  · obtain ⟨C', hC', c', i', hs'⟩ := h.exists_side_after t
    have hc' : c' = !c := h.family_ne hAB hC' hB hu
      fun ζ hζ => mem_union_of_mem_circles (hs' ζ hζ)
    refine hcorner (right_mem_Icc.2 hAB.le) hB A C' hAB hC' fun u hu' hn => ?_
    have : t < u := lt_of_not_ge fun h0 => hn ⟨hu'.1.le, h0⟩
    exact hc' ▸ mem_union_of_mem_circles (hs' _ ⟨u, ⟨this.le, hu'.2.le⟩, rfl⟩)
  obtain ⟨c₀, hc₀⟩ := h.exists_family (hno t ⟨h1, h2⟩)
  obtain rfl : c₀ = c := by
    by_contra hne
    obtain ⟨s, ⟨hs, hsI⟩, hs'⟩ :=
      ((((((h.continuous_circle.tendsto t).eventually hc₀)).and
        (Ioo_mem_nhds h1 h2 : ∀ᶠ s in 𝓝 t, s ∈ Ioo A B)).filter_mono nhdsWithin_le_nhds).and
        (h.eventually_notMem_crossings t)).exists
    have e1 := hs.1 (h.mem_frontier (mem_sphere_zero_iff_norm.2 (norm_circlePoint s)))
    have e2 := hu _ ⟨s, Ioo_subset_Icc_self hsI, rfl⟩
    cases c₀ <;> cases c
    exacts [hne rfl, hs' ⟨e1, e2⟩, hs' ⟨e2, e1⟩, hne rfl]
  filter_upwards [htend.eventually hc₀, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (NICE.eventually_exists_angle h1 h2)] with ξ hξc hξ hξN hξi
  obtain ⟨u, hu', rfl⟩ := hξN (mem_sphere_zero_iff_norm.1
    (h.mem_sphere hξ (hξc.2 (mem_union_of_mem_circles hξi) (hK hξ))))
  exact mem_image_of_mem _ (Ioo_subset_Icc_self hu')

/-- The conjugate parametrisation is a polygon disc too. -/
theorem comp_conj (h : P.IsPolygonDisc f e) : P.IsPolygonDisc f fun z => e (conj z) := by
  have hm : ∀ {s : Set ℂ}, (∀ z ∈ s, conj z ∈ s) → (fun z => e (conj z)) '' s = e '' s := by
    intro s hs
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_image_of_mem e (hs z hz)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨conj z, hs z hz, by simp⟩
  have hcb : ∀ z ∈ closedBall (0 : ℂ) 1, conj z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    simpa using hz
  exact
    { h with
      continuousOn := h.continuousOn.comp Complex.continuous_conj.continuousOn hcb
      injOn := fun z hz w hw hzw => (starRingEnd ℂ).injective (h.injOn (hcb z hz) (hcb w hw) hzw)
      image_closedBall := (hm hcb).trans h.image_closedBall
      image_sphere := (hm fun z hz => by simpa using hz).trans h.image_sphere }

end IsPolygonDisc

end Cells.CurvePair

end FloerAnalysis
