/-
The angle about a component of a link inside whose projection another component lies.
-/
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.BarNatan.RingThroughRing.Sweep
import Mathlib.Topology.TietzeExtension

/-!
# The angle about a ring

A component `A` of a link is projected to the plane without crossings, and another component `B` is
projected into a bounded region whose boundary belongs to the projection of `A`.  A disc over this
region is bounded by `A`.  Crossing this disc from below to above, an angle about `A` goes once
around.  So the rays that go up and those that go down from the points of `B` end at different
integers.

## Main results

* `AdditionalLemmas.exists_angle_inside`.
-/

open Set Filter Diagram Knot
open scoped Manifold ContDiff Topology

noncomputable section

namespace AdditionalLemmas

/-- A function that is `0` up to `-1/2` and `1` from `1/2` on. -/
def ramp (u : ℝ) : ℝ := max 0 (min 1 (u + 1 / 2))

theorem continuous_ramp : Continuous ramp := by unfold ramp; fun_prop

theorem ramp_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : ramp u = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem ramp_of_le {u : ℝ} (h : u ≤ -(1 / 2)) : ramp u = 0 := by
  rw [ramp, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Far from zero the function is an integer. -/
theorem coe_ramp {u : ℝ} (h : 1 / 2 ≤ |u|) : (ramp u : AddCircle (1 : ℝ)) = 0 := by
  rcases le_abs.1 h with h | h
  · rw [ramp_of_ge h]
    exact AddCircle.coe_period 1
  · rw [ramp_of_le (by linarith), AddCircle.coe_zero]

/-- The heights of the points of a curve in space that is projected without crossings are the values
of a continuous function of the plane. -/
theorem exists_height {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hinj : InjOn vertProj K) :
    ∃ H : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous H ∧ ∀ x ∈ K, H (vertProj x) = x 2 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have he : Topology.IsClosedEmbedding fun x : K => vertProj x :=
    (contDiff_vertProj.continuous.comp continuous_subtype_val).isClosedEmbedding
      fun x y h => Subtype.ext (hinj x.2 y.2 h)
  obtain ⟨H, hH⟩ := ContinuousMap.exists_extension' he
    (⟨fun x : K => x.1 2, (EuclideanSpace.proj 2).continuous.comp continuous_subtype_val⟩ : C(K, ℝ))
  exact ⟨H, H.continuous, fun x hx => congrFun hH ⟨x, hx⟩⟩

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {R : Set (EuclideanSpace ℝ (Fin 2))} {H : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The height of a point over a disc, measured by the distance from the boundary of the disc. -/
def relHeight (R : Set (EuclideanSpace ℝ (Fin 2))) (H : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x 2 - H (vertProj x)) / Metric.infDist (vertProj x) Rᶜ

open scoped Classical in
/-- The angle about the boundary of a disc over the region `R`. -/
def discAngle (R : Set (EuclideanSpace ℝ (Fin 2))) (H : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : AddCircle (1 : ℝ) :=
  if vertProj x ∈ R then (ramp (relHeight R H x) : AddCircle (1 : ℝ)) else 0

theorem infDist_pos (hR : IsOpen R) (hR' : Rᶜ.Nonempty) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ R) : 0 < Metric.infDist q Rᶜ :=
  (hR.isClosed_compl.notMem_iff_infDist_pos hR').1 fun h => h hq

theorem continuousAt_relHeight (hR : IsOpen R) (hR' : Rᶜ.Nonempty) (hH : Continuous H)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : vertProj x ∈ R) : ContinuousAt (relHeight R H) x := by
  have hv := contDiff_vertProj.continuous
  refine ContinuousAt.div ?_ ?_ (infDist_pos hR hR' hx).ne'
  · exact (((EuclideanSpace.proj 2).continuous).sub (hH.comp hv)).continuousAt
  · exact ((Metric.continuous_infDist_pt Rᶜ).comp hv).continuousAt

/-- The angle is continuous off the boundary of the disc. -/
theorem continuousAt_discAngle (hR : IsOpen R) (hR' : Rᶜ.Nonempty) (hH : Continuous H)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : vertProj x ∈ frontier R → x 2 ≠ H (vertProj x)) :
    ContinuousAt (discAngle R H) x := by
  have hv := contDiff_vertProj.continuous
  by_cases hxR : vertProj x ∈ R
  · have h1 : ContinuousAt (fun y => (ramp (relHeight R H y) : AddCircle (1 : ℝ))) x :=
      (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp
        (continuous_ramp.continuousAt.comp (continuousAt_relHeight hR hR' hH hxR))
    refine h1.congr ?_
    filter_upwards [(hR.preimage hv).mem_nhds hxR] with y hy
    exact (if_pos hy).symm
  · have h0 : discAngle R H x = 0 := if_neg hxR
    refine ContinuousAt.congr (f := fun _ => 0) continuousAt_const ?_
    by_cases hcl : vertProj x ∈ closure R
    · have hne := sub_ne_zero.2 (hx ⟨hcl, by rwa [hR.interior_eq]⟩)
      have hd : Metric.infDist (vertProj x) Rᶜ = 0 := Metric.infDist_zero_of_mem hxR
      have hc : Continuous fun y : EuclideanSpace ℝ (Fin 3) => |y 2 - H (vertProj y)| -
          Metric.infDist (vertProj y) Rᶜ :=
        ((((EuclideanSpace.proj 2).continuous).sub (hH.comp hv)).abs).sub
          ((Metric.continuous_infDist_pt Rᶜ).comp hv)
      have hpos : 0 < |x 2 - H (vertProj x)| - Metric.infDist (vertProj x) Rᶜ := by
        rw [hd, sub_zero]
        exact abs_pos.2 hne
      filter_upwards [hc.continuousAt.eventually_const_lt hpos] with y hy
      rw [discAngle]
      split_ifs with hyR
      · have hdy := infDist_pos hR hR' hyR
        refine (coe_ramp ?_).symm
        rw [relHeight, abs_div, abs_of_pos hdy, le_div_iff₀ hdy]
        linarith
      · rfl
    · filter_upwards [(isClosed_closure.isOpen_compl.preimage hv).mem_nhds hcl] with y hy
      exact (if_neg fun h => hy (subset_closure h)).symm

/-- Far away the angle vanishes. -/
theorem exists_discAngle_eq_zero (hR : IsOpen R) (hb : Bornology.IsBounded R) (hH : Continuous H) :
    ∃ M, ∀ x, M ≤ ‖x‖ → discAngle R H x = 0 := by
  have hcl : IsCompact (closure R) := hb.isCompact_closure
  have hR' : Rᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact NormedSpace.unbounded_univ ℝ _ (h ▸ hb)
  obtain ⟨M₀, h₀⟩ := hcl.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨M₁, h₁⟩ := hcl.exists_bound_of_continuousOn hH.continuousOn
  obtain ⟨M₂, h₂⟩ := hcl.exists_bound_of_continuousOn
    (Metric.continuous_infDist_pt (s := Rᶜ)).continuousOn
  refine ⟨M₀ + M₁ + M₂, fun x hx => ?_⟩
  rw [discAngle]
  split_ifs with h
  · have hc := subset_closure h
    have hd := infDist_pos hR hR' h
    have h3 : ‖x‖ ≤ ‖vertProj x‖ + |x 2| := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      have e0 : vertProj x 0 = x 0 := rfl
      have e1 : vertProj x 1 = x 1 := rfl
      rw [e0, e1]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have hs := Real.sq_sqrt (by positivity : 0 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
      have hp : 0 ≤ √(‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) * |x 2| := by positivity
      rw [add_sq, hs, ← Real.norm_eq_abs (x 2)]
      rw [← Real.norm_eq_abs (x 2)] at hp
      linarith
    have h4 := h₀ _ hc
    have h5 := h₁ _ hc
    have h6 := h₂ _ hc
    rw [id] at h4
    rw [Real.norm_eq_abs] at h5 h6
    refine coe_ramp ?_
    rw [relHeight, abs_div, abs_of_pos hd, le_div_iff₀ hd]
    have h7 := abs_sub_abs_le_abs_sub (x 2) (H (vertProj x))
    have h8 := le_abs_self (Metric.infDist (vertProj x) Rᶜ)
    linarith
  · rfl

/-- The relative height along a vertical line. -/
theorem relHeight_add (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    relHeight R H (x + r • upward) = relHeight R H x + r / Metric.infDist (vertProj x) Rᶜ := by
  rw [relHeight, relHeight, Angle.vertProj_add_upward, Angle.add_upward_apply_two]
  ring

/-- **The angle about a ring.**  Let the component `j` of the link `L` be projected without
crossings, and let its projection contain the boundary of a bounded region `R` into which the
component `i` is projected.  Then an angle about the other components exists for which the upward
rays of the component `i` end at `1` and its downward rays at `0`. -/
theorem exists_angle_inside {i j : Fin n} (hij : j ≠ i) (hinj : InjOn vertProj (range (L j)))
    (hR : IsOpen R) (hb : Bornology.IsBounded R) (hfr : frontier R ⊆ vertProj '' range (L j))
    (hi : ∀ θ, vertProj (L i θ) ∈ R) :
    ∃ D : Angle (LinkCobordism.cylinder L).carrier, ∀ s, D.Splits s L i ∧
      ∀ θ, D.EndsAt 1 (L i θ, s) 1 ∧ D.EndsAt (-1) (L i θ, s) 0 := by
  have hcomp : ∀ k, IsCompact (range (L k)) := fun k =>
    (L.periodic k).compact_of_continuous Real.two_pi_pos.ne' (L.contMDiff k).continuous
  obtain ⟨H, hH, hHj⟩ := exists_height (hcomp j) hinj
  have hR' : Rᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact NormedSpace.unbounded_univ ℝ _ (h ▸ hb)
  have hfst : Continuous (Prod.fst : EuclideanSpace ℝ (Fin 3) × ℝ → _) := continuous_fst
  have hramp : ∀ {p : EuclideanSpace ℝ (Fin 3) × ℝ}, vertProj p.1 ∈ R →
      ContinuousAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => ramp (relHeight R H p.1)) p := fun hp =>
    (continuous_ramp.continuousAt.comp (continuousAt_relHeight hR hR' hH hp)).comp hfst.continuousAt
  let D : Angle (LinkCobordism.cylinder L).carrier :=
    { a := Prod.fst ⁻¹' ⋃ k ∈ {k | k ≠ i}, range (L k)
      b := Prod.fst ⁻¹' range (L i)
      f := fun p => discAngle R H p.1
      lift := fun p => ramp (relHeight R H p.1)
      isClosed_a := ((toFinite _).isClosed_biUnion fun k _ => (hcomp k).isClosed).preimage hfst
      isClosed_b := (hcomp i).isClosed.preimage hfst
      disjoint := by
        refine Disjoint.preimage _ (disjoint_left.2 ?_)
        rintro _ hx ⟨t, rfl⟩
        obtain ⟨k, hk, s, hs⟩ := mem_iUnion₂.1 hx
        exact hk (L.injective hs).1
      union := by
        ext p
        refine ⟨?_, fun hp => ?_⟩
        · rintro (hp | hp)
          · obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hp
            exact mem_iUnion.2 ⟨k, hk⟩
          · exact mem_iUnion.2 ⟨i, hp⟩
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
          by_cases h : k = i
          · exact .inr (h ▸ hk)
          · exact .inl (mem_iUnion₂.2 ⟨k, h, hk⟩)
      continuousOn_f := fun p hp => by
        refine ((continuousAt_discAngle hR hR' hH fun hfp he => hp ?_).comp
          hfst.continuousAt).continuousWithinAt
        obtain ⟨x, hx, hxp⟩ := hfr hfp
        have : x = p.1 := eq_of_vertProj_eq hxp (by rw [he, ← hxp, hHj x hx])
        exact mem_iUnion₂.2 ⟨j, hij, this ▸ hx⟩
      continuousOn_lift := by
        rintro p ⟨t, ht⟩
        exact (hramp (ht ▸ hi t)).continuousWithinAt
      coe_lift := by
        rintro p ⟨t, ht⟩
        exact (if_pos (ht ▸ hi t)).symm
      bound := by
        obtain ⟨M, hM⟩ := exists_discAngle_eq_zero hR hb hH
        exact ⟨M, fun p => hM p.1⟩ }
  refine ⟨D, fun s => ⟨⟨fun θ => ⟨θ, rfl⟩, fun k hk θ => mem_iUnion₂.2 ⟨k, hk, θ, rfl⟩⟩,
    fun θ => ?_⟩⟩
  set x := L i θ
  have hx : vertProj x ∈ R := hi θ
  set d := Metric.infDist (vertProj x) Rᶜ
  have hd : 0 < d := infDist_pos hR hR' hx
  have hlevel : ∀ ε T : ℝ, D.level ε T (x, s) = ramp (relHeight R H x + ε * T / d) := by
    intro ε T
    have h1 : AddCircle.liftIncrease (fun r => D.f (x + (ε * r) • upward, s)) 0 T =
        ramp (relHeight R H x + ε * T / d) - ramp (relHeight R H x + ε * 0 / d) := by
      refine AddCircle.liftIncrease_eq (c := 0) (θ := fun r => ramp (relHeight R H x + ε * r / d))
        (continuous_ramp.comp (by fun_prop)).continuousOn fun r _ => ?_
      rw [add_zero, ← relHeight_add]
      exact (if_pos (by rwa [Angle.vertProj_add_upward])).symm
    have h2 : D.lift (x, s) = ramp (relHeight R H x) := rfl
    rw [Angle.level, h1, h2, mul_zero, zero_div, add_zero, add_sub_cancel]
  constructor
  · filter_upwards [eventually_ge_atTop ((1 / 2 - relHeight R H x) * d)] with T hT
    rw [hlevel, one_mul]
    refine ramp_of_ge ?_
    have := (le_div_iff₀ hd).2 hT
    linarith
  · filter_upwards [eventually_ge_atTop ((1 / 2 + relHeight R H x) * d)] with T hT
    rw [hlevel]
    refine ramp_of_le ?_
    have := (le_div_iff₀ hd).2 hT
    rw [neg_one_mul, neg_div]
    linarith

end AdditionalLemmas

end
