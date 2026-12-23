/-
The count of the curves in the standard tube consists of products.
-/
import Canon.Lemmas.BareCurves.Brane.PathValue
import Canon.Lemmas.BareCurves.Disc.Above
import Canon.Lemmas.BareCurves.Disc.BraidSum
import Canon.Lemmas.BareCurves.Disc.CircleTube
import Canon.Lemmas.BareCurves.Disc.Frame
import Canon.Lemmas.BareCurves.Disc.Product
import Canon.Lemmas.BareCurves.Disc.RingMap
import Canon.Lemmas.BareCurves.EmptyValue
import Canon.Lemmas.BareCurves.Path.TubePath
import Canon.Lemmas.BareCurves.Value.Character
import Canon.Lemmas.BareCurves.Value.Functional
import Canon.Lemmas.BareCurves.Value.SeriesSum
import Canon.Lemmas.BareCurves.Value.Specialise

/-!
# The curves of a plane circle

The holomorphic curves with boundary on the shifted conormal of a plane circle lie above or below
the plane.  So their value is a sum of products of values of the curves above the plane and of those
below it.  Along a path of almost complex structures they become curves in the standard tube, so the
count of the tube consists of products.

## Main result

* `BareCurves.exists_isSplitCount`
-/

open LowDimensionalTopology.OoguriVafa (halfPower halfPowerSeries)
open Homfly hiding thickening
open AlgebraicTopology Filter KnotContact Manifold Metric Set SkeinCount Topology
open scoped ContDiff LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

/-- Closed curves have the area zero. -/
theorem area_phase_eq_zero {L : Set Phase} {u : BareMap L}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun) (h : (𝓡∂ 2).boundary u.carrier = ∅) :
    area u phase = 0 := by
  obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
    (BorderedRiemannSurface.orientation u.carrier) fun _ => rfl
  rw [area_phase_eq_sum hu hγ]
  exact Finset.sum_eq_zero fun k _ => (h.subset ((hγ.1 k).2 0).2.1).elim

/-- **The count of the tube consists of products**, up to any number of windings. -/
theorem exists_isSplitCount {β : ℝ} (hβ : 0 < β)
    {closes : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)) → Prop}
    (hcl : IsSpinTest closes)
    {closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
    (hcl' : IsTubeTest planeCircle circleNormal circleRadius (fun _ => β) 1 id planeCircle β closes
      closes') {Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩} (hΨ : IsTubeCount closes' Ψ) (k₀ : ℕ) :
    ∃ ε X Y, IsSplitCount Ψ (halfPower ℚ ^ (k₀ + 1)) k₀ ε X Y := by
  obtain ⟨hF, hφ, hn, hcon, hdual⟩ := isConormalFrame_planeCircle hβ
  obtain ⟨c, hc, hpath⟩ := exists_isTubePath
  have hα : 0 < 2 * Real.pi * β := by positivity
  set α := 2 * Real.pi * β with hα'
  have hκ : 0 < c * (β / 4) / (k₀ * α + 1) := by positivity
  obtain ⟨s, δ, J, V', hJ⟩ := hpath (A := k₀ * α) hF hφ (r := 2)
    (fun t => (hn t).trans_lt one_lt_two) (h := β / 4) (by positivity) hκ (by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hc hβ]) (fun q hq => by linarith [(hcon q hq).2])
  have hξ : IsDualField planeCircle circleNormal circleRadius fun _ => !₂[0, 0, 1] :=
    ⟨contDiff_const, fun _ h => by simpa using congrArg (fun v : Space => v 2) h, 1, one_pos,
      fun t c c' _ _ => hdual t c c'⟩
  have hz : ((isUnit_rootVar_sub_inv.unit : Scalarsˣ) : Scalars) = ↑rootVar - ↑rootVar⁻¹ := rfl
  obtain ⟨r₀, hr₀, h1⟩ := hJ.exists_isValue hF hφ hξ hcl hcl' hΨ hz
  obtain ⟨r₁, hr₁⟩ := exists_between hr₀
  obtain ⟨S, hS, h2⟩ := h1 r₁ hr₁
  choose P Φ hΦ using exists_isPhaseValue
  obtain ⟨L, T, hT, hL, h3⟩ := exists_circleTube
  obtain ⟨τ, -, hτ, hτ', ρ, hρ⟩ := exists_specialisation (a := halfPower ℚ ^ (k₀ + 1))
    ⟨halfPowerSeries ℚ ^ (k₀ + 1), congrArg Units.val
      (map_pow (Units.map (HahnSeries.ofPowerSeries ℤ ℚ).toMonoidHom) _ _)⟩
  -- the values of the curves
  let S₀ : ChainSystem phasePart (fun _ => J 0) (circleBrane β) :=
    S.comp (τ := fun _ => 0) contDiff_const
  let v (M : ℤ) (u : BareMap (range (circleBrane β))) : CountSkein Annulus.region :=
    S₀.value ![rootVar ^ M, framingVar] isUnit_rootVar_sub_inv.unit 1 (Φ M) (0, u)
  have hv (M : ℤ) : IsCurveValue (fun _ => J 0) (circleBrane β) (thickeningOrientation phaseRegion)
      fun q => v M q.2 := (hΦ M).isCurveValue hF S₀ hz
  have hord (M : ℤ) (u : BareMap (range (circleBrane β))) :
      v M u ∈ orderSubgroup Annulus.region (-eulerCharacteristic u.carrier) :=
    (hΦ M).value_mem_orderSubgroup S₀ hz (0, u)
  obtain ⟨ε, hε⟩ := exists_value_sum
  have hprod := hε β hβ (hJ.isTamed 0) S₀ (fun u => (hS.1 0 u).1) hz (Φ := Φ)
    (fun M => (hΦ M).isSkeinValue) (fun M L D h => (hΦ M).apply_eq_linkClass h)
  -- the curves lie above or below the plane
  have hp : IsAdmissiblePath closes phase (fun _ => J 0) (circleBrane β) :=
    (hJ.isAdmissiblePath hF hcl).const 0
  have hi := isSmoothEmbedding_phaseBrane hF
  have : Nonempty (SkeinCount.thickening phaseRegion) :=
    ⟨⟨discInverse 0, mem_thickening_phaseRegion.2 (.inl (norm_shadow_discInverse_lt 0))⟩⟩
  obtain ⟨K₀, hK₀, ε₀, hε₀, hcomp⟩ := hJ.exists_isCompact
  have hcur (u : BareMap (range (circleBrane β))) (hu : u.IsHolomorphic fun _ => J 0)
      (hA : area u phase ≤ k₀ * α) (p) : u.toFun p ∈ K₀ ∧ 2 * (β / 4) < |(u.toFun p).2 2| := by
    have h4 := hcomp 0 ⟨le_rfl, zero_le_one⟩ u _ (fun p => isWithin_self (hJ.isTamed 0) ε₀ _ _) hu
      hA
    exact ⟨(h4 p).1, lt_abs_of_isHolomorphic_slope hβ (by positivity) hκ hJ.eq_slopeStructure hu
      (fun p => ((h4 p).2.1 rfl).2) p⟩
  obtain ⟨R, hR, hKR⟩ := hK₀.isBounded.subset_ball_lt β 0
  let U (t : ℝ) : Set Phase := {q | β / 4 < t * q.2 2} ∩ ball 0 R
  have hy (t : ℝ) : Continuous fun q : Phase => t * q.2 2 := by fun_prop
  have hU (t : ℝ) : IsOpen (U t) := (isOpen_lt continuous_const (hy t)).inter isOpen_ball
  have hU' (t : ℝ) : IsCompact (closure (U t)) :=
    (isBounded_ball.subset inter_subset_right).isCompact_closure
  have harea (t : ℝ) (u : BareMap (range (circleBrane β)))
      (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun) (hu' : ∀ p, u.toFun p ∈ U t) :
      ∃ k : ℤ, area u phase = k * α := exists_area_eq_circle hβ hu fun p h0 => by
    have h4 : β / 4 < t * (u.toFun p).2 2 := (hu' p).1
    rw [h0, PiLp.zero_apply, mul_zero] at h4
    linarith
  have hU0 (t : ℝ) (ht : |t| = 1) : (U t).Nonempty := by
    refine ⟨(0, EuclideanSpace.single 2 (t * (β / 2))), ?_, ?_⟩
    · have h4 : β / 4 < t * (t * (β / 2)) := by
        rw [← mul_assoc, ← abs_mul_abs_self, ht]
        linarith
      simpa using h4
    · rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, PiLp.norm_single, norm_mul,
        Real.norm_eq_abs, ht, one_mul, Real.norm_of_nonneg (by positivity)]
      exact max_lt (by linarith) (by linarith)
  have key (t : ℝ) (ht : |t| = 1) := by
    have hK : IsClosed {q : Phase | β / 2 ≤ t * q.2 2} := isClosed_le continuous_const (hy t)
    exact exists_functional hp isSmoothRetract_self isSmoothRetract_opens (hU t)
      (hU0 t ht) (hU' t) hα (harea t)
      (hK₀.inter_right hK)
      (fun q hq => ⟨(by linarith : β / 4 < β / 2).trans_le hq.2, hKR hq.1⟩) (k₀ := k₀)
      (fun q hq u hu hu' hA p => by
        have h4 := hcur u hu (hA.trans_le (by gcongr)) p
        refine ⟨h4.1, ?_⟩
        have h5 : u.toFun p ∈ {q : Phase | β / 4 ≤ t * q.2 2} :=
          closure_minimal (fun q hq => le_of_lt hq.1) (isClosed_le continuous_const (hy t)) (hu' p)
        have h6 := h4.2
        rw [← one_mul |_|, ← ht, ← abs_mul, abs_of_nonneg (by linarith [h5.out])] at h6
        show β / 2 ≤ t * (u.toFun p).2 2
        linarith) (v := fun u => ρ (v 0 u)) ((hv 0).map ρ)
      (fun g P hP u => by
        have h4 := apply_mem_seriesTail hτ' hρ hP (hord 0 u)
        rwa [neg_add_eq_sub] at h4) fun u hu => by
        rw [← ringMap_linkClass hρ]
        exact congrArg ρ ((S₀.value_of_isEmpty eventually_phasePart_eq' hi (hΦ 0).isSkeinValue 0
          hu).trans ((hΦ 0).apply_eq_linkClass rfl))
  obtain ⟨X, hX0, hX, -⟩ := key 1 abs_one
  obtain ⟨Y, hY0, hY, hY'⟩ := key (-1) (by simp)
  refine ⟨ε, X, Y, fun g hg => ⟨hX0 g hg, hY0 g hg⟩, fun g hg => ?_⟩
  obtain ⟨f, hf⟩ := hY' g hg
  refine ⟨f, hf, fun k hk M W hW => ?_⟩
  -- the value of all curves
  have hx : IsSeriesValueIn closes phase (J 0) (circleBrane β) (U 1 ∪ U (-1)) (k * α)
      (fun u => g (ρ (v M u))) (∑ μ ∈ YoungDiagram.ofCard k, ∑ ν ∈ YoungDiagram.ofCard k,
        Ψ μ ν * unknotValue M μ * g (W ν)) := fun m => by
    obtain ⟨N, hN⟩ := exists_forall_sum_mem_seriesTail k (fun μ ν => unknotValue M μ * g (W ν)) m
    obtain ⟨H, hH, hH'⟩ := h3 k M
    obtain ⟨χ, hχ⟩ := exists_character k
    have hkα : k * α ≤ k₀ * α := by gcongr
    obtain ⟨n₀, h4⟩ := h2 (hΦ M) hT hL hH hkα N
    obtain ⟨Q, hQ⟩ := hg.exists_forall_mem_seriesTail hτ' hρ
    filter_upwards [eventually_le_atBot n₀, eventually_le_atBot (1 + Q - m)] with n hn hn'
    let π : CountSkein Annulus.region →+ ℚ⸨X⸩ ⧸ seriesTail m :=
      (seriesTail m).mkQ.toAddMonoidHom.comp (g.toAddMonoidHom.comp ρ)
    have hπ (x) (hx : x ∈ orderSubgroup Annulus.region (1 - n)) : π x = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 fun j hj => hQ _ x hx j (by omega)
    obtain ⟨w, hw, -, hw'⟩ := h4 n hn _ π hπ
    have h5 := sum_smul_braidClosure hτ hρ hχ (hH' χ hχ) hW g w
    have h6 := hN _ (hw' χ hχ)
    intro E' _ _ _ X' _ _ _ M' _ _ _ o' closes' σ' J' i' φ ψ h' hφ
    have hK : IsClosed {q : Phase | β / 2 ≤ |q.2 2|} :=
      isClosed_le continuous_const (by fun_prop)
    have : Nonempty X' :=
      range_nonempty_iff_nonempty.1 (hφ ▸ (hU0 1 abs_one).mono subset_union_left)
    have h7 := IsValue.comp_push hp isSmoothRetract_self isSmoothRetract_opens h' hK₀ hε₀
      (fun u J' h7 h8 _ ⟨B, hB, hu⟩ => ⟨fun p => (hcomp 0 ⟨le_rfl, zero_le_one⟩ u J' h7 h8
        ((hB u h8.1 hu).le.trans hkα) p).1, (hB u h8.1 hu).le⟩) (hK₀.inter_right hK)
      (fun q hq => hφ ▸ ?_) (fun u hu _ hA p => ?_) ((hv M).map π) (fun u hu => hπ _ ?_) hw
    · have h8 : (w.sum fun p q => q • π ((HahnSeries.single (-p.1) 1 *
          HahnSeries.ofPowerSeries ℤ _ ((H p.2.1).map LaurentPolynomial.C) : Scalars) •
            Annulus.braidClosure 1 framingVar⁻¹ _ p.2.2)) = (seriesTail m).mkQ (w.sum fun p q =>
              q • g (ρ ((HahnSeries.single (-p.1) 1 * HahnSeries.ofPowerSeries ℤ _
                ((H p.2.1).map LaurentPolynomial.C) : Scalars) •
                  Annulus.braidClosure 1 framingVar⁻¹ _ p.2.2))) := by
        rw [map_finsuppSum]
        rfl
      rw [h8, h5] at h7
      refine Eq.subst (motive := IsValue closes' _ n σ' J' _) ((Submodule.Quotient.eq _).2 ?_) h7
      simpa only [sub_mul, Finset.sum_sub_distrib, mul_assoc] using h6
    · have h8 : β / 2 ≤ |q.2 2| := hq.2
      exact (le_abs.1 h8).imp (fun h9 => ⟨(by linarith : β / 4 < 1 * q.2 2), hKR hq.1⟩)
        fun h9 => ⟨(by linarith : β / 4 < -1 * q.2 2), hKR hq.1⟩
    · have h8 := hcur u hu (hA.trans_le hkα) p
      exact ⟨h8.1, (by linarith : β / 2 < |(u.toFun p).2 2|).le⟩
    · exact orderSubgroup_antitone _ (by omega) (hord M u)
  obtain ⟨P, hP⟩ := id hg
  let c (p : ℕ) : ℚ⸨X⸩ := ((halfPower ℚ ^ (ε * M * (2 * p - k)) : ℚ⸨X⸩ˣ) : ℚ⸨X⸩)
  refine hx.eq_sum hp isSmoothRetract_self isSmoothRetract_opens (hU 1) (hU (-1)) (hU' 1) (hU' (-1))
    (disjoint_left.2 fun q h h' => by linarith [h.1.out, h'.1.out]) hα
    (fun u hu h => h.elim (harea 1 u hu) (harea (-1) u hu)) (fun u => area_phase_eq_zero) (N := P)
    (fun u m hm => apply_mem_seriesTail hτ' hρ hP (hord M u) m (by omega))
    (B := fun p u v' => c p * g (Annulus.mul 1 _ _ (ρ (v 0 u)) (ρ (v 0 v'))))
    (fun p hp u v' h1 h2 h3 hu hv' ha hb => ?_)
    (G := fun p u => c p * f (k - p) (ρ (v 0 u))) (fun p hp u => ?_)
    (y := fun p => c p * X p (f (k - p))) fun p hp => ?_
  · have h4 := hprod M u v' h1 h2 h3 (fun q => by linarith [(hu q).1.out])
      (fun q => by linarith [(hv' q).1.out]) p (k - p : ℕ) (by rwa [Int.cast_natCast])
      (by rwa [Int.cast_natCast])
    have h5 : (ε * M * (p - (k - p : ℕ)) : ℤ) = ε * M * (2 * p - k) := by
      rw [Nat.cast_sub hp]
      ring
    show g (ρ (v M (u.sum v'))) = _
    rw [show v M (u.sum v') = _ from h4, ringMap_smul hρ, ringMap_mul hρ, map_smul,
      map_rootVar_zpow hτ, h5, smul_eq_mul]
  · have h4 := (hY (k - p) (by omega) _ (hg.comp_mul (ρ (v 0 u)))).const_mul (c p)
    rwa [← (hf (k - p) (by omega)).2] at h4
  · exact (hX p (by omega) _ (hf (k - p) (by omega)).1).const_mul (c p)

end BareCurves
