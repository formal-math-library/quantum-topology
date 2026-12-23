import Canon.CobordismLow.DimensionOne.Proofs.Circles.Existence
import Canon.CobordismLow.DimensionOne.Proofs.Circles.GapBump
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TotalTangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A profile spreading the time on every compact piece

A function of the time spreads a compact piece when it takes values some way apart on it.  The time
spreads every piece of a family without level pieces uniformly.  For any family the time
plus the gap bump times a small oscillating profile spreads every compact piece: near a regular
point the time does, and near a critical point a coordinate is monotone along the members, so an
oscillation in it fast compared with the modulus of continuity of what is there cannot cancel.

## Main definitions

* `CobordismLow.DimensionOne.shearedTime`: the time plus a multiple of the bump times a profile.
* `CobordismLow.DimensionOne.Spreads`: spreading the pieces through a set.

## Main results

* `CobordismLow.DimensionOne.exists_spreads_time`: without level pieces the time spreads.
* `CobordismLow.DimensionOne.exists_profile`: some small profile spreads every piece.
-/

open CategoryTheory Set Filter Canon.Bordism
open scoped Topology ContDiff

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}

/-- A function spreads by `μ` the compact pieces through the points of a set. -/
def Spreads (σ : BordismFamily 1 m k a.len) (W : Set (Point 1 a.len)) (T : Point 1 a.len → ℝ)
    (μ : ℝ) : Prop :=
  ∀ s, ∀ U : Set (Canon.Bordism.Ambient 1), IsOpen U → IsCompact (U ∩ memberAt σ s) →
    ∀ e ∈ U ∩ memberAt σ s, (e, s) ∈ W →
      ∃ x ∈ U ∩ memberAt σ s, ∃ y ∈ U ∩ memberAt σ s, μ ≤ |T (x, s) - T (y, s)|

/-- The time of a point. -/
def timeOf (p : Point 1 a.len) : ℝ := p.1.2 0

variable {σ : BordismFamily 1 m k a.len} {W : Set (Point 1 a.len)} {T T' : Point 1 a.len → ℝ}
  {μ δ : ℝ}

/-- A uniformly small change keeps a function spreading. -/
theorem Spreads.of_close (h : Spreads σ W T μ) (hclose : ∀ p, |T' p - T p| ≤ δ) :
    Spreads σ W T' (μ - 2 * δ) := by
  intro s U hU hc e he heW
  obtain ⟨x, hx, y, hy, hxy⟩ := h s U hU hc e he heW
  refine ⟨x, hx, y, hy, ?_⟩
  have h₁ := abs_sub_abs_le_abs_sub (T (x, s) - T (y, s)) (T' (x, s) - T' (y, s))
  have h₂ : |T (x, s) - T (y, s) - (T' (x, s) - T' (y, s))| ≤ 2 * δ := by
    have hx' := abs_le.1 (hclose (x, s))
    have hy' := abs_le.1 (hclose (y, s))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- Spreading by more gives spreading by less. -/
theorem Spreads.mono (h : Spreads σ W T μ) {μ' : ℝ} (hμ : μ' ≤ μ) : Spreads σ W T μ' := by
  intro s U hU hc e he heW
  obtain ⟨x, hx, y, hy, hxy⟩ := h s U hU hc e he heW
  exact ⟨x, hx, y, hy, hμ.trans hxy⟩

/-- A compact piece meeting a regular cut reaches beyond both of its ends. -/
theorem exists_abs_time_sub_ge {s : Canon.TopologicalSimplex a.len} {c d : ℝ}
    (hreg : ∀ t ∈ Icc c d, IsRegularTime σ s t)
    {U : Set (Canon.Bordism.Ambient 1)} (hU : IsOpen U) (hc : IsCompact (U ∩ memberAt σ s))
    {e : Canon.Bordism.Ambient 1} (he : e ∈ U ∩ memberAt σ s) (het : e.2 0 ∈ Icc c d) :
    ∃ x ∈ U ∩ memberAt σ s, ∃ y ∈ U ∩ memberAt σ s, d - c ≤ |x.2 0 - y.2 0| := by
  obtain ⟨x, hx, hxm⟩ := hc.exists_isMaxOn ⟨e, he⟩ continuous_time.continuousOn
  obtain ⟨y, hy, hym⟩ := hc.exists_isMinOn ⟨e, he⟩ continuous_time.continuousOn
  have hout : ∀ z ∈ U ∩ memberAt σ s, ((z, s) : Point 1 a.len) ∈ criticalPoints σ →
      z.2 0 ∉ Icc c d := fun z _ hz ht => (isRegularTime_iff σ).1 (hreg _ ht) _ hz rfl rfl
  have hxd : d < x.2 0 := not_le.1 fun h => hout x hx
    (mem_criticalPoints_of_isMinMax σ hU hx (Or.inl hxm)) ⟨het.1.trans (hxm he), h⟩
  have hyc : y.2 0 < c := not_le.1 fun h => hout y hy
    (mem_criticalPoints_of_isMinMax σ hU hy (Or.inr hym)) ⟨h, (hym he).trans het.2⟩
  exact ⟨x, hx, y, hy, by linarith [le_abs_self (x.2 0 - y.2 0)]⟩

/-- Without level pieces the time spreads all compact pieces by a positive amount. -/
theorem exists_spreads_time (h : HasNoLevelPiece σ) :
    ∃ μ, 0 < μ ∧ Spreads σ univ timeOf μ := by
  classical
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  choose S hS hd using exists_isValidAt h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun s₀ : Canon.TopologicalSimplex a.len => {s | IsValidAt (S s₀) σ s})
    fun s₀ _ => (hS s₀).eventually (hd s₀)
  let L : Finset ℝ := insert 1 ((t.biUnion fun s₀ => (S s₀).cuts).image fun J => J.2 - J.1)
  have hL : L.Nonempty := Finset.insert_nonempty _ _
  refine ⟨L.min' hL, (Finset.lt_min'_iff _ _).2 fun x hx => ?_, fun s U hU hc e he _ => ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨s₀, -, hJ⟩ := Finset.mem_biUnion.1 hJ
      exact sub_pos.2 ((S s₀).lt J hJ)
  · obtain ⟨s₀, hs₀, hs⟩ := mem_iUnion₂.1 (ht (mem_univ s))
    obtain ⟨J, hJ, z, hz, hzJ⟩ := hs.meets U hU hc ⟨e, he⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_abs_time_sub_ge (hs.regular J hJ) hU hc hz hzJ
    exact ⟨x, hx, y, hy, le_trans (L.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨s₀, hs₀, hJ⟩)))) hxy⟩

variable (σ) {N : ℕ}

/-- The time plus a multiple of the gap bump times a profile of the position. -/
noncomputable def shearedTime (f : (Fin N → ℝ) → ℝ) (b : ℝ) (p : Point 1 a.len) : ℝ :=
  timeOf p + b * (gapBump (σ.intervals 0) (timeOf p, p.2) * f (projLinear 1 N p.1).1)

/-- Every adjustment of a small profile can be made spread the pieces through the set. -/
def IsAdjustable (N : ℕ) (W : Set (Point 1 a.len)) (ε₀ : ℝ) : Prop :=
  ∀ f : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ f → (∀ x, |f x| ≤ ε₀) → ∀ δ > 0,
    ∃ g : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, |g x| ≤ δ) ∧
      ∃ μ, 0 < μ ∧ Spreads σ W (shearedTime σ (f + g) 1) μ

variable {σ}

/-- Changing the profile by little changes the sheared time by little. -/
theorem abs_shearedTime_sub_le {C ε : ℝ}
    (hC : ∀ t s, gapBump (σ.intervals 0) (t, s) ≤ C) {f f' : (Fin N → ℝ) → ℝ}
    (hf : ∀ x, |f' x - f x| ≤ ε) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (p : Point 1 a.len) :
    |shearedTime σ f' b p - shearedTime σ f b p| ≤ C * ε := by
  set x := (projLinear 1 N p.1).1
  have h0 := gapBump_nonneg (σ.intervals 0) (timeOf p, p.2)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hf x)
  calc |shearedTime σ f' b p - shearedTime σ f b p|
      = |b * gapBump (σ.intervals 0) (timeOf p, p.2) * (f' x - f x)| := by
        simp only [shearedTime, x]; ring_nf
    _ = b * gapBump (σ.intervals 0) (timeOf p, p.2) * |f' x - f x| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hb.1 h0)]
    _ ≤ 1 * C * ε := mul_le_mul
        (mul_le_mul hb.2 (hC _ _) h0 zero_le_one) (hf x) (abs_nonneg _)
        (mul_nonneg zero_le_one (h0.trans (hC (timeOf p) p.2)))
    _ = C * ε := by rw [one_mul]

/-- A small profile keeps the time spreading. -/
theorem Spreads.shearedTime {C ε : ℝ} (hC : ∀ t s, gapBump (σ.intervals 0) (t, s) ≤ C)
    (h : Spreads σ W timeOf μ) {f : (Fin N → ℝ) → ℝ} (hf : ∀ x, |f x| ≤ ε) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) :
    Spreads σ W (DimensionOne.shearedTime σ f b) (μ - 2 * (C * ε)) := by
  have h0 : DimensionOne.shearedTime σ (0 : (Fin N → ℝ) → ℝ) b = timeOf := funext fun p => by
    simp [DimensionOne.shearedTime]
  refine h.of_close fun p => ?_
  rw [← h0]
  exact abs_shearedTime_sub_le hC (f := 0) (fun x => by simpa using hf x) hb p

/-- Near a regular point a small profile needs no adjustment. -/
theorem exists_isAdjustable_of_surjects {p : Point 1 a.len} (hp : p ∈ σ.total)
    (hs : SurjectsOntoTimesFrom (verticalTangent σ.total p) 0) :
    ∃ W, IsOpen W ∧ p ∈ W ∧ ∃ ε₀, 0 < ε₀ ∧ IsAdjustable σ N W ε₀ := by
  obtain ⟨C, hC0, hC⟩ := exists_gapBump_bound (σ.intervals 0)
  obtain ⟨W, hW, hpW, hjoin⟩ := exists_nhds_joined σ hp
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1
    (eventually_exists_time σ hp hs (hW.mem_nhds hpW))
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨v', hv'v, hv', hpv'⟩ := mem_nhds_iff.1 hv
  have key : Spreads σ (W ∩ Prod.snd ⁻¹' v') timeOf r := by
    intro s U hU hc e he heW
    have hmem : ∀ d : ℝ, |d| < r → ∃ x ∈ U ∩ memberAt σ s, x.2 0 = p.1.2 0 + d := by
      intro d hd
      obtain ⟨q, hqW, hq, hqt, hqs⟩ := huv (show (p.1.2 0 + d, s) ∈ u ×ˢ v from
        ⟨hru (by simpa [Real.dist_eq] using hd), hv'v heW.2⟩)
      simp only at hqt hqs
      obtain ⟨D, hD, hDM, heD, hqD⟩ := hjoin (e, s) heW.1 he.2 q hqW hq hqs
      exact ⟨q.1, subset_piece σ hU hc hD hDM ⟨e, heD, he.1⟩ hqD, hqt⟩
    obtain ⟨x, hx, hxt⟩ := hmem (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith)
    obtain ⟨y, hy, hyt⟩ := hmem (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)
    refine ⟨x, hx, y, hy, ?_⟩
    change r ≤ |x.2 0 - y.2 0|
    rw [hxt, hyt, show p.1.2 0 + r / 2 - (p.1.2 0 + -(r / 2)) = r by ring, abs_of_pos hr]
  refine ⟨W ∩ Prod.snd ⁻¹' v', hW.inter (hv'.preimage continuous_snd), ⟨hpW, hpv'⟩,
    r / (4 * C), by positivity, fun f _ hfε δ hδ =>
      ⟨0, contDiff_const, fun x => by simpa using hδ.le,
      r - 2 * (C * (r / (4 * C))), ?_, key.shearedTime (fun t s => (hC t s).1) (fun x => by
        simpa using hfε x) ⟨zero_le_one, le_rfl⟩⟩⟩
  rw [show C * (r / (4 * C)) = r / 4 by field_simp]
  linarith

/-- At a critical point the tangent line of the member is horizontal, so some coordinate is not
constant along it to first order. -/
theorem exists_coordinate_of_criticalPoint (hzero : ∀ p ∈ σ.total, ∀ j, N ≤ j → p.1.1 j = 0)
    {q₀ : ((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex a.len}
    (hp : inclPoint N q₀ ∈ criticalPoints σ) :
    ∃ (c : Fin N) (w : (Fin N → ℝ) × (Fin 1 → ℝ)), w ∈ Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, q₀.2) ∈ inclPoint N ⁻¹' σ.total} q₀.1) ∧ w.1 c ≠ 0 := by
  have hpT : inclPoint N q₀ ∈ σ.total := hp.1
  obtain ⟨hdim, -⟩ := σ.finrank_verticalTangent_total hpT
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ verticalTangent σ.total (inclPoint N q₀), v ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
    rw [h, finrank_bot] at hdim
    exact zero_ne_one hdim
  have hvec : v.2 0 = 0 := by
    by_contra h
    refine hp.2 fun u => ⟨(u 0 / v.2 0) • v, Submodule.smul_mem _ _ hv, fun j _ => ?_⟩
    rw [Subsingleton.elim j 0]
    simp [div_mul_cancel₀ _ h]
  rw [verticalTangent_inclPoint hzero] at hv
  obtain ⟨w, hw, hwv⟩ := hv
  have hw0 : w ≠ 0 := fun h0 => hv0 (by rw [← hwv, h0, map_zero])
  obtain ⟨c, hc⟩ : ∃ c, w.1 c ≠ 0 := by
    by_contra hn
    refine hw0 (Prod.ext (funext fun j => not_not.1 fun h => hn ⟨j, h⟩) (funext fun i => ?_))
    rw [Subsingleton.elim i 0]
    rw [← hwv] at hvec
    simpa [inclLinear] using hvec
  exact ⟨c, w, hw, hc⟩

/-- Where a coordinate is not constant to first order along the members, they are nearby the values
of a continuous section of that coordinate. -/
theorem exists_coordinate_section (hfam : IsFibrewiseSubmanifold 1 (inclPoint N ⁻¹' σ.total))
    {q₀ : ((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex a.len}
    (hq₀ : inclPoint N q₀ ∈ σ.total) {c : Fin N} {w : (Fin N → ℝ) × (Fin 1 → ℝ)}
    (hw : w ∈ Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, q₀.2) ∈ inclPoint N ⁻¹' σ.total} q₀.1)) (hc : w.1 c ≠ 0) :
    ∃ (O : Set (ℝ × Canon.TopologicalSimplex a.len))
      (W₀ : Set (((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex a.len))
      (γ : ℝ × Canon.TopologicalSimplex a.len → Canon.Bordism.Ambient 1),
      IsOpen O ∧ IsOpen W₀ ∧ q₀ ∈ W₀ ∧ ContinuousOn γ O ∧
      (∀ x ∈ O, γ x ∈ memberAt σ x.2 ∧ (projLinear 1 N (γ x)).1 c = x.1) ∧
      ∀ q ∈ W₀, q ∈ inclPoint N ⁻¹' σ.total →
        (q.1.1 c, q.2) ∈ O ∧ γ (q.1.1 c, q.2) = (inclPoint N q).1 := by
  let τ : (Fin N → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj c).comp (ContinuousLinearMap.fst ℝ _ _)
  obtain ⟨E, π, O, W₀, sec, hE, hπ, hπτ, hO, hW₀, hqW₀, hsec, hval, huniq⟩ :=
    hfam.exists_graph_preserving (p := q₀) hq₀ τ ⟨w, hw, hc⟩
  let u : E := (τ w)⁻¹ • π w
  have hτu : τ (u : (Fin N → ℝ) × (Fin 1 → ℝ)) = 1 := by
    change τ ((τ w)⁻¹ • (π w : (Fin N → ℝ) × (Fin 1 → ℝ))) = 1
    rw [map_smul, hπτ, smul_eq_mul, inv_mul_cancel₀ (show τ w ≠ 0 from hc)]
  have hu : u ≠ 0 := fun h0 =>
      one_ne_zero (hτu.symm.trans (by rw [h0, Submodule.coe_zero, map_zero]))
  have hline : ∀ z : E, z = τ (z : (Fin N → ℝ) × (Fin 1 → ℝ)) • u := fun z => by
    obtain ⟨d, rfl⟩ := (finrank_eq_one_iff_of_nonzero' u hu).1 hE z
    rw [Submodule.coe_smul, map_smul, hτu, smul_eq_mul, mul_one]
  let lift : ℝ × Canon.TopologicalSimplex a.len → E × Canon.TopologicalSimplex a.len :=
    fun x => (x.1 • u, x.2)
  have hlift : Continuous lift := (continuous_fst.smul continuous_const).prodMk continuous_snd
  let γ : ℝ × Canon.TopologicalSimplex a.len → Canon.Bordism.Ambient 1 :=
    fun x => inclLinear 1 N (sec (lift x))
  have hγ : ContinuousOn γ (lift ⁻¹' O) :=
    (inclLinear 1 N).continuous.comp_continuousOn
      (hsec.continuousOn.comp hlift.continuousOn (mapsTo_preimage _ _))
  have hmem : ∀ x ∈ lift ⁻¹' O, γ x ∈ memberAt σ x.2 ∧ (projLinear 1 N (γ x)).1 c = x.1 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have h : inclPoint N (sec (lift x), x.2) ∈ σ.total := (hval _ hx).1
      rwa [inclPoint_eq] at h
    · change τ (projLinear 1 N (inclLinear 1 N (sec (lift x)))) = x.1
      rw [projLinear_inclLinear, ← hπτ, (hval _ hx).2]
      change τ ((x.1 • u : E) : (Fin N → ℝ) × (Fin 1 → ℝ)) = x.1
      rw [Submodule.coe_smul, map_smul, hτu, smul_eq_mul, mul_one]
  have hback : ∀ q ∈ W₀, q ∈ inclPoint N ⁻¹' σ.total →
      lift (τ q.1, q.2) ∈ O ∧ γ (τ q.1, q.2) = (inclPoint N q).1 := fun q hq hqT => by
    obtain ⟨h₁, h₂⟩ := huniq q hq hqT
    have e : lift (τ q.1, q.2) = (π q.1, q.2) :=
      Prod.ext (by rw [hline (π q.1), hπτ]) rfl
    refine ⟨e ▸ h₁, ?_⟩
    change inclLinear 1 N (sec (lift (τ q.1, q.2))) = _
    rw [e, h₂, inclPoint_eq]
  exact ⟨lift ⁻¹' O, W₀, γ, hO.preimage hlift, hW₀, hqW₀, hγ, hmem, hback⟩

/-- Near a critical point there is an arc of each nearby member along which a coordinate runs
through an interval, in the gaps, joined to all points nearby. -/
theorem exists_coordinate_arc
    (hzero : ∀ p ∈ σ.total, ∀ j, N ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold 1 (inclPoint N ⁻¹' σ.total))
    {p : Point 1 a.len} (hp : p ∈ criticalPoints σ) :
    ∃ (c : Fin N) (r₀ r : ℝ) (K : Set (Canon.TopologicalSimplex a.len))
      (γ : ℝ × Canon.TopologicalSimplex a.len → Canon.Bordism.Ambient 1)
      (W : Set (Point 1 a.len)), IsOpen W ∧ p ∈ W ∧ 0 < r ∧ IsCompact K ∧
        ContinuousOn γ (Metric.closedBall r₀ r ×ˢ K) ∧
        (∀ x ∈ Metric.closedBall r₀ r ×ˢ K, γ x ∈ memberAt σ x.2 ∧
          (projLinear 1 N (γ x)).1 c = x.1 ∧ 0 < gapBump (σ.intervals 0) ((γ x).2 0, x.2)) ∧
        ∀ q ∈ W, q ∈ σ.total → ∀ U : Set (Canon.Bordism.Ambient 1), IsOpen U →
          IsCompact (U ∩ memberAt σ q.2) → q.1 ∈ U → q.2 ∈ K ∧
            ∀ x ∈ Metric.closedBall r₀ r, γ (x, q.2) ∈ U ∩ memberAt σ q.2 := by
  obtain ⟨q₀, rfl⟩ := exists_inclPoint (hzero p hp.1)
  obtain ⟨c, w, hw, hc⟩ := exists_coordinate_of_criticalPoint hzero hp
  obtain ⟨O, W₀, γ, hO, hW₀, hqW₀, hγ, hmem, hback⟩ := exists_coordinate_section hfam hp.1 hw hc
  let τ : (Fin N → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj c).comp (ContinuousLinearMap.fst ℝ _ _)
  obtain ⟨hqO, hqγ⟩ : (τ q₀.1, q₀.2) ∈ O ∧ γ (τ q₀.1, q₀.2) = (inclPoint N q₀).1 :=
    hback q₀ hqW₀ hp.1
  let pos : ℝ × Canon.TopologicalSimplex a.len → ℝ :=
    fun x => gapBump (σ.intervals 0) ((γ x).2 0, x.2)
  have hpos : ContinuousOn pos O :=
    (continuous_gapBump _).comp_continuousOn
      ((continuous_time.comp_continuousOn hγ).prodMk continuousOn_snd)
  have hD : O ∩ pos ⁻¹' Ioi 0 ∈ 𝓝 (τ q₀.1, q₀.2) := by
    refine (hpos.isOpen_inter_preimage hO isOpen_Ioi).mem_nhds ⟨hqO, ?_⟩
    change 0 < gapBump (σ.intervals 0) ((γ (τ q₀.1, q₀.2)).2 0, q₀.2)
    rw [hqγ]
    exact gapBump_pos _ (time_mem_Ioo_of_mem_criticalPoints σ hp)
      (notMem_Icc_of_mem_criticalPoints σ hp)
  obtain ⟨d, hd, v, hv, hdv⟩ := mem_nhds_prod_iff.1 hD
  obtain ⟨r, hr, hrd⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hd
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  obtain ⟨K, hK, hKv, hKc⟩ := local_compact_nhds hv
  have hbox : Metric.closedBall (τ q₀.1) r ×ˢ K ⊆ O ∩ pos ⁻¹' Ioi 0 :=
    fun x hx => hdv ⟨hrd hx.1, hKv hx.2⟩
  let pr : Point 1 a.len → ((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex a.len :=
    fun x => (projLinear 1 N x.1, x.2)
  have hpr : Continuous pr :=
    ((projLinear 1 N).continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨c, τ q₀.1, r, K, γ, pr ⁻¹' W₀ ∩ {q | τ (pr q).1 ∈ Metric.ball (τ q₀.1) r} ∩
    Prod.snd ⁻¹' interior K, ((hW₀.preimage hpr).inter (Metric.isOpen_ball.preimage
      (τ.continuous.comp (continuous_fst.comp hpr)))).inter
      (isOpen_interior.preimage continuous_snd), ?_, hr, hKc,
    hγ.mono fun x hx => (hbox hx).1, fun x hx => ⟨(hmem x (hbox hx).1).1,
      (hmem x (hbox hx).1).2, (hbox hx).2⟩, fun q hq hqT U hU hc hqU => ?_⟩
  · have e : pr (inclPoint N q₀) = q₀ := by
      change (projLinear 1 N (inclPoint N q₀).1, (inclPoint N q₀).2) = q₀
      rw [inclPoint_eq, projLinear_inclLinear]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change pr _ ∈ W₀
      rwa [e]
    · change τ (pr _).1 ∈ Metric.ball (τ q₀.1) r
      rw [e]
      exact Metric.mem_ball_self hr
    · change (inclPoint N q₀).2 ∈ interior K
      exact mem_interior_iff_mem_nhds.2 hK
  · obtain ⟨⟨hqW, hqb⟩, hqK⟩ := hq
    have hqK' := interior_subset hqK
    refine ⟨hqK', fun x hx => ?_⟩
    have hincl : inclPoint N (pr q) = q := inclPoint_projLinear (hzero q hqT)
    obtain ⟨-, h₂⟩ := hback (pr q) hqW (show inclPoint N (pr q) ∈ σ.total by rwa [hincl])
    rw [hincl] at h₂
    have hline : ContinuousOn (fun x => γ (x, q.2)) (Metric.closedBall (τ q₀.1) r) :=
      (hγ.mono fun z hz => (hbox hz).1).comp (Continuous.prodMk_left q.2).continuousOn
        fun z hz => ⟨hz, hqK'⟩
    refine subset_piece σ hU hc ((convex_closedBall _ r).isPreconnected.image _ hline) ?_
      ⟨q.1, ⟨τ (pr q).1, Metric.ball_subset_closedBall hqb, h₂⟩, hqU⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hmem _ (hbox (show (z, q.2) ∈ _ from ⟨hz, hqK'⟩)).1).1

/-- An oscillation along such an arc, fast compared with the modulus of continuity of the profile
there, spreads the pieces. -/
theorem exists_isAdjustable_of_criticalPoint
    (hzero : ∀ p ∈ σ.total, ∀ j, N ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold 1 (inclPoint N ⁻¹' σ.total))
    {p : Point 1 a.len} (hp : p ∈ criticalPoints σ) :
    ∃ W, IsOpen W ∧ p ∈ W ∧ ∃ ε₀, 0 < ε₀ ∧ IsAdjustable σ N W ε₀ := by
  obtain ⟨c, r₀, r, K, γ, W, hW, hpW, hr, hK, hγ, hprop, hjoin⟩ :=
    exists_coordinate_arc hzero hfam hp
  refine ⟨W, hW, hpW, 1, one_pos, fun f hf _ δ hδ => ?_⟩
  set B := Metric.closedBall r₀ r ×ˢ K
  have hB : IsCompact B := (isCompact_closedBall r₀ r).prod hK
  have hG : ContinuousOn (fun x => gapBump (σ.intervals 0) ((γ x).2 0, x.2)) B :=
    (continuous_gapBump _).comp_continuousOn
      ((continuous_time.comp_continuousOn hγ).prodMk continuousOn_snd)
  obtain ⟨c₀, hc₀, hc₀le⟩ : ∃ c₀, 0 < c₀ ∧ ∀ x ∈ B,
      c₀ ≤ gapBump (σ.intervals 0) ((γ x).2 0, x.2) := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, hxm⟩ := hB.exists_isMinOn h hG
      exact ⟨_, (hprop x hx).2.2, fun y hy => hxm hy⟩
  let h₀ : ℝ × Canon.TopologicalSimplex a.len → ℝ := fun x => (γ x).2 0 +
    gapBump (σ.intervals 0) ((γ x).2 0, x.2) * f (projLinear 1 N (γ x)).1
  have hh₀ : ContinuousOn h₀ B := (continuous_time.comp_continuousOn hγ).add (hG.mul
    ((hf.continuous.comp (continuous_fst.comp (projLinear 1 N).continuous)).comp_continuousOn hγ))
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hB.uniformContinuousOn_of_continuous hh₀) (δ * c₀) (mul_pos hδ hc₀)
  set l := min (η / 2) r
  have hl : 0 < l := lt_min (half_pos hη) hr
  have hlη : l ≤ η / 2 := min_le_left _ _
  have hlr : l ≤ r := min_le_right _ _
  let g : (Fin N → ℝ) → ℝ := fun x => δ * Real.sin (Real.pi / l * (x c - (r₀ - r)))
  refine ⟨g, by fun_prop, fun x => ?_, δ * c₀, mul_pos hδ hc₀, fun s U hU hc' e he heW => ?_⟩
  · change |δ * _| ≤ δ
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _)
  obtain ⟨hsK, hmem⟩ := hjoin (e, s) heW he.2 U hU hc' he.1
  let x := r₀ - r + l / 2
  let y := r₀ - r + 3 * l / 2
  have hx : x ∈ Metric.closedBall r₀ r := by
    rw [Real.closedBall_eq_Icc]; constructor <;> simp only [x] <;> linarith
  have hy : y ∈ Metric.closedBall r₀ r := by
    rw [Real.closedBall_eq_Icc]; constructor <;> simp only [y] <;> linarith
  have hgx : g (projLinear 1 N (γ (x, s))).1 = δ := by
    have e : Real.pi / l * (x - (r₀ - r)) = Real.pi / 2 := by simp only [x]; field_simp; ring
    change δ * Real.sin (Real.pi / l * ((projLinear 1 N (γ (x, s))).1 c - (r₀ - r))) = δ
    rw [(hprop (x, s) ⟨hx, hsK⟩).2.1, e, Real.sin_pi_div_two, mul_one]
  have hgy : g (projLinear 1 N (γ (y, s))).1 = -δ := by
    have e : Real.pi / l * (y - (r₀ - r)) = Real.pi / 2 + Real.pi := by
      simp only [y]; field_simp; ring
    change δ * Real.sin (Real.pi / l * ((projLinear 1 N (γ (y, s))).1 c - (r₀ - r))) = -δ
    rw [(hprop (y, s) ⟨hy, hsK⟩).2.1, e, Real.sin_add_pi, Real.sin_pi_div_two, mul_neg_one]
  have hdist : dist ((x, s) : ℝ × Canon.TopologicalSimplex a.len) (y, s) < η := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq,
      show x - y = -l by simp only [x, y]; ring, abs_neg, abs_of_pos hl, max_eq_left hl.le]
    linarith
  have hclose := huc (x, s) ⟨hx, hsK⟩ (y, s) ⟨hy, hsK⟩ hdist
  rw [Real.dist_eq, abs_lt] at hclose
  refine ⟨_, hmem x hx, _, hmem y hy, le_trans ?_ (le_abs_self _)⟩
  have h₁ := hc₀le (x, s) ⟨hx, hsK⟩
  have h₂ := hc₀le (y, s) ⟨hy, hsK⟩
  simp only [shearedTime, timeOf, one_mul, Pi.add_apply, hgx, hgy]
  simp only [h₀] at hclose
  nlinarith [hclose.1, mul_le_mul_of_nonneg_left h₁ hδ.le, mul_le_mul_of_nonneg_left h₂ hδ.le]

/-- A family has arbitrarily small profiles by which the sheared time spreads every
compact piece. -/
theorem exists_profile
    (hzero : ∀ p ∈ σ.total, ∀ j, N ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold 1 (inclPoint N ⁻¹' σ.total)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, |f x| ≤ ε) ∧
      ∃ μ, 0 < μ ∧ Spreads σ univ (shearedTime σ f 1) μ := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_gapBump_bound (σ.intervals 0)
  have hpatch : ∀ p : window σ, ∃ W, IsOpen W ∧ (p : Point 1 a.len) ∈ W ∧
      ∃ ε₀, 0 < ε₀ ∧ IsAdjustable σ N W ε₀ := fun p => by
    by_cases h : SurjectsOntoTimesFrom (verticalTangent σ.total p.1) 0
    · exact exists_isAdjustable_of_surjects p.2.1 h
    · exact exists_isAdjustable_of_criticalPoint hzero hfam ⟨p.2.1, h⟩
  choose W hWo hpW ε₀ hε₀ hadj using hpatch
  obtain ⟨t, ht⟩ := (isCompact_window σ).elim_finite_subcover W hWo
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hpW _⟩
  have key : ∀ t : Finset (window σ), ∀ δ > 0, (∀ i ∈ t, δ ≤ ε₀ i) →
      ∃ f : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, |f x| ≤ δ) ∧
        ∃ μ, 0 < μ ∧ ∀ i ∈ t, Spreads σ (W i) (shearedTime σ f 1) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun δ hδ _ => ⟨0, contDiff_const, fun x => by simpa using hδ.le, 1, one_pos,
        by simp⟩
    | insert i t _ ih =>
      intro δ hδ hδt
      obtain ⟨f, hf, hfb, μ, hμ, hsp⟩ := ih (δ / 2) (half_pos hδ)
        fun j hj => (half_le_self hδ.le).trans (hδt j (Finset.mem_insert_of_mem hj))
      obtain ⟨g, hg, hgb, ν, hν, hgsp⟩ := hadj i f hf (fun x => (hfb x).trans
        ((half_le_self hδ.le).trans (hδt i (Finset.mem_insert_self _ _))))
        (min (δ / 2) (μ / (4 * C))) (lt_min (half_pos hδ) (by positivity))
      refine ⟨f + g, hf.add hg, fun x => ?_, min (μ / 2) ν, lt_min (half_pos hμ) hν,
        fun j hj => ?_⟩
      · have h₁ := abs_add_le (f x) (g x)
        have h₂ := hfb x
        have h₃ := (hgb x).trans (min_le_left _ _)
        change |f x + g x| ≤ δ
        linarith
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hgsp.mono (min_le_right _ _)
      refine ((hsp j hj).of_close (δ := C * (μ / (4 * C))) fun p => abs_shearedTime_sub_le
        (fun t s => (hC t s).1) (fun x => ?_) ⟨zero_le_one, le_rfl⟩ p).mono ?_
      · simpa using (hgb x).trans (min_le_right _ _)
      · refine (min_le_left _ _).trans_eq ?_
        field_simp
        ring
  let L : Finset ℝ := insert ε (t.image ε₀)
  obtain ⟨f, hf, hfb, μ, hμ, hsp⟩ := key t (L.min' (Finset.insert_nonempty _ _))
    ((Finset.lt_min'_iff _ _).2 fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hε
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact hε₀ i)
    fun i hi => L.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
  refine ⟨f, hf, fun x => (hfb x).trans (L.min'_le _ (Finset.mem_insert_self _ _)), μ, hμ,
    fun s U hU hc e he _ => ?_⟩
  obtain ⟨i, hi, hW⟩ := mem_iUnion₂.1 (ht (show ((e, s) : Point 1 a.len) ∈ window σ from
    ⟨he.2, Ioo_subset_Icc_self (time_mem_Ioo_of_isCompact_piece σ hU hc he)⟩))
  exact hsp i hi s U hU hc e he hW

end CobordismLow.DimensionOne
