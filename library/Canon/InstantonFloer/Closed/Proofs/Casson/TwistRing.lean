/-
The ring round a hole of the standard surface as a twist band.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.TwistBandMove
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleRing
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.TwistLoops

/-!
# The twist band of the ring round a hole

Read backwards and from outside, the ring round the `k`-th hole of the standard surface is a
twist band for the second generator of the `k`-th handle: the first generator of this handle
crosses it once and the other generators have representatives off its middle.

## Main statements

* `FarTopology.InstantonClosed.Casson.nonempty_twistBand_holeRing`
-/

noncomputable section

open Set SU2Rep Canon Canon.StandardSurface Canon.HandlebodyProfile Canon.RegularFunction
open scoped Manifold ContDiff unitInterval

open Path.Homotopic.Quotient renaming mk → pmk

namespace FarTopology.InstantonClosed.Casson

variable {g k : ℕ}

/-- The points below the equator or seen from above off the annulus between the radii `5 / 4` and
`7 / 4` round a hole. -/
def offRing (g k : ℕ) : Set (Surface g) :=
  {p | incl p 2 ≤ 0 ∨ ((plane p).1 - holeAbscissa k) ^ 2 + (plane p).2 ^ 2 < (5 / 4) ^ 2 ∨
    (7 / 4) ^ 2 < ((plane p).1 - holeAbscissa k) ^ 2 + (plane p).2 ^ 2}

/-- The base point is off the ring. -/
theorem base_mem_offRing : base g ∈ offRing g k := Or.inl (by simp)

/-- The middle of the ring is not off the ring. -/
theorem holeRing_notMem_offRing (hk : k < g) {u : ℝ × ℝ}
    (hu : u.2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) : holeRing g k u ∉ offRing g k := by
  have hlo := ringRadius_half.2 ▸ strictMono_ringRadius.monotone hu.1
  have hhi := ringRadius_half.1 ▸ strictMono_ringRadius.monotone hu.2
  rintro (h | h | h)
  · rw [incl_holeRing hk] at h
    have := Real.sqrt_pos.2 (profile_ringPlane_pos hk u)
    simp at h
    linarith [Real.sqrt_eq_zero'.2 h]
  · rw [plane_holeRing hk, sq_ringPlane] at h
    nlinarith
  · rw [plane_holeRing hk, sq_ringPlane] at h
    nlinarith

/-- A curve of the planar domain keeping away from the annulus lifts to one off the ring. -/
theorem joinedIn_offRing_lift (s : Bool) {f : I → ℝ × ℝ} (hf : Continuous f)
    (hr : ∀ t, InRegion g (f t)) (hs : ∀ t, 0 ≤ sign s * (f t).2)
    (ho : ∀ t, ((f t).1 - holeAbscissa k) ^ 2 + (f t).2 ^ 2 < (5 / 4) ^ 2 ∨
      (7 / 4) ^ 2 < ((f t).1 - holeAbscissa k) ^ 2 + (f t).2 ^ 2) :
    JoinedIn (quarter g (s, true) ∩ offRing g k) (lift g true (f 0)) (lift g true (f 1)) :=
  ⟨{ toFun := fun t => lift g true (f t)
     continuous_toFun := continuous_lift true hf hr
     source' := rfl
     target' := rfl }, fun t => ⟨lift_mem (q := (s, true)) (hr t) (hs t),
      Or.inr (by simpa [plane, incl_lift true (hr t)] using ho t)⟩⟩

/-- Points of the axis outside the ring are joined to the base point off it. -/
theorem joinedIn_offRing_outer (s : Bool) {x : ℝ} (hx : |x| ≤ 3 * (g : ℝ) + 2)
    (hreg : InRegion g (x, 0)) (ho : (7 / 4) ^ 2 < (x - holeAbscissa k) ^ 2) :
    JoinedIn (quarter g (s, true) ∩ offRing g k) (base g) (lift g true (x, 0)) := by
  have h1 : JoinedIn (quarter g (s, true) ∩ offRing g k) (base g)
      (lift g true (x, sign s * rim g x)) := by
    refine (joinedIn_rim hx s true false).symm.mono fun p hp => ⟨hp.1, Or.inl ?_⟩
    simpa [sign] using hp.2.2
  refine h1.trans ?_
  have h0 : 0 ≤ rim g x := Real.sqrt_nonneg _
  have := joinedIn_offRing_lift (g := g) (k := k) s
    (f := fun t => (x, (1 - (t : ℝ)) * (sign s * rim g x)))
    (by fun_prop) (fun t => ?_) (fun t => ?_) fun t => Or.inr ?_
  · simpa using this
  · have ht : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    refine inRegion_of_le (w := (x, 0)) hreg (by simp; positivity) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg h0,
      show |sign s| = 1 by cases s <;> simp [sign]]
    nlinarith [t.2.1]
  · have ht : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    rw [show sign s * ((1 - (t : ℝ)) * (sign s * rim g x)) =
      (1 - (t : ℝ)) * rim g x * (sign s * sign s) by ring, sign_mul_self, mul_one]
    positivity
  · show (7 / 4) ^ 2 < (x - holeAbscissa k) ^ 2 + ((1 - (t : ℝ)) * (sign s * rim g x)) ^ 2
    nlinarith

/-- The quarters of the lower sheet are off the ring. -/
theorem joinedIn_offRing_lower (s : Bool) {p : Surface g} (hp : p ∈ quarter g (s, false)) :
    JoinedIn (quarter g (s, false) ∩ offRing g k) (base g) p :=
  (joinedIn_base hp).mono fun q hq => ⟨hq, Or.inl (by simpa [sign] using hq.2)⟩

/-- The right ends of the other segments are joined to the base point off the ring. -/
theorem joinedIn_offRing_rightEnd {l : ℕ} (hlk : l ≠ k) (s : Bool) :
    JoinedIn (quarter g (s, true) ∩ offRing g k) (base g) (rightEnd g l) := by
  rcases Nat.lt_or_ge g l with hgl | hgl
  · rw [rightEnd_eq_base hgl]
    exact JoinedIn.refl ⟨base_mem _, base_mem_offRing⟩
  · have hl : (l : ℝ) ≤ g := by exact_mod_cast hgl
    refine joinedIn_offRing_outer s (by rw [abs_of_nonneg (by positivity)]; linarith)
      (inRegion_segment hgl (by linarith [Nat.cast_nonneg (α := ℝ) l])
        (Or.inr (by linarith)) le_rfl) ?_
    rcases Nat.lt_or_gt_of_ne hlk with h | h
    · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
      simp only [holeAbscissa]; nlinarith
    · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
      simp only [holeAbscissa]; nlinarith

/-- The class of a switch by paths in the quarters. -/
theorem switch_eq_fromPath {q q' : Bool × Bool} {p : Surface g} (hp : p ∈ quarter g q)
    (hp' : p ∈ quarter g q') {γ δ : Path (base g) p} (hγ : ∀ t, γ t ∈ quarter g q)
    (hδ : ∀ t, δ t ∈ quarter g q') :
    switch hp hp' = FundamentalGroup.fromPath (pmk (δ.trans γ.symm)) := by
  rw [switch, ← mk_eq_ray hp (range_subset_iff.2 hγ), ← mk_eq_ray hp' (range_subset_iff.2 hδ)]
  rfl

/-- A switch by paths off the ring is off the ring. -/
theorem switch_mem_loopsIn {q q' : Bool × Bool} {p : Surface g} (hp : p ∈ quarter g q)
    (hp' : p ∈ quarter g q') (h : JoinedIn (quarter g q ∩ offRing g k) (base g) p)
    (h' : JoinedIn (quarter g q' ∩ offRing g k) (base g) p) :
    switch hp hp' ∈ loopsIn (base_mem_offRing (g := g) (k := k)) :=
  ⟨h'.somePath.trans h.somePath.symm,
    (switch_eq_fromPath hp hp' (fun t => (h.somePath_mem t).1) fun t => (h'.somePath_mem t).1).symm,
    trans_mem (fun t => (h'.somePath_mem t).2) fun _ => (h.somePath_mem _).2⟩

/-- The change of parameters of the band. -/
def ringParam : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 (-(2 * Real.pi)⁻¹)
    (neg_ne_zero.2 (inv_ne_zero Real.two_pi_pos.ne')))).prodCongr (ContinuousLinearEquiv.neg ℝ)

/-- The value of the change of parameters. -/
theorem ringParam_apply (p : ℝ × ℝ) : ringParam p = (-(p.1 / (2 * Real.pi)), -p.2) := by
  refine Prod.ext ?_ rfl
  show -(2 * Real.pi)⁻¹ * p.1 = -(p.1 / (2 * Real.pi))
  rw [div_eq_mul_inv]; ring

/-- The standard generators in terms of the crossings. -/
theorem standard_eq (l : Fin g) :
    (loops g).standard g (l, 0) = (crossing g (true, true) (false, true) l)⁻¹ * arcLoop g l *
        crossing g (true, true) (false, true) l ∧
      (loops g).standard g (l, 1) = (crossing g (true, true) (false, true) (l + 1))⁻¹ *
        crossing g (true, true) (false, true) l := by
  constructor
  · show CharacterVariety.HandlebodyDensity.prefixProd (loops g).x l * arcLoop g l * _⁻¹ = _
    rw [prefixProd_upperLoop, inv_inv]
  · show CharacterVariety.HandlebodyDensity.prefixProd (loops g).x l * upperLoop g l * _⁻¹ = _
    rw [prefixProd_upperLoop, upperLoop]
    group

/-- The crossing of two quarters in the reversed order. -/
theorem crossing_swap (q q' : Bool × Bool) (l : ℕ) :
    crossing g q' q l = (crossing g q q' l)⁻¹ :=
  (switch_inv _ _).symm

/-- The ring round the `k`-th hole, read backwards and from outside with period `2π`. -/
def ringBand (g k : ℕ) : ℝ × ℝ → Surface g := holeRing g k ∘ ringParam

/-- The band is continuous. -/
theorem continuous_ringBand (hk : k < g) : Continuous (ringBand g k) :=
  (isAnnularBand_holeRing hk).contMDiff.continuous.comp ringParam.continuous

/-- The band closes up. -/
theorem periodic_ringBand (hk : k < g) (u : ℝ) :
    Function.Periodic (fun τ => ringBand g k (τ, u)) (2 * Real.pi) := fun τ => by
  simp only [ringBand, Function.comp_apply, ringParam_apply]
  rw [← (isAnnularBand_holeRing hk).periodic (-((τ + 2 * Real.pi) / (2 * Real.pi)))]
  congr 2
  field_simp
  ring

/-- The arc of the band at time zero lies on the axis. -/
theorem ringBand_zero (u : ℝ) :
    ringBand g k (0, u) = lift g true (holeAbscissa k - ringRadius (-u), 0) := by
  simp [ringBand, ringParam_apply, holeRing, ringPlane]

/-- The axis of the segment before a hole is in the planar region. -/
theorem inRegion_segment' (hk : k < g) {x : ℝ} (h1 : 3 * (k : ℝ) + 1 ≤ x)
    (h2 : x ≤ 3 * (k : ℝ) + 2) : InRegion g (x, 0) :=
  inRegion_segment hk.le (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) g])
    (Or.inr h1) h2

/-- The arc of the band at time zero is in both quarters of the upper sheet. -/
theorem ringBand_zero_mem (hk : k < g) (s : Bool) (u : ℝ) :
    ringBand g k (0, u) ∈ quarter g (s, true) := by
  obtain ⟨h1, h2⟩ := ringRadius_mem (-u)
  rw [ringBand_zero]
  refine lift_mem (q := (s, true)) (inRegion_segment' hk ?_ ?_) (by simp) <;>
    simp only [holeAbscissa] <;> linarith

/-- Points off the ring are off the inner strip of the band. -/
theorem notMem_innerStrip (hk : k < g) {p : Surface g} (hp : p ∈ offRing g k) :
    p ∉ innerStrip (ringBand g k) := by
  rintro ⟨⟨a, u⟩, ⟨-, hu⟩, rfl⟩
  refine holeRing_notMem_offRing hk ?_ hp
  rw [ringParam_apply]
  exact ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- The outer end of the arc is joined to the base point off the ring. -/
theorem joinedIn_ringBand_outer (hk : k < g) (s : Bool) :
    JoinedIn (quarter g (s, true) ∩ offRing g k) (base g) (ringBand g k (0, -1)) := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  obtain ⟨hr1, hr2⟩ := ringRadius_mem 1
  have hr3 : 7 / 4 < ringRadius 1 := ringRadius_half.1 ▸ strictMono_ringRadius (by norm_num)
  have hc : holeAbscissa k = 3 * ((k : ℝ) + 1) := rfl
  rw [ringBand_zero, neg_neg]
  refine joinedIn_offRing_outer s (by rw [abs_of_nonneg (by linarith)]; linarith)
    (inRegion_segment' hk (by linarith) (by linarith)) ?_
  nlinarith

/-- The inner end of the arc is joined to the right end off the ring. -/
theorem joinedIn_ringBand_inner (hk : k < g) :
    JoinedIn (quarter g (false, true) ∩ offRing g k) (ringBand g k (0, 1)) (rightEnd g k) := by
  obtain ⟨hi1, hi2⟩ := ringRadius_mem (-1)
  have hi3 : ringRadius (-1) < 5 / 4 := ringRadius_half.2 ▸ strictMono_ringRadius (by norm_num)
  have hc : holeAbscissa k = 3 * ((k : ℝ) + 1) := rfl
  rw [ringBand_zero, rightEnd]
  have := joinedIn_offRing_lift (g := g) (k := k) false
    (f := fun t => ((1 - (t : ℝ)) * (holeAbscissa k - ringRadius (-1)) + t * (3 * (k : ℝ) + 2), 0))
    (by fun_prop) (fun t => inRegion_segment' hk ?_ ?_) (fun t => by simp) fun t => Or.inl ?_
  · simpa using this
  all_goals have := t.2.1; have := t.2.2
  · nlinarith
  · nlinarith
  · show ((1 - (t : ℝ)) * (holeAbscissa k - ringRadius (-1)) + t * (3 * (k : ℝ) + 2) -
      holeAbscissa k) ^ 2 + 0 ^ 2 < (5 / 4) ^ 2
    have h1 : -(5 / 4) < (1 - (t : ℝ)) * (holeAbscissa k - ringRadius (-1)) +
        t * (3 * (k : ℝ) + 2) - holeAbscissa k := by nlinarith
    have h2 : (1 - (t : ℝ)) * (holeAbscissa k - ringRadius (-1)) +
        t * (3 * (k : ℝ) + 2) - holeAbscissa k ≤ 0 := by nlinarith
    nlinarith

/-- The two quarters switch at the outer end of the arc as at the right end. -/
theorem switch_ringBand (hk : k < g) :
    switch (ringBand_zero_mem hk true (-1)) (ringBand_zero_mem hk false (-1)) =
      crossing g (true, true) (false, true) k := by
  obtain ⟨hr1, hr2⟩ := ringRadius_mem 1
  have hc : holeAbscissa k = 3 * ((k : ℝ) + 1) := rfl
  refine (switch_eq_of_joinedIn ?_ _ _ _ _).symm
  have h := joinedIn_segment (g := g) (x := holeAbscissa k - ringRadius 1) hk.le
    (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) g])
    (Or.inr (by linarith)) (by linarith) true false true
  rw [← neg_neg (1 : ℝ), ← ringBand_zero (g := g) (-1)] at h
  exact h

/-- A band point at height `-1 / 2` is on the outer circle of the twist. -/
theorem ringBand_half (hk : k < g) (t : ℝ) :
    ringBand g k (t, -(1 / 2)) = polar k.lt_succ_self hk (outerRadius k (k + 1), -t) := by
  obtain ⟨hcb, hob⟩ : centreBetween k (k + 1) = holeAbscissa k ∧
      outerRadius k (k + 1) = 7 / 4 := by
    constructor <;> simp only [centreBetween, outerRadius, holeAbscissa] <;> push_cast <;> ring
  have hri := (radius_lt (i := k) (j := k + 1) k.lt_succ_self).2
  show lift g true _ = lift g true _
  congr 1
  rw [ringParam_apply, neg_neg]
  have hmax : max (innerRadius k (k + 1)) (7 / 4) = 7 / 4 := max_eq_right (hob ▸ hri.le)
  simp only [ringPlane, polarPlane, min_self, ringRadius_half.1, hcb, hob, Nat.succ_eq_add_one,
    hmax]
  congr 4 <;> field_simp

/-- The loop along the outer side, based through the front upper quarter, is the second
generator. -/
theorem fromPath_lower (hk : k < g) {start : Path (base g) (ringBand g k (0, -1))}
    (hs : ∀ τ, start τ ∈ quarter g (false, true))
    {lower : Path (ringBand g k (0, -1)) (ringBand g k (0, -1))}
    (hl : ∀ τ : I, lower τ = ringBand g k (2 * Real.pi * τ, -1)) :
    FundamentalGroup.fromPath (pmk ((start.trans lower).trans start.symm)) =
      (loops g).standard g (⟨k, hk⟩, 1) := by
  have hbc := continuous_ringBand hk
  have hnat : ringBand g k (0, -(1 / 2)) = outerPoint g k := by
    rw [ringBand_half hk, neg_zero]
    simpa using polar_outer (g := g) k.lt_succ_self hk 0
  let P : Path ((0 : ℝ), (-1 : ℝ)) (0, -(1 / 2)) :=
    { toFun := fun τ => (0, -1 + (τ : ℝ) / 2)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by norm_num }
  let Q : Path ((0 : ℝ), (-(1 / 2) : ℝ)) (2 * Real.pi, -(1 / 2)) :=
    { toFun := fun τ => (2 * Real.pi * τ, -(1 / 2))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let R : Path ((2 * Real.pi : ℝ), (-(1 / 2) : ℝ)) (2 * Real.pi, -1) :=
    { toFun := fun τ => (2 * Real.pi, -(1 / 2) - (τ : ℝ) / 2)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by norm_num }
  let L : Path ((0 : ℝ), (-1 : ℝ)) (2 * Real.pi, -1) :=
    { toFun := fun τ => (2 * Real.pi * τ, -1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hend : ringBand g k (2 * Real.pi, -1) = ringBand g k (0, -1) := by
    simpa using periodic_ringBand hk (-1) 0
  let rad : Path (ringBand g k (0, -1)) (outerPoint g k) := (P.map hbc).cast rfl hnat.symm
  have hhom := ((SimplyConnectedSpace.paths_homotopic L ((P.trans Q).trans R)).map
    ⟨ringBand g k, hbc⟩).pathCast rfl hend.symm
  have e1 : (L.map hbc).cast rfl hend.symm = lower := Path.ext (funext fun τ => (hl τ).symm)
  have e2 : (((P.trans Q).trans R).map hbc).cast rfl hend.symm =
      (rad.trans (circlePath k.lt_succ_self hk (-1))).trans rad.symm := by
    refine Path.ext (funext fun τ => ?_)
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    · rfl
    · simp only [Q, circlePath, Path.coe_mk_mk, ringBand_half hk]
      congr 2
      push_cast
      ring
    · simp only [R, P, rad, Path.coe_mk_mk, Path.symm_apply, Path.cast_coe, Path.map_coe,
        Function.comp_apply, unitInterval.coe_symm_eq]
      refine ((periodic_ringBand hk _).eq).trans ?_
      congr 2
      ring
  have hmk : pmk lower = pmk ((rad.trans (circlePath k.lt_succ_self hk (-1))).trans rad.symm) :=
    Path.Homotopic.Quotient.eq.2 (e1 ▸ e2 ▸ hhom)
  have hradq : range (start.trans rad) ⊆ quarter g (false, true) :=
    range_subset_iff.2 (trans_mem hs fun τ => ringBand_zero_mem hk false _)
  rw [show FundamentalGroup.fromPath (pmk ((start.trans lower).trans start.symm)) =
      FundamentalGroup.fromPath (((pmk (start.trans rad)).trans
        (pmk (circlePath k.lt_succ_self hk (-1)))).trans (pmk (start.trans rad).symm)) by
      simp only [Path.Homotopic.Quotient.mk_trans, hmk, Path.trans_symm,
        Path.Homotopic.Quotient.trans_assoc],
    Path.Homotopic.Quotient.mk_symm, mk_eq_ray (outerPoint_mem k.lt_succ_self hk false) hradq,
    ray_circlePath k.lt_succ_self hk false (-1), turnLoop, (standard_eq _).2,
    crossing_swap (true, true) (false, true) k,
    show crossing g (false, true) (false, true) k = 1 from switch_self _]
  group

/-- The loop through the band, back below and round the end of the arc is the first
generator. -/
theorem fromPath_crossing (hk : k < g) {hout : Bool → Path (base g) (ringBand g k (0, -1))}
    (ho : ∀ s τ, hout s τ ∈ quarter g (s, true))
    {across : Path (ringBand g k (0, -1)) (ringBand g k (0, 1))}
    (ha : ∀ τ, across τ ∈ quarter g (false, true))
    {d : Path (ringBand g k (0, 1)) (rightEnd g k)} (hd : ∀ τ, d τ ∈ quarter g (false, true))
    {l : Path (base g) (rightEnd g k)} (hl : ∀ τ, l τ ∈ quarter g (true, false)) :
    FundamentalGroup.fromPath (pmk (((hout false).trans across).trans
      ((d.trans l.symm).trans ((hout true).trans (hout false).symm)))) =
      (loops g).standard g (⟨k, hk⟩, 0) := by
  have e : pmk (((hout false).trans across).trans
      ((d.trans l.symm).trans ((hout true).trans (hout false).symm))) =
      pmk (((((hout false).trans across).trans d).trans l.symm).trans
        ((hout true).trans (hout false).symm)) := by
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [e, fromPath_mk_trans,
    ← switch_eq_fromPath (rightEnd_mem k (true, false)) (rightEnd_mem k (false, true)) hl
      (trans_mem (trans_mem (ho false) ha) hd),
    ← switch_eq_fromPath (ringBand_zero_mem hk false (-1)) (ringBand_zero_mem hk true (-1))
      (ho false) (ho true),
    ← switch_inv (ringBand_zero_mem hk true (-1)) (ringBand_zero_mem hk false (-1)),
    switch_ringBand hk, (standard_eq _).1, arcLoop]
  show _ * crossing g (true, false) (false, true) k = _
  rw [← crossing_mul (true, false) (true, true) (false, true) k,
    crossing_swap (true, true) (true, false) k]
  group

/-- The generators other than the crossing one are made of crossings off the ring. -/
theorem standard_mem_loopsIn (hk : k < g) {p : Fin g × Fin 2} (hp : p ≠ (⟨k, hk⟩, 0)) :
    (loops g).standard g p ∈ loopsIn (base_mem_offRing (g := g) (k := k)) := by
  set W := loopsIn (base_mem_offRing (g := g) (k := k)) with hW
  have hC : ∀ l ≤ g, crossing g (true, true) (false, true) l ∈ W := by
    intro l hl
    by_cases hlk : l = k
    · subst hlk
      exact switch_ringBand hk ▸ switch_mem_loopsIn _ _ (joinedIn_ringBand_outer hk true)
        (joinedIn_ringBand_outer hk false)
    · exact switch_mem_loopsIn _ _ (joinedIn_offRing_rightEnd hlk true)
        (joinedIn_offRing_rightEnd hlk false)
  obtain ⟨l, e⟩ := p
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · have hlk : (l : ℕ) ≠ k := fun h => hp (by simp [Fin.ext_iff, h])
    have hD : crossing g (true, true) (true, false) l ∈ W :=
      switch_mem_loopsIn _ _ (joinedIn_offRing_rightEnd hlk true)
        (joinedIn_offRing_lower true (rightEnd_mem l _))
    rw [show (loops g).standard g (l, 0) = _ from (standard_eq l).1, arcLoop]
    exact W.mul_mem (W.mul_mem (W.inv_mem (hC l l.isLt.le)) (W.inv_mem hD)) (hC l l.isLt.le)
  · rw [show (loops g).standard g (l, 1) = _ from (standard_eq l).2]
    exact W.mul_mem (W.inv_mem (hC _ (Nat.succ_le_of_lt l.isLt))) (hC l l.isLt.le)

/-- **The ring round a hole is a twist band** for the second generator of its handle. -/
theorem nonempty_twistBand_holeRing (k : Fin g) :
    Nonempty (TwistBand (base g) ((loops g).standard g) (.second k)) := by
  obtain ⟨k, hk⟩ := k
  have hout := joinedIn_ringBand_outer hk
  have hin := joinedIn_ringBand_inner hk
  have hlow := joinedIn_offRing_lower (k := k) true (rightEnd_mem (g := g) k (true, false))
  have hbc := continuous_ringBand hk
  refine ⟨{
    band := ringBand g k
    isLocalDiffeomorph := IsLocalDiffeomorph.comp
      (isAnnularBand_holeRing hk).isLocalDiffeomorph ringParam.toDiffeomorph.isLocalDiffeomorph
    periodic := periodic_ringBand hk
    injective_mod := fun p p' e => ?_
    base_notMem := ?_
    start := (hout false).somePath
    across :=
      { toFun := fun τ => ringBand g k (0, 2 * τ - 1)
        continuous_toFun := hbc.comp (by fun_prop)
        source' := by norm_num
        target' := by norm_num }
    across_apply := fun τ => rfl
    lower :=
      { toFun := fun τ => ringBand g k (2 * Real.pi * τ, -1)
        continuous_toFun := hbc.comp (by fun_prop)
        source' := by simp
        target' := by simpa using periodic_ringBand hk (-1) 0 }
    lower_apply := fun τ => rfl
    finish := (hin.somePath.trans hlow.somePath.symm).trans
      ((hout true).somePath.trans (hout false).somePath.symm)
    start_notMem := fun τ => notMem_innerStrip hk ((hout false).somePath_mem τ).2
    finish_notMem := fun τ => notMem_innerStrip hk (trans_mem
      (trans_mem (fun τ => (hin.somePath_mem τ).2) fun τ => (hlow.somePath_mem _).2)
      (trans_mem (fun τ => ((hout true).somePath_mem τ).2)
        fun τ => ((hout false).somePath_mem _).2) τ)
    crossing_eq := fromPath_crossing hk (hout := fun s => (hout s).somePath)
      (fun s τ => ((hout s).somePath_mem τ).1) (fun τ => ringBand_zero_mem hk false _)
      (fun τ => (hin.somePath_mem τ).1) fun τ => (hlow.somePath_mem τ).1
    lower_eq := fromPath_lower hk (fun τ => ((hout false).somePath_mem τ).1) fun τ => rfl
    fixed_notMem := ?_ }⟩
  · obtain ⟨h2, m, hm⟩ := (isAnnularBand_holeRing hk).injective_mod _ _ e
    simp only [ringParam_apply, neg_inj] at h2 hm
    refine ⟨h2, -m, ?_⟩
    field_simp at hm
    push_cast
    linarith
  · refine fun h => ?_
    have hcl : IsClosed
        {p : Surface g | ((plane p).1 - holeAbscissa k) ^ 2 + (plane p).2 ^ 2 ≤ 4} :=
      isClosed_le (((continuous_fst.comp continuous_plane).sub continuous_const).pow 2 |>.add
        ((continuous_snd.comp continuous_plane).pow 2)) continuous_const
    have hmem := hcl.closure_subset_iff.2 (?_ : ringBand g k '' (univ ×ˢ Icc (-1) 1) ⊆ _) h
    · simp only [mem_ofPred_eq, plane, incl_base] at hmem
      simp [holeAbscissa] at hmem
      have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · rintro _ ⟨u, -, rfl⟩
      obtain ⟨h1, h2⟩ := ringRadius_mem (-u.2)
      show _ ≤ (4 : ℝ)
      rw [ringBand, Function.comp_apply, plane_holeRing hk, sq_ringPlane, ringParam_apply]
      nlinarith
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hpA⟩ := standard_mem_loopsIn hk (p := q) hq
    exact ⟨p, hp, fun τ => notMem_innerStrip hk (hpA τ)⟩

end FarTopology.InstantonClosed.Casson

end
