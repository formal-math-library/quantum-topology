/-
The exchange of the two angles of a folded tube, as a homeomorphism of the quotient.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.ArcShape

/-!
# Exchanging the angles of a folded tube

Outside `|z| < 1` the exchange `(t, r e^{2πiu}) ↦ (u, r e^{2πit})` commutes with the flip, so it
acts on the quotient `ℝ × ℂ`.  Inside it is completed by the two pillows to a homeomorphism
`crossHomeomorph` of `ℝ × ℂ`.  The map `crossFold = crossHomeomorph ∘ tubeFold` is what a surgered
tube covers its ball by; it carries the fixed lines of the flip onto the two smooth curves
`crossArc`.

## Main definitions

* `BranchedCover.crossFold`, `BranchedCover.crossHomeomorph`, `BranchedCover.crossArc`.

## Main results

* `BranchedCover.crossFold_exchange`: outside the unit tube it is the exchange.
* `BranchedCover.crossHomeomorph_tubeFold`.
* `BranchedCover.image_crossHomeomorph_lines`: where the two lines go.
-/

open Set Function Topology Real
open scoped ComplexConjugate

noncomputable section

namespace BranchedCover

/-- The point `r e^{2πit}`. -/
def turnPoint (r t : ℝ) : ℂ := ⟨r * cos (2 * π * t), r * sin (2 * π * t)⟩

/-- A point is its modulus times the point of its turn. -/
theorem exists_turnPoint_eq (z : ℂ) : ∃ u, turnPoint ‖z‖ u = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, by simp [turnPoint, Complex.ext_iff]⟩
  · refine ⟨Complex.arg z / (2 * π), ?_⟩
    rw [turnPoint, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    exact Complex.ext (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)

/-- The modulus of `r e^{2πit}`. -/
theorem norm_turnPoint {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖turnPoint r t‖ = r := by
  rw [Complex.norm_eq_sqrt_sq_add_sq,
    show (turnPoint r t).re ^ 2 + (turnPoint r t).im ^ 2 = r ^ 2 by
      simp only [turnPoint]; linear_combination r ^ 2 * cos_sq_add_sin_sq (2 * π * t),
    Real.sqrt_sq hr]

/-- Equal points of one positive modulus have turns differing by an integer. -/
theorem exists_int_of_turnPoint_eq {r : ℝ} (hr : r ≠ 0) {s t : ℝ}
    (h : turnPoint r s = turnPoint r t) : ∃ k : ℤ, t = s + k := by
  have hc : cos (2 * π * s) = cos (2 * π * t) := mul_left_cancel₀ hr (congrArg Complex.re h)
  have hs : sin (2 * π * s) = sin (2 * π * t) := mul_left_cancel₀ hr (congrArg Complex.im h)
  have h1 : cos (2 * π * t - 2 * π * s) = 1 := by
    rw [cos_sub, hc, hs]; linear_combination cos_sq_add_sin_sq (2 * π * t)
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h1
  exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination -hk)⟩

/-- Turning back is conjugation. -/
theorem turnPoint_neg (r t : ℝ) : turnPoint r (-t) = conj (turnPoint r t) :=
  Complex.ext (by simp [turnPoint]) (by simp [turnPoint])

/-- Whole turns change nothing. -/
theorem turnPoint_add_int (r t : ℝ) (k : ℤ) : turnPoint r (t + k) = turnPoint r t := by
  simp only [turnPoint, show 2 * π * (t + k) = 2 * π * t + k * (2 * π) by ring,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- Points in one orbit have one modulus. -/
theorem SameFold.norm_eq {p q : ℝ × ℂ} (h : SameFold p q) : ‖q.2‖ = ‖p.2‖ := by
  rcases h with ⟨hz, -⟩ | ⟨hz, -⟩ <;> simp [hz]

/-- Exchanging the first two coordinates of the pillow. -/
def pillowSwap (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (u.2.1, u.1, u.2.2)

/-- The exchange keeps the pillow. -/
theorem pillowSwap_mem {u : ℝ × ℝ × ℝ} (hu : u ∈ pillowSet) : pillowSwap u ∈ pillowSet :=
  ⟨hu.2.1, hu.1, hu.2.2.trans_eq (mul_comm _ _)⟩

/-- The exchange of the angles outside the core, folded. -/
def crossOuter (p : ℝ × ℂ) : ℝ × ℂ :=
  (‖p.2‖ * cos (2 * π * p.1),
    ⟨p.2.re / ‖p.2‖ * cosh (‖p.2‖ * sin (2 * π * p.1)),
      -(p.2.im / ‖p.2‖ * sinh (‖p.2‖ * sin (2 * π * p.1)))⟩)

/-- The map by which a surgered tube covers its ball. -/
def crossFold (p : ℝ × ℂ) : ℝ × ℂ :=
  if ‖p.2‖ ≤ 1 then pillowUnfold midProfile (pillowSwap (pillowMap arcProfile p))
  else crossOuter p

/-- The cosine of a complex number by its two parts. -/
theorem cos_real_add_mul_I (φ y : ℝ) :
    Complex.cos ((φ : ℂ) + (y : ℂ) * Complex.I) =
      ⟨cos φ * cosh y, -(sin φ * sinh y)⟩ := by
  rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh]
  refine Complex.ext ?_ ?_ <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

/-- Outside the core the exchange is the folded exchange of the angles. -/
theorem crossOuter_eq {r : ℝ} (hr : 0 < r) (t u : ℝ) :
    crossOuter (t, turnPoint r u) = tubeFold (u, turnPoint r t) := by
  simp only [crossOuter, tubeFold, norm_turnPoint hr.le, cos_real_add_mul_I]
  simp [turnPoint, mul_div_cancel_left₀ _ hr.ne']

/-- On the unit torus the two definitions agree. -/
theorem pillowUnfold_eq_crossOuter {p : ℝ × ℂ} (hp : ‖p.2‖ = 1) :
    pillowUnfold midProfile (pillowSwap (pillowMap arcProfile p)) = crossOuter p := by
  obtain ⟨t, z⟩ := p
  obtain ⟨u, hu⟩ := exists_turnPoint_eq z
  rw [show ‖z‖ = 1 from hp] at hu
  subst hu
  rw [crossOuter_eq one_pos]
  have hone : ∀ s, (turnPoint 1 s).re ^ 2 + (turnPoint 1 s).im ^ 2 = 1 := fun s => by
    simp only [turnPoint]; linear_combination cos_sq_add_sin_sq (2 * π * s)
  have he : pillowSwap (pillowMap arcProfile (t, turnPoint 1 u)) =
      pillowMap midProfile (u, turnPoint 1 t) := by
    simp only [pillowMap, pillowSwap, hone, isPillowProfile_arcProfile.map_one,
      isPillowProfile_midProfile.map_one]
    simp [turnPoint]
    ring
  rw [he, pillowUnfold_pillowMap isPillowProfile_midProfile (hone t).le]

/-- Outside the unit tube the covering map is the exchange of the angles. -/
theorem crossFold_exchange {r : ℝ} (hr : 1 ≤ r) (t u : ℝ) :
    crossFold (t, turnPoint r u) = tubeFold (u, turnPoint r t) := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hn : ‖turnPoint r u‖ = r := norm_turnPoint hr0.le u
  unfold crossFold
  split_ifs with h
  · rw [pillowUnfold_eq_crossOuter (le_antisymm h (hr.trans_eq hn.symm)), crossOuter_eq hr0]
  · exact crossOuter_eq hr0 t u

/-- Where the covering map takes a point: to a point of the same side of the unit torus, of the
same modulus outside. -/
theorem exists_crossFold_eq (p : ℝ × ℂ) :
    ∃ q : ℝ × ℂ, crossFold p = tubeFold q ∧ (‖p.2‖ ≤ 1 → ‖q.2‖ ≤ 1) ∧
      (1 < ‖p.2‖ → ‖q.2‖ = ‖p.2‖) := by
  rcases le_or_gt ‖p.2‖ 1 with h | h
  · have hu := pillowSwap_mem
      (pillowMap_mem isPillowProfile_arcProfile (mem_closedTube_iff_norm.2 h))
    obtain ⟨q, hq, hqu⟩ := exists_pillowMap_eq isPillowProfile_midProfile hu
    refine ⟨q, ?_, fun _ => mem_closedTube_iff_norm.1 hq, fun h' => absurd h h'.not_ge⟩
    rw [crossFold, if_pos h, ← hqu, pillowUnfold_pillowMap isPillowProfile_midProfile hq]
  · obtain ⟨t, z⟩ := p
    obtain ⟨u, hu⟩ := exists_turnPoint_eq z
    refine ⟨(u, turnPoint ‖z‖ t), ?_, fun h' => absurd h' h.not_ge,
      fun _ => norm_turnPoint (norm_nonneg z) t⟩
    conv_lhs => rw [← hu]
    exact crossFold_exchange h.le t u

/-- Points in one orbit have one image. -/
theorem crossFold_eq_of_sameFold {p q : ℝ × ℂ} (h : SameFold p q) :
    crossFold p = crossFold q := by
  rcases le_or_gt ‖p.2‖ 1 with hp | hp
  · rw [crossFold, crossFold, if_pos hp, if_pos (h.norm_eq.trans_le hp),
      pillowMap_eq_of_sameFold arcProfile h]
  · obtain ⟨t, z⟩ := p
    obtain ⟨t', z'⟩ := q
    obtain ⟨u, hu⟩ := exists_turnPoint_eq z
    set r := ‖z‖
    have hr : 1 ≤ r := le_of_lt hp
    rcases h with ⟨hz, k, hk⟩ | ⟨hz, k, hk⟩
    · subst hk
      rw [show z' = turnPoint r u from hz.trans hu.symm, ← hu, crossFold_exchange hr,
        crossFold_exchange hr, turnPoint_add_int]
    · subst hk
      rw [show z' = turnPoint r (-u) by rw [turnPoint_neg, hu]; exact hz, ← hu,
        crossFold_exchange hr, crossFold_exchange hr, turnPoint_add_int, turnPoint_neg]
      exact tubeFold_eq_iff.2 (.inr ⟨rfl, 0, by simp⟩)

/-- Two points with one image lie in one orbit. -/
theorem sameFold_of_crossFold_eq {p q : ℝ × ℂ} (h : crossFold p = crossFold q) :
    SameFold p q := by
  obtain ⟨p', hp', hp1, hp2⟩ := exists_crossFold_eq p
  obtain ⟨q', hq', hq1, hq2⟩ := exists_crossFold_eq q
  have hn : ‖q'.2‖ = ‖p'.2‖ := (tubeFold_eq_iff.1 (hp'.symm.trans (h.trans hq'))).norm_eq
  rcases le_or_gt ‖p.2‖ 1 with hp | hp <;> rcases le_or_gt ‖q.2‖ 1 with hq | hq
  · rw [crossFold, crossFold, if_pos hp, if_pos hq] at h
    have hp' := mem_closedTube_iff_norm.2 hp
    have hq' := mem_closedTube_iff_norm.2 hq
    have hh := isPillowProfile_midProfile
    obtain ⟨a, ha, hau⟩ := exists_pillowMap_eq hh
      (pillowSwap_mem (pillowMap_mem isPillowProfile_arcProfile hp'))
    obtain ⟨b, hb, hbu⟩ := exists_pillowMap_eq hh
      (pillowSwap_mem (pillowMap_mem isPillowProfile_arcProfile hq'))
    rw [← hau, ← hbu, pillowUnfold_pillowMap hh ha, pillowUnfold_pillowMap hh hb] at h
    have he := (hau.symm.trans ((pillowMap_eq_of_sameFold _ (tubeFold_eq_iff.1 h)).trans hbu))
    exact sameFold_of_pillowMap_eq isPillowProfile_arcProfile hp' hq'
      (congrArg pillowSwap he)
  · have := hp1 hp; have := hq2 hq; linarith
  · have := hp2 hp; have := hq1 hq; linarith
  · obtain ⟨t, z⟩ := p
    obtain ⟨t', z'⟩ := q
    obtain ⟨u, hu⟩ := exists_turnPoint_eq z
    obtain ⟨u', hu'⟩ := exists_turnPoint_eq z'
    have hrr : ‖z'‖ = ‖z‖ := by rw [← hp2 hp, ← hq2 hq, hn]
    set r := ‖z‖
    have hr0 : r ≠ 0 := (zero_lt_one.trans hp).ne'
    rw [hrr] at hu'
    rw [← hu, ← hu', crossFold_exchange (le_of_lt hp), crossFold_exchange (le_of_lt hp),
      tubeFold_eq_iff] at h
    rcases h with ⟨hz, k, hk⟩ | ⟨hz, k, hk⟩
    · obtain ⟨j, hj⟩ := exists_int_of_turnPoint_eq hr0 hz.symm
      refine .inl ⟨?_, j, hj⟩
      rw [← hu, ← hu', show u' = u + k from hk, turnPoint_add_int]
    · have hz' : turnPoint r (-t) = turnPoint r t' := (turnPoint_neg r t).trans hz.symm
      obtain ⟨j, hj⟩ := exists_int_of_turnPoint_eq hr0 hz'
      refine .inr ⟨?_, j, hj⟩
      rw [← hu, ← hu', show u' = -u + k from hk, turnPoint_add_int, turnPoint_neg]

/-- Every point is covered, from the same side of the unit torus. -/
theorem exists_crossFold_eq_tubeFold (q : ℝ × ℂ) :
    ∃ p : ℝ × ℂ, crossFold p = tubeFold q ∧ (‖q.2‖ ≤ 1 → ‖p.2‖ ≤ 1) ∧
      (1 < ‖q.2‖ → ‖p.2‖ = ‖q.2‖) := by
  rcases le_or_gt ‖q.2‖ 1 with h | h
  · have hu := pillowSwap_mem
      (pillowMap_mem isPillowProfile_midProfile (mem_closedTube_iff_norm.2 h))
    obtain ⟨p, hp, hpu⟩ := exists_pillowMap_eq isPillowProfile_arcProfile hu
    refine ⟨p, ?_, fun _ => mem_closedTube_iff_norm.1 hp, fun h' => absurd h h'.not_ge⟩
    rw [crossFold, if_pos (mem_closedTube_iff_norm.1 hp), hpu,
      show pillowSwap (pillowSwap (pillowMap midProfile q)) = pillowMap midProfile q from rfl,
      pillowUnfold_pillowMap isPillowProfile_midProfile (mem_closedTube_iff_norm.2 h)]
  · obtain ⟨u, z⟩ := q
    obtain ⟨t, ht⟩ := exists_turnPoint_eq z
    refine ⟨(t, turnPoint ‖z‖ u), ?_, fun h' => absurd h' h.not_ge,
      fun _ => norm_turnPoint (norm_nonneg z) u⟩
    rw [crossFold_exchange h.le, ht]

/-- The covering map is continuous. -/
theorem continuous_crossFold : Continuous crossFold := by
  have hA : IsClosed {p : ℝ × ℂ | ‖p.2‖ ≤ 1} := isClosed_le (by fun_prop) continuous_const
  have hB : IsClosed {p : ℝ × ℂ | 1 ≤ ‖p.2‖} := isClosed_le continuous_const (by fun_prop)
  have h1 : ContinuousOn crossFold {p | ‖p.2‖ ≤ 1} := by
    refine ContinuousOn.congr ?_ fun p hp => if_pos hp
    refine (continuousOn_pillowUnfold isPillowProfile_midProfile).comp
      (f := fun p => pillowSwap (pillowMap arcProfile p)) ?_
      fun p hp => pillowSwap_mem
        (pillowMap_mem isPillowProfile_arcProfile (mem_closedTube_iff_norm.2 hp))
    exact (by unfold pillowSwap; fun_prop : Continuous pillowSwap).comp_continuousOn
      ((continuousOn_pillowMap isPillowProfile_arcProfile).mono fun p hp =>
        mem_closedTube_iff_norm.2 hp)
  have h2 : ContinuousOn crossFold {p | 1 ≤ ‖p.2‖} := by
    have hc : ContinuousOn crossOuter {p : ℝ × ℂ | 1 ≤ ‖p.2‖} := fun p hp => by
      have hp0 : ‖p.2‖ ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hk : ContinuousAt (fun q : ℝ × ℂ => (q.2.re / ‖q.2‖ * cosh (‖q.2‖ * sin (2 * π * q.1)),
          -(q.2.im / ‖q.2‖ * sinh (‖q.2‖ * sin (2 * π * q.1))))) p := by
        refine ContinuousAt.prodMk ?_ ?_
        · refine ((Complex.continuous_re.comp continuous_snd).continuousAt.div
            (continuous_snd.norm).continuousAt hp0).mul ?_
          fun_prop
        · refine (((Complex.continuous_im.comp continuous_snd).continuousAt.div
            (continuous_snd.norm).continuousAt hp0).mul ?_).neg
          fun_prop
      have hf : ContinuousAt (fun q : ℝ × ℂ => ‖q.2‖ * cos (2 * π * q.1)) p := by fun_prop
      exact (hf.prodMk
        (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp hk)).continuousWithinAt
    refine hc.congr fun p hp => ?_
    unfold crossFold
    split_ifs with h
    · exact pillowUnfold_eq_crossOuter (le_antisymm h hp)
    · rfl
  rw [← continuousOn_univ]
  convert h1.union_of_isClosed h2 hA hB using 1
  ext p
  simpa using le_total ‖p.2‖ 1

/-- The exchange on the quotient, as a map. -/
def crossMap (w : ℝ × ℂ) : ℝ × ℂ := crossFold (surjInv tubeFold_surjective w)

/-- The exchange on the quotient under the covering map. -/
theorem crossMap_tubeFold (p : ℝ × ℂ) : crossMap (tubeFold p) = crossFold p :=
  crossFold_eq_of_sameFold (tubeFold_eq_iff.1 (surjInv_eq tubeFold_surjective _))

/-- The exchange on the quotient is continuous. -/
theorem continuous_crossMap : Continuous crossMap := by
  rw [isQuotientMap_tubeFold.continuous_iff]
  exact continuous_crossFold.congr fun p => (crossMap_tubeFold p).symm

/-- The exchange on the quotient is a bijection. -/
theorem bijective_crossMap : Bijective crossMap := by
  refine ⟨fun v w hvw => ?_, fun w => ?_⟩
  · obtain ⟨p, rfl⟩ := tubeFold_surjective v
    obtain ⟨q, rfl⟩ := tubeFold_surjective w
    rw [crossMap_tubeFold, crossMap_tubeFold] at hvw
    exact tubeFold_eq_iff.2 (sameFold_of_crossFold_eq hvw)
  · obtain ⟨q, rfl⟩ := tubeFold_surjective w
    obtain ⟨p, hp, -⟩ := exists_crossFold_eq_tubeFold q
    exact ⟨tubeFold p, (crossMap_tubeFold p).trans hp⟩

/-- The exchange of the angles on the quotient of a tube, completed inside. -/
def crossHomeomorph : ℝ × ℂ ≃ₜ ℝ × ℂ where
  toEquiv := Equiv.ofBijective crossMap bijective_crossMap
  continuous_toFun := continuous_crossMap
  continuous_invFun := by
    set e := Equiv.ofBijective crossMap bijective_crossMap
    refine continuous_iff_continuousAt.2 fun w => ?_
    obtain ⟨q₀, rfl⟩ := tubeFold_surjective w
    set R := max 1 ‖q₀.2‖ + 1
    have hR : 1 < R := lt_add_of_le_of_pos (le_max_left _ _) one_pos
    set K := tubeFold '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R)
    have hK : IsCompact K :=
      (isCompact_Icc.prod (isCompact_closedBall _ _)).image continuous_tubeFold
    have hmem : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ R → tubeFold p ∈ K := fun p hp =>
      ⟨(Int.fract p.1, p.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by simpa using hp⟩,
        tubeFold_eq_iff.2 (.inl ⟨rfl, ⌊p.1⌋, (Int.fract_add_floor p.1).symm⟩)⟩
    have hinv : ∀ v ∈ K, e.symm v ∈ K := by
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      have hq' : ‖q.2‖ ≤ R := by simpa using hq
      obtain ⟨p, hp, hp1, hp2⟩ := exists_crossFold_eq_tubeFold q
      rw [show e.symm (tubeFold q) = tubeFold p from
        e.injective (by rw [e.apply_symm_apply]; exact ((crossMap_tubeFold p).trans hp).symm)]
      refine hmem p ?_
      rcases le_or_gt ‖q.2‖ 1 with h | h
      · linarith [hp1 h]
      · linarith [hp2 h]
    have hcont : ContinuousOn e.symm K := by
      intro v hv
      have hc : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK
      rw [ContinuousWithinAt, tendsto_nhds]
      intro U hU hvU
      have hclosed : IsClosed (crossMap '' (K \ U)) :=
        ((hK.diff hU).image continuous_crossMap).isClosed
      have hv' : v ∉ crossMap '' (K \ U) := by
        rintro ⟨x, ⟨-, hxU⟩, hxv⟩
        rw [← hxv, show crossMap x = e x from rfl, e.symm_apply_apply] at hvU
        exact hxU hvU
      filter_upwards [nhdsWithin_le_nhds (hclosed.isOpen_compl.mem_nhds hv'), self_mem_nhdsWithin]
        with x hx hxK
      by_contra hxU
      exact hx ⟨e.symm x, ⟨hinv x hxK, hxU⟩, e.apply_symm_apply x⟩
    refine ContinuousOn.continuousAt (s := K) hcont (Filter.mem_of_superset
      ((isOpenMap_tubeFold _
        (isOpen_univ.prod (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)))).mem_nhds ?_) ?_)
    · exact ⟨q₀, ⟨trivial, show q₀.2 ∈ Metric.ball (0 : ℂ) R by
        simpa using lt_add_of_le_of_pos (le_max_right 1 ‖q₀.2‖) one_pos⟩, rfl⟩
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      exact hmem p (le_of_lt (by simpa using hp))

/-- The homeomorphism after folding is the covering map. -/
theorem crossHomeomorph_tubeFold (p : ℝ × ℂ) :
    crossHomeomorph (tubeFold p) = crossFold p :=
  crossMap_tubeFold p

/-- The two new curves in the quotient. -/
def crossArc (ε : Bool) (l : ℝ) : ℝ × ℂ :=
  tubeFold (arcTurn l, ((if ε then arcDepth l else -arcDepth l : ℝ) : ℂ))

/-- A point of the real diameter is covered by the point with the same signed turn. -/
theorem crossFold_line {b : Bool} {a : ℝ} (ha : |a| ≤ 1) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (hpos : arcPosition l = a) :
    crossFold ((if b then 0 else 1 / 2 : ℝ), (a : ℂ)) = crossArc b l := by
  have hn : ‖(a : ℂ)‖ ≤ 1 := by simpa using ha
  have hA : arcProfile (a ^ 2) = arcDepth l := by
    rcases le_total l (1 / 2) with h | h
    · rw [← hpos]; exact arcProfile_sq ⟨hl.1, h⟩
    · have h1 : arcPosition (1 - l) ^ 2 = a ^ 2 := by rw [arcPosition_one_sub, hpos, neg_sq]
      rw [← h1, arcProfile_sq ⟨by linarith [hl.2], by linarith⟩]
      unfold arcDepth; ring
  have hd : arcDepth l ≤ 1 := (arcDepth_le_one_iff l).2 hl
  rw [crossFold, if_pos hn, crossArc,
    ← pillowUnfold_pillowMap isPillowProfile_midProfile (show ((arcTurn l,
      ((if b then arcDepth l else -arcDepth l : ℝ) : ℂ)) : ℝ × ℂ) ∈ closedTube from
        mem_closedTube_iff_norm.2 (by
          cases b <;> simpa [abs_of_pos (arcDepth_pos l)] using hd))]
  have key : ∀ (h : ℝ → ℝ) (s x : ℝ),
      pillowMap h (s, (x : ℂ)) = (cos (2 * π * s) * h (x ^ 2), x, 0) := fun h s x => by
    simp [pillowMap]
  rw [key, key]
  congr 1
  rw [arcPosition] at hpos
  cases b <;> simp only [pillowSwap, if_true, if_false, Bool.false_eq_true, hA, neg_sq, hpos,
    show 2 * π * (1 / 2 : ℝ) = π by ring, mul_zero, Real.cos_zero, Real.cos_pi, one_mul,
    neg_one_mul]

/-- The exchange takes the two lines `(a, ± 1)` onto the two new curves. -/
theorem image_crossHomeomorph_lines :
    crossHomeomorph '' {w | w.2 = 1 ∨ w.2 = -1} = range (crossArc true) ∪ range (crossArc false) := by
  have hturn : ∀ {l : ℝ}, l ≤ 0 → arcTurn l = 0 := fun h => by
    simp [arcTurn, smoothTransition.zero_of_nonpos h]
  have hturn' : ∀ {l : ℝ}, 1 ≤ l → arcTurn l = 1 / 2 := fun h => by
    simp [arcTurn, smoothTransition.one_of_one_le h]
  -- outside the unit torus a line point goes to a line point
  have houter : ∀ (b c : Bool) {r : ℝ}, 1 ≤ r →
      crossFold ((if b then 0 else 1 / 2 : ℝ), ((if c then r else -r : ℝ) : ℂ)) =
        tubeFold ((if c then 0 else 1 / 2 : ℝ), ((if b then r else -r : ℝ) : ℂ)) := by
    intro b c r hr
    have ht : ∀ d : Bool, turnPoint r (if d then 0 else 1 / 2) =
        ((if d then r else -r : ℝ) : ℂ) := fun d => by
      cases d <;> apply Complex.ext <;>
        simp [turnPoint, show 2 * π * (2 : ℝ)⁻¹ = π by ring]
    rw [← ht c, ← ht b]
    exact crossFold_exchange hr _ _
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨p, rfl⟩ := tubeFold_surjective v
    rw [mem_ofPred_eq, tubeFold_snd_eq_one_iff, tubeFold_snd_eq_neg_one_iff] at hv
    obtain ⟨b, a, hba⟩ : ∃ (b : Bool) (a : ℝ),
        tubeFold p = tubeFold ((if b then 0 else 1 / 2 : ℝ), (a : ℂ)) := by
      rcases hv with ⟨hb, k, hk⟩ | ⟨hb, k, hk⟩
      · exact ⟨true, p.2.re, tubeFold_eq_iff.2 (.inl ⟨Complex.ext rfl (by simp [hb]), -k, by
          simp [hk]⟩)⟩
      · exact ⟨false, p.2.re, tubeFold_eq_iff.2 (.inl ⟨Complex.ext rfl (by simp [hb]), -k, by
          simp [hk]⟩)⟩
    rw [hba, crossHomeomorph_tubeFold]
    rcases le_or_gt |a| 1 with ha | ha
    · obtain ⟨l, hl, hla⟩ : ∃ l ∈ Icc (0 : ℝ) 1, arcPosition l = a := by
        obtain ⟨l, hl, hla⟩ := exists_arcPosition_eq ⟨abs_nonneg a, ha⟩
        rcases abs_choice a with h | h
        · exact ⟨l, ⟨hl.1, by linarith [hl.2]⟩, hla.trans h⟩
        · exact ⟨1 - l, ⟨by linarith [hl.2], by linarith [hl.1]⟩,
            by rw [arcPosition_one_sub, hla, h, neg_neg]⟩
      rw [crossFold_line ha hl hla]
      cases b
      exacts [.inr ⟨l, rfl⟩, .inl ⟨l, rfl⟩]
    · obtain ⟨c, r, hr, rfl⟩ : ∃ (c : Bool) (r : ℝ), 1 < r ∧ a = if c then r else -r := by
        rcases abs_choice a with h | h
        · exact ⟨true, |a|, ha, by simp [h]⟩
        · exact ⟨false, |a|, ha, by simp [h]⟩
      rw [houter b c hr.le]
      set d := Real.sqrt ((r - 1 / 2) / 2)
      have hd : d ^ 2 = (r - 1 / 2) / 2 := Real.sq_sqrt (by linarith)
      have hd2 : 1 / 2 ≤ d := Real.le_sqrt_of_sq_le (by linarith)
      have key : tubeFold ((if c then 0 else 1 / 2 : ℝ), ((if b then r else -r : ℝ) : ℂ)) =
          crossArc b (if c then 1 / 2 - d else 1 / 2 + d) := by
        have hdepth : arcDepth (if c then 1 / 2 - d else 1 / 2 + d) = r := by
          cases c <;> simp only [arcDepth, if_true, if_false, Bool.false_eq_true] <;>
            linear_combination 2 * hd
        have ht : arcTurn (if c then 1 / 2 - d else 1 / 2 + d) = if c then 0 else 1 / 2 := by
          cases c
          · simpa using hturn' (l := 1 / 2 + d) (by linarith)
          · simpa using hturn (l := 1 / 2 - d) (by linarith)
        rw [crossArc, hdepth, ht]
      rw [key]
      cases b
      exacts [.inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩]
  · intro hw
    obtain ⟨b, l, rfl⟩ : ∃ (b : Bool) (l : ℝ), w = crossArc b l := by
      rcases hw with ⟨l, rfl⟩ | ⟨l, rfl⟩
      exacts [⟨true, l, rfl⟩, ⟨false, l, rfl⟩]
    have hline : ∀ (d : Bool) (a : ℝ),
        (tubeFold ((if d then 0 else 1 / 2 : ℝ), (a : ℂ))).2 = 1 ∨
          (tubeFold ((if d then 0 else 1 / 2 : ℝ), (a : ℂ))).2 = -1 := fun d a => by
      cases d
      · exact .inr ((tubeFold_snd_eq_neg_one_iff _).2 ⟨by simp, 0, by simp⟩)
      · exact .inl ((tubeFold_snd_eq_one_iff _).2 ⟨by simp, 0, by simp⟩)
    by_cases hl : l ∈ Icc (0 : ℝ) 1
    · refine ⟨_, hline b (arcPosition l), ?_⟩
      rw [crossHomeomorph_tubeFold]
      refine crossFold_line ?_ hl rfl
      rcases le_total l (1 / 2) with h | h
      · have := strictAntiOn_arcPosition.antitoneOn
        rw [abs_le]
        constructor
        · linarith [arcPosition_half, this ⟨hl.1, h⟩ (right_mem_Icc.2 (by norm_num)) h]
        · linarith [arcPosition_zero, this (left_mem_Icc.2 (by norm_num)) ⟨hl.1, h⟩ hl.1]
      · have := strictAntiOn_arcPosition.antitoneOn
        have hm : 1 - l ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hl.2], by linarith⟩
        have e := arcPosition_one_sub l
        rw [abs_le]
        constructor
        · linarith [arcPosition_zero, this (left_mem_Icc.2 (by norm_num)) hm hm.1]
        · linarith [arcPosition_half, this hm (right_mem_Icc.2 (by norm_num)) hm.2]
    · have hr : 1 ≤ arcDepth l := (not_le.1 (mt (arcDepth_le_one_iff l).1 hl)).le
      obtain ⟨c, hc⟩ : ∃ c : Bool, arcTurn l = if c then 0 else 1 / 2 := by
        rcases le_or_gt l 0 with h | h
        · exact ⟨true, by simpa using hturn h⟩
        · exact ⟨false, by simpa using hturn' (le_of_lt (not_le.1 fun h' => hl ⟨h.le, h'⟩))⟩
      refine ⟨_, hline b (if c then arcDepth l else -arcDepth l), ?_⟩
      rw [crossHomeomorph_tubeFold, houter b c hr, crossArc, hc]

end BranchedCover
