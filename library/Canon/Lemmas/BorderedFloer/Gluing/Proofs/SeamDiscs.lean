/-
The two parts of the surface of a pointed matched circle as seamed discs.
-/
import Canon.Lemmas.BorderedFloer.Gluing.CorePath
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBallUnion

/-!
# The marked disc and the outside region as seamed discs

The marked disc is a disc without seams.  The rest of the surface, cut along the cores, is the
polygon disc: its seams are the cores, and the free part of its rim is the marked circle.

## Main results

* `BorderedFloer.Gluing.IsSeamDisc.comp`: the image of a seamed disc.
* `BorderedFloer.Gluing.exists_markedSeamDisc`: the marked disc.
* `BorderedFloer.Gluing.exists_outsideSeamDisc`: the outside region.
-/

noncomputable section

open scoped Real
open Set Metric Function Topology BorderedFloer.PointedMatchedCircle

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- An embedding carries a seamed disc to a seamed disc. -/
theorem IsSeamDisc.comp {X X' J : Type*} [TopologicalSpace X] [TopologicalSpace X'] {κ : E2 → X}
    {e : J × Bool → ℝ → E2} {g : X → X'} (h : IsSeamDisc κ e)
    (hc : ContinuousOn g (κ '' closedBall 0 1)) (hi : InjOn g (κ '' closedBall 0 1)) :
    IsSeamDisc (g ∘ κ) e where
  continuousOn_map := hc.comp h.continuousOn_map (mapsTo_image _ _)
  continuousOn_edge := h.continuousOn_edge
  mapsTo_edge := h.mapsTo_edge
  edge_injective := h.edge_injective
  apply_edge s u hu := congrArg g (h.apply_edge s u hu)
  eq_or_of_apply_eq hx hy e' :=
    h.eq_or_of_apply_eq hx hy (hi (mem_image_of_mem κ hx) (mem_image_of_mem κ hy) e')

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- The plane as the complex line. -/
private def toC : E2 ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private theorem toC_mem {z : E2} (hz : z ∈ closedBall (0 : E2) 1) :
    toC z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, toC.norm_map]
  exact mem_closedBall_zero_iff.1 hz

/-- Every point of the marked circle comes from a point of the circle of radius one half. -/
private theorem mem_range_markedCircle_iff {x : Z.Surface} :
    x ∈ range (Surface.markedCircle Z) ↔ ∃ z : ℂ, ‖z‖ = 1 / 2 ∧ Z.planePoint z = x := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨_, ?_, (Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩ t).symm⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Complex.arg z / (2 * π), ?_⟩
    rw [Surface.markedCircle, Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩, ← hz,
      mul_div_cancel₀ _ (by positivity), Complex.norm_mul_exp_arg_mul_I]

/-- **The marked disc.** -/
theorem exists_markedSeamDisc :
    ∃ κ : E2 → Z.Surface, IsSeamDisc (J := Empty) κ (fun _ _ => 0) ∧
      κ '' closedBall 0 1 = Surface.markedDisc Z ∧
      κ '' freeRim (fun (_ : Empty × Bool) _ => (0 : E2)) = range (Surface.markedCircle Z) := by
  have hn : ∀ {z : E2}, z ∈ closedBall (0 : E2) 1 → ‖toC z / 2‖ ≤ 1 / 2 := fun {z} hz => by
    rw [norm_div, toC.norm_map, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 hz]
  refine ⟨fun z => Z.planePoint (toC z / 2), ⟨?_, fun p => p.1.elim, fun p => p.1.elim,
    fun {p} => p.1.elim, fun s => s.elim, fun {x y} hx hy h => .inl (toC.injective ?_)⟩, ?_, ?_⟩
  · exact Z.continuousOn_planePoint.comp (toC.continuous.div_const 2).continuousOn
      fun z hz => mem_closedBall_zero_iff.2 ((hn hz).trans (by norm_num))
  · exact (div_left_inj' two_ne_zero).1
      (Z.eq_of_planePoint_eq ((hn hx).trans_lt (by norm_num)) ((hn hy).trans (by norm_num)) h)
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨‖toC z / 2‖, Complex.arg (toC z / 2) / (2 * π), ⟨norm_nonneg _, hn hz⟩, ?_⟩
      rw [Z.polar_eq_planePoint ⟨norm_nonneg _, (hn hz).trans (by norm_num)⟩,
        mul_div_cancel₀ _ (by positivity), Complex.norm_mul_exp_arg_mul_I]
    · rintro ⟨r, t, hr, rfl⟩
      refine ⟨toC.symm (2 * ((r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I))), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, toC.symm.norm_map, norm_mul, norm_mul,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_of_nonneg hr.1, Complex.norm_ofNat]
        linarith [hr.2]
      · show Z.planePoint (toC (toC.symm _) / 2) = _
        rw [toC.apply_symm_apply, mul_div_cancel_left₀ _ two_ne_zero,
          Z.polar_eq_planePoint ⟨hr.1, hr.2.trans (by norm_num)⟩]
  · ext x
    rw [mem_range_markedCircle_iff]
    constructor
    · rintro ⟨z, ⟨hz, -⟩, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [norm_div, toC.norm_map, Complex.norm_ofNat, mem_sphere_zero_iff_norm.1 hz]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨toC.symm (2 * w), ⟨?_, by simp⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, toC.symm.norm_map, norm_mul, Complex.norm_ofNat, hw]
        norm_num
      · show Z.planePoint (toC (toC.symm _) / 2) = _
        rw [toC.apply_symm_apply, mul_div_cancel_left₀ _ two_ne_zero]

/-- The outside region when there are no handles: a disc. -/
private theorem exists_outsideSeamDisc_zero (Z : PointedMatchedCircle 0) :
    ∃ (κ : E2 → Z.Surface) (e : Fin (2 * 0) × Bool → ℝ → E2), IsSeamDisc κ e ∧
      κ '' closedBall 0 1 = Surface.markedComplement Z ∧
      κ '' freeRim e = range (Surface.markedCircle Z) ∧
      ∀ i, κ '' (e (i, true) '' Icc 0 1) = Surface.handleCore Z i := by
  have hfin : ∀ p : Fin (2 * 0) × Bool, False := fun p => absurd p.1.2 (by omega)
  have hvert : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → Z.planePoint z = Z.planePoint w := fun z w hz hw =>
    (Z.planePoint_eq_planePoint_iff hz.le hw.le).2 (.inr (.inr ⟨hz, by simp, hw, by simp⟩))
  let P : ℂ → ℂ := fun z => ((1 - ‖z‖ / 2 : ℝ) : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)
  have hPn : ∀ {z : ℂ}, ‖z‖ ≤ 1 → ‖P z‖ = 1 - ‖z‖ / 2 := fun {z} hz => by
    simp only [P]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (by linarith)]
  let κ : E2 → Z.Surface := fun z => Z.planePoint (P (toC z))
  have hz1 : ∀ {z : E2}, z ∈ closedBall (0 : E2) 1 → ‖toC z‖ ≤ 1 := fun hz =>
    mem_closedBall_zero_iff.1 (toC_mem hz)
  -- the disc as a quotient of the rectangle of polar coordinates
  set Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let q : Q → closedBall (0 : E2) 1 := fun p =>
    ⟨toC.symm ((p.1.1 : ℂ) * Complex.exp ((2 * π * p.1.2 : ℝ) * Complex.I)), by
      rw [mem_closedBall_zero_iff, toC.symm.norm_map, norm_mul, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_of_nonneg p.2.1.1]
      exact p.2.1.2⟩
  have hqs : Surjective q := fun z => by
    obtain ⟨m, hm⟩ : ∃ m, m = Int.fract (Complex.arg (toC z) / (2 * π)) := ⟨_, rfl⟩
    refine ⟨⟨(‖toC z‖, m), ⟨norm_nonneg _, hz1 z.2⟩,
      hm ▸ Int.fract_nonneg _, hm ▸ (Int.fract_lt_one _).le⟩, Subtype.ext (toC.injective ?_)⟩
    show toC (toC.symm _) = _
    rw [toC.apply_symm_apply]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (toC z)]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-⌊Complex.arg (toC z) / (2 * π)⌋, ?_⟩
    show ((2 * π * m : ℝ) : ℂ) * Complex.I = _
    rw [hm, ← Int.self_sub_floor]
    push_cast
    field_simp
    ring
  have hκq : ∀ p : Q, κ (q p) = Z.planePoint
      (((1 - p.1.1 / 2 : ℝ) : ℂ) * Complex.exp ((2 * π * p.1.2 : ℝ) * Complex.I)) := fun p => by
    show Z.planePoint (P (toC (toC.symm _))) = _
    rw [toC.apply_symm_apply]
    rcases p.2.1.1.eq_or_lt with h0 | h0
    · simp only [P, ← h0, Complex.ofReal_zero, zero_mul, norm_zero]
      refine hvert _ _ ?_ ?_ <;>
        simp [Complex.norm_exp_ofReal_mul_I, -Complex.ofReal_mul]
    · set w := (p.1.1 : ℂ) * Complex.exp ((2 * π * p.1.2 : ℝ) * Complex.I) with hw
      have hwn : ‖w‖ = p.1.1 := by
        rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_of_nonneg p.2.1.1]
      have hw0 := Complex.norm_mul_exp_arg_mul_I w
      rw [hwn] at hw0
      simp only [P, hwn]
      congr 2
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0.ne') hw0
  have hc : Continuous ((closedBall (0 : E2) 1).domRestrict κ) := by
    have hqc : Continuous q := Continuous.subtype_mk (toC.symm.continuous.comp (by fun_prop)) _
    refine (hqc.isClosedMap.isQuotientMap hqc hqs).continuous_iff.2 ?_
    refine (Z.continuousOn_planePoint.comp_continuous (f := fun p : Q =>
      ((1 - p.1.1 / 2 : ℝ) : ℂ) * Complex.exp ((2 * π * p.1.2 : ℝ) * Complex.I)) (by fun_prop)
      fun p => ?_).congr fun p => (hκq p).symm
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (by linarith [p.2.1.2])]
    linarith [p.2.1.1]
  refine ⟨κ, fun _ _ => 0, ⟨continuousOn_iff_continuous_domRestrict.2 hc,
    fun p => (hfin p).elim, fun p => (hfin p).elim, fun {p} => (hfin p).elim,
    fun s => (hfin (s, true)).elim, fun {x y} hx hy h => .inl (toC.injective ?_)⟩, ?_, ?_,
    fun i => (hfin (i, true)).elim⟩
  · have key : ∀ {z w : ℂ}, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → z ≠ 0 → Z.planePoint (P z) = Z.planePoint (P w) →
        z = w := by
      intro z w hz hw hne he
      have h2 := Z.eq_of_planePoint_eq
        (by rw [hPn hz]; linarith [norm_pos_iff.2 hne])
        (by rw [hPn hw]; linarith [norm_nonneg w]) he
      have h3 := congrArg norm h2
      rw [hPn hz, hPn hw] at h3
      have h4 : ‖z‖ = ‖w‖ := by linarith
      simp only [P, h4] at h2
      rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I w, h4,
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) h2]
    by_cases hx0 : toC x = 0
    · by_contra hne
      exact hne (key (hz1 hy) (hz1 hx) (fun hy0 => hne (hx0.trans hy0.symm)) h.symm).symm
    · exact key (hz1 hx) (hz1 hy) hx0 h
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨1 - ‖toC z‖ / 2, Complex.arg (toC z) / (2 * π),
        ⟨by linarith [hz1 hz], by linarith [norm_nonneg (toC z)]⟩, ?_⟩
      rw [Z.polar_eq_planePoint ⟨by linarith [hz1 hz], by linarith [norm_nonneg (toC z)]⟩,
        mul_div_cancel₀ _ (by positivity)]
    · rintro ⟨r, t, hr, rfl⟩
      refine ⟨_, (q ⟨(2 * (1 - r), Int.fract t), ⟨by linarith [hr.2], by linarith [hr.1]⟩,
        Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).2, ?_⟩
      rw [hκq, Z.polar_eq_planePoint ⟨by linarith [hr.1], hr.2⟩]
      congr 2
      · push_cast; ring
      · rw [Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-⌊t⌋, ?_⟩
        show ((2 * π * Int.fract t : ℝ) : ℂ) * Complex.I = _
        rw [← Int.self_sub_floor]
        push_cast
        ring
  · ext x
    rw [mem_range_markedCircle_iff]
    constructor
    · rintro ⟨z, ⟨hz, -⟩, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [hPn (hz1 (sphere_subset_closedBall hz)), toC.norm_map, mem_sphere_zero_iff_norm.1 hz]
      norm_num
    · rintro ⟨w, hw, rfl⟩
      have h2w : ‖2 * w‖ = 1 := by rw [norm_mul, Complex.norm_ofNat, hw]; norm_num
      refine ⟨toC.symm (2 * w), ⟨?_, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, toC.symm.norm_map, h2w]
      · simp only [mem_iUnion]
        rintro ⟨p, -⟩
        exact hfin p
      · show Z.planePoint (P (toC (toC.symm _))) = _
        rw [toC.apply_symm_apply]
        have := Complex.norm_mul_exp_arg_mul_I (2 * w)
        rw [h2w, Complex.ofReal_one, one_mul] at this
        simp only [P, h2w, this]
        congr 1
        push_cast
        ring

/-- **The outside region.** -/
theorem exists_outsideSeamDisc :
    ∃ (κ : E2 → Z.Surface) (e : Fin (2 * k) × Bool → ℝ → E2), IsSeamDisc κ e ∧
      κ '' closedBall 0 1 = Surface.markedComplement Z ∧
      κ '' freeRim e = range (Surface.markedCircle Z) ∧
      ∀ i, κ '' (e (i, true) '' Icc 0 1) = Surface.handleCore Z i := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact exists_outsideSeamDisc_zero Z
  have ha : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
  obtain ⟨Φ, hΦ⟩ := Z.exists_homeomorph_bandComplement hk ha
  let W := Fin (4 * k) × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1)
  let g : W → bandComplement Z (1 / 4) := fun w =>
    ⟨Surface.mk (cornerPoint (1 / 4) w), range_cornerPoint ha.1 ▸ mem_range_self w⟩
  let L : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : E2) 1 :=
    toC.symm.toHomeomorph.subtype fun z => by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
      exact iff_of_eq (congrArg (· ≤ 1) (toC.symm.norm_map z).symm)
  let T : W → closedBall (0 : E2) 1 := fun w => L (Φ (g w))
  have hgs : Surjective g := fun ⟨x, hx⟩ => by
    obtain ⟨w, hw⟩ := (range_cornerPoint ha.1).symm ▸ hx
    exact ⟨w, Subtype.ext hw⟩
  have hTs : Surjective T := L.surjective.comp (Φ.surjective.comp hgs)
  have hTc : Continuous T := L.continuous.comp (Φ.continuous.comp
    ((Surface.continuous_mk.comp (continuous_cornerPoint _)).subtype_mk _))
  have hTn : ∀ w : W, ‖(T w : E2)‖ = max |(w.2.1 : ℝ)| (w.2.2 : ℝ) := fun w => by
    show ‖toC.symm _‖ = _
    rw [toC.symm.norm_map]
    exact hΦ w _ rfl
  have hT : ∀ w w', T w = T w' ↔
      (Surface.mk (cornerPoint (1 / 4) w) : Z.Surface) = Surface.mk (cornerPoint (1 / 4) w') :=
    fun w w' => by
      rw [L.injective.eq_iff, Φ.injective.eq_iff, Subtype.ext_iff]
  let wide : W → Z.Surface := fun w => Surface.mk (cornerPoint (1 / 2) w)
  let κ : E2 → Z.Surface := extend Subtype.val (fun z : closedBall (0 : E2) 1 =>
    wide (surjInv hTs z)) fun _ => Z.planePoint 0
  have hκT : ∀ w, κ (T w) = wide w := fun w =>
    (Subtype.val_injective.extend_apply _ _ _).trans
      (cornerPoint_half_of_quarter ((hT _ _).1 (surjInv_eq hTs (T w))))
  have hκs : ∀ {z : E2}, z ∈ closedBall (0 : E2) 1 → ∃ w, (T w : E2) = z ∧ κ z = wide w :=
    fun {z} hz => by
      obtain ⟨w, hw⟩ := hTs ⟨z, hz⟩
      exact ⟨w, congrArg Subtype.val hw, by rw [← hκT w, hw]⟩
  -- the banks of the cores
  let p0 : ↥(Icc (-1 : ℝ) 1) := ⟨1, by norm_num⟩
  let m0 : ↥(Icc (-1 : ℝ) 1) := ⟨-1, by norm_num⟩
  let bank : Fin (4 * k) → ℝ → W := fun a u =>
    if u ≤ 1 / 2 then (a, p0, projIcc 0 1 zero_le_one (1 - 2 * u))
    else (Z.cornerNext a, m0, projIcc 0 1 zero_le_one (2 * u - 1))
  let bk : Fin (4 * k) → ℝ → E2 := fun a u => T (bank a u)
  have hpc : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (projIcc 0 1 zero_le_one x : ℝ) = x := fun {x} hx => by
    rw [projIcc_of_mem zero_le_one hx]
  have hbank : ∀ {a : Fin (4 * k)} {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
      (bank a u).1 = a ∧ ((bank a u).2.1 : ℝ) = 1 ∧ ((bank a u).2.2 : ℝ) = 1 - 2 * u ∧ u ≤ 1 / 2 ∨
      (bank a u).1 = Z.cornerNext a ∧ ((bank a u).2.1 : ℝ) = -1 ∧
        ((bank a u).2.2 : ℝ) = 2 * u - 1 ∧ 1 / 2 < u := fun {a u} hu => by
    simp only [bank]
    split_ifs with h
    · exact .inl ⟨rfl, rfl, hpc ⟨by linarith, by linarith [hu.1]⟩, h⟩
    · exact .inr ⟨rfl, rfl, hpc ⟨by linarith [not_le.1 h], by linarith [hu.2]⟩, not_le.1 h⟩
  have hwb : ∀ {a : Fin (4 * k)} {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → wide (bank a u) = Z.coreAt a u := by
    intro a u hu
    simp only [wide, mk_cornerPoint_half, coreAt]
    rcases hbank (a := a) hu with ⟨h1, h2, h3, h⟩ | ⟨h1, h2, h3, h⟩
    · rw [if_pos h, h1, h2, h3]
      ring_nf
    · rw [if_neg (not_le.2 h), h1, h2, h3,
        show (1 / 2 : ℝ) * (-1) = -(1 / 2) by norm_num, ← sidePoint_partner_eq]
      ring_nf
  -- every point of an edge of a sector is on a bank
  have hedge : ∀ w : W, |(w.2.1 : ℝ)| = 1 →
      ∃ a, ∃ u ∈ Icc (0 : ℝ) 1, T w = T (bank a u) ∧ wide w = Z.coreAt a u := by
    rintro ⟨p, s, h⟩ hs
    obtain ⟨a, u, hu, hcore, hor⟩ := cornerPoint_half_edge (Z := Z) h (p := p) hs
    refine ⟨a, u, hu, (hT _ _).2 ((mk_cornerPoint_eq_iff ha _ _).2 ?_), hcore⟩
    have hh := h.2.1
    rcases hor with ⟨hs', rfl, rfl⟩ | ⟨hs', hn, rfl⟩ <;>
      rcases hbank (a := a) hu with ⟨h1, h2, h3, hle⟩ | ⟨h1, h2, h3, hlt⟩
    · exact .inl (Prod.ext h1.symm (Prod.ext (Subtype.ext (hs'.trans h2.symm))
        (Subtype.ext (show (h : ℝ) = _ by rw [h3]; ring))))
    · exact absurd hlt (by linarith)
    · have h0 : (h : ℝ) = 0 := by linarith
      exact .inr (.inr ⟨h0, by rw [h3, h0]; norm_num, by rw [h2, hs', neg_neg],
        .inr ⟨by rw [hs']; norm_num, by rw [h1, hn]⟩⟩)
    · exact .inl (Prod.ext (hn.symm.trans h1.symm) (Prod.ext (Subtype.ext (hs'.trans h2.symm))
        (Subtype.ext (show (h : ℝ) = _ by rw [h3]; ring))))
  have hwinj : ∀ {a b : Fin (4 * k)} {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      bk a u = bk b v → a = b ∧ u = v := by
    intro a b u v hu hv he
    rcases (mk_cornerPoint_eq_iff ha _ _).1 ((hT _ _).1 (Subtype.ext he)) with
      h | ⟨h, -⟩ | ⟨hh, hh', hss, -⟩
    · rcases hbank (a := a) hu with ⟨h1, h2, h3, hu'⟩ | ⟨h1, h2, h3, hu'⟩ <;>
        rcases hbank (a := b) hv with ⟨g1, g2, g3, hv'⟩ | ⟨g1, g2, g3, hv'⟩ <;>
        rw [h] at h1 h2 h3
      · exact ⟨h1.symm.trans g1, by linarith⟩
      · linarith
      · linarith
      · exact ⟨(Z.partner_partner a).symm.trans
          ((congrArg Z.partner ((finRotate _).injective (h1.symm.trans g1) :)).trans
            (Z.partner_partner b)), by linarith⟩
    · rcases hbank (a := a) hu with ⟨-, h2, -, -⟩ | ⟨-, h2, -, -⟩ <;> linarith
    · rcases hbank (a := a) hu with ⟨-, h2, h3, hu'⟩ | ⟨-, h2, h3, hu'⟩ <;>
        rcases hbank (a := b) hv with ⟨-, g2, g3, hv'⟩ | ⟨-, g2, g3, hv'⟩ <;> linarith
  -- the edges
  choose first hfirst using fun i : Fin (2 * k) => Finset.card_pos.1
    (show 0 < (Finset.univ.filter fun q => Z.matching q = i).card by rw [Z.card_fiber]; norm_num)
  replace hfirst : ∀ i, Z.matching (first i) = i := fun i => (Finset.mem_filter.1 (hfirst i)).2
  let e : Fin (2 * k) × Bool → ℝ → E2 := fun p u =>
    if p.2 then bk (first p.1) u else bk (Z.partner (first p.1)) (1 - u)
  have hflip : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → 1 - u ∈ Icc (0 : ℝ) 1 := fun {u} hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hsph : ∀ a u, bk a u ∈ sphere (0 : E2) 1 := fun a u => by
    rw [mem_sphere_zero_iff_norm, hTn]
    simp only [bank]
    split_ifs <;> simp [p0, m0, (projIcc _ _ _ _).2.2]
  have hκbk : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, κ (bk a u) = Z.coreAt a u := fun a u hu => by
    rw [hκT, hwb hu]
  have hκe : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, κ (e p u) = Z.coreAt (first p.1) u := fun p u hu => by
    simp only [e]
    split_ifs
    · exact hκbk _ _ hu
    · rw [hκbk _ _ (hflip hu), Z.coreAt_partner]
  have hbkc : ∀ a, ContinuousOn (bk a) (Icc 0 1) := fun a => by
    refine (Continuous.comp continuous_subtype_val ?_).continuousOn
    show Continuous fun u => T (bank a u)
    simp only [bank, apply_ite T]
    refine Continuous.if_le (hTc.comp ?_) (hTc.comp ?_) continuous_id continuous_const ?_
    · exact continuous_const.prodMk (continuous_const.prodMk
        (continuous_projIcc.comp (by fun_prop)))
    · exact continuous_const.prodMk (continuous_const.prodMk
        (continuous_projIcc.comp (by fun_prop)))
    · rintro u rfl
      exact (hT _ _).2 ((mk_cornerPoint_eq_iff ha _ _).2 (.inr (.inr
        ⟨by norm_num, by norm_num, by norm_num [p0, m0], .inl ⟨by norm_num [p0], rfl⟩⟩)))
  have hseam : IsSeamDisc κ e :=
    { continuousOn_map := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (hTc.isClosedMap.isQuotientMap hTc hTs).continuous_iff.2
          ((Surface.continuous_mk.comp (continuous_cornerPoint _)).congr fun w => (hκT w).symm)
      continuousOn_edge := fun ⟨i, b⟩ => by
        cases b
        · exact (hbkc _).comp (continuousOn_const.sub continuousOn_id) fun u hu => hflip hu
        · exact hbkc _
      mapsTo_edge := fun p u _ => by
        simp only [e]
        split_ifs <;> exact hsph _ _
      edge_injective := fun {p q u v} hu hv he => by
        obtain ⟨i, b⟩ := p
        obtain ⟨i', b'⟩ := q
        cases b <;> cases b' <;>
          simp only [e, Bool.false_eq_true, if_false, if_true] at he
        · obtain ⟨h1, h2⟩ := hwinj (hflip hu) (hflip hv) he
          have := congrArg Z.matching h1
          rw [Z.matching_partner, Z.matching_partner, hfirst, hfirst] at this
          exact ⟨by rw [this], by linarith⟩
        · obtain ⟨h1, -⟩ := hwinj (hflip hu) hv he
          have := congrArg Z.matching h1
          rw [Z.matching_partner, hfirst, hfirst] at this
          exact absurd h1 (by rw [this]; exact Z.partner_ne _)
        · obtain ⟨h1, -⟩ := hwinj hu (hflip hv) he
          have := congrArg Z.matching h1
          rw [Z.matching_partner, hfirst, hfirst] at this
          exact absurd h1.symm (by rw [this]; exact Z.partner_ne _)
        · obtain ⟨h1, h2⟩ := hwinj hu hv he
          have := congrArg Z.matching h1
          rw [hfirst, hfirst] at this
          exact ⟨by rw [this], h2⟩
      apply_edge := fun s u hu => by rw [hκe _ u hu, hκe _ u hu]
      eq_or_of_apply_eq := fun {x y} hx hy he => by
        obtain ⟨w, rfl, hw⟩ := hκs hx
        obtain ⟨w', rfl, hw'⟩ := hκs hy
        rw [hw, hw'] at he
        rcases cornerPoint_half_cases w w' he with h | ⟨h, h'⟩
        · exact .inl (congrArg Subtype.val ((hT _ _).2 h))
        obtain ⟨a, u, hu, hTa, hwa⟩ := hedge w h
        obtain ⟨b, v, hv, hTb, hwb'⟩ := hedge w' h'
        rw [hwa, hwb', Z.coreAt_eq_iff hu hv] at he
        rw [hTa, hTb]
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl rfl
        right
        rcases Z.eq_or_eq_partner (hfirst (Z.matching a)).symm with h1 | h1
        · refine ⟨Z.matching a, true, u, hu, ?_, ?_⟩
          · show bk a u = bk (first (Z.matching a)) u
            rw [← h1]
          · show bk (Z.partner a) (1 - u) = bk (Z.partner (first (Z.matching a))) (1 - u)
            rw [← h1]
        · refine ⟨Z.matching a, false, 1 - u, hflip hu, ?_, ?_⟩
          · show bk a u = bk (Z.partner (first (Z.matching a))) (1 - (1 - u))
            rw [← h1, sub_sub_cancel]
          · show bk (Z.partner a) (1 - u) = bk (first (Z.matching a)) (1 - u)
            conv_lhs => rw [h1, Z.partner_partner] }
  have hrad : ∀ w : W, wide w ∈ range (Surface.markedCircle Z) ↔ (w.2.2 : ℝ) = 1 := by
    intro w
    have h2 := w.2.2.2.2
    have h1 := w.2.2.2.1
    rw [mem_range_markedCircle_iff]
    have hn := norm_smul_sidePoint (k := k) (show 0 ≤ 1 - (w.2.2 : ℝ) / 2 by linarith) w.1
      (1 / 2 * w.2.1)
    constructor
    · rintro ⟨z, hz, he⟩
      simp only [wide, mk_cornerPoint_half] at he
      have := congrArg norm (Z.eq_of_planePoint_eq (by rw [hz]; norm_num)
        (hn.le.trans (by linarith)) he)
      rw [hz, hn] at this
      linarith
    · intro h
      exact ⟨_, by rw [hn, h]; norm_num, (mk_cornerPoint_half w).symm⟩
  refine ⟨κ, e, hseam, ?_, ?_, fun i => ?_⟩
  · rw [← range_cornerPoint_half hk]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, -, hw⟩ := hκs hz
      exact ⟨w, hw.symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨_, (T w).2, hκT w⟩
  · ext x
    constructor
    · rintro ⟨z, ⟨hz, hfree⟩, rfl⟩
      obtain ⟨w, rfl, hw⟩ := hκs (sphere_subset_closedBall hz)
      rw [hw, hrad]
      have hmax := (hTn w).symm.trans (mem_sphere_zero_iff_norm.1 hz)
      rcases max_choice |(w.2.1 : ℝ)| (w.2.2 : ℝ) with hc | hc <;> rw [hc] at hmax
      · obtain ⟨a, u, hu, hTa, -⟩ := hedge w hmax
        by_contra hne
        obtain ⟨i, b, v, hv, hev, hvu⟩ : ∃ i b, ∃ v ∈ Icc (0 : ℝ) 1,
            e (i, b) v = bk a u ∧ (v = u ∨ v = 1 - u) := by
          rcases Z.eq_or_eq_partner (hfirst (Z.matching a)).symm with h1 | h1
          · refine ⟨Z.matching a, true, u, hu, ?_, .inl rfl⟩
            show bk (first (Z.matching a)) u = bk a u
            rw [← h1]
          · refine ⟨Z.matching a, false, 1 - u, hflip hu, ?_, .inr rfl⟩
            show bk (Z.partner (first (Z.matching a))) (1 - (1 - u)) = bk a u
            rw [← h1, sub_sub_cancel]
        refine hfree (mem_iUnion.2 ⟨(i, b), v, ?_, by rw [hev, hTa]⟩)
        have hu' : u ∈ Ioo (0 : ℝ) 1 := by
          have h3 : (Surface.mk (cornerPoint (1 / 4) w) : Z.Surface) = _ := (hT _ _).1 hTa
          rcases (mk_cornerPoint_eq_iff ha _ _).1 h3 with h | ⟨h, -⟩ | ⟨hh, hh', -, -⟩
          · rcases hbank (a := a) hu with ⟨-, -, g, g'⟩ | ⟨-, -, g, g'⟩ <;> rw [← h] at g
            · exact ⟨hu.1.lt_of_ne fun h0 => hne (by rw [g, ← h0]; norm_num), by linarith⟩
            · exact ⟨by linarith, hu.2.lt_of_ne fun h0 => hne (by rw [g, h0]; norm_num)⟩
          · rw [h] at hmax; norm_num at hmax
          · rcases hbank (a := a) hu with ⟨-, -, g, g'⟩ | ⟨-, -, g, g'⟩ <;>
              exact ⟨by linarith, by linarith⟩
        rcases hvu with rfl | rfl
        exacts [hu', ⟨by linarith [hu'.2], by linarith [hu'.1]⟩]
      · exact hmax
    · intro hx
      obtain ⟨z, hz, hzx⟩ := (mem_range_markedCircle_iff Z).1 hx
      obtain ⟨w, rfl⟩ : x ∈ range wide := by
        show x ∈ range fun w => (Surface.mk (cornerPoint (1 / 2) w) : Z.Surface)
        rw [range_cornerPoint_half hk, ← hzx]
        refine ⟨1 / 2, Complex.arg z / (2 * π), ⟨le_rfl, by norm_num⟩, ?_⟩
        rw [Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩, ← hz,
          mul_div_cancel₀ _ (by positivity), Complex.norm_mul_exp_arg_mul_I]
      refine ⟨_, ⟨mem_sphere_zero_iff_norm.2 ?_, fun hm => ?_⟩, hκT w⟩
      · rw [hTn, (hrad w).1 hx]
        exact max_eq_right (abs_le.2 w.2.1.2)
      obtain ⟨p, v, hv, he⟩ := mem_iUnion.1 hm
      have hv' := Ioo_subset_Icc_self hv
      have hmem : κ (e p v) ∈ range (Surface.markedCircle Z) := by rwa [he, hκT]
      rw [hκe p v hv', ← hwb hv', hrad] at hmem
      rcases hbank (a := first p.1) hv' with ⟨-, -, g, -⟩ | ⟨-, -, g, -⟩ <;>
        linarith [hv.1, hv.2]
  · rw [Z.handleCore_eq_image (hfirst i), image_image]
    exact image_congr fun u hu => hκe (i, true) u hu

end BorderedFloer.Gluing
