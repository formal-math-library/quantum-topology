/-
Tracks along a band of a drawing, and the faces they meet.
-/
import Canon.Knot.StateSurface.Proofs.FibreModel
import Canon.Knot.StateSurface.Proofs.FibreTrackPaths

/-!
# Strips along a band

A band is moved to either side along the diagonal of its box, keeping the height; this changes the
sign of its form.  So tracks into one side run along the whole band, with ends above the plane
in the middle and near the two ends of the band.  In the plane each side of the band over the
open box is in one face.

## Main results

* `SkeinStructure.StateSurface.Drawing.mem_whiteFace_of_bandForm`
* `SkeinStructure.StateSurface.Drawing.exists_bandTracks`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold unitInterval
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V} {c : Fin C.numCrossings} {ε : ℝ}

/-- A point of a band in its domain is on no disc and on no other band. -/
theorem eventually_mem_band {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.bandDomain c)
    (hb : p ∈ d.band c) : ∀ᶠ q in 𝓝 p, q ∈ F → q ∈ d.band c := by
  have hdisc : ∀ j, p ∉ range (d.disc j) := fun j hj => by
    obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, e⟩ := hb
    have hse := d.disc_inter_band j c s hs u hu (e.symm ▸ hj :)
    have h := hp.2.1
    rw [← e, coord_eq (bandBase_mem_square hs hu) (groundPoint_bandPoint (d := d) (c := c) (s, u))]
      at h
    simp only [bandBase, show (1 - u) * s - -(u * s) = s by ring] at h
    rcases hse with rfl | rfl <;> norm_num at h
  have hother : ∀ c', c' ≠ c → p ∉ d.band c' := fun c' hne hc' => by
    obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, e⟩ := hc'
    obtain ⟨w, hw, he⟩ := hp.1
    exact disjoint_left.1 (d.disjoint_box hne) ⟨_, bandBase_mem_square hs hu, rfl⟩
      ⟨w, openSquare_subset hw, by
        rw [he, ← e]
        exact groundPoint_bandPoint (d := d) (c := c') (s, u)⟩
  filter_upwards [eventually_all.2 fun j =>
      ((isCompact_range (d.isEmbedding_disc j).continuous).isClosed.isOpen_compl.mem_nhds
        (hdisc j) :),
    eventually_all.2 fun c' : {c' // c' ≠ c} =>
      ((isClosed_band (d := d) (c := c'.1)).isOpen_compl.mem_nhds (hother c'.1 c'.2) :)]
    with q hq hq' hqF
  rw [d.surface_eq] at hqF
  rcases hqF with h | h
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact absurd hj (hq j)
  · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
    by_cases hcc : c' = c
    · exact hcc ▸ hc'
    · exact absurd hc' (hq' ⟨c', hcc⟩)

/-- In the plane a point of the domain of a band off the band is off the surface. -/
theorem notMem_of_mem_bandDomain_plane {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.bandDomain c)
    (hz : p 2 = 0) (hne : d.bandForm c p ≠ 0) : p ∉ F := by
  obtain ⟨hu, hu'⟩ := coord_spec hp.1
  rw [d.surface_eq]
  rintro (h | h)
  · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 h
    obtain ⟨q, hq, hqz⟩ := d.rims.subset
      (mem_iUnion.2 ⟨j, z, (d.disc_height j z).2.1 hz, rfl⟩)
    rw [← hqz, (groundPoint_planeHeightHomeomorph _).1] at hu'
    rcases hq with ⟨-, hq⟩ | hq
    · exact hq (mem_iUnion.2 ⟨c, _, openSquare_subset hu, hqz ▸ hu'⟩)
    · obtain ⟨c', _, ⟨s, v, hs, hv, rfl⟩, e⟩ := mem_iUnion.1 hq
      have hsq := bandBase_mem_square (s := s) (by rcases hs with rfl | rfl <;> norm_num) hv
      obtain rfl : c' = c := by_contra fun hne' => disjoint_left.1 (d.disjoint_box hne')
        ⟨_, hsq, e⟩ ⟨_, openSquare_subset hu, hqz ▸ hu'⟩
      have := d.injOn_box c' hsq (openSquare_subset hu) (e.trans (hqz ▸ hu').symm)
      have h' := hp.2.1
      rw [← this] at h'
      simp only [bandBase, show (1 - v) * s - -(v * s) = s by ring] at h'
      rcases hs with rfl | rfl <;> norm_num at h'
  · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
    by_cases hcc : c' = c
    · exact hne ((mem_band_iff_bandForm_eq_zero hp).1 (hcc ▸ hc'))
    · obtain ⟨⟨s, u⟩, ⟨hs, hu₁⟩, e⟩ := hc'
      exact disjoint_left.1 (d.disjoint_box hcc) ⟨_, bandBase_mem_square hs hu₁, rfl⟩
        ⟨_, openSquare_subset hu, by
          rw [hu', ← e]
          exact (groundPoint_planeHeightHomeomorph _).1⟩

/-- In the plane the points of the domain of a band on one side of it are in the face of that
side. -/
theorem mem_whiteFace_of_bandForm (hε : ε = 1 ∨ ε = -1) {i : Fin 4}
    (hi : cornerCoord i = (ε * (3 / 4), ε * (3 / 4))) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ d.bandDomain c) (hz : p 2 = 0) (hform : ε * d.bandForm c p < 0) :
    p ∈ d.whiteFace (c, i) := by
  obtain ⟨⟨⟨x0, x1⟩, y0, y1⟩, hu⟩ := coord_spec hp.1
  set x := (d.coord c p).1
  set y := (d.coord c p).2
  obtain ⟨s0, s1⟩ := abs_lt.1 hp.2.1
  -- the points over the square with the sign of the side
  let Q : Set (ℝ × ℝ) := {v | v ∈ openSquare ∧ |v.1 - v.2| < 1 ∧
    0 < ε * (v.1 * d.hi c (v.1 - v.2) - v.2 * d.lo c (v.2 - v.1))}
  have hQF : (fun v : ℝ × ℝ => planeHeightHomeomorph (d.box c v, (0 : ℝ))) '' Q ⊆
      {q : EuclideanSpace ℝ (Fin 3) | q 2 = 0} \ F := by
    rintro _ ⟨v, ⟨hv, hvs, hvf⟩, rfl⟩
    obtain ⟨v0, v1⟩ := abs_lt.1 hvs
    set r := planeHeightHomeomorph (d.box c v, (0 : ℝ))
    have hrz : r 2 = 0 := (groundPoint_planeHeightHomeomorph _).2
    have hco : d.coord c r = v :=
      coord_eq (openSquare_subset hv) (groundPoint_planeHeightHomeomorph _).1
    have hrd : r ∈ d.bandDomain c := by
      refine ⟨⟨v, hv, ((groundPoint_planeHeightHomeomorph (d.box c v, (0 : ℝ))).1).symm⟩,
      by rwa [hco], ?_, ?_⟩ <;>
        rw [hco, hrz]
      · exact d.lo_neg c _ ⟨by linarith, by linarith⟩
      · exact d.hi_pos c _ ⟨v0, v1⟩
    refine ⟨hrz, notMem_of_mem_bandDomain_plane hrd hrz ?_⟩
    rw [bandForm, hco, hrz]
    intro h0
    have : v.1 * d.hi c (v.1 - v.2) - v.2 * d.lo c (v.2 - v.1) = 0 := by linarith
    simp [this] at hvf
  have hh := d.hi_pos c (x - y) ⟨s0, s1⟩
  have hl := d.lo_neg c (y - x) ⟨by linarith, by linarith⟩
  rw [bandForm, hz] at hform
  -- along the diagonal to the open quadrant, and there to the corner
  set x' := (ε + (x - y)) / 2
  set y' := (ε - (x - y)) / 2
  have hxy' : x' - y' = x - y := by simp only [x', y']; ring
  have hyx' : y' - x' = y - x := by simp only [x', y']; ring
  have hεx : 0 < ε * x' ∧ 0 < ε * y' := by
    rcases hε with rfl | rfl <;> constructor <;> simp only [x', y'] <;> linarith
  have hx'b : x' ∈ Ioo (-1 : ℝ) 1 ∧ y' ∈ Ioo (-1 : ℝ) 1 := by
    rcases hε with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [x', y'] <;> linarith
  have hseg₁ : segment ℝ ((x, y) : ℝ × ℝ) (x', y') ⊆ Q := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨(convex_Ioo _ _).prod (convex_Ioo _ _) (x := (x, y)) ⟨⟨x0, x1⟩, y0, y1⟩
      (y := (x', y')) hx'b ha hb hab, ?_, ?_⟩ <;>
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · rw [show a * x + b * x' - (a * y + b * y') = x - y by
        linear_combination b * hxy' + (x - y) * hab]
      exact abs_lt.2 ⟨s0, s1⟩
    · rw [show a * x + b * x' - (a * y + b * y') = x - y by
          linear_combination b * hxy' + (x - y) * hab,
        show a * y + b * y' - (a * x + b * x') = y - x by
          linear_combination b * hyx' + (y - x) * hab]
      have h1 : 0 < ε * (x * d.hi c (x - y) - y * d.lo c (y - x)) := by linarith
      have h2 : 0 < ε * (x' * d.hi c (x - y) - y' * d.lo c (y - x)) := by
        have := mul_pos hεx.1 hh
        have := mul_pos hεx.2 (neg_pos.2 hl)
        linarith
      rcases ha.eq_or_lt with rfl | ha'
      · obtain rfl : b = 1 := by linarith
        simpa using h2
      · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]
  have hseg₂ : segment ℝ ((x', y') : ℝ × ℝ) (ε * (3 / 4), ε * (3 / 4)) ⊆ Q := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have hc : ε * (3 / 4) ∈ Ioo (-1 : ℝ) 1 := by
      rcases hε with rfl | rfl <;> constructor <;> norm_num
    have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hs : |a * x' + b * (ε * (3 / 4)) - (a * y' + b * (ε * (3 / 4)))| < 1 := by
      rw [show a * x' + b * (ε * (3 / 4)) - (a * y' + b * (ε * (3 / 4))) = a * (x - y) by
        linear_combination a * hxy', abs_mul, abs_of_nonneg ha]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt (abs_lt.2 ⟨s0, s1⟩)
    refine ⟨(convex_Ioo _ _).prod (convex_Ioo _ _) (x := (x', y')) hx'b
      (y := (ε * (3 / 4), ε * (3 / 4))) ⟨hc, hc⟩ ha hb hab, ?_, ?_⟩ <;>
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · exact hs
    obtain ⟨hs0, hs1⟩ := abs_lt.1 hs
    set X := a * x' + b * (ε * (3 / 4))
    set Y := a * y' + b * (ε * (3 / 4))
    have hXY : ∀ z, 0 < ε * z → 0 < ε * (a * z + b * (ε * (3 / 4))) := fun z hz => by
      rw [show ε * (a * z + b * (ε * (3 / 4))) = a * (ε * z) + b * (3 / 4) by
        linear_combination (3 / 4 * b) * hεε]
      rcases ha.eq_or_lt with rfl | ha'
      · obtain rfl : b = 1 := by linarith
        norm_num
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hz) (mul_nonneg hb (by norm_num))
    rw [show ε * (X * d.hi c (X - Y) - Y * d.lo c (Y - X)) =
      ε * X * d.hi c (X - Y) + ε * Y * -d.lo c (Y - X) by ring]
    exact add_pos (mul_pos (hXY _ hεx.1) (d.hi_pos c (X - Y) ⟨hs0, hs1⟩))
      (mul_pos (hXY _ hεx.2) (neg_pos.2 (d.lo_neg c (Y - X) ⟨by linarith, by linarith⟩)))
  have hcont : Continuous fun v : ℝ × ℝ => planeHeightHomeomorph (d.box c v, (0 : ℝ)) :=
    planeHeightHomeomorph.continuous.comp ((d.continuous_box c).prodMk continuous_const)
  refine (((convex_segment (x, y) (x', y')).isPreconnected.union (x', y')
    (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    (convex_segment (x', y') (ε * (3 / 4), ε * (3 / 4))).isPreconnected).image _
      hcont.continuousOn).subset_connectedComponentIn (x := d.cornerPoint (c, i)) ?_
    ((image_mono (union_subset hseg₁ hseg₂)).trans hQF) ?_
  · exact ⟨_, .inr (right_mem_segment ℝ _ _), by rw [cornerPoint, hi]⟩
  · refine ⟨_, .inl (left_mem_segment ℝ _ _), ?_⟩
    have e := eq_lift_coord hp.1
    rw [hz] at e
    exact e.symm

variable (d c) in
/-- The point of a band moved by `η` along the diagonal of its box. -/
def bandShift (η : ℝ) (w : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  planeHeightHomeomorph (d.box c ((bandBase w.1 w.2).1 + η, (bandBase w.1 w.2).2 + η),
    (1 - w.2) * d.hi c w.1 + w.2 * d.lo c (-w.1))

/-- The shifts are continuous. -/
theorem continuous_bandShift : Continuous fun a : ℝ × (ℝ × ℝ) => d.bandShift c a.1 a.2 := by
  have := d.continuous_box c
  have := d.continuous_hi c
  have := d.continuous_lo c
  unfold bandShift bandBase
  fun_prop

/-- The band itself is the shift by `0`. -/
theorem bandShift_zero (w : ℝ × ℝ) : d.bandShift c 0 w = d.bandPoint c w := by
  simp [bandShift, bandPoint]

/-- A small shift of an inner point of a band stays in the domain, with the form of its sign. -/
theorem bandShift_mem {η : ℝ} {w : ℝ × ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hsq : ((bandBase w.1 w.2).1 + η, (bandBase w.1 w.2).2 + η) ∈ openSquare) :
    d.bandShift c η w ∈ d.bandDomain c ∧ d.bandForm c (d.bandShift c η w) =
      -η * (d.hi c w.1 - d.lo c (-w.1)) := by
  obtain ⟨s, u⟩ := w
  obtain ⟨⟨s0, s1⟩, u0, u1⟩ := hw
  have hco := coord_eq (d := d) (c := c) (openSquare_subset hsq)
    (groundPoint_planeHeightHomeomorph (d.box c ((bandBase s u).1 + η, (bandBase s u).2 + η),
      (1 - u) * d.hi c s + u * d.lo c (-s))).1
  have hz : d.bandShift c η (s, u) 2 = (1 - u) * d.hi c s + u * d.lo c (-s) :=
    (groundPoint_planeHeightHomeomorph _).2
  have e1 : (bandBase s u).1 + η - ((bandBase s u).2 + η) = s := by simp [bandBase]; ring
  have e2 : (bandBase s u).2 + η - ((bandBase s u).1 + η) = -s := by simp [bandBase]; ring
  have hh := d.hi_pos c s ⟨s0, s1⟩
  have hl := d.lo_neg c (-s) ⟨by linarith, by linarith⟩
  refine ⟨⟨⟨_, hsq, ((groundPoint_planeHeightHomeomorph (d.box c ((bandBase s u).1 + η,
    (bandBase s u).2 + η), (1 - u) * d.hi c s + u * d.lo c (-s))).1).symm⟩, ?_, ?_, ?_⟩, ?_⟩
  · show |(d.coord c (planeHeightHomeomorph _)).1 - (d.coord c (planeHeightHomeomorph _)).2| < 1
    rw [hco, e1]
    exact abs_lt.2 ⟨s0, s1⟩
  · show d.lo c ((d.coord c (planeHeightHomeomorph _)).2 -
      (d.coord c (planeHeightHomeomorph _)).1) < d.bandShift c η (s, u) 2
    rw [hco, e2, hz]
    nlinarith
  · show d.bandShift c η (s, u) 2 < d.hi c ((d.coord c (planeHeightHomeomorph _)).1 -
      (d.coord c (planeHeightHomeomorph _)).2)
    rw [hco, e1, hz]
    nlinarith
  · rw [bandForm, show d.coord c (d.bandShift c η (s, u)) = _ from hco, e1, e2, hz]
    simp only [bandBase]
    ring

/-- Tracks along a band into the side of the sign `ε`: one with its end above the plane, and near
two given points of the band one each, joined to it by tracks ending in that side. -/
theorem exists_bandTracks (hε : ε = 1 ∨ ε = -1) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ p ∈ d.bandDomain c, p ∈ d.band c →
      ∀ᶠ q in 𝓝 p, q ∉ F → ε * d.bandForm c q < 0 → q ∈ U)
    (p : Bool → EuclideanSpace ℝ (Fin 3)) (hp : ∀ b, p b ∈ d.bandDomain c ∧ p b ∈ d.band c)
    (O : Bool → Set (EuclideanSpace ℝ (Fin 3))) (hO : ∀ b, O b ∈ 𝓝 (p b)) :
    ∃ m : Track F L.carrier U, 0 < m.1 1 2 ∧ ∀ b, ∃ β : Track F L.carrier U, β.1 0 = p b ∧
      (∀ t, β.1 t ∈ O b) ∧
      (∀ t, t ≠ 0 → β.1 t ∈ d.bandDomain c ∧ ε * d.bandForm c (β.1 t) < 0) ∧
      JoinedIn {β : Track F L.carrier U | β.1 1 ∈ d.bandDomain c \ F ∧
        ε * d.bandForm c (β.1 1) < 0} m β := by
  -- band coordinates of the three points
  have hin : ∀ b, ∃ w ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, d.bandPoint c w = p b := fun b => by
    obtain ⟨hd, ⟨s, u⟩, ⟨hs, hu⟩, e⟩ := hp b
    obtain ⟨-, hs', h1, h2⟩ := hd
    rw [← e, coord_eq (bandBase_mem_square hs hu) (groundPoint_bandPoint (d := d) (c := c) (s, u))]
      at hs' h1 h2
    simp only [bandBase, show (1 - u) * s - -(u * s) = s by ring,
      show -(u * s) - (1 - u) * s = -s by ring, bandPoint_height] at hs' h1 h2
    have hsI : s ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 hs'
    have hne : 0 < d.hi c s - d.lo c (-s) := by
      linarith [d.hi_pos c s hsI, d.lo_neg c (-s) ⟨by linarith [hsI.2], by linarith [hsI.1]⟩]
    exact ⟨(s, u), ⟨hsI, hu.1.lt_of_ne fun h => by subst h; simp at h2,
      hu.2.lt_of_ne fun h => by subst h; simp at h1⟩, e⟩
  choose w hw hwp using hin
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hh := d.hi_pos c 0 h0
  have hl := d.lo_neg c 0 h0
  set u₀ := d.hi c 0 / (2 * (d.hi c 0 - d.lo c 0))
  have hu₀' : u₀ * (d.hi c 0 - d.lo c 0) = d.hi c 0 / 2 := by
    have : d.hi c 0 - d.lo c 0 ≠ 0 := by linarith
    simp only [u₀]
    field_simp
  have hu₀ : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hh (by linarith), by nlinarith⟩
  let γ : Bool → I → ℝ × ℝ := fun b r =>
    (1 - (r : ℝ)) • ((0 : ℝ), u₀) + (r : ℝ) • w b
  have hγ : ∀ b r, γ b r ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun b r =>
    ((convex_Ioo _ _).prod (convex_Ioo _ _)) ⟨h0, hu₀⟩ (hw b) (sub_nonneg.2 r.2.2) r.2.1
      (by ring)
  have hγc : ∀ b, Continuous (γ b) := fun b => by unfold γ; fun_prop
  have hγ1 : ∀ b, γ b 1 = w b := fun b => by simp [γ]
  have hγ0 : ∀ b, γ b 0 = (0, u₀) := fun b => by simp [γ]
  have hdom : ∀ b r, d.bandPoint c (γ b r) ∈ d.bandDomain c ∧
      d.bandPoint c (γ b r) ∈ d.band c := fun b r => by
    obtain ⟨hs, hu⟩ := hγ b r
    refine ⟨?_, ⟨_, ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self hu⟩, rfl⟩⟩
    rw [← bandShift_zero]
    refine (bandShift_mem ⟨hs, hu⟩ ?_).1
    obtain ⟨s0, s1⟩ := hs
    obtain ⟨u0, u1⟩ := hu
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [bandBase] <;> nlinarith
  -- small shifts of the segments
  have hsmall : ∀ᶠ η in 𝓝 (0 : ℝ), (∀ x : Bool × I,
      ((bandBase (γ x.1 x.2).1 (γ x.1 x.2).2).1 + η, (bandBase (γ x.1 x.2).1 (γ x.1 x.2).2).2 + η) ∈
        openSquare ∧ (d.bandShift c η (γ x.1 x.2) ∈ F → d.bandShift c η (γ x.1 x.2) ∈ d.band c)) ∧
      (∀ b, d.bandShift c η (w b) ∈ O b) := by
    refine .and ?_ (eventually_all.2 fun b => ?_)
    · have hkey : ∀ x ∈ (univ : Set (Bool × I)), ∀ᶠ a in 𝓝 ((x, (0 : ℝ))),
          ((bandBase (γ a.1.1 a.1.2).1 (γ a.1.1 a.1.2).2).1 + a.2,
            (bandBase (γ a.1.1 a.1.2).1 (γ a.1.1 a.1.2).2).2 + a.2) ∈ openSquare ∧
          (d.bandShift c a.2 (γ a.1.1 a.1.2) ∈ F →
            d.bandShift c a.2 (γ a.1.1 a.1.2) ∈ d.band c) := by
        rintro ⟨b, r⟩ -
        have hγb : Continuous fun a : (Bool × I) × ℝ => γ a.1.1 a.1.2 :=
          ((continuous_prod_of_discrete_left (f := fun x : Bool × I => γ x.1 x.2)).2 hγc).comp
            continuous_fst
        have h1 : Continuous fun a : (Bool × I) × ℝ =>
            ((bandBase (γ a.1.1 a.1.2).1 (γ a.1.1 a.1.2).2).1 + a.2,
              (bandBase (γ a.1.1 a.1.2).1 (γ a.1.1 a.1.2).2).2 + a.2) := by
          unfold bandBase
          fun_prop
        have hsq : bandBase (γ b r).1 (γ b r).2 ∈ openSquare := by
          obtain ⟨⟨s0, s1⟩, u0, u1⟩ := hγ b r
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [bandBase] <;> nlinarith
        refine ((h1.tendsto _).eventually
          ((isOpen_Ioo.prod isOpen_Ioo).eventually_mem ?_)).and ?_
        · simpa using hsq
        · have h2 : Continuous fun a : (Bool × I) × ℝ => d.bandShift c a.2 (γ a.1.1 a.1.2) :=
            continuous_bandShift.comp (continuous_snd.prodMk hγb)
          refine (h2.tendsto ((b, r), 0)).eventually (p := fun q => q ∈ F → q ∈ d.band c) ?_
          rw [bandShift_zero]
          exact eventually_mem_band (hdom b r).1 (hdom b r).2
      exact ((isCompact_univ : IsCompact (univ : Set (Bool × I)))
        |>.eventually_forall_of_forall_eventually
        (P := fun η x => ((bandBase (γ x.1 x.2).1 (γ x.1 x.2).2).1 + η,
            (bandBase (γ x.1 x.2).1 (γ x.1 x.2).2).2 + η) ∈ openSquare ∧
          (d.bandShift c η (γ x.1 x.2) ∈ F → d.bandShift c η (γ x.1 x.2) ∈ d.band c))
        fun x hx => ((continuous_swap.tendsto (0, x)).eventually (hkey x hx))).mono
        fun η h x => h x (mem_univ x)
    · have h : Continuous fun η => d.bandShift c η (w b) :=
        continuous_bandShift.comp (continuous_id.prodMk continuous_const)
      exact (h.tendsto 0).eventually (by rw [bandShift_zero, hwp]; exact hO b)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
  let η : I → ℝ := fun t => ε * (r₀ / 2 * t)
  have hη : ∀ t, dist (η t) 0 < r₀ := fun t => by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_mul, abs_of_nonneg t.2.1,
      show |ε| = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul,
      abs_of_pos (half_pos hr₀)]
    nlinarith [t.2.2]
  let Γ : Bool → C(I × I, EuclideanSpace ℝ (Fin 3)) := fun b =>
    ⟨fun x => d.bandShift c (η x.2) (γ b x.1),
      continuous_bandShift.comp (((by unfold η; fun_prop : Continuous η).comp continuous_snd).prodMk
        ((hγc b).comp continuous_fst))⟩
  have hεη : ∀ t : I, t ≠ 0 → 0 < ε * η t := fun t ht => by
    have ht0 : (0 : ℝ) < t := t.2.1.lt_of_ne fun h => ht (Subtype.ext h.symm)
    simp only [η, ← mul_assoc ε]
    rcases hε with rfl | rfl <;> nlinarith
  have hΓt : ∀ b r t, t ≠ 0 → Γ b (r, t) ∈ d.bandDomain c \ F ∧
      ε * d.bandForm c (Γ b (r, t)) < 0 := fun b r t ht => by
    obtain ⟨hsq, hF⟩ := (hball (hη t)).1 (b, r)
    obtain ⟨hd, hform⟩ := bandShift_mem (d := d) (c := c) (hγ b r) hsq
    obtain ⟨⟨s0, s1⟩, -⟩ := hγ b r
    have hh' := d.hi_pos c _ ⟨s0, s1⟩
    have hl' := d.lo_neg c (-(γ b r).1) ⟨by linarith, by linarith⟩
    have hneg : ε * d.bandForm c (d.bandShift c (η t) (γ b r)) < 0 := by
      rw [hform]
      nlinarith [mul_pos (hεη t ht) (sub_pos.2 (hl'.trans hh'))]
    refine ⟨⟨hd, fun hmem => ?_⟩, hneg⟩
    rw [(mem_band_iff_bandForm_eq_zero hd).1 (hF hmem), mul_zero] at hneg
    exact lt_irrefl _ hneg
  have hΓ0 : ∀ b r, Γ b (r, 0) = d.bandPoint c (γ b r) := fun b r => by
    show d.bandShift c (η 0) _ = _
    rw [show η 0 = 0 by simp [η], bandShift_zero]
  have hbF : ∀ b r, Γ b (r, 0) ∈ F \ L.carrier := fun b r => by
    rw [hΓ0]
    refine ⟨?_, d.notMem_carrier_of_mem_bandDomain (hdom b r).1⟩
    exact d.surface_eq.symm.subset (.inr (mem_iUnion.2 ⟨c, (hdom b r).2⟩))
  have hΓU : ∀ b r, ∀ᶠ t in 𝓝[≠] (0 : I), Γ b (r, t) ∈ U := fun b r => by
    have hc : Continuous fun t => Γ b (r, t) := by fun_prop
    filter_upwards [nhdsWithin_le_nhds ((hc.tendsto 0).eventually
      (show ∀ᶠ q in 𝓝 (Γ b (r, 0)), q ∉ F → ε * d.bandForm c q < 0 → q ∈ U by
        rw [hΓ0]; exact hU _ (hdom b r).1 (hdom b r).2)), self_mem_nhdsWithin] with t ht htne
    exact ht (hΓt b r t htne).1.2 (hΓt b r t htne).2
  let row : Bool → I → Track F L.carrier U := fun b r =>
    ⟨(Γ b).curry r, hbF b r, fun t ht => (hΓt b r t ht).1.2, hΓU b r⟩
  refine ⟨row true 0, ?_, fun b => ⟨row b 1, ?_, ?_, fun t ht =>
    ⟨(hΓt b 1 t ht).1.1, (hΓt b 1 t ht).2⟩, ?_⟩⟩
  · show 0 < d.bandShift c (η 1) (γ true 0) 2
    rw [hγ0, bandShift, (groundPoint_planeHeightHomeomorph _).2]
    simp only [neg_zero]
    linarith
  · show Γ b (1, 0) = p b
    rw [hΓ0, hγ1, hwp]
  · intro t
    show d.bandShift c (η t) (γ b 1) ∈ O b
    rw [hγ1]
    exact (hball (hη t)).2 b
  · refine joinedIn_track_of_strip (A := {q | q ∈ d.bandDomain c \ F ∧ ε * d.bandForm c q < 0})
      (Γ b) (hbF b) (fun r t ht => (hΓt b r t ht).1.2) (hΓU b)
      (fun r => hΓt b r 1 one_ne_zero) (β' := row b 1) (fun t => ?_) fun t => rfl
    show d.bandShift c (η t) (γ b 0) = d.bandShift c (η t) (γ true 0)
    rw [hγ0, hγ0]

end SkeinStructure.StateSurface.Drawing
