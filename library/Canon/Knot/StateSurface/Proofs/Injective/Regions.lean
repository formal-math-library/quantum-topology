import Canon.Knot.StateSurface.Proofs.Injective.Boxes
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.SurfacePieces
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.UpperRegion

/-!
# The regions about a drawing of a state surface

Space less the link is covered by the points seen from above, the points below the plane off the
bands, and, over each box, the points between its two arcs.  Labels of the faces give labels of
the points below the plane off the bands: over an A-quadrant of a box and above the band a point
takes the label of the B-quadrant beside it, from which alone it can be reached.

## Main definitions

* `SkeinStructure.StateSurface.Drawing.upper`, `SkeinStructure.StateSurface.Drawing.below`,
  `SkeinStructure.StateSurface.Drawing.between`: the regions.
* `SkeinStructure.StateSurface.Drawing.belowLabel`: the label of a point below the plane.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)
open Canon.LinkDiagram.Visits (quarterSlot)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  (d : Drawing L F V) (c : Fin C.numCrossings) {G : Type}

/-- The point of the band of a crossing with coordinates `(s, u)`. -/
def bandPoint (w : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  planeHeightHomeomorph (d.box c (bandBase w.1 w.2),
    (1 - w.2) * d.hi c w.1 + w.2 * d.lo c (-w.1))

/-- The band of a crossing. -/
def band : Set (EuclideanSpace ℝ (Fin 3)) := d.bandPoint c '' (Icc (-1) 1 ×ˢ Icc 0 1)

/-- The points with no strand over them. -/
def upper : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i t, ¬ L.toPeriodOne.Overlies i t p}

/-- The points below the plane off the bands. -/
def below : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 2 < 0 ∧ ∀ c, p ∉ d.band c}

/-- The coordinates in a box of the point below a point. -/
def coord (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  Function.invFunOn (d.box c) square (groundPoint p)

/-- The points over an open box. -/
def aboveBox : Set (EuclideanSpace ℝ (Fin 3)) := groundPoint ⁻¹' (d.box c '' openSquare)

/-- The points over an open box between its two arcs. -/
def between : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p ∈ d.aboveBox c ∧ d.lo c (d.coord c p).2 < p 2 ∧ p 2 < d.hi c (d.coord c p).1}

/-- The height of the band over a point of an A-quadrant of a box. -/
def bandHeight (u : ℝ × ℝ) : ℝ :=
  (1 + u.2 / (u.1 - u.2)) * d.hi c (u.1 - u.2) + -(u.2 / (u.1 - u.2)) * d.lo c (-(u.1 - u.2))

/-- The points over an A-quadrant, inside the band, that lie above it. -/
def IsPocket (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  p ∈ d.aboveBox c ∧ (d.coord c p).1 * (d.coord c p).2 < 0 ∧
    |(d.coord c p).1 - (d.coord c p).2| < 1 ∧ d.bandHeight c (d.coord c p) < p 2

variable {d c}

/-- The open square lies in the square. -/
theorem openSquare_subset : openSquare ⊆ square :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- The coordinates of a point over a box point. -/
theorem coord_eq {p : EuclideanSpace ℝ (Fin 3)} {u : ℝ × ℝ} (hu : u ∈ square)
    (h : groundPoint p = d.box c u) : d.coord c p = u := by
  rw [coord, h]
  exact (d.injOn_box c).leftInvOn_invFunOn hu

/-- The coordinates of a point over an open box lie in the open square, below it. -/
theorem coord_spec {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.aboveBox c) :
    d.coord c p ∈ openSquare ∧ d.box c (d.coord c p) = groundPoint p := by
  obtain ⟨u, hu, e⟩ := hp
  rw [coord_eq (openSquare_subset hu) e.symm]
  exact ⟨hu, e⟩

/-- A point over a box is given by its coordinates and its height. -/
theorem eq_lift_coord {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.aboveBox c) :
    p = planeHeightHomeomorph (d.box c (d.coord c p), p 2) := by
  rw [(coord_spec hp).2]
  exact (planeHeightHomeomorph.apply_symm_apply p).symm

/-- The points over an open box form an open set. -/
theorem isOpen_aboveBox : IsOpen (d.aboveBox c) :=
  (d.isOpen_image_box c).preimage Canon.continuous_groundPoint

/-- The coordinates are continuous over an open box. -/
theorem continuousAt_coord {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.aboveBox c) :
    ContinuousAt (d.coord c) p := by
  have h : ContinuousOn (d.coord c) (d.aboveBox c) :=
    (Canon.StateSurface.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
      (d.continuous_box c).continuousOn (d.injOn_box c)).comp
        Canon.continuous_groundPoint.continuousOn
        fun _ h => image_mono openSquare_subset h
  exact h.continuousAt (isOpen_aboveBox.mem_nhds hp)

/-- A point is over one box only. -/
theorem eq_of_mem_aboveBox {c' : Fin C.numCrossings} {p : EuclideanSpace ℝ (Fin 3)}
    (h : p ∈ d.aboveBox c) (h' : p ∈ d.aboveBox c') : c = c' := by
  by_contra hne
  exact disjoint_left.1 (d.disjoint_box hne) (image_mono openSquare_subset h)
    (image_mono openSquare_subset h')

/-- The point below a point of a band. -/
theorem groundPoint_bandPoint (w : ℝ × ℝ) :
    groundPoint (d.bandPoint c w) = d.box c (bandBase w.1 w.2) :=
  (groundPoint_planeHeightHomeomorph _).1

/-- The height of a point of a band. -/
theorem bandPoint_height (w : ℝ × ℝ) :
    d.bandPoint c w 2 = (1 - w.2) * d.hi c w.1 + w.2 * d.lo c (-w.1) :=
  (groundPoint_planeHeightHomeomorph _).2

/-- A band is closed. -/
theorem isClosed_band : IsClosed (d.band c) := by
  refine ((isCompact_Icc.prod isCompact_Icc).image ?_).isClosed
  have := d.continuous_box c
  have := d.continuous_hi c
  have := d.continuous_lo c
  unfold bandPoint bandBase
  fun_prop

/-- The points below the plane off the bands form an open set. -/
theorem isOpen_below : IsOpen d.below :=
  (isOpen_lt (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (g := fun _ => (0 : ℝ)) (by fun_prop)
    continuous_const).inter
    ((isOpen_iff_eventually.2 fun _ hp => eventually_all.2 fun c =>
      (isClosed_band (d := d) (c := c)).isOpen_compl.mem_nhds (hp c)) :
        IsOpen {p | ∀ c, p ∉ d.band c})

/-- The points between the two arcs of a box form an open set. -/
theorem isOpen_between : IsOpen (d.between c) := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨hp, h1, h2⟩ => ?_
  have hc := continuousAt_coord hp
  have hz : Continuous fun r : EuclideanSpace ℝ (Fin 3) => r 2 := by fun_prop
  filter_upwards [isOpen_aboveBox.mem_nhds hp,
    (((d.continuous_lo c).comp continuous_snd).continuousAt.comp hc).eventually_lt
      hz.continuousAt h1,
    hz.continuousAt.eventually_lt
      (((d.continuous_hi c).comp continuous_fst).continuousAt.comp hc) h2] with r h0 ha hb
  exact ⟨h0, ha, hb⟩

/-- The curves of the link lie on it. -/
theorem mem_carrier_curve (i : Fin L.toPeriodOne.numComponents) (t : ℝ) :
    L.toPeriodOne.curve i t ∈ L.carrier := by
  rw [← Knot.Link.image_toPeriodOne]
  exact mem_iUnion.2 ⟨i, t, rfl⟩

/-- A strand over a box has there one of the two heights. -/
theorem height_cases {i : Fin L.toPeriodOne.numComponents} {t : ℝ} {u : ℝ × ℝ} (hu : u ∈ square)
    (h : L.toPeriodOne.shadow i t = d.box c u) :
    u.2 = 0 ∧ L.toPeriodOne.curve i t 2 = d.hi c u.1 ∨
      u.1 = 0 ∧ L.toPeriodOne.curve i t 2 = d.lo c u.2 := by
  have hm := mem_carrier_curve i t
  rw [← planeHeightHomeomorph.apply_symm_apply (L.toPeriodOne.curve i t)] at hm
  refine (d.mem_carrier_iff c u hu _).1 ?_
  rwa [show planeHeightHomeomorph.symm (L.toPeriodOne.curve i t) =
    (d.box c u, L.toPeriodOne.curve i t 2) from Prod.ext h rfl] at hm

/-- A point of the link over a box lies on one of the curves. -/
theorem exists_strand {u : ℝ × ℝ} {z : ℝ}
    (h : planeHeightHomeomorph (d.box c u, z) ∈ L.carrier) :
    ∃ i t, L.toPeriodOne.shadow i t = d.box c u ∧ L.toPeriodOne.curve i t 2 = z := by
  rw [← Knot.Link.image_toPeriodOne] at h
  obtain ⟨i, t, e⟩ := mem_iUnion.1 h
  refine ⟨i, t, ?_, ?_⟩
  · rw [← L.toPeriodOne.groundPoint_curve, e, (groundPoint_planeHeightHomeomorph _).1]
  · rw [e, (groundPoint_planeHeightHomeomorph _).2]

/-- A point over an open box is seen from above exactly when it is above the arcs under it. -/
theorem mem_upper_iff {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.aboveBox c) :
    p ∈ upper (L := L) ↔ ((d.coord c p).2 = 0 → d.hi c (d.coord c p).1 < p 2) ∧
      ((d.coord c p).1 = 0 → d.lo c (d.coord c p).2 < p 2) := by
  obtain ⟨hu, e⟩ := coord_spec hp
  constructor
  · intro h
    constructor <;> intro h0
    · obtain ⟨i, t, e1, e2⟩ := exists_strand
        ((d.mem_carrier_iff c _ (openSquare_subset hu) _).2 (Or.inl ⟨h0, rfl⟩))
      exact not_le.1 fun hle => h i t ⟨e1.trans e, e2.symm ▸ hle⟩
    · obtain ⟨i, t, e1, e2⟩ := exists_strand
        ((d.mem_carrier_iff c _ (openSquare_subset hu) _).2 (Or.inr ⟨h0, rfl⟩))
      exact not_le.1 fun hle => h i t ⟨e1.trans e, e2.symm ▸ hle⟩
  · rintro ⟨h1, h2⟩ i t ⟨hsh, hle⟩
    rcases height_cases (openSquare_subset hu) (hsh.trans e.symm) with ⟨h0, hz⟩ | ⟨h0, hz⟩
    · linarith [h1 h0]
    · linarith [h2 h0]

/-- A point between the arcs with no strand over it is off the first axis. -/
theorem snd_ne_zero_of_mem {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ d.between c)
    (hu : p ∈ upper (L := L)) : (d.coord c p).2 ≠ 0 := fun h0 =>
  lt_asymm h.2.2 (((mem_upper_iff h.1).1 hu).1 h0)

/-- The height of the band over a point of an A-quadrant is that of the band there. -/
theorem mem_band_of_height {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.aboveBox c)
    (hA : (d.coord c p).1 * (d.coord c p).2 ≤ 0) (hne : (d.coord c p).1 - (d.coord c p).2 ≠ 0)
    (hs : |(d.coord c p).1 - (d.coord c p).2| ≤ 1)
    (hz : p 2 = d.bandHeight c (d.coord c p)) : p ∈ d.band c := by
  have e := eq_lift_coord hp
  rw [hz] at e
  set u := d.coord c p
  obtain ⟨s0, s1⟩ := abs_le.1 hs
  refine ⟨(u.1 - u.2, -(u.2 / (u.1 - u.2))), ⟨⟨s0, s1⟩, ?_, ?_⟩, ?_⟩
  · rw [← neg_div]
    rcases lt_or_gt_of_ne hne with h | h
    · exact div_nonneg_of_nonpos (by nlinarith) h.le
    · exact div_nonneg (by nlinarith) h.le
  · rw [← neg_div]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [div_le_one_of_neg h]; nlinarith
    · rw [div_le_one h]; nlinarith
  · rw [e, bandPoint, sub_neg_eq_add]
    refine congrArg planeHeightHomeomorph (Prod.ext (congrArg (d.box c) ?_) rfl)
    ext <;> simp only [bandBase] <;> (field_simp; try ring)

/-- The height of a band is continuous off the diagonal. -/
theorem continuousAt_bandHeight {u : ℝ × ℝ} (hne : u.1 - u.2 ≠ 0) :
    ContinuousAt (d.bandHeight c) u := by
  have := d.continuous_hi c
  have := d.continuous_lo c
  unfold bandHeight
  fun_prop (disch := assumption)

/-- The height over a band is continuous off the diagonal. -/
theorem continuousAt_height {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.aboveBox c)
    (hne : (d.coord c p).1 - (d.coord c p).2 ≠ 0) :
    ContinuousAt (fun r => r 2 - d.bandHeight c (d.coord c r)) p :=
  (by fun_prop : Continuous fun r : EuclideanSpace ℝ (Fin 3) => r 2).continuousAt.sub
    ((continuousAt_bandHeight hne).comp (continuousAt_coord hp))

/-- The pocket is open. -/
theorem eventually_isPocket {p : EuclideanSpace ℝ (Fin 3)} (h : d.IsPocket c p) :
    ∀ᶠ r in 𝓝 p, d.IsPocket c r := by
  obtain ⟨hp, hA, hs, hz⟩ := h
  have hne : (d.coord c p).1 - (d.coord c p).2 ≠ 0 := fun h0 => by
    rw [sub_eq_zero.1 h0] at hA
    nlinarith [mul_self_nonneg (d.coord c p).2]
  have hc := continuousAt_coord hp
  filter_upwards [isOpen_aboveBox.mem_nhds hp,
    (((continuous_fst.mul continuous_snd).continuousAt.comp hc)).eventually (eventually_lt_nhds hA),
    ((continuous_abs.comp (continuous_fst.sub continuous_snd)).continuousAt.comp hc).eventually
      (eventually_lt_nhds hs),
    (continuousAt_height hp hne).eventually (eventually_gt_nhds (sub_pos.2 hz))] with r h1 h2 h3 h4
  exact ⟨h1, h2, h3, sub_pos.1 h4⟩

/-- Below the plane and off the bands, a pocket ends only over the second axis and above the arc
there. -/
theorem eventually_not_isPocket {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.below)
    (hnot : ¬ d.IsPocket c p) (hx : p ∈ d.aboveBox c → (d.coord c p).1 ≠ 0) :
    ∀ᶠ r in 𝓝 p, ¬ d.IsPocket c r := by
  by_contra hfr
  rw [not_eventually] at hfr
  simp only [not_not] at hfr
  -- the point is a limit of pockets, so it lies over the closure of the open quadrants
  let K : Set (ℝ × ℝ) := {u | u ∈ square ∧ u.1 * u.2 ≤ 0 ∧ |u.1 - u.2| ≤ 1}
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    exact (isClosed_le (f := fun u : ℝ × ℝ => u.1 * u.2) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun u : ℝ × ℝ => |u.1 - u.2|) (by fun_prop) continuous_const)
  have hpK : groundPoint p ∈ d.box c '' K := by
    by_contra hn
    have hev := (((hK.image (d.continuous_box c)).isClosed.preimage
      Canon.continuous_groundPoint).isOpen_compl.mem_nhds (show p ∈ _ from hn))
    obtain ⟨r, hr, hrn⟩ := (hfr.and_eventually hev).exists
    exact hrn ⟨_, ⟨openSquare_subset (coord_spec hr.1).1, hr.2.1.le, hr.2.2.1.le⟩,
      (coord_spec hr.1).2⟩
  obtain ⟨u, ⟨huq, hA, hs⟩, hu⟩ := hpK
  have hcu : d.coord c p = u := coord_eq huq hu.symm
  obtain ⟨hz0, hband⟩ := hp
  -- the band over the rim of the diamond is in the plane, so the ground point is inside it
  have hcont : ContinuousOn (fun r => d.coord c r) (groundPoint ⁻¹' (d.box c '' square)) :=
    (Canon.StateSurface.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
      (d.continuous_box c).continuousOn (d.injOn_box c)).comp
        Canon.continuous_groundPoint.continuousOn fun _ h => h
  by_cases h0 : u.1 - u.2 = 0
  · have e1 : u.1 = 0 := by
      rw [sub_eq_zero.1 h0] at hA ⊢
      nlinarith [mul_self_nonneg u.2]
    have e2 : u.2 = 0 := by linarith
    have hov : p ∈ d.aboveBox c := ⟨u, by simp [e1, e2], hu⟩
    exact hx hov (hcu.symm ▸ e1)
  have hmem : p ∈ groundPoint ⁻¹' (d.box c '' square) := ⟨u, huq, hu⟩
  -- so the band is below the point, or through it
  have hle : d.bandHeight c u ≤ p 2 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm1, hm2⟩ := exists_between hlt
    have h1 : ∀ᶠ r in 𝓝[groundPoint ⁻¹' (d.box c '' square)] p,
        m < d.bandHeight c (d.coord c r) :=
      (Tendsto.comp (continuousAt_bandHeight (u := u) h0).tendsto
        (hcu ▸ (hcont p hmem).tendsto)).eventually (eventually_gt_nhds hm2)
    rw [eventually_nhdsWithin_iff] at h1
    have h2 : ∀ᶠ r in 𝓝 p, r 2 < m :=
      (by fun_prop : Continuous fun r : EuclideanSpace ℝ (Fin 3) => r 2).continuousAt.eventually
        (eventually_lt_nhds hm1)
    obtain ⟨r, ⟨hr, hr1⟩, hr2⟩ := ((hfr.and_eventually h1).and_eventually h2).exists
    have := hr1 (image_mono openSquare_subset hr.1)
    linarith [hr.2.2.2]
  rcases hs.lt_or_eq with hs' | hs'
  · have hov : p ∈ d.aboveBox c := by
      refine ⟨u, ⟨?_, ?_⟩, hu⟩ <;>
        (obtain ⟨a1, a2⟩ := abs_lt.1 hs'
         refine ⟨?_, ?_⟩ <;> nlinarith)
    rcases eq_or_lt_of_le hle with h | h
    · exact hband c (mem_band_of_height hov (hcu ▸ hA) (hcu ▸ h0) (hcu ▸ hs) (hcu ▸ h.symm))
    · rcases hA.lt_or_eq with hA' | hA'
      · exact hnot ⟨hov, hcu ▸ hA', hcu ▸ hs', hcu ▸ h⟩
      · rcases mul_eq_zero.1 hA' with e | e
        · exact hx hov (hcu.symm ▸ e)
        · -- over the first axis the band is at the height of the upper arc
          rw [bandHeight, e, sub_zero] at hle
          simp only [zero_div, add_zero, one_mul, neg_zero, zero_mul] at hle
          have := d.hi_pos c u.1 (by rw [e, sub_zero] at hs'; exact abs_lt.1 hs')
          linarith
  · have : d.bandHeight c u = 0 := by
      rcases (abs_eq zero_le_one).1 hs' with e | e <;> rw [bandHeight, e] <;>
        simp [d.hi_end, d.lo_end]
    linarith

/-- A point beside a B-quadrant: it is in a pocket or over the second axis. -/
def IsBeside (d : Drawing L F V) (c : Fin C.numCrossings) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  d.IsPocket c p ∨ p ∈ d.aboveBox c ∧ (d.coord c p).1 = 0

/-- A point beside a B-quadrant is over its box. -/
theorem IsBeside.mem_aboveBox {p : EuclideanSpace ℝ (Fin 3)} (h : d.IsBeside c p) :
    p ∈ d.aboveBox c :=
  h.elim (fun h => h.1) And.left

open scoped Classical in
/-- The label of a point below the plane: beside a B-quadrant that of this quadrant, otherwise
that of the face below it. -/
def belowLabel (d : Drawing L F V) (R : Fin C.numCrossings × Fin 4 → G) (φ : ℝ × ℝ → G)
    (p : EuclideanSpace ℝ (Fin 3)) : G :=
  if h : ∃ c, d.IsBeside c p then
    R (h.choose, quarterSlot (decide (0 < (d.coord h.choose p).2))
      (decide (0 < (d.coord h.choose p).2)))
  else φ (groundPoint p)

/-- The label beside a B-quadrant is that of the quadrant. -/
theorem belowLabel_of_isBeside {R : Fin C.numCrossings × Fin 4 → G} {φ : ℝ × ℝ → G}
    {p : EuclideanSpace ℝ (Fin 3)} (h : d.IsBeside c p) :
    d.belowLabel R φ p = R (c, quarterSlot (decide (0 < (d.coord c p).2))
      (decide (0 < (d.coord c p).2))) := by
  have hex : ∃ c, d.IsBeside c p := ⟨c, h⟩
  rw [belowLabel, dif_pos hex, eq_of_mem_aboveBox hex.choose_spec.mem_aboveBox h.mem_aboveBox]

/-- Elsewhere the label is that of the face below. -/
theorem belowLabel_of_not {R : Fin C.numCrossings × Fin 4 → G} {φ : ℝ × ℝ → G}
    {p : EuclideanSpace ℝ (Fin 3)} (h : ∀ c, ¬ d.IsBeside c p) :
    d.belowLabel R φ p = φ (groundPoint p) := by
  rw [belowLabel, dif_neg fun ⟨c, hc⟩ => h c hc]

/-- Below the plane a point of a disc is on no band. -/
theorem notMem_band_of_mem_disc {j : Fin d.numDiscs}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ range (d.disc j)) (hz : p 2 < 0) :
    p ∉ d.band c := by
  rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
  rw [bandPoint_height] at hz
  rcases d.disc_inter_band j c s hs u hu hp with rfl | rfl <;> simp [d.hi_end, d.lo_end] at hz

/-- Below the plane the link runs in the bands. -/
theorem exists_mem_band_of_mem_carrier {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ L.carrier) (hz : p 2 < 0) : ∃ c, p ∈ d.band c := by
  by_contra hn
  by_cases h : ∀ c, groundPoint p ∉ d.box c '' square
  · exact hz.ne (d.height_eq_zero p hp h)
  push Not at h
  obtain ⟨c, u, hu, e⟩ := h
  have ep : p = planeHeightHomeomorph (d.box c u, p 2) := by
    rw [e]
    exact (planeHeightHomeomorph.apply_symm_apply p).symm
  rcases (d.mem_carrier_iff c u hu (p 2)).1 (ep ▸ hp) with ⟨-, h2⟩ | ⟨h1, h2⟩
  · refine absurd hz (not_lt.2 ?_)
    rw [h2]
    rcases eq_or_lt_of_le hu.1.1 with h1 | h1
    · rw [d.hi_end c _ (.inl h1.symm)]
    rcases eq_or_lt_of_le hu.1.2 with h1' | h1'
    · rw [d.hi_end c _ (.inr h1')]
    exact (d.hi_pos c _ ⟨h1, h1'⟩).le
  · refine hn ⟨c, (-u.2, 1), ⟨⟨by linarith [hu.2.2], by linarith [hu.2.1]⟩,
      zero_le_one, le_rfl⟩, ?_⟩
    rw [ep, h2, bandPoint, show bandBase (-u.2) 1 = u from Prod.ext (by simp [bandBase, h1])
      (by simp [bandBase])]
    simp

end SkeinStructure.StateSurface.Drawing
