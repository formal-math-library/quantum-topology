/-
Surgery on flat graph claspers on the hexagonal lattice.
-/
import Canon.Lemmas.Clasper.ExchangeFamily
import Canon.Lemmas.Clasper.HTree
import Canon.Lemmas.Clasper.LeafEdge

/-!
# Surgery on flat graph claspers on the hexagonal lattice

A flat graph clasper laid out on the hexagonal lattice (`Clasper.hexLatticeClasper`) has, for
each of its edges, a clasped pair of solid tori.  Seen from the constituent at the end `false`
of the edge, its home, the pair is the standard clasp at a slot, and the surgery on it is
realised by the surgery map of the clasp, which moves only points near the solid torus at the
home and near the disc spanned by the solid torus at the other end, the partner of the edge.

If the edges can be ranked so that every edge comes after all the other edges at its partner,
and no leaf is a partner, then these surgeries can be performed one after the other in the
order of the rank: the solid tori of an edge stay clear of the regions in which the surgeries
on the earlier edges move points.  The composite realises surgery on the clasper, which is
therefore tame (`Clasper.exists_isSurgeryMap_hexLatticeClasper`).

## Main definitions and results

* `Clasper.HexAdj`: two star charts on the hexagonal lattice fit together along slots.
* `Clasper.hexSupport`: the closed set around the clasp at a slot of a star chart.
* `Clasper.disjoint_hexSupport_of_ne`, `Clasper.HexAdj.disjoint_hexSupport`,
  `Clasper.HexAdj.norm_sub_hexPoint_le_of_mem_hexSupport`: the closed sets at different slots of
  one chart and at slots of two fitting charts other than the fitting ones are disjoint; the
  closed set at a slot stays near the centres of the two charts which fit along it.
* `Clasper.layoutTube`: the solid tori of a flat graph clasper on the hexagonal lattice.
* `Clasper.layoutTube_notMem_placeSupport`: the solid tori of an edge avoid the closed sets of
  the edges of smaller rank.
* `Clasper.exists_isSupportedExchange_layoutTube`: the surgery along all the solid tori of a
  layout with ranked edges is realised inside `ℝ × ℂ` within a compact set.
* `Clasper.exists_isSurgeryMap_hexLatticeClasper`: tameness.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

/-! ### Star charts on the hexagonal lattice -/

/-- A sixth root of unity is not zero. -/
theorem hexDir_ne_zero (k : ℤ) : hexDir k ≠ 0 := by
  rw [← norm_pos_iff, norm_hexDir]
  exact one_pos

/-- The conjugate of a sixth root of unity. -/
theorem conj_hexDir (k : ℤ) : (starRingEnd ℂ) (hexDir k) = hexDir (-k) := by
  have h1 : hexDir k * hexDir (-k) = 1 := by rw [← hexDir_add, add_neg_cancel, hexDir_zero]
  have h2 : hexDir k * (starRingEnd ℂ) (hexDir k) = 1 := by
    rw [Complex.mul_conj', norm_hexDir]
    norm_num
  exact mul_left_cancel₀ (hexDir_ne_zero k) (h2.trans h1.symm)

/-- A sixth root of unity times its conjugate. -/
theorem conj_hexDir_mul_self (k : ℤ) : (starRingEnd ℂ) (hexDir k) * hexDir k = 1 := by
  rw [Complex.conj_mul', norm_hexDir]
  norm_num

/-- A star chart on the hexagonal lattice is injective. -/
theorem hexChart_injective (k m n : ℤ) : Function.Injective (hexChart k m n) :=
  rigidChart_injective (hexDir_ne_zero k) _

/-- A star chart on the hexagonal lattice is smooth. -/
theorem contMDiff_hexChart (k m n : ℤ) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (hexChart k m n) :=
  (contDiff_rigidChart _ _).contMDiff

/-- A star chart on the hexagonal lattice preserves the standard orientation. -/
theorem preserves_hexChart (k m n : ℤ) : stdOr.Preserves stdOr (hexChart k m n) :=
  fun z => preservesAt_rigidChart (hexDir_ne_zero k) _ z

/-- The second coordinate of the image of a point of the slot `s` under a star chart. -/
theorem hexChart_slotRot_snd (k m n : ℤ) (s : Fin 3) (q : ℝ × ℂ) :
    (hexChart k m n (slotRot s q)).2 =
      hexDir (k + 2 * ((s : ℕ) : ℤ)) * q.2 + hexPoint m n := by
  show hexDir k * (slotDir s * q.2) + hexPoint m n = _
  rw [hexDir_add, hexDir_two_mul]
  ring

/-- `HexAdj k m n s k' m' n' s'` says that the star charts on the hexagonal lattice with the
directions `k`, `k'` and the centres `(m, n)`, `(m', n')` fit together as the charts at the two
ends of an edge which leaves them at the slots `s` and `s'`: the two slots point in opposite
directions, and the first centre is the neighbour of the second in the direction of the slot
`s'`. -/
def HexAdj (k m n : ℤ) (s : Fin 3) (k' m' n' : ℤ) (s' : Fin 3) : Prop :=
  (k + 2 * ((s : ℕ) : ℤ) - (k' + 2 * ((s' : ℕ) : ℤ) + 3)) % 6 = 0 ∧
    m = hexRe (k' + 2 * ((s' : ℕ) : ℤ)) + m' ∧ n = hexIm (k' + 2 * ((s' : ℕ) : ℤ)) + n'

/-- The directions of the slots along which two star charts fit together are opposite. -/
theorem HexAdj.hexDir_eq {k m n : ℤ} {s : Fin 3} {k' m' n' : ℤ} {s' : Fin 3}
    (h : HexAdj k m n s k' m' n' s') :
    hexDir (k + 2 * ((s : ℕ) : ℤ)) = -hexDir (k' + 2 * ((s' : ℕ) : ℤ)) := by
  rw [hexDir_eq_of_emod_eq h.1, hexDir_add, hexDir_three]
  ring

/-- The centres of two star charts which fit together are `26/5` apart in the direction of the
slot of the second. -/
theorem HexAdj.hexPoint_eq {k m n : ℤ} {s : Fin 3} {k' m' n' : ℤ} {s' : Fin 3}
    (h : HexAdj k m n s k' m' n' s') :
    hexPoint m n = 26 / 5 * hexDir (k' + 2 * ((s' : ℕ) : ℤ)) + hexPoint m' n' := by
  rw [h.2.1, h.2.2, hexPoint_add, hexPoint_hexRe_hexIm]

/-- Star charts which fit together differ by the half turn of the band, rotated to the
slots. -/
theorem HexAdj.hexChart_slotRot_stdFlip {k m n : ℤ} {s : Fin 3} {k' m' n' : ℤ} {s' : Fin 3}
    (h : HexAdj k m n s k' m' n' s') (q : ℝ × ℂ) :
    hexChart k m n (slotRot s (stdFlip false q)) = hexChart k' m' n' (slotRot s' q) := by
  refine Prod.ext ?_ ?_
  · rw [stdFlip_false]
    rfl
  · rw [hexChart_slotRot_snd, hexChart_slotRot_snd, h.hexDir_eq, h.hexPoint_eq, stdFlip_false]
    ring

/-! ### The closed set around the clasp at a slot of a star chart -/

/-- The closed set around the clasp of the edge which leaves the star chart with the direction
`k` and the centre `(m, n)` at the slot `s`: the image of `Clasper.claspSupport`, rotated to the
slot.  The surgery map of this clasp is the identity outside it. -/
def hexSupport (k m n : ℤ) (s : Fin 3) : Set (ℝ × ℂ) :=
  hexChart k m n '' (slotRot s '' claspSupport)

/-- The two solid tori of the clasp at a slot of a star chart lie in the closed set around the
clasp. -/
theorem hexChart_slotTube_mem (k m n : ℤ) (s : Fin 3) (b : Bool) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : hexChart k m n (slotTube (s, b) (t, w)) ∈ hexSupport k m n s :=
  ⟨_, slotTube_mem (s, b) t hw, rfl⟩

/-- The standard solid torus at a slot of a star chart lies in the closed set around the clasp
at this slot. -/
theorem hexChart_stdTube_mem (k m n : ℤ) (s : Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    hexChart k m n (slotRot s (stdTube (t, w))) ∈ hexSupport k m n s :=
  hexChart_slotTube_mem k m n s false t hw

/-- The standard solid torus at a slot of a star chart lies in the closed set around the clasp
at the slot of a star chart which fits together with it along this slot. -/
theorem HexAdj.hexChart_stdTube_mem {k m n : ℤ} {s : Fin 3} {k' m' n' : ℤ} {s' : Fin 3}
    (h : HexAdj k m n s k' m' n' s') (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    hexChart k' m' n' (slotRot s' (stdTube (t, w))) ∈ hexSupport k m n s := by
  rw [← h.hexChart_slotRot_stdFlip]
  exact hexChart_slotTube_mem k m n s true t hw

/-- The closed sets around the clasps at two different slots of one star chart are disjoint. -/
theorem disjoint_hexSupport_of_ne (k m n : ℤ) {s s' : Fin 3} (h : s ≠ s') :
    Disjoint (hexSupport k m n s) (hexSupport k m n s') :=
  (disjoint_image_iff (hexChart_injective k m n)).2 (disjoint_slotRot_claspSupport h)

/-- Twice the difference of two slots, modulo `6`. -/
theorem two_mul_sub_emod_six : ∀ s a : Fin 3,
    (2 * ((s : ℕ) : ℤ) - 2 * ((a : ℕ) : ℤ) - 2 * (((s - a : Fin 3) : ℕ) : ℤ)) % 6 = 0 := by
  decide

/-- The closed set around the clasp at the slot `s` of a star chart lies before the chord of any
other slot `a` of the chart: measured from the centre in the direction of the slot `a`, its
points have coordinate less than `2`. -/
theorem re_lt_two_of_mem_hexSupport {k m n : ℤ} {s a : Fin 3} (h : s ≠ a) {p : ℝ × ℂ}
    (hp : p ∈ hexSupport k m n s) :
    ((starRingEnd ℂ) (hexDir (k + 2 * ((a : ℕ) : ℤ))) * (p.2 - hexPoint m n)).re < 2 := by
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hp
  have hr : s - a ≠ 0 := sub_ne_zero.2 h
  have hd : (starRingEnd ℂ) (hexDir (k + 2 * ((a : ℕ) : ℤ))) *
      hexDir (k + 2 * ((s : ℕ) : ℤ)) = slotDir (s - a) := by
    rw [conj_hexDir, ← hexDir_add, ← hexDir_two_mul]
    apply hexDir_eq_of_emod_eq
    have := two_mul_sub_emod_six s a
    omega
  have h2 := re_lt_two_of_mem_slotRot_claspSupport hr (p := slotRot (s - a) q) ⟨q, hq, rfl⟩
  have e : (starRingEnd ℂ) (hexDir (k + 2 * ((a : ℕ) : ℤ))) *
      ((hexChart k m n (slotRot s q)).2 - hexPoint m n) = slotDir (s - a) * q.2 := by
    rw [hexChart_slotRot_snd, ← hd]
    ring
  rw [e]
  exact h2

/-- The closed sets around the clasps at slots of two star charts which fit together, other than
the slots along which they fit, are disjoint: they lie on the two sides of the band between the
charts. -/
theorem HexAdj.disjoint_hexSupport {k m n : ℤ} {a : Fin 3} {k' m' n' : ℤ} {a' : Fin 3}
    (h : HexAdj k m n a k' m' n' a') {s s' : Fin 3} (hs : s ≠ a) (hs' : s' ≠ a') :
    Disjoint (hexSupport k m n s) (hexSupport k' m' n' s') := by
  rw [Set.disjoint_left]
  intro p hp hp'
  have h1 := re_lt_two_of_mem_hexSupport hs hp
  have h2 := re_lt_two_of_mem_hexSupport hs' hp'
  have e : (starRingEnd ℂ) (hexDir (k + 2 * ((a : ℕ) : ℤ))) * (p.2 - hexPoint m n) =
      26 / 5 - (starRingEnd ℂ) (hexDir (k' + 2 * ((a' : ℕ) : ℤ))) * (p.2 - hexPoint m' n') := by
    rw [h.hexDir_eq, h.hexPoint_eq, map_neg]
    linear_combination (26 / 5 : ℂ) * conj_hexDir_mul_self (k' + 2 * ((a' : ℕ) : ℤ))
  rw [e] at h1
  have e2 : ((26 / 5 : ℂ) -
      (starRingEnd ℂ) (hexDir (k' + 2 * ((a' : ℕ) : ℤ))) * (p.2 - hexPoint m' n')).re =
      26 / 5 - ((starRingEnd ℂ) (hexDir (k' + 2 * ((a' : ℕ) : ℤ))) *
        (p.2 - hexPoint m' n')).re := by
    rw [Complex.sub_re]
    norm_num
  rw [e2] at h1
  linarith

/-! ### Distances -/

/-- The points of the closed standard solid torus are within `31/10` of the vertical axis. -/
theorem norm_stdTube_snd_le (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(stdTube (t, w)).2‖ ≤ 31 / 10 := by
  obtain ⟨-, a2, a3⟩ := stdTube_coords t w
  obtain ⟨hρ1, hρ2, -⟩ := stdTube_radius_mem (hw.trans (by norm_num : (1 : ℝ) ≤ 2))
  have hsq : ‖(stdTube (t, w)).2‖ ^ 2 =
      (stdTube (t, w)).2.re ^ 2 + (stdTube (t, w)).2.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [a2, a3] at hsq
  have e1 := Real.cos_sq_add_sin_sq t
  have hc := Real.cos_le_one t
  set ρ : ℝ := 2 + w.re / 20
  have e2 : (1 + ρ * Real.cos t) ^ 2 + (ρ * Real.sin t) ^ 2 = 1 + 2 * ρ * Real.cos t + ρ ^ 2 := by
    linear_combination ρ ^ 2 * e1
  have e3 : ρ * Real.cos t ≤ ρ := by
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ρ)]
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [norm_nonneg (stdTube (t, w)).2]

/-- A point of the closed set around the clasp is within `31/10` of the axis of the first leaf
or within `22/5` of the axis of the second. -/
theorem norm_sub_le_of_mem_claspSupport {q : ℝ × ℂ} (hq : q ∈ claspSupport) :
    ‖q.2‖ ≤ 31 / 10 ∨ ‖q.2 - 26 / 5‖ ≤ 22 / 5 := by
  rcases hq with ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ | ⟨-, h2, h3, h4⟩
  · exact Or.inl (norm_stdTube_snd_le t (mem_closedBall_zero_iff.1 hw))
  · right
    have hsq : ‖q.2 - 26 / 5‖ ^ 2 = (q.2.re - 26 / 5) ^ 2 + q.2.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have e1 : (q.2 - 26 / 5 : ℂ).re = q.2.re - 26 / 5 := by
        rw [Complex.sub_re]
        norm_num
      have e2 : (q.2 - 26 / 5 : ℂ).im = q.2.im := by
        rw [Complex.sub_im]
        norm_num
      rw [e1, e2]
      ring
    rw [abs_le] at h4
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [norm_nonneg (q.2 - 26 / 5)]

/-- The points of the standard solid torus at a slot of a star chart are within `31/10` of the
centre of the chart. -/
theorem norm_hexChart_stdTube_sub_le (k m n : ℤ) (s : Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(hexChart k m n (slotRot s (stdTube (t, w)))).2 - hexPoint m n‖ ≤ 31 / 10 := by
  rw [hexChart_slotRot_snd, add_sub_cancel_right, norm_mul, norm_hexDir, one_mul]
  exact norm_stdTube_snd_le t hw

/-- A point of the closed set around the clasp at a slot of a star chart is within `31/10` of
the centre of the chart or within `22/5` of the centre of a chart which fits together with it
along this slot. -/
theorem HexAdj.norm_sub_hexPoint_le_of_mem_hexSupport {k m n : ℤ} {s : Fin 3} {k' m' n' : ℤ}
    {s' : Fin 3} (h : HexAdj k' m' n' s' k m n s) {p : ℝ × ℂ} (hp : p ∈ hexSupport k m n s) :
    ‖p.2 - hexPoint m n‖ ≤ 31 / 10 ∨ ‖p.2 - hexPoint m' n'‖ ≤ 22 / 5 := by
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hp
  rw [hexChart_slotRot_snd]
  rcases norm_sub_le_of_mem_claspSupport hq with h1 | h1
  · left
    rw [add_sub_cancel_right, norm_mul, norm_hexDir, one_mul]
    exact h1
  · right
    have e : hexDir (k + 2 * ((s : ℕ) : ℤ)) * q.2 + hexPoint m n - hexPoint m' n' =
        hexDir (k + 2 * ((s : ℕ) : ℤ)) * (q.2 - 26 / 5) := by
      rw [h.hexPoint_eq]
      ring
    rw [e, norm_mul, norm_hexDir, one_mul]
    exact h1

/-- Two lattice points, one within `31/10` and the other within `22/5` of a point of the plane,
are equal or neighbours in the lattice. -/
theorem hexPoint_metric_le {z : ℂ} {m n m' n' : ℤ} (h1 : ‖z - hexPoint m n‖ ≤ 31 / 10)
    (h2 : ‖z - hexPoint m' n'‖ ≤ 22 / 5) : (m - m') ^ 2 + 3 * (n - n') ^ 2 ≤ 10 := by
  have hd : ‖hexPoint (m - m') (n - n')‖ ≤ 15 / 2 := by
    rw [hexPoint_sub]
    have e : hexPoint m n - hexPoint m' n' = (z - hexPoint m' n') - (z - hexPoint m n) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have hsq := sq_norm_hexPoint (m - m') (n - n')
  have h0 := norm_nonneg (hexPoint (m - m') (n - n'))
  have h3 : (((m - m') ^ 2 + 3 * (n - n') ^ 2 : ℤ) : ℝ) < 11 := by
    push_cast at hsq ⊢
    nlinarith
  have h4 : (m - m') ^ 2 + 3 * (n - n') ^ 2 < 11 := by exact_mod_cast h3
  omega

/-! ### Places of a layout -/

section Places

variable {nl nd nn ne : ℕ}

/-- The rotation to a slot carries the chart domain of a disk-leaf into that of a node. -/
theorem slotRot_mem_nodeDomain_of_mem_diskLeafDomain (s : Fin 3) {q : ℝ × ℂ}
    (hq : q ∈ diskLeafDomain) : slotRot s q ∈ nodeDomain := by
  rcases hq with ⟨h1, h2⟩ | hq
  · left
    refine ⟨h1, ?_⟩
    show ‖slotDir s * q.2‖ < 3
    rw [norm_mul, norm_slotDir, one_mul]
    exact h2
  · exact Or.inr (Set.mem_iUnion.2 ⟨s, q, hq, rfl⟩)

/-- The chart domain of a leaf, rotated to the slot of a place, lies in the chart domain of the
constituent at the place. -/
theorem slotRot_endSlot_mem_chartDomain_of_mem_leafDomain
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ leafDomain) :
    slotRot (endSlot x) q ∈ chartDomain (endConstituent x) := by
  rcases x with l | d | ⟨v, s⟩
  · show slotRot 0 q ∈ leafDomain
    rw [slotRot_zero]
    exact hq
  · show slotRot 0 q ∈ diskLeafDomain
    rw [slotRot_zero]
    exact hq.1
  · exact slotRot_mem_nodeDomain_of_mem_diskLeafDomain s hq.1

/-- The chart domain of a disk-leaf, rotated to the slot of a place which is not at a leaf, lies
in the chart domain of the constituent at the place. -/
theorem slotRot_endSlot_mem_chartDomain_of_mem_diskLeafDomain
    {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hx : ∀ l, x ≠ Sum.inl l) {q : ℝ × ℂ}
    (hq : q ∈ diskLeafDomain) : slotRot (endSlot x) q ∈ chartDomain (endConstituent x) := by
  rcases x with l | d | ⟨v, s⟩
  · exact absurd rfl (hx l)
  · show slotRot 0 q ∈ diskLeafDomain
    rw [slotRot_zero]
    exact hq
  · exact slotRot_mem_nodeDomain_of_mem_diskLeafDomain s hq

variable {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}

/-- The two places at the ends of an edge lie at different ends. -/
theorem ends_snd_ne_of_ne {u u' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hne : u ≠ u')
    (he : (ends u).1 = (ends u').1) : (ends u).2 ≠ (ends u').2 :=
  fun h2 => hne (ends.injective (Prod.ext he h2))

end Places

/-! ### The solid tori of a layout and the closed sets around its clasps -/

section Layout

variable {nl nd nn ne : ℕ} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {k m n : Fin nl ⊕ Fin nd ⊕ Fin nn → ℤ}

/-- The closed set around the clasp of the edge with an end at the place `x` of a layout on the
hexagonal lattice, seen from the constituent at `x`. -/
def placeSupport (k m n : Fin nl ⊕ Fin nd ⊕ Fin nn → ℤ) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    Set (ℝ × ℂ) :=
  hexSupport (k (endConstituent x)) (m (endConstituent x)) (n (endConstituent x)) (endSlot x)

/-- The closed sets around the clasps at two different places of one constituent are
disjoint. -/
theorem disjoint_placeSupport_of_ne {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (hc : endConstituent x = endConstituent y) (hne : x ≠ y) :
    Disjoint (placeSupport k m n x) (placeSupport k m n y) := by
  unfold placeSupport
  rw [hc]
  exact disjoint_hexSupport_of_ne _ _ _ fun hs =>
    hne (eq_of_endConstituent_eq_of_endSlot_eq hc hs)

/-- The solid tori of a flat graph clasper laid out on the hexagonal lattice: at the end `b` of
the edge `e` the solid torus `Clasper.slotTube (s, b)` in the star chart of the home of `e`, the
constituent at its end `false`, where `s` is the slot at which `e` leaves its home. -/
def layoutTube (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (k m n : Fin nl ⊕ Fin nd ⊕ Fin nn → ℤ) (x : Fin ne × Bool) : ℝ × ℂ → ℝ × ℂ :=
  hexChart (k (endConstituent (ends.symm (x.1, false))))
      (m (endConstituent (ends.symm (x.1, false)))) (n (endConstituent (ends.symm (x.1, false)))) ∘
    slotTube (endSlot (ends.symm (x.1, false)), x.2)

/-- The solid torus at a place of a layout is the standard solid torus at the slot of the place
in the star chart of its constituent. -/
theorem layoutTube_apply (h : IsHexLayout ends k m n) (z : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
    (p : ℝ × ℂ) :
    layoutTube ends k m n (ends z) p =
      hexChart (k (endConstituent z)) (m (endConstituent z)) (n (endConstituent z))
        (slotRot (endSlot z) (stdTube p)) := by
  generalize hz : ends z = eb
  obtain ⟨e, b⟩ := eb
  have hz' : z = ends.symm (e, b) := by rw [← hz, Equiv.symm_apply_apply]
  cases b
  · subst hz'
    rfl
  · have hne : ends.symm (e, false) ≠ z := by
      intro hc
      rw [← hc, Equiv.apply_symm_apply] at hz
      exact absurd (congrArg Prod.snd hz) (by simp)
    have hfit : HexAdj _ _ _ _ _ _ _ _ :=
      h.1 (ends.symm (e, false)) z hne (by rw [Equiv.apply_symm_apply, hz])
    exact hfit.hexChart_slotRot_stdFlip (stdTube p)

/-- **The solid tori of a later edge avoid the closed set of an earlier one.**  Let the edges
of a layout on the hexagonal lattice be ranked so that every edge has larger rank than the other
edges at its partner, the constituent at its end `true`.  Then the solid tori of an edge `i` do
not meet the closed set around the clasp of an edge `j` of smaller rank, seen from the home of
`j`. -/
theorem layoutTube_notMem_placeSupport (h : IsHexLayout ends k m n) (r : Fin ne → ℕ)
    (hrank : ∀ x y, (ends y).2 = true → (ends x).1 ≠ (ends y).1 →
      endConstituent x = endConstituent y → r (ends x).1 < r (ends y).1)
    {i j : Fin ne} (hij : r j < r i) (b : Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    layoutTube ends k m n (i, b) (t, w) ∉ placeSupport k m n (ends.symm (j, false)) := by
  intro hT
  have hne : i ≠ j := fun e => by
    rw [e] at hij
    exact lt_irrefl _ hij
  obtain ⟨z, ez⟩ : ∃ z, ends z = (i, b) := ⟨ends.symm (i, b), Equiv.apply_symm_apply _ _⟩
  obtain ⟨z', ez'⟩ : ∃ z', ends z' = (i, !b) := ⟨ends.symm (i, !b), Equiv.apply_symm_apply _ _⟩
  obtain ⟨zj, ezj, hzj⟩ : ∃ zj, ends zj = (j, false) ∧ zj = ends.symm (j, false) :=
    ⟨_, Equiv.apply_symm_apply _ _, rfl⟩
  obtain ⟨yj, eyj⟩ : ∃ yj, ends yj = (j, true) := ⟨ends.symm (j, true), Equiv.apply_symm_apply _ _⟩
  rw [← hzj, ← ez, layoutTube_apply h z] at hT
  have hzz' : z ≠ z' := fun e => by
    have h2 : (ends z).2 = (ends z').2 := by rw [e]
    rw [ez, ez'] at h2
    cases b <;> simp at h2
  have hzjyj : zj ≠ yj := fun e => by
    have h2 : (ends zj).2 = (ends yj).2 := by rw [e]
    rw [ezj, eyj] at h2
    exact absurd h2 (by simp)
  have hzzj : z ≠ zj := fun e => hne (by
    have h2 : (ends z).1 = (ends zj).1 := by rw [e]
    rwa [ez, ezj] at h2)
  have hz'zj : z' ≠ zj := fun e => hne (by
    have h2 : (ends z').1 = (ends zj).1 := by rw [e]
    rwa [ez', ezj] at h2)
  -- the point of the solid torus lies in the closed sets of the edge `i` at its two ends
  have hTz : hexChart (k (endConstituent z)) (m (endConstituent z)) (n (endConstituent z))
      (slotRot (endSlot z) (stdTube (t, w))) ∈ placeSupport k m n z :=
    hexChart_stdTube_mem _ _ _ _ t hw
  have hTz' : hexChart (k (endConstituent z)) (m (endConstituent z)) (n (endConstituent z))
      (slotRot (endSlot z) (stdTube (t, w))) ∈ placeSupport k m n z' :=
    (show HexAdj _ _ _ _ _ _ _ _ from
      h.1 z' z (Ne.symm hzz') (by rw [ez, ez'])).hexChart_stdTube_mem t hw
  -- an end of `i` at the home of `j`: two slots of one chart
  by_cases hA : endConstituent z = endConstituent zj
  · exact Set.disjoint_left.1 (disjoint_placeSupport_of_ne hA hzzj) hTz hT
  by_cases hA' : endConstituent z' = endConstituent zj
  · exact Set.disjoint_left.1 (disjoint_placeSupport_of_ne hA' hz'zj) hTz' hT
  -- an end of `i` at the partner of `j`: excluded by the rank
  by_cases hB : endConstituent z = endConstituent yj
  · have h1 := hrank z yj (by rw [eyj]) (by rw [ez, eyj]; exact hne) hB
    rw [ez, eyj] at h1
    exact lt_asymm h1 hij
  by_cases hB' : endConstituent z' = endConstituent yj
  · have h1 := hrank z' yj (by rw [eyj]) (by rw [ez', eyj]; exact hne) hB'
    rw [ez', eyj] at h1
    exact lt_asymm h1 hij
  by_cases hM : (m (endConstituent z) - m (endConstituent zj)) ^ 2 +
      3 * (n (endConstituent z) - n (endConstituent zj)) ^ 2 ≤ 10
  · -- the constituent of the solid torus is joined with the home of `j` by a third edge
    obtain ⟨u, u', hu, hcu, hcu'⟩ := h.2 _ _ hA hM
    have huu' : u ≠ u' := fun e => hA (by rw [← hcu, ← hcu', e])
    have hfit : HexAdj _ _ _ _ _ _ _ _ := h.1 u u' huu' hu
    have hzu : z ≠ u := by
      intro e
      have h1 : (ends u').1 = i := by rw [← hu, ← e, ez]
      have h2 : (ends u').2 = !b := by
        have h3 := ends_snd_ne_of_ne huu' hu
        rw [← e, ez] at h3
        cases hb : (ends u').2 <;> cases b <;> simp_all
      have h4 : u' = z' := ends.injective (by rw [ez']; exact Prod.ext h1 h2)
      exact hA' (by rw [← h4, hcu'])
    have hzju' : zj ≠ u' := by
      intro e
      have h1 : (ends u).1 = j := by rw [hu, ← e, ezj]
      have h2 : (ends u).2 = true := by
        have h3 := ends_snd_ne_of_ne huu' hu
        rw [← e, ezj] at h3
        simpa using h3
      have h4 : u = yj := ends.injective (by rw [eyj]; exact Prod.ext h1 h2)
      exact hB (by rw [← h4, hcu])
    have hs : endSlot z ≠ endSlot u := fun hs =>
      hzu (eq_of_endConstituent_eq_of_endSlot_eq hcu.symm hs)
    have hs' : endSlot zj ≠ endSlot u' := fun hs =>
      hzju' (eq_of_endConstituent_eq_of_endSlot_eq hcu'.symm hs)
    have hd := hfit.disjoint_hexSupport hs hs'
    rw [hcu, hcu'] at hd
    exact Set.disjoint_left.1 hd hTz hT
  · -- the constituent of the solid torus is not next to the home of `j`
    have hfitj : HexAdj _ _ _ _ _ _ _ _ := h.1 yj zj (Ne.symm hzjyj) (by rw [eyj, ezj])
    have hT1 : ‖(hexChart (k (endConstituent z)) (m (endConstituent z)) (n (endConstituent z))
        (slotRot (endSlot z) (stdTube (t, w)))).2 -
          hexPoint (m (endConstituent z)) (n (endConstituent z))‖ ≤ 31 / 10 :=
      norm_hexChart_stdTube_sub_le _ _ _ _ t hw
    rcases hfitj.norm_sub_hexPoint_le_of_mem_hexSupport hT with h1 | h1
    · exact hM (hexPoint_metric_le hT1 (h1.trans (by norm_num)))
    · -- it is next to the partner of `j`: excluded by the rank
      obtain ⟨u, u', hu, hcu, hcu'⟩ := h.2 _ _ hB (hexPoint_metric_le hT1 h1)
      have huu' : u ≠ u' := fun e => hB (by rw [← hcu, ← hcu', e])
      have huj : (ends u).1 ≠ j := by
        intro e
        cases hb : (ends u).2
        · exact hA (by
            rw [← hcu, ends.injective (show ends u = ends zj by rw [ezj]; exact Prod.ext e hb)])
        · exact hB (by
            rw [← hcu, ends.injective (show ends u = ends yj by rw [eyj]; exact Prod.ext e hb)])
      have h2 : r (ends u').1 < r j := by
        have h3 := hrank u' yj (by rw [eyj]) (by rw [eyj, ← hu]; exact huj) hcu'
        rwa [eyj] at h3
      have h3 : (ends u').2 = false := by
        by_contra hc
        have hc' : (ends u').2 = true := by simpa using hc
        have h4 := hrank yj u' hc' (by rw [eyj, ← hu]; exact fun e => huj e.symm) hcu'.symm
        rw [eyj] at h4
        exact lt_asymm h4 h2
      have h4 : (ends u).2 = true := by
        have h5 := ends_snd_ne_of_ne huu' hu
        rw [h3] at h5
        simpa using h5
      by_cases hi : (ends u).1 = i
      · rw [← hu, hi] at h2
        exact lt_asymm h2 hij
      · have h5 := hrank z u h4 (by rw [ez]; exact fun e => hi e.symm) hcu.symm
        rw [ez, hu] at h5
        exact lt_asymm (h5.trans h2) hij

/-- **The surgeries on the clasps of a layout, one after the other.**  Let the edges of a layout
on the hexagonal lattice have an injective rank `r` such that every edge has larger rank than
the other edges with an end at its partner, the constituent at its end `true`.  Then the surgery
along all the solid tori of the layout is realised inside `ℝ × ℂ` within a compact set: by the
composite, in the order of the rank, of the surgery maps of the clasps of the edges, each seen
from the home of its edge.  If the surgery map of the clasp at each slot is the identity outside
the rotated copy of a set `K₀`, the composite is the identity outside the union of the copies of
`K₀` at the homes of the edges. -/
theorem exists_isSupportedExchange_layoutTube (h : IsHexLayout ends k m n) (hne : 0 < ne)
    (r : Fin ne → ℕ) (hr : Function.Injective r)
    (hrank : ∀ x y, (ends y).2 = true → (ends x).1 ≠ (ends y).1 →
      endConstituent x = endConstituent y → r (ends x).1 < r (ends y).1)
    {K₀ : Set (ℝ × ℂ)}
    (hK₀ : ∀ (s : Fin 3) (p : ℝ × ℂ), p ∉ slotRot s '' K₀ → slotSurgery s p = p) :
    ∃ (ν : Fin ne × Bool → ℝ × ℂ → ℝ × ℂ) (f : ℝ × ℂ → ℝ × ℂ) (S : Set (ℝ × ℂ)),
      IsSupportedExchange stdOr (layoutTube ends k m n) ν f S ∧
        ∀ p, p ∉ ⋃ e : Fin ne, hexChart (k (endConstituent (ends.symm (e, false))))
          (m (endConstituent (ends.symm (e, false)))) (n (endConstituent (ends.symm (e, false)))) ''
            (slotRot (endSlot (ends.symm (e, false))) '' K₀) → f p = p := by
  obtain ⟨N, rfl⟩ : ∃ N, ne = N + 1 := ⟨ne - 1, by omega⟩
  -- the surgery on the clasp of each edge, seen from its home
  have hex : ∀ e : Fin (N + 1), IsSupportedExchange stdOr
      (fun b => layoutTube ends k m n (e, b))
      (fun b => hexChart (k (endConstituent (ends.symm (e, false))))
        (m (endConstituent (ends.symm (e, false)))) (n (endConstituent (ends.symm (e, false)))) ∘
          slotNu (endSlot (ends.symm (e, false)), b))
      (Function.extend (hexChart (k (endConstituent (ends.symm (e, false))))
          (m (endConstituent (ends.symm (e, false)))) (n (endConstituent (ends.symm (e, false)))))
        (hexChart (k (endConstituent (ends.symm (e, false))))
          (m (endConstituent (ends.symm (e, false)))) (n (endConstituent (ends.symm (e, false)))) ∘
            slotSurgery (endSlot (ends.symm (e, false)))) id)
      (placeSupport k m n (ends.symm (e, false))) := fun e =>
    (isSupportedExchange_slotSurgery (endSlot (ends.symm (e, false)))).map
      (j := hexChart (k (endConstituent (ends.symm (e, false))))
        (m (endConstituent (ends.symm (e, false)))) (n (endConstituent (ends.symm (e, false)))))
      (contMDiff_hexChart _ _ _) (hexChart_injective _ _ _) (preserves_hexChart _ _ _)
  have hid : ∀ (e : Fin (N + 1)) (p : ℝ × ℂ),
      p ∉ hexChart (k (endConstituent (ends.symm (e, false))))
        (m (endConstituent (ends.symm (e, false)))) (n (endConstituent (ends.symm (e, false)))) ''
          (slotRot (endSlot (ends.symm (e, false))) '' K₀) →
      Function.extend (hexChart (k (endConstituent (ends.symm (e, false))))
          (m (endConstituent (ends.symm (e, false)))) (n (endConstituent (ends.symm (e, false)))))
        (hexChart (k (endConstituent (ends.symm (e, false))))
          (m (endConstituent (ends.symm (e, false)))) (n (endConstituent (ends.symm (e, false)))) ∘
            slotSurgery (endSlot (ends.symm (e, false)))) id p = p := by
    intro e p hp
    by_cases hpr : p ∈ Set.range (hexChart (k (endConstituent (ends.symm (e, false))))
        (m (endConstituent (ends.symm (e, false)))) (n (endConstituent (ends.symm (e, false)))))
    · obtain ⟨q, rfl⟩ := hpr
      have hq : q ∉ slotRot (endSlot (ends.symm (e, false))) '' K₀ := fun hq => hp ⟨q, hq, rfl⟩
      rw [(hexChart_injective _ _ _).extend_apply, Function.comp_apply, hK₀ _ q hq]
    · exact Function.extend_apply' _ _ _ hpr
  obtain ⟨ν', F, hF, hFid⟩ := IsSupportedExchange.exists_of_rank r hr hex hid
    fun i i' hlt b t w hw => layoutTube_notMem_placeSupport h r hrank hlt b t hw.le
  exact ⟨ν', F, _, hF, hFid⟩

end Layout

/-! ### Surgery on a flat graph clasper on the hexagonal lattice -/

section Empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The surgery along no solid torus is realised by the identity. -/
theorem isTubeExchange_id_of_isEmpty {ι : Type*} [IsEmpty ι] (o : Manifold.Orientation I M)
    (κ ν : ι → ℝ × ℂ → M) : IsTubeExchange o κ ν id := by
  have hc : GraphClasper.tubeCores κ = ∅ := by
    ext p
    simp [GraphClasper.tubeCores]
  refine ⟨contMDiffOn_id, Set.injOn_id _, fun p _ => o.preservesAt_id p, fun x => isEmptyElim x,
    fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x, ?_,
    fun x => isEmptyElim x⟩
  rw [hc]
  simp

end Empty

section Surgery

variable {nl nd nn ne : ℕ} {γ : Set (ℝ × ℂ)}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {k m n : Fin nl ⊕ Fin nd ⊕ Fin nn → ℤ}
  {h : IsHexLayout ends k m n}
  {hl : ∀ l, ∀ p ∈ leafDomain,
      hexChart (k (Sum.inl l)) (m (Sum.inl l)) (n (Sum.inl l)) p ∉ γ}
  {hn : ∀ v, ∀ p ∈ nodeDomain, hexChart (k (Sum.inr (Sum.inr v))) (m (Sum.inr (Sum.inr v)))
      (n (Sum.inr (Sum.inr v))) p ∉ γ}
  {hd : ∀ d, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ ∀ p ∈ diskLeafDomain,
      hexChart (k (Sum.inr (Sum.inl d))) (m (Sum.inr (Sum.inl d))) (n (Sum.inr (Sum.inl d))) p ∈
        γ ↔ p.2 ∈ F}

/-- **Surgery on a flat graph clasper on the hexagonal lattice.**  Call the constituent at the
end `false` of an edge its home and the constituent at its end `true` its partner.  Suppose that
no leaf is a partner, and that the edges have an injective rank `r` such that every edge has
larger rank than the other edges with an end at its partner.  Then the clasper is tame: surgery
on it is realised by a map of `ℝ × ℂ` which is the identity outside a compact subset of the
neighbourhood of the clasper covered by its star charts.

The map is the composite, in the order of the rank, of the surgery maps of the clasps of the
edges, each seen from the home of its edge: the surgery on the clasp of an edge moves only points
near the solid torus at its home and near the disc spanned by the solid torus at its partner,
and the solid tori of the edges of larger rank stay clear of these. -/
theorem exists_isSurgeryMap_hexLatticeClasper (r : Fin ne → ℕ) (hr : Function.Injective r)
    (hleaf : ∀ l : Fin nl, (ends (Sum.inl l)).2 = false)
    (hrank : ∀ x y, (ends y).2 = true → (ends x).1 ≠ (ends y).1 →
      endConstituent x = endConstituent y → r (ends x).1 < r (ends y).1) :
    ∃ f : ℝ × ℂ → ℝ × ℂ, (hexLatticeClasper γ ends k m n h hl hn hd).IsSurgeryMap f := by
  have htube : (hexLatticeClasper γ ends k m n h hl hn hd).IsSurgeryTube
      (⋃ c, hexChart (k c) (m c) (n c) '' chartDomain c) (layoutTube ends k m n) :=
    isSurgeryTube_hexLatticeClasper _ fun x t w _ => layoutTube_apply h x (t, w)
  rcases Nat.eq_zero_or_pos ne with h0 | hpos
  · -- a clasper without edges
    subst h0
    have : IsEmpty (Fin (hexLatticeClasper γ ends k m n h hl hn hd).numEdges × Bool) :=
      inferInstanceAs (IsEmpty (Fin 0 × Bool))
    exact ⟨id, GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.2 ⟨_, _, fun x => x.1.elim0,
      htube, ⟨∅, isCompact_empty, Set.empty_subset _, fun p _ => rfl⟩,
      isTubeExchange_id_of_isEmpty _ _ _⟩⟩
  obtain ⟨K₀, hK₀, hK₀N, hK₀id⟩ := exists_isCompact_claspSurgery_leafEdge_nhd
  have hslot : ∀ (s : Fin 3) (p : ℝ × ℂ), p ∉ slotRot s '' K₀ → slotSurgery s p = p :=
    fun s p hp => by
      rw [slotSurgery, hK₀id _ fun h' => hp ((mem_slotRot_image s).2 h'), slotRot_slotRotInv]
  obtain ⟨ν', F, S, hF, hFid⟩ := exists_isSupportedExchange_layoutTube h hpos r hr hrank hslot
  refine ⟨F, GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.2 ⟨_, _, ν', htube,
    ⟨_, isCompact_iUnion fun e => (hK₀.image (contDiff_slotRot _).continuous).image
      (continuous_rigidChart _ _), ?_, hFid⟩, hF.exchange⟩⟩
  -- the compact set lies in the neighbourhood covered by the star charts
  intro p hp
  obtain ⟨e, hp⟩ := Set.mem_iUnion.1 hp
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hp
  rcases hK₀N hq with hq1 | ⟨q', hq', rfl⟩
  · exact Set.mem_iUnion.2 ⟨endConstituent (ends.symm (e, false)), _,
      slotRot_endSlot_mem_chartDomain_of_mem_leafDomain _ hq1, rfl⟩
  · have hne : ends.symm (e, false) ≠ ends.symm (e, true) := fun hc => by
      have h2 := ends.symm.injective hc
      exact absurd (congrArg Prod.snd h2) (by simp)
    have hfit : HexAdj _ _ _ _ _ _ _ _ :=
      h.1 (ends.symm (e, false)) (ends.symm (e, true)) hne (by simp)
    have hy : ∀ l, ends.symm (e, true) ≠ Sum.inl l := fun l hc => by
      have h2 := hleaf l
      rw [← hc, Equiv.apply_symm_apply] at h2
      exact absurd h2 (by simp)
    show hexChart (k (endConstituent (ends.symm (e, false))))
      (m (endConstituent (ends.symm (e, false)))) (n (endConstituent (ends.symm (e, false))))
      (slotRot (endSlot (ends.symm (e, false))) (stdFlip false q')) ∈ _
    rw [hfit.hexChart_slotRot_stdFlip q']
    exact Set.mem_iUnion.2 ⟨endConstituent (ends.symm (e, true)), _,
      slotRot_endSlot_mem_chartDomain_of_mem_diskLeafDomain hy hq', rfl⟩

end Surgery

end Clasper
