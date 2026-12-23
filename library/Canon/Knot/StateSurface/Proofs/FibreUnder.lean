/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.StateSurface.Proofs.FibreLower
import Canon.Knot.StateSurface.Proofs.FibreModel
import Canon.Lemmas.SkeinStructure.StateSurface.RegionsUnder

/-!
# The regions under the faces of a drawing

Each lower region of a drawing reaches marked corners of one face of the all-`A` state, and the
corners of one such face all have the same lower region.  For the first, two corners over one
region are on the same side of the rim of each disc, so by the Jordan curve theorem and
Janiszewski's theorem they are joined in the plane off the rims, where the labels of the faces
glued across all bands are locally constant.  For the second, the sides of the discs are the same
along a white face and across a box.

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_isUnder`
* `SkeinStructure.StateSurface.Drawing.leftFace_empty_eq_of_isUnder`
* `SkeinStructure.StateSurface.Drawing.isUnder_iff_of_leftFace_empty_eq`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)
open Canon.LinkDiagram.Visits (quarterSlot)

namespace SkeinStructure.StateSurface

namespace Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  (d : Drawing L F V)

/-- The rim of a disc, in coordinates of the plane. -/
def rimSet (j : Fin d.numDiscs) : Set (ℝ × ℝ) :=
  {q | planeHeightHomeomorph (q, (0 : ℝ)) ∈ range (d.disc j)}

variable {d}

/-- A rim point is on a corner segment of a box or on the shadow off the boxes. -/
theorem mem_rims_of_mem_rimSet {j : Fin d.numDiscs} {q : ℝ × ℝ} (h : q ∈ d.rimSet j) :
    q ∈ (groundPoint '' L.carrier \ ⋃ c, d.box c '' square) ∪
      ⋃ c, d.box c '' Diagram.PlaneDiagram.cornerSegments := by
  obtain ⟨z, hz⟩ := h
  have h0 : d.disc j z 2 = 0 := by
    rw [hz]; exact (groundPoint_planeHeightHomeomorph _).2
  obtain ⟨q', hq', e⟩ := d.rims.subset (mem_iUnion.2 ⟨j, z, (d.disc_height j z).2.1 h0, hz⟩)
  obtain rfl : q' = q := (Prod.ext_iff.1 (planeHeightHomeomorph.injective e)).1
  exact hq'

/-- The corner segments are in the model square, and there they are cut out by the difference of
the coordinates being `±1`. -/
theorem mem_cornerSegments_iff {u : ℝ × ℝ} :
    u ∈ Diagram.PlaneDiagram.cornerSegments ↔ u ∈ square ∧ |u.1 - u.2| = 1 := by
  constructor
  · rintro ⟨s, w, hs, hw, rfl⟩
    refine ⟨bandBase_mem_square (by rcases hs with rfl | rfl <;> norm_num) hw, ?_⟩
    show |(1 - w) * s - -(w * s)| = 1
    rw [show (1 - w) * s - -(w * s) = s by ring]
    rcases hs with rfl | rfl <;> norm_num
  · rintro ⟨⟨⟨a1, a2⟩, b1, b2⟩, hu⟩
    rcases (abs_eq zero_le_one).1 hu with h | h
    · refine ⟨1, -u.2, Or.inl rfl, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩ <;>
        simp only <;> linarith
    · refine ⟨-1, u.2, Or.inr rfl, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩ <;>
        simp only <;> linarith

/-- In a box the rims run along the corner segments only. -/
theorem abs_sub_eq_one_of_mem_rimSet {j : Fin d.numDiscs} {c : Fin C.numCrossings} {u : ℝ × ℝ}
    (hu : u ∈ square) (h : d.box c u ∈ d.rimSet j) : |u.1 - u.2| = 1 := by
  rcases mem_rims_of_mem_rimSet h with h | h
  · exact absurd (mem_iUnion.2 ⟨c, mem_image_of_mem _ hu⟩) h.2
  obtain ⟨c', v, hv, e⟩ := mem_iUnion.1 h
  obtain ⟨hvs, hv1⟩ := mem_cornerSegments_iff.1 hv
  obtain rfl : c' = c := by
    by_contra hne
    exact disjoint_left.1 (d.disjoint_box hne) ⟨v, hvs, e⟩ (mem_image_of_mem _ hu)
  rwa [← d.injOn_box c' hvs hu e]

/-- The coordinates of a corner are in the open square, off the axes and the corner segments. -/
theorem cornerCoord_mem (s : Fin 4) : cornerCoord s ∈ openSquare ∧ (cornerCoord s).1 ≠ 0 ∧
    (cornerCoord s).2 ≠ 0 ∧ |(cornerCoord s).1 - (cornerCoord s).2| ≠ 1 := by
  fin_cases s <;> norm_num [cornerCoord, openSquare, abs_of_nonneg, abs_of_nonpos]

/-- The plane point of the marked corner on the left of a slot. -/
def cornerPlane (d : Drawing L F V) (x : Fin C.numCrossings × Fin 4) : ℝ × ℝ :=
  d.box x.1 (cornerCoord x.2)

/-- A marked corner is off the rims. -/
theorem cornerPlane_notMem_rimSet (x : Fin C.numCrossings × Fin 4) (j : Fin d.numDiscs) :
    d.cornerPlane x ∉ d.rimSet j := fun h =>
  (cornerCoord_mem x.2).2.2.2
    (abs_sub_eq_one_of_mem_rimSet (openSquare_subset (cornerCoord_mem x.2).1) h)

/-- A marked corner is off the surface. -/
theorem cornerPoint_notMem (x : Fin C.numCrossings × Fin 4) : d.cornerPoint x ∉ F := by
  intro hmem
  rcases d.surface_eq.subset hmem with h | h
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact cornerPlane_notMem_rimSet x j hj
  obtain ⟨c, ⟨s, w⟩, ⟨hs, hw⟩, e⟩ := mem_iUnion.1 h
  have e' : d.box c (bandBase s w) = d.cornerPlane x :=
    (Prod.ext_iff.1 (planeHeightHomeomorph.injective e)).1
  have hsq := bandBase_mem_square hs hw
  have hcs := cornerCoord_mem (x.2)
  obtain rfl : c = x.1 := by
    by_contra hne
    exact disjoint_left.1 (d.disjoint_box hne) ⟨_, hsq, e'⟩
      ⟨_, openSquare_subset hcs.1, rfl⟩
  have hu := d.injOn_box x.1 hsq (openSquare_subset hcs.1) e'
  obtain ⟨c, s'⟩ := x
  obtain ⟨hu1, hu2⟩ := Prod.ext_iff.1 hu
  simp only [bandBase] at hu1 hu2
  fin_cases s' <;> simp [cornerCoord] at hu1 hu2 <;>
    nlinarith [hw.1, hw.2, hs.1, hs.2, mul_nonneg hw.1 (sub_nonneg.2 hw.2)]

/-- The functions that tell the sides of the rims in the plane, and with them the corners under
which a point lies. -/
theorem exists_rimSides (d : Drawing L F V) :
    ∃ g : Fin d.numDiscs → ℝ × ℝ → ℤˣ,
      (∀ j, ∀ q ∉ d.rimSet j, ∀ᶠ q' in 𝓝 q, g j q' = g j q) ∧
      (∀ j, ∃ q q', q ∉ d.rimSet j ∧ q' ∉ d.rimSet j ∧ g j q ≠ g j q') ∧
      (∀ x, ∃ p, d.IsUnder x p) ∧
      ∀ x y p, d.IsUnder x p →
        (d.IsUnder y p ↔ ∀ j, g j (d.cornerPlane x) = g j (d.cornerPlane y)) := by
  set S := d.lowerSystem
  have hS : S.surface = F := d.surface_lowerSystem
  set H : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 2 < 0} with hH
  obtain ⟨f, hf, hval, hsame⟩ := S.exists_sides
  rw [hS] at hsame
  choose g hgnear hgloc hgne using fun j => S.exists_planeSides j (hf j) (hval j)
  let e : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun q => Diagram.coordPairL q
  let e' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => !₂[q.1, q.2]
  have hee : ∀ q, e (e' q) = q := fun q => by
    simp [e, e', Diagram.coordPairL]
  have hlift : ∀ q : ℝ × ℝ,
      Diagram.PlaneDiagram.lift (e' q) 0 = planeHeightHomeomorph (q, (0 : ℝ)) := fun q => by
    rw [← planeHeightHomeomorph_coordPairL, show Diagram.coordPairL (e' q) = q from hee q]
  have he' : Continuous e' := by fun_prop
  have hnear : ∀ x, ∀ᶠ q in 𝓝[H] (d.cornerPoint x), q ∈ H \ F ∧
      ∀ j, f j q = g j (e' (d.cornerPlane x)) := by
    intro x
    have hFc : IsClosed F := by
      rw [← hS]
      exact ((isCompact_iUnion fun j => isCompact_range (S.isEmbedding j).continuous).union
        (isCompact_iUnion fun c => (S.box c).isCompact_band)).isClosed
    have h1 : ∀ᶠ q in 𝓝[H] (d.cornerPoint x), ∀ j, f j q = g j (e' (d.cornerPlane x)) :=
      eventually_all.2 fun j => by
        have := hgnear j (e' (d.cornerPlane x)) (by
          rw [hlift]; exact cornerPlane_notMem_rimSet x j)
        rwa [hlift] at this
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hFc.isOpen_compl.mem_nhds (cornerPoint_notMem x)), h1] with q hq hqF hj
    exact ⟨⟨hq, hqF⟩, hj⟩
  have hne : ∀ x, (𝓝[H] (d.cornerPoint x)).NeBot := fun x => by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have hc : Continuous fun t : ℝ => planeHeightHomeomorph (d.cornerPlane x, t) := by fun_prop
    refine mem_closure_of_tendsto (hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 0) (a := (0 : ℝ)))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    show planeHeightHomeomorph (d.cornerPlane x, t) 2 < 0
    rw [(groundPoint_planeHeightHomeomorph _).2]
    exact ht
  have hiff : ∀ x p, d.IsUnder x p ↔
      p ∈ H \ F ∧ ∀ j, f j p = g j (e' (d.cornerPlane x)) := by
    intro x p
    constructor
    · rintro ⟨hp, hcl⟩
      refine ⟨hp, fun j => ?_⟩
      obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hnear x)
      obtain ⟨q, hqU, hqR⟩ := mem_closure_iff_nhds.1 hcl U hU
      have hq := connectedComponentIn_subset _ _ hqR
      rw [(hsame p hp q hq).1 hqR j]
      exact (hUs ⟨hqU, hq.1⟩).2 j
    · rintro ⟨hp, hj⟩
      refine ⟨hp, mem_closure_iff_nhds.2 fun U hU => ?_⟩
      have := hne x
      obtain ⟨q, hqU, hqp, hqj⟩ :=
        ((show ∀ᶠ q in 𝓝[H] (d.cornerPoint x), q ∈ U from
          nhdsWithin_le_nhds hU).and (hnear x)).exists
      exact ⟨q, hqU, (hsame p hp q hqp).2 fun j => (hj j).trans (hqj j).symm⟩
  refine ⟨fun j q => g j (e' q), fun j q hq => ?_, fun j => ?_, fun x => ?_, fun x y p hx => ?_⟩
  · exact he'.continuousAt.eventually (hgloc j (e' q) (by rw [hlift]; exact hq))
  · obtain ⟨q, q', hq, hq', hn⟩ := hgne j
    have he'e : ∀ q, e' (e q) = q := fun q => Diagram.coordPairL_injective (hee (e q))
    exact ⟨e q, e q',
      fun h => hq (by rw [← he'e q, hlift]; exact h),
      fun h => hq' (by rw [← he'e q', hlift]; exact h), by simpa only [he'e] using hn⟩
  · have := hne x
    obtain ⟨p, hp⟩ := (hnear x).exists
    exact ⟨p, (hiff x p).2 hp⟩
  · rw [hiff y p]
    obtain ⟨hp, hxj⟩ := (hiff x p).1 hx
    exact ⟨fun h j => (hxj j).symm.trans (h.2 j), fun h => ⟨hp, fun j => (hxj j).trans (h j)⟩⟩

/-- Every marked corner has points under it. -/
theorem exists_isUnder (d : Drawing L F V) (x : Fin C.numCrossings × Fin 4) :
    ∃ p, d.IsUnder x p := by
  obtain ⟨g, -, -, h, -⟩ := d.exists_rimSides
  exact h x

/-- The open hexagon of a box between its corner segments. -/
def hexagon (d : Drawing L F V) (c : Fin C.numCrossings) : Set (ℝ × ℝ) :=
  d.box c '' {u | u ∈ openSquare ∧ |u.1 - u.2| < 1}

/-- The hexagon is open. -/
theorem isOpen_hexagon (c : Fin C.numCrossings) : IsOpen (d.hexagon c) := by
  have h : d.hexagon c = d.box c '' openSquare \ d.box c '' {u | u ∈ square ∧ 1 ≤ |u.1 - u.2|} := by
    ext q
    constructor
    · rintro ⟨u, ⟨hu, hd⟩, rfl⟩
      refine ⟨⟨u, hu, rfl⟩, ?_⟩
      rintro ⟨v, ⟨hv, hvd⟩, e⟩
      rw [d.injOn_box c hv (openSquare_subset hu) e] at hvd
      linarith
    · rintro ⟨⟨u, hu, rfl⟩, hn⟩
      exact ⟨u, ⟨hu, not_le.1 fun hle => hn ⟨u, ⟨openSquare_subset hu, hle⟩, rfl⟩⟩, rfl⟩
  rw [h]
  refine (d.isOpen_image_box c).sdiff (IsCompact.isClosed (IsCompact.image ?_ (d.continuous_box c)))
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (f := fun _ : ℝ × ℝ => (1 : ℝ)) continuous_const (by fun_prop))

/-- A point of two hexagons. -/
theorem eq_of_mem_hexagon {c c' : Fin C.numCrossings} {q : ℝ × ℝ} (h : q ∈ d.hexagon c)
    {u : ℝ × ℝ} (hu : u ∈ square) (h' : d.box c' u = q) :
    c' = c ∧ u ∈ openSquare ∧ |u.1 - u.2| < 1 := by
  obtain ⟨v, ⟨hv, hd⟩, e⟩ := h
  obtain rfl : c' = c := by
    by_contra hne
    exact disjoint_left.1 (d.disjoint_box hne) ⟨u, hu, h'⟩ ⟨v, openSquare_subset hv, e⟩
  rw [d.injOn_box c' hu (openSquare_subset hv) (h'.trans e.symm)]
  exact ⟨rfl, hv, hd⟩

/-- Two marked corners over one lower region are of one face of the all-`A` state. -/
theorem leftFace_empty_eq_of_isUnder (hC : C.toUnorientedDiagram.IsConnected)
    (d : Drawing L F V) {x y : Fin C.numCrossings × Fin 4} {p : EuclideanSpace ℝ (Fin 3)}
    (hx : d.IsUnder x p) (hy : d.IsUnder y p) :
    C.toUnorientedDiagram.leftFace ∅ x = C.toUnorientedDiagram.leftFace ∅ y := by
  classical
  obtain ⟨g, hgloc, hgne, -, hiff⟩ := d.exists_rimSides
  -- the corners are joined in the plane off the rims
  let e : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun q => Diagram.coordPairL q
  let e' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => !₂[q.1, q.2]
  have hee : ∀ q, e (e' q) = q := fun q => by simp [e, e', Diagram.coordPairL]
  have hrim : ∀ j q, Diagram.PlaneDiagram.lift q 0 ∈ range (d.disc j) ↔ e q ∈ d.rimSet j :=
    fun j q => by rw [← planeHeightHomeomorph_coordPairL]; rfl
  have hoff : ∀ z j, Diagram.PlaneDiagram.lift (e' (d.cornerPlane z)) 0 ∉ range (d.disc j) :=
    fun z j => by rw [hrim, hee]; exact cornerPlane_notMem_rimSet z j
  have hjoin := d.lowerSystem.mem_connectedComponentIn_of_forall_eq
    (g := fun j q => g j (e q)) (q := e' (d.cornerPlane x)) (q' := e' (d.cornerPlane y))
    (fun j q hq => (map_continuous Diagram.coordPairL).continuousAt.eventually
      (hgloc j _ fun h => hq ((hrim j q).2 h)))
    (fun j => by
      obtain ⟨q, q', hq, hq', hn⟩ := hgne j
      exact ⟨e' q, e' q', fun h => hq (hee q ▸ (hrim j _).1 h),
        fun h => hq' (hee q' ▸ (hrim j _).1 h), by simpa only [hee] using hn⟩)
    (hoff x) (hoff y) fun j => by simpa only [hee] using (hiff x y p hx).1 hy j
  -- the labels glued across all bands are locally constant off the rims
  let R : Fin C.numCrossings × Fin 4 → C.toUnorientedDiagram.GluedFace ∅ := fun z =>
    Quotient.mk _ z
  have : Nonempty (C.toUnorientedDiagram.GluedFace ∅) := ⟨R x⟩
  obtain ⟨φ, hφ⟩ := V.exists_isFaceLabel hC R
    fun z => Canon.UnorientedDiagram.mk_turn_edge (S := ∅) z
  have hglue : ∀ c : Fin C.numCrossings, R (c, 2) = R (c, 0) := fun c =>
    (Quotient.sound (Relation.EqvGen.rel (c, 0) (c, 2)
      (Or.inr ⟨c, Finset.notMem_empty c, rfl, rfl⟩) :
        (C.toUnorientedDiagram.faceGlueSetoid ∅) (c, 0) (c, 2))).symm
  let ψ : ℝ × ℝ → C.toUnorientedDiagram.GluedFace ∅ := fun q =>
    if h : ∃ c, q ∈ d.hexagon c then R (h.choose, 0) else φ q
  have hin : ∀ {c : Fin C.numCrossings} {q : ℝ × ℝ}, q ∈ d.hexagon c → ψ q = R (c, 0) :=
      fun {c q} h => by
    have hex : ∃ c, q ∈ d.hexagon c := ⟨c, h⟩
    simp only [ψ, dif_pos hex]
    obtain ⟨v, ⟨hv, -⟩, e⟩ := hex.choose_spec
    rw [(eq_of_mem_hexagon h (openSquare_subset hv) e).1]
  have hout : ∀ {q : ℝ × ℝ}, (∀ c, q ∉ d.hexagon c) → ψ q = φ q := fun {q} h => by
    simp only [ψ, dif_neg (not_exists.2 h)]
  have hloc : ∀ q, (∀ j, q ∉ d.rimSet j) → ∀ᶠ q' in 𝓝 q, ψ q' = ψ q := by
    intro q hq
    by_cases hex : ∃ c, q ∈ d.hexagon c
    · obtain ⟨c, hc⟩ := hex
      filter_upwards [(isOpen_hexagon c).mem_nhds hc] with q' hq'
      rw [hin hc, hin hq']
    push Not at hex
    have hcorner : ∀ c, ∀ u ∈ square, d.box c u = q → |u.1 - u.2| ≠ 1 := fun c u hu e h1 => by
      obtain ⟨j, t, ht, e'⟩ : ∃ (j : Fin d.numDiscs) (t : closedBall (0 : ℂ) 1), ‖(t : ℂ)‖ = 1 ∧
          d.disc j t = planeHeightHomeomorph (q, (0 : ℝ)) := by
        have := d.rims.superset (mem_image_of_mem (fun q => planeHeightHomeomorph (q, (0 : ℝ)))
          (Or.inr (mem_iUnion.2 ⟨c, u, mem_cornerSegments_iff.2 ⟨hu, h1⟩, e⟩)))
        simpa [mem_iUnion] using this
      exact hq j ⟨t, e'⟩
    have hshadow : ∀ i t, L.toPeriodOne.shadow i t ≠ q := by
      intro i t e
      have hcar : L.toPeriodOne.curve i t ∈ L.carrier := by
        rw [← Knot.Link.image_toPeriodOne]
        exact mem_iUnion.2 ⟨i, t, rfl⟩
      have hg : groundPoint (L.toPeriodOne.curve i t) = q := e
      by_cases hbox : q ∈ ⋃ c, d.box c '' square
      · obtain ⟨c, u, hu, hue⟩ := mem_iUnion.1 hbox
        have hmem : planeHeightHomeomorph (d.box c u, L.toPeriodOne.curve i t 2) ∈ L.carrier := by
          rw [hue, ← hg]
          convert hcar using 1
          exact planeHeightHomeomorph.apply_symm_apply _
        have hor : u.2 = 0 ∨ u.1 = 0 :=
          ((d.mem_carrier_iff c u hu _).1 hmem).imp And.left And.left
        obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hu
        have hle : |u.1 - u.2| ≤ 1 := by
          rcases hor with h0 | h0 <;> rw [h0] <;> simp [abs_le] <;> constructor <;> linarith
        rcases hle.lt_or_eq with h1 | h1
        · refine hex c ⟨u, ⟨?_, h1⟩, hue⟩
          obtain ⟨c1, c2⟩ := abs_lt.1 h1
          rcases hor with h0 | h0 <;>
            exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · exact hcorner c u ⟨⟨a1, a2⟩, b1, b2⟩ hue h1
      · obtain ⟨j, t', ht', e'⟩ : ∃ (j : Fin d.numDiscs) (t' : closedBall (0 : ℂ) 1),
            ‖(t' : ℂ)‖ = 1 ∧
            d.disc j t' = planeHeightHomeomorph (q, (0 : ℝ)) := by
          have := d.rims.superset (mem_image_of_mem (fun q => planeHeightHomeomorph (q, (0 : ℝ)))
            (Or.inl ⟨⟨_, hcar, hg⟩, hbox⟩))
          simpa [mem_iUnion] using this
        exact hq j ⟨t', e'⟩
    have hφq := hφ.eventually_eq q hshadow
    -- where a hexagon reaches the point it has the label there
    have hedge : ∀ c, ∀ u ∈ square, d.box c u = q → |u.1 - u.2| ≤ 1 → φ q = R (c, 0) := by
      intro c u hu e hle
      have h1 := hle.lt_of_ne (hcorner c u hu e)
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hu
      obtain ⟨c1, c2⟩ := abs_lt.1 h1
      have hpos : 0 < u.1 ∧ 0 < u.2 ∨ u.1 < 0 ∧ u.2 < 0 := by
        by_contra hn
        push Not at hn
        refine hex c ⟨u, ⟨?_, h1⟩, e⟩
        rcases lt_trichotomy u.1 0 with h | h | h
        · have := hn.2 h
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · have := hn.1 h
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      have hlim : Tendsto (fun t : ℝ => d.box c (t * u.1, t * u.2)) (𝓝[<] 1) (𝓝 q) := by
        rw [← e]
        have hc : Continuous fun t : ℝ => d.box c (t * u.1, t * u.2) :=
          (d.continuous_box c).comp (by fun_prop)
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht, ht0, ht1⟩ :=
        ((hlim.eventually hφq).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
      rw [← ht]
      have hts : (t * u.1, t * u.2) ∈ openSquare :=
        ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
      rw [d.quarter R φ hφ c _ hts
        (by rcases hpos with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [ht0.ne', h.ne, h.ne'])
        (by rcases hpos with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [ht0.ne', h.ne, h.ne'])]
      rcases hpos with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        simp [quarterSlot, ht0, h, h', h.not_gt, h'.not_gt, hglue, mul_pos_iff_of_pos_left]
    have hclosed : ∀ c, IsClosed (d.box c '' {u | u ∈ square ∧ |u.1 - u.2| ≤ 1}) := fun c =>
      (IsCompact.image ((isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_le (f := fun u : ℝ × ℝ => |u.1 - u.2|) (by fun_prop) continuous_const))
        (d.continuous_box c)).isClosed
    have hfar : ∀ᶠ q' in 𝓝 q, ∀ c, q' ∈ d.hexagon c →
        q ∈ d.box c '' {u | u ∈ square ∧ |u.1 - u.2| ≤ 1} := eventually_all.2 fun c => by
      by_cases h : q ∈ d.box c '' {u | u ∈ square ∧ |u.1 - u.2| ≤ 1}
      · exact Eventually.of_forall fun _ _ => h
      · filter_upwards [(hclosed c).isOpen_compl.mem_nhds h] with q' hq' hq''
        obtain ⟨u, ⟨hu, hu'⟩, e⟩ := hq''
        exact ((show q' ∉ d.box c '' {u | u ∈ square ∧ |u.1 - u.2| ≤ 1} from hq')
          ⟨u, ⟨openSquare_subset hu, hu'.le⟩, e⟩).elim
    filter_upwards [hφq, hfar] with q' h1 h2
    rw [hout hex]
    by_cases h : ∃ c, q' ∈ d.hexagon c
    · obtain ⟨c, hc⟩ := h
      obtain ⟨u, ⟨hu, hle⟩, e⟩ := h2 c hc
      rw [hin hc, hedge c u hu e hle]
    · rw [hout fun c hc => h ⟨c, hc⟩, h1]
  have hval : ∀ z, ψ (d.cornerPlane z) = C.toUnorientedDiagram.leftFace ∅ z := by
    rintro ⟨c, s⟩
    obtain ⟨hs, hs1, hs2, -⟩ := cornerCoord_mem s
    by_cases hd : |(cornerCoord s).1 - (cornerCoord s).2| < 1
    · rw [hin (show d.cornerPlane (c, s) ∈ d.hexagon c from ⟨_, ⟨hs, hd⟩, rfl⟩)]
      fin_cases s <;> norm_num [cornerCoord, abs_of_nonneg, abs_of_nonpos] at hd <;>
        first
        | exact (hglue c).symm
        | rfl
    · rw [hout fun c' hc' => hd ?_, cornerPlane, d.quarter R φ hφ c _ hs hs1 hs2]
      · fin_cases s <;> norm_num [cornerCoord, abs_of_nonneg, abs_of_nonpos] at hd <;>
          norm_num [cornerCoord, quarterSlot] <;> rfl
      · exact (eq_of_mem_hexagon hc' (openSquare_subset hs) rfl).2.2
  have hconst : ψ (d.cornerPlane y) = ψ (d.cornerPlane x) := by
    let : TopologicalSpace (C.toUnorientedDiagram.GluedFace ∅) := ⊥
    have : DiscreteTopology (C.toUnorientedDiagram.GluedFace ∅) := ⟨rfl⟩
    have h := isPreconnected_connectedComponentIn.constant (f := fun q => ψ (e q))
      (fun q hq => (continuousAt_const.congr (Filter.EventuallyEq.symm
        ((map_continuous Diagram.coordPairL).continuousAt.eventually (hloc _ fun j hj =>
          (show ∀ j, Diagram.PlaneDiagram.lift q 0 ∉ range (d.disc j) from
            connectedComponentIn_subset _ _ hq) j ((hrim j q).2 hj))))).continuousWithinAt)
      hjoin (mem_connectedComponentIn (hoff x))
    simpa only [hee] using h
  rw [← hval x, ← hval y, hconst]

/-- The marked corners of one face of the all-`A` state have the same points under them. -/
theorem isUnder_iff_of_leftFace_empty_eq (d : Drawing L F V)
    (hwhite : ∀ x y, C.toUnorientedDiagram.leftFace Finset.univ x =
      C.toUnorientedDiagram.leftFace Finset.univ y → d.whiteFace x = d.whiteFace y)
    {x y : Fin C.numCrossings × Fin 4}
    (h : C.toUnorientedDiagram.leftFace ∅ x = C.toUnorientedDiagram.leftFace ∅ y)
    (p : EuclideanSpace ℝ (Fin 3)) : d.IsUnder x p ↔ d.IsUnder y p := by
  obtain ⟨g, hgloc, -, -, hiff⟩ := d.exists_rimSides
  suffices ∀ j, g j (d.cornerPlane x) = g j (d.cornerPlane y) from
    ⟨fun hx => (hiff x y p hx).2 this, fun hy => (hiff y x p hy).2 fun j => (this j).symm⟩
  intro j
  let back : Fin C.numCrossings × Fin 4 → Fin C.numCrossings × Fin 4 := fun w => (w.1, w.2 - 1)
  have hback : ∀ a, back (C.toUnorientedDiagram.turn a) = a := fun a => by
    simp [back, Canon.UnorientedDiagram.turn]
  have hdesc : C.toUnorientedDiagram.faceGlueSetoid ∅ ≤
      Setoid.ker fun w => g j (d.cornerPlane (back w)) := by
    refine Setoid.eqvGen_le ?_
    rintro a b (rfl | ⟨c, -, rfl, rfl⟩)
    · have hface : C.toUnorientedDiagram.leftFace Finset.univ (back a) =
          C.toUnorientedDiagram.leftFace Finset.univ (C.toUnorientedDiagram.edge a) := by
        rw [Canon.UnorientedDiagram.leftFace, Canon.UnorientedDiagram.leftFace,
          show C.toUnorientedDiagram.turn (back a) = a by
            simp [back, Canon.UnorientedDiagram.turn],
          Canon.UnorientedDiagram.mk_turn_edge]
      have hmem : ∀ z, d.cornerPoint z ∈ {p | p 2 = 0} \ F := fun z =>
        ⟨(groundPoint_planeHeightHomeomorph _).2, cornerPoint_notMem z⟩
      have hG : ContinuousOn (fun p => g j (groundPoint p)) ({p | p 2 = 0} \ F) := fun p hp => by
        refine (continuousAt_const.congr (Filter.EventuallyEq.symm
          (Canon.continuous_groundPoint.continuousAt.eventually (hgloc j _ ?_)))).continuousWithinAt
        rintro ⟨t, ht⟩
        refine hp.2 (d.surface_eq ▸ Or.inl (mem_iUnion.2 ⟨j, t, ?_⟩))
        rw [ht, ← show p 2 = 0 from hp.1]
        exact planeHeightHomeomorph.apply_symm_apply p
      show g j (d.cornerPlane (back a)) = g j (d.cornerPlane (back (_)))
      rw [hback]
      have := isPreconnected_connectedComponentIn.constant
        (hG.mono (connectedComponentIn_subset _ _))
        (mem_connectedComponentIn (hmem (back a)))
        ((hwhite _ _ hface).symm.subset
          (mem_connectedComponentIn (hmem (C.toUnorientedDiagram.edge a))))
      simpa [cornerPoint, cornerPlane, groundPoint_planeHeightHomeomorph] using this
    · have hseg : ∀ t ∈ Icc (-(3 / 4) : ℝ) (3 / 4), d.box c (t, t) ∉ d.rimSet j := fun t ht hm => by
        have := abs_sub_eq_one_of_mem_rimSet (u := (t, t))
          ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩ hm
        norm_num at this
      have hG : ContinuousOn (fun t : ℝ => g j (d.box c (t, t))) (Icc (-(3 / 4)) (3 / 4)) :=
        fun t ht => (continuousAt_const.congr (Filter.EventuallyEq.symm
          (((d.continuous_box c).comp (by fun_prop : Continuous fun t : ℝ => (t, t))).continuousAt
            |>.eventually (hgloc j _ (hseg t ht))))).continuousWithinAt
      have := isPreconnected_Icc.constant hG (left_mem_Icc.2 (by norm_num))
        (right_mem_Icc.2 (by norm_num : (-(3 / 4) : ℝ) ≤ 3 / 4))
      show g j (d.cornerPlane (c, 0 - 1)) = g j (d.cornerPlane (c, 2 - 1))
      simpa [cornerPlane, cornerCoord] using this
  have := hdesc (Quotient.exact h)
  simpa [hback] using this

end Drawing

end SkeinStructure.StateSurface
