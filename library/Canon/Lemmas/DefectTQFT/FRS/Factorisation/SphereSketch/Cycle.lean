/-
The cycle in the drawing of the two-point sphere.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Sketch
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.World
import Canon.Lemmas.DefectTQFT.FRS.Existence.SquareFaces
import Canon.Lemmas.Jordan.ArcChain
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The cycle in the drawing of the two-point sphere

The ribbons in the slice, continued to the middles of the rectangles of the pairs and the edges and
joined there by level segments, form a closed curve.  With the six rectangles it is the shadow of
the drawing, so the faces are planes: the curve cuts the sphere into discs and every rectangle
meets it in finitely many points of its rim.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.cycle`: the closed curve.
* `DefectTQFT.FRS.SphereSketch.box`: a rectangle as a set of the plane.

## Main results

* `DefectTQFT.FRS.SphereSketch.planeFaces_figure`: the rectangles and the ribbons in the slice
  have plane faces in the sphere.
-/

open Set Real Filter Metric
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The middle level of the rectangle of a pair. -/
def pairLevel (b : Bool) : ℝ :=
  poleLevel b - 23 / 40

/-- The middle level of the edge which the ribbon out of a field enters. -/
def edgeLevel (b : Bool) : ℝ :=
  if b then 69 / 40 else 57 / 40

/-- The middle ribbon and the ribbon out of the field, as one path. -/
def path (b : Bool) (Z : ℝ) : ℝ :=
  if Z ≤ poleLevel b + scale then middlePlace b Z else outPlace b Z

/-- The path between the two middle levels. -/
def pathSet (b : Bool) : Set (ℝ × ℝ) :=
  (fun Z => (path b Z, Z)) '' Icc (pairLevel b) (edgeLevel b)

/-- The second ribbon of a pair between the two middle levels. -/
def legSet (b : Bool) : Set (ℝ × ℝ) :=
  (fun Z => (legPlace b Z, Z)) '' Icc (pairLevel b) (edgeLevel (!b))

/-- The segment in the middle of a pair. -/
def pairBar (b : Bool) : Set (ℝ × ℝ) :=
  (fun X => (X, pairLevel b)) '' Icc (stand b + 3 / 4 * scale) (stand b + 5 / 4 * scale)

/-- The segment in the middle of an edge. -/
def edgeBar (b : Bool) : Set (ℝ × ℝ) :=
  (fun X => (X, edgeLevel b)) '' Icc (if b then 2 * scale else 1 / 2) (if b then 2 else 1)

/-- **The cycle of the drawing.** -/
def cycle : Set (ℝ × ℝ) :=
  ⋃ b, pathSet b ∪ legSet b ∪ pairBar b ∪ edgeBar b

/-- A rectangle as a set of the plane. -/
def box (c : Rect) : Set (ℝ × ℝ) :=
  Icc c.sides.1.1 c.sides.1.2 ×ˢ Icc c.sides.2.1 c.sides.2.2

theorem path_of_le {b : Bool} {Z : ℝ} (h : Z ≤ poleLevel b + scale) :
    path b Z = middlePlace b Z :=
  if_pos h

theorem path_of_ge {b : Bool} {Z : ℝ} (h : poleLevel b + scale ≤ Z) : path b Z = outPlace b Z := by
  rcases h.eq_or_lt with rfl | h
  · rw [path_of_le le_rfl, middlePlace_end]
    cases b
    · simp only [outPlace, smoothStep_of_le (show (-(9 / 10) : ℝ) < -(4 / 5) by norm_num)
        (show poleLevel false + scale ≤ -(9 / 10) by norm_num [poleLevel, scale])]
      ring
    · rw [outPlace_north]
  · exact if_neg h.not_ge

theorem continuous_path (b : Bool) : Continuous (path b) := by
  refine Continuous.if_le (contDiff_middlePlace b).continuous (contDiff_outPlace b).continuous
    continuous_id continuous_const fun Z hZ => ?_
  rw [← path_of_le (b := b) (Z := Z) hZ.le, path_of_ge hZ.ge]

theorem path_south_of_ge {Z : ℝ} (h : -(4 / 5) ≤ Z) : path false Z = 1 := by
  rw [path_of_ge (by norm_num [poleLevel, scale]; linarith), outPlace_south_of_ge h]

theorem legPlace_south_of_ge {Z : ℝ} (h : -(27 / 20) ≤ Z) : legPlace false Z = 2 := by
  rw [legPlace_of_ge false (by norm_num [poleLevel]; linarith)]
  rfl

theorem path_pairLevel (b : Bool) : path b (pairLevel b) = stand b + 3 / 4 * scale := by
  rw [path_of_le (by norm_num [pairLevel, scale]; linarith),
    middlePlace_of_le b (by rw [pairLevel]; linarith)]

theorem legPlace_pairLevel (b : Bool) : legPlace b (pairLevel b) = stand b + 5 / 4 * scale :=
  legPlace_of_le b (by rw [pairLevel]; linarith)

theorem path_edgeLevel (b : Bool) : path b (edgeLevel b) = if b then 2 * scale else 1 := by
  cases b
  · simpa [edgeLevel] using path_south_of_ge (Z := 57 / 40) (by norm_num)
  · rw [path_of_ge (by norm_num [poleLevel, scale, edgeLevel]), outPlace_north]
    rfl

theorem legPlace_edgeLevel (b : Bool) : legPlace b (edgeLevel (!b)) = legTarget b :=
  legPlace_of_ge b (by cases b <;> norm_num [edgeLevel, poleLevel])

/-- The path runs left of the second ribbon of its pair. -/
theorem path_lt_legPlace (b : Bool) {Z : ℝ} (h1 : pairLevel b ≤ Z) :
    path b Z < legPlace b Z := by
  have hε : scale = 1 / 100 := rfl
  rcases le_or_gt Z (poleLevel b + scale) with hm | hm
  · rw [path_of_le hm]
    rcases le_or_gt Z (poleLevel b - 1 / 5) with hZ | hZ
    · rw [middlePlace_of_le b hZ]
      have := (legPlace_mem b Z).1
      rw [hε] at this ⊢
      linarith
    · have h6 := (Ribbon.middle_ne_leg b (Z := Z) ⟨by simp only [Ribbon.ends]; linarith,
        by simp only [Ribbon.ends]; linarith⟩).2
      simp only [Ribbon.place] at h6
      rw [legPlace_of_ge b (by linarith)]
      cases b <;> norm_num [legTarget, hε] at h6 ⊢ <;> linarith
  · rw [path_of_ge hm.le]
    cases b
    · rw [legPlace_south_of_ge (by norm_num [poleLevel, hε] at hm; linarith)]
      linarith [(outPlace_south_mem Z).2]
    · rw [outPlace_north, legPlace_of_ge true (by linarith)]
      norm_num [legTarget, hε]

/-- The places of the four lines on the levels of the upper half. -/
theorem lines_north {Z : ℝ} (h : pairLevel true ≤ Z) :
    path false Z = 1 ∧ legPlace false Z = 2 ∧ legPlace true Z ≤ 1 / 2 ∧
      path true Z < legPlace true Z ∧ (57 / 40 ≤ Z → path true Z = 2 * scale) := by
  have h' : 17 / 40 ≤ Z := by norm_num [pairLevel, poleLevel] at h; linarith
  refine ⟨path_south_of_ge (by linarith), legPlace_south_of_ge (by linarith), ?_,
    path_lt_legPlace true h, fun h2 => ?_⟩
  · simpa [legTarget] using (legPlace_mem true Z).2
  · rw [path_of_ge (by norm_num [poleLevel, scale]; linarith), outPlace_north]

theorem path_true_lt {Z : ℝ} (h : pairLevel true ≤ Z) : path true Z < 1 := by
  obtain ⟨-, -, h3, h4, -⟩ := lines_north h
  linarith

/-- The two paths are apart. -/
theorem path_inter {b b' : Bool} {q : ℝ × ℝ} (h : q ∈ pathSet b) (h' : q ∈ pathSet b') :
    b = b' := by
  obtain ⟨Z, hZ, rfl⟩ := h
  obtain ⟨Z', hZ', e⟩ := h'
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  cases b <;> cases b' <;> first | rfl | exfalso
  · linarith [(lines_north hZ'.1).1, path_true_lt hZ'.1]
  · linarith [(lines_north hZ.1).1, path_true_lt hZ.1]

/-- The two second ribbons are apart. -/
theorem leg_inter {b b' : Bool} {q : ℝ × ℝ} (h : q ∈ legSet b) (h' : q ∈ legSet b') :
    b = b' := by
  obtain ⟨Z, hZ, rfl⟩ := h
  obtain ⟨Z', hZ', e⟩ := h'
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  cases b <;> cases b' <;> first | rfl | exfalso
  · obtain ⟨-, h2, h3, -, -⟩ := lines_north hZ'.1
    linarith
  · obtain ⟨-, h2, h3, -, -⟩ := lines_north hZ.1
    linarith

theorem path_inter_leg {b b' : Bool} {q : ℝ × ℝ} (h : q ∈ pathSet b) (h' : q ∈ legSet b') :
    False := by
  obtain ⟨Z, hZ, rfl⟩ := h
  obtain ⟨Z', hZ', e⟩ := h'
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  cases b <;> cases b'
  · linarith [path_lt_legPlace false hZ.1]
  · obtain ⟨h1, -, h3, -, -⟩ := lines_north hZ'.1
    linarith
  · linarith [(lines_north hZ.1).2.1, path_true_lt hZ.1]
  · linarith [path_lt_legPlace true hZ'.1]

theorem pairLevel_lt_edgeLevel (b b' : Bool) : pairLevel b < edgeLevel b' := by
  cases b <;> cases b' <;> norm_num [pairLevel, edgeLevel, poleLevel]

theorem pairBar_inter_edgeBar {b b' : Bool} {q : ℝ × ℝ} (h : q ∈ pairBar b)
    (h' : q ∈ edgeBar b') : False := by
  obtain ⟨X, -, rfl⟩ := h
  obtain ⟨X', -, e⟩ := h'
  linarith [(Prod.mk.inj e).2, pairLevel_lt_edgeLevel b b']

theorem pairBar_inter {b b' : Bool} {q : ℝ × ℝ} (h : q ∈ pairBar b) (h' : q ∈ pairBar b') :
    b = b' := by
  obtain ⟨X, -, rfl⟩ := h
  obtain ⟨X', -, e⟩ := h'
  have := (Prod.mk.inj e).2
  cases b <;> cases b' <;> first | rfl | norm_num [pairLevel, poleLevel] at this

theorem edgeBar_inter {b b' : Bool} {q : ℝ × ℝ} (h : q ∈ edgeBar b) (h' : q ∈ edgeBar b') :
    b = b' := by
  obtain ⟨X, -, rfl⟩ := h
  obtain ⟨X', -, e⟩ := h'
  have := (Prod.mk.inj e).2
  cases b <;> cases b' <;> first | rfl | norm_num [edgeLevel] at this

theorem path_inter_pairBar {b b' : Bool} {q : ℝ × ℝ} (h : q ∈ pathSet b)
    (h' : q ∈ pairBar b') : b = b' ∧ q = (path b (pairLevel b), pairLevel b) := by
  obtain ⟨Z, hZ, rfl⟩ := h
  obtain ⟨X, hX, e⟩ := h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  cases b <;> cases b' <;> first | exact ⟨rfl, rfl⟩ | exfalso
  · rw [path_south_of_ge (by norm_num [pairLevel, poleLevel])] at hX
    norm_num [stand, scale] at hX
  · norm_num [pairLevel, poleLevel] at hZ

theorem leg_inter_pairBar {b b' : Bool} {q : ℝ × ℝ} (h : q ∈ legSet b)
    (h' : q ∈ pairBar b') : b = b' ∧ q = (legPlace b (pairLevel b), pairLevel b) := by
  obtain ⟨Z, hZ, rfl⟩ := h
  obtain ⟨X, hX, e⟩ := h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  cases b <;> cases b' <;> first | exact ⟨rfl, rfl⟩ | exfalso
  · rw [legPlace_south_of_ge (by norm_num [pairLevel, poleLevel])] at hX
    norm_num [stand, scale] at hX
  · norm_num [pairLevel, poleLevel] at hZ

theorem path_inter_edgeBar {b b' : Bool} {q : ℝ × ℝ} (h : q ∈ pathSet b)
    (h' : q ∈ edgeBar b') : b = b' ∧ q = (path b (edgeLevel b), edgeLevel b) := by
  obtain ⟨Z, hZ, rfl⟩ := h
  obtain ⟨X, hX, e⟩ := h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  cases b <;> cases b' <;> first | exact ⟨rfl, rfl⟩ | exfalso
  · norm_num [edgeLevel] at hZ
  · rw [(lines_north hZ.1).2.2.2.2 (by norm_num [edgeLevel])] at hX
    norm_num [scale] at hX

theorem leg_inter_edgeBar {b b' : Bool} {q : ℝ × ℝ} (h : q ∈ legSet b)
    (h' : q ∈ edgeBar b') : b' = !b ∧ q = (legPlace b (edgeLevel !b), edgeLevel !b) := by
  obtain ⟨Z, hZ, rfl⟩ := h
  obtain ⟨X, hX, e⟩ := h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  cases b <;> cases b' <;> first | exact ⟨rfl, rfl⟩ | exfalso
  · rw [legPlace_south_of_ge (by norm_num [edgeLevel])] at hX
    norm_num at hX
  · norm_num [edgeLevel] at hZ

/-- A graph over an interval of levels is an arc. -/
theorem isArc_graph {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    Jordan.IsArc ((fun Z => (f Z, Z)) '' Icc a b) (f a, a) (f b, b) :=
  Jordan.IsArc.of_Icc hab (hf.prodMk continuous_id).continuousOn fun _ _ _ _ e =>
    congrArg Prod.snd e

/-- A level segment is an arc. -/
theorem isArc_level (c : ℝ) {a b : ℝ} (hab : a < b) :
    Jordan.IsArc ((fun X => (X, c)) '' Icc a b) (a, c) (b, c) :=
  Jordan.IsArc.of_Icc hab (Continuous.prodMk_left c).continuousOn fun _ _ _ _ e =>
    congrArg Prod.fst e

theorem isArc_pathSet (b : Bool) : Jordan.IsArc (pathSet b)
    (path b (pairLevel b), pairLevel b) (path b (edgeLevel b), edgeLevel b) :=
  isArc_graph (continuous_path b) (pairLevel_lt_edgeLevel b b)

theorem isArc_legSet (b : Bool) : Jordan.IsArc (legSet b)
    (legPlace b (pairLevel b), pairLevel b) (legPlace b (edgeLevel !b), edgeLevel !b) :=
  isArc_graph (contDiff_legPlace b).continuous (pairLevel_lt_edgeLevel b !b)

theorem isArc_pairBar (b : Bool) : Jordan.IsArc (pairBar b)
    (path b (pairLevel b), pairLevel b) (legPlace b (pairLevel b), pairLevel b) := by
  rw [path_pairLevel, legPlace_pairLevel]
  exact isArc_level _ (by linarith [scale_pos])

theorem isArc_edgeBar_true : Jordan.IsArc (edgeBar true)
    (path true (edgeLevel true), edgeLevel true)
    (legPlace false (edgeLevel true), edgeLevel true) := by
  rw [path_edgeLevel, show edgeLevel true = edgeLevel !false from rfl, legPlace_edgeLevel]
  simpa [legTarget, edgeBar] using isArc_level (edgeLevel true)
    (show 2 * scale < 2 by norm_num [scale])

theorem isArc_edgeBar_false : Jordan.IsArc (edgeBar false)
    (legPlace true (edgeLevel false), edgeLevel false)
    (path false (edgeLevel false), edgeLevel false) := by
  rw [path_edgeLevel, show edgeLevel false = edgeLevel !true from rfl, legPlace_edgeLevel]
  simpa [legTarget, edgeBar] using isArc_level (edgeLevel false)
    (show (1 : ℝ) / 2 < 1 by norm_num)

/-- All pieces of the cycle but the middle of the inner edge form an arc. -/
theorem exists_isArc_cycle : ∃ L, Jordan.IsArc L (path false (edgeLevel false), edgeLevel false)
    (legPlace true (edgeLevel false), edgeLevel false) ∧ cycle = L ∪ edgeBar false ∧
    L ∩ edgeBar false ⊆ {(path false (edgeLevel false), edgeLevel false),
      (legPlace true (edgeLevel false), edgeLevel false)} := by
  have j : ∀ {A B : Set (ℝ × ℝ)} {x y z : ℝ × ℝ}, Jordan.IsArc A x y → Jordan.IsArc B y z →
      (∀ q ∈ A, q ∈ B → q = y) → Jordan.IsArc (A ∪ B) x z := fun hA hB h =>
    hA.union hB (Subset.antisymm (fun q hq => h q hq.1 hq.2)
      (singleton_subset_iff.2 ⟨hA.right_mem, hB.left_mem⟩))
  have h1 := j (isArc_pathSet false).symm (isArc_pairBar false) fun q h h' =>
    (path_inter_pairBar h h').2
  have h2 := j h1 (isArc_legSet false) fun q h h' => by
    rcases h with h | h
    exacts [(path_inter_leg h h').elim, (leg_inter_pairBar h' h).2]
  have h3 := j h2 isArc_edgeBar_true.symm fun q h h' => by
    rcases h with (h | h) | h
    exacts [Bool.noConfusion (path_inter_edgeBar h h').1, (pairBar_inter_edgeBar h h').elim,
      (leg_inter_edgeBar h h').2]
  have h4 := j h3 (isArc_pathSet true).symm fun q h h' => by
    rcases h with ((h | h) | h) | h
    exacts [Bool.noConfusion (path_inter h h'), Bool.noConfusion (path_inter_pairBar h' h).1,
      (path_inter_leg h' h).elim, (path_inter_edgeBar h' h).2]
  have h5 := j h4 (isArc_pairBar true) fun q h h' => by
    rcases h with (((h | h) | h) | h) | h
    exacts [Bool.noConfusion (path_inter_pairBar h h').1, Bool.noConfusion (pairBar_inter h h'),
      Bool.noConfusion (leg_inter_pairBar h h').1, (pairBar_inter_edgeBar h' h).elim,
      (path_inter_pairBar h h').2]
  have h6 := j h5 (isArc_legSet true) fun q h h' => by
    rcases h with ((((h | h) | h) | h) | h) | h
    exacts [(path_inter_leg h h').elim, Bool.noConfusion (leg_inter_pairBar h' h).1,
      Bool.noConfusion (leg_inter h h'), Bool.noConfusion (leg_inter_edgeBar h' h).1,
      (path_inter_leg h h').elim, (leg_inter_pairBar h' h).2]
  refine ⟨_, h6, ?_, ?_⟩
  · ext q
    simp only [cycle, mem_iUnion, mem_union, Bool.exists_bool]
    tauto
  · rintro q ⟨h, h'⟩
    rcases h with (((((h | h) | h) | h) | h) | h) | h
    exacts [Or.inl (path_inter_edgeBar h h').2, (pairBar_inter_edgeBar h h').elim,
      Bool.noConfusion (leg_inter_edgeBar h h').1, Bool.noConfusion (edgeBar_inter h h'),
      Bool.noConfusion (path_inter_edgeBar h h').1, (pairBar_inter_edgeBar h h').elim,
      Or.inr (leg_inter_edgeBar h h').2]

/-- Off a point the sphere is a plane. -/
theorem planeFaces_point (p : RoundSheets.Sheet) :
    ∀ x ∉ ({p} : Set RoundSheets.Sheet),
      Nonempty (connectedComponentIn ({p} : Set RoundSheets.Sheet)ᶜ x ≃ₜ ℝ × ℝ) := by
  intro x hx
  set q : S2 := RoundSheets.toSheet.symm p with hq
  let e := stereographic' 2 q
  have hs : e.source = RoundSheets.toSheet ⁻¹' ({p} : Set RoundSheets.Sheet)ᶜ := by
    refine (stereographic'_source q).trans ?_
    ext y
    exact not_congr ⟨fun h => mem_singleton_iff.2 ((congrArg RoundSheets.toSheet
        (mem_singleton_iff.1 h)).trans (RoundSheets.toSheet.apply_symm_apply p)),
      fun h => mem_singleton_iff.2 ((RoundSheets.toSheet.symm_apply_apply y).symm.trans
        (congrArg RoundSheets.toSheet.symm (mem_singleton_iff.1 h)))⟩
  let E : EuclideanSpace ℝ (Fin 2) ≃ₜ (({p} : Set RoundSheets.Sheet)ᶜ : Set RoundSheets.Sheet) :=
    (Homeomorph.Set.univ _).symm.trans ((Homeomorph.setCongr
      (stereographic'_target q).symm).trans (e.toHomeomorphSourceTarget.symm.trans
        ((Homeomorph.setCongr hs).trans
          (RoundSheets.toSheet.toHomeomorph.sets rfl))))
  have hc : IsPreconnected (({p} : Set RoundSheets.Sheet)ᶜ) := by
    have := isPreconnected_range (continuous_subtype_val.comp E.continuous)
    rwa [range_comp, E.surjective.range_eq, image_univ, Subtype.range_coe] at this
  rw [hc.connectedComponentIn hx]
  exact ⟨E.symm.trans ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
    (Homeomorph.piFinTwo fun _ => ℝ))⟩

/-- **The cycle cuts the sphere into discs.** -/
theorem planeFaces_cycle : ∀ x ∉ worldPt '' cycle,
    Nonempty (connectedComponentIn (worldPt '' cycle)ᶜ x ≃ₜ ℝ × ℝ) := by
  obtain ⟨L, hL, hcyc, hmeet⟩ := exists_isArc_cycle
  obtain ⟨γ, hγc, hγi, rfl, hγ0, hγ1⟩ := hL
  obtain ⟨δ, hδc, hδi, hδimg, hδ0, hδ1⟩ := isArc_edgeBar_false
  set p := worldPt (γ 0) with hp
  set α := fun t : ℝ => if t ≤ 1 then γ t else δ (t - 1) with hα
  have hm : MapsTo (fun t : ℝ => t - 1) (Icc 1 2) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hr : ∀ t ∈ Icc (1 : ℝ) 2, α t = δ (t - 1) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · simp only [hα, le_refl, if_true, sub_self, hγ1, hδ0]
    · exact if_neg h.not_ge
  have hαc : ContinuousOn α (Icc 0 2) := by
    rw [← Icc_union_Icc_eq_Icc zero_le_one one_le_two]
    exact (hγc.congr fun t ht => if_pos ht.2).union_of_isClosed
      ((hδc.comp (continuous_id.sub continuous_const).continuousOn hm).congr hr) isClosed_Icc
      isClosed_Icc
  have himg : α '' Icc 0 2 = cycle := by
    rw [hcyc, ← hδimg, ← Icc_union_Icc_eq_Icc zero_le_one one_le_two, image_union]
    congr 1
    · exact image_congr fun t ht => if_pos ht.2
    · rw [image_congr hr, ← image_image δ (fun t : ℝ => t - 1)]
      congr 1
      rw [image_sub_const_Icc]
      norm_num
  have hinj : InjOn α (Ioo 0 2) := by
    have key : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioo (1 : ℝ) 2, γ s ≠ δ (t - 1) := by
      intro s hs t ht e
      have ht' : t - 1 ∈ Icc (0 : ℝ) 1 := hm ⟨ht.1.le, ht.2.le⟩
      rcases hmeet ⟨mem_image_of_mem γ (Ioc_subset_Icc_self hs),
        hδimg ▸ e ▸ mem_image_of_mem δ ht'⟩ with h | h
      · rw [← hγ0] at h
        linarith [hγi (Ioc_subset_Icc_self hs) (left_mem_Icc.2 zero_le_one) h, hs.1]
      · rw [mem_singleton_iff, e, ← hδ0] at h
        linarith [hδi ht' (left_mem_Icc.2 zero_le_one) h, ht.1]
    intro s hs t ht e
    simp only [hα] at e
    split_ifs at e with h h' h'
    · exact hγi ⟨hs.1.le, h⟩ ⟨ht.1.le, h'⟩ e
    · exact absurd e (key s ⟨hs.1, h⟩ t ⟨not_le.1 h', ht.2⟩)
    · exact absurd e.symm (key t ⟨ht.1, h'⟩ s ⟨not_le.1 h, hs.2⟩)
    · linarith [hδi (hm ⟨(not_le.1 h).le, hs.2.le⟩) (hm ⟨(not_le.1 h').le, ht.2.le⟩) e]
  have h0 : worldPt (α 0) = p := by simp [hα, hp]
  have h2 : worldPt (α 2) = p := by
    rw [hr 2 (right_mem_Icc.2 one_le_two), show (2 : ℝ) - 1 = 1 by norm_num, hδ1, hp, hγ0]
  have hfin : (Ioo (0 : ℝ) 2 ∩ (worldPt ∘ α) ⁻¹' {p}).Finite := by
    refine Set.Finite.of_finite_image (f := worldPt ∘ α) ((finite_singleton p).subset ?_)
      ((worldPt_injective.comp_injOn hinj).mono inter_subset_left)
    rintro _ ⟨t, ht, rfl⟩
    exact ht.2
  have h := Net.planeFaces_union_arc (planeFaces_point p) two_pos
    (contMDiff_worldPt.continuous.comp_continuousOn hαc) (worldPt_injective.comp_injOn hinj)
    h0 h2 hfin
  rw [image_comp, himg] at h
  have hp' : p ∈ worldPt '' cycle := himg ▸ ⟨α 0, mem_image_of_mem α
    (left_mem_Icc.2 two_pos.le), h0⟩
  rwa [union_eq_right.2 (singleton_subset_iff.2 hp')] at h

/-- The plane of the drawing is open in the sphere. -/
theorem isOpenMap_worldPt : IsOpenMap worldPt := by
  intro U hU
  have hV : IsOpen (planeTilt '' U) := by
    have : planeTilt '' U = (fun w : ℝ × ℝ => (w.1, w.2 + tilt * w.1)) ⁻¹' U := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [planeTilt_apply] using hu
      · exact fun hw => ⟨_, hw, by simp [planeTilt_apply]⟩
    rw [this]
    exact hU.preimage (by fun_prop)
  have hP : IsOpen {p : S2 | 0 < 1 + (spherePos p).1} :=
    isOpen_lt continuous_const (continuous_const.add contMDiff_spherePos.continuous.fst)
  have himg : planePt '' (planeTilt '' U) =
      {p | 0 < 1 + (spherePos p).1} ∩ planeCoord ⁻¹' (planeTilt '' U) := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨one_add_spherePos_planePt_pos w, by rwa [mem_preimage, planeCoord_planePt]⟩
    · exact fun hp => ⟨_, hp.2, planePt_planeCoord hp.1⟩
  have h : IsOpen (planePt '' (planeTilt '' U)) := by
    rw [himg]
    exact ContinuousOn.isOpen_inter_preimage
      (fun p hp => (contMDiffAt_planeCoord hp).continuousAt.continuousWithinAt) hP hV
  rw [image_image] at h
  show IsOpen ((fun q => RoundSheets.toSheet (planePt (planeTilt q))) '' U)
  rw [← image_image RoundSheets.toSheet (fun q => planePt (planeTilt q))]
  exact RoundSheets.toSheet.toHomeomorph.isOpenMap _ h

/-- The band of levels of a rectangle determines it. -/
theorem Rect.eq_of_level {c c' : Rect} {Z : ℝ} (h : Z ∈ Icc c.sides.2.1 c.sides.2.2)
    (h' : Z ∈ Icc c'.sides.2.1 c'.sides.2.2) : c = c' := by
  by_contra hne
  rcases Rect.sides_disjoint hne with hh | hh <;> linarith [h.1, h.2, h'.1, h'.2]

/-- A ribbon in the band of a rectangle is off its sides. -/
theorem Rect.place_mem_Ioo (r : Ribbon) (c : Rect) {Z : ℝ} (hr : Z ∈ Icc r.ends.1 r.ends.2)
    (hc : Z ∈ Icc c.sides.2.1 c.sides.2.2) (hX : r.place Z ∈ Icc c.sides.1.1 c.sides.1.2) :
    r.place Z ∈ Ioo c.sides.1.1 c.sides.1.2 := by
  rcases Rect.avoid r c hr hc hX with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
  · obtain ⟨e, h⟩ := c.finish_below r hm
    rwa [e]
  · obtain ⟨e, h⟩ := c.start_above r hm
    rwa [e]

theorem path_mem_Ioo (b : Bool) {c : Rect} {Z : ℝ} (hZ : Z ∈ Icc (pairLevel b) (edgeLevel b))
    (hc : Z ∈ Icc c.sides.2.1 c.sides.2.2) (hX : path b Z ∈ Icc c.sides.1.1 c.sides.1.2) :
    path b Z ∈ Ioo c.sides.1.1 c.sides.1.2 := by
  have hε : scale = 1 / 100 := rfl
  rcases le_or_gt Z (poleLevel b + scale) with hm | hm
  · rw [path_of_le hm] at hX ⊢
    rcases le_or_gt (poleLevel b - 11 / 20) Z with h | h
    · exact Rect.place_mem_Ioo (.middle b) c ⟨h, hm⟩ hc hX
    · obtain rfl : c = .pair b := Rect.eq_of_level hc
        ⟨by simp only [Rect.sides]
            linarith [hZ.1, show pairLevel b = poleLevel b - 23 / 40 from rfl],
          by simp only [Rect.sides]; linarith⟩
      rw [middlePlace_of_le b (by linarith)]
      simp only [Rect.sides, hε]
      constructor <;> linarith
  · rw [path_of_ge hm.le] at hX ⊢
    rcases lt_or_ge Z (poleLevel b + 2 * scale) with h | h
    · obtain rfl : c = .field b := Rect.eq_of_level hc ⟨hm.le, h.le⟩
      have : outPlace b Z = 2 * scale := by
        cases b
        · simp only [poleLevel, Bool.false_eq_true, if_false, hε] at h
          simp only [outPlace, smoothStep_of_le (show (-(9 / 10) : ℝ) < -(4 / 5) by norm_num)
            (show Z ≤ -(9 / 10) by linarith)]
          ring
        · rw [outPlace_north]
      rw [this]
      simp only [Rect.sides, hε]
      constructor <;> norm_num
    · rcases le_or_gt Z (if b then 17 / 10 else 7 / 5) with h' | h'
      · exact Rect.place_mem_Ioo (.out b) c ⟨h, h'⟩ hc hX
      · cases b
        · simp only [edgeLevel, Bool.false_eq_true, if_false, mem_Icc] at hZ h'
          obtain rfl : c = .edge true := Rect.eq_of_level hc
            ⟨by simp only [Rect.sides]; linarith, by simp only [Rect.sides]; linarith [hZ.2]⟩
          rw [outPlace_south_of_ge (by linarith)]
          norm_num [Rect.sides]
        · simp only [edgeLevel, if_true, mem_Icc] at hZ h'
          obtain rfl : c = .edge false := Rect.eq_of_level hc
            ⟨by simp only [Rect.sides]; linarith, by simp only [Rect.sides]; linarith [hZ.2]⟩
          rw [outPlace_north, hε]
          norm_num [Rect.sides]

theorem legPlace_mem_Ioo (b : Bool) {c : Rect} {Z : ℝ}
    (hZ : Z ∈ Icc (pairLevel b) (edgeLevel !b))
    (hc : Z ∈ Icc c.sides.2.1 c.sides.2.2) (hX : legPlace b Z ∈ Icc c.sides.1.1 c.sides.1.2) :
    legPlace b Z ∈ Ioo c.sides.1.1 c.sides.1.2 := by
  have hε : scale = 1 / 100 := rfl
  rcases lt_or_ge Z (poleLevel b - 11 / 20) with h | h
  · obtain rfl : c = .pair b := Rect.eq_of_level hc
      ⟨by simp only [Rect.sides]
          linarith [hZ.1, show pairLevel b = poleLevel b - 23 / 40 from rfl],
        by simp only [Rect.sides]; linarith⟩
    rw [legPlace_of_le b (by linarith)]
    simp only [Rect.sides, hε]
    constructor <;> linarith
  rcases le_or_gt Z (if b then 7 / 5 else 17 / 10) with h' | h'
  · exact Rect.place_mem_Ioo (.leg b) c ⟨h, h'⟩ hc hX
  · cases b
    · simp only [edgeLevel, Bool.not_false, Bool.false_eq_true, if_false, if_true, mem_Icc] at hZ h'
      obtain rfl : c = .edge false := Rect.eq_of_level hc
        ⟨by simp only [Rect.sides]; linarith, by simp only [Rect.sides]; linarith [hZ.2]⟩
      rw [legPlace_south_of_ge (by linarith)]
      norm_num [Rect.sides]
    · simp only [edgeLevel, Bool.not_true, Bool.false_eq_true, if_false, if_true, mem_Icc] at hZ h'
      obtain rfl : c = .edge true := Rect.eq_of_level hc
        ⟨by simp only [Rect.sides]; linarith, by simp only [Rect.sides]; linarith [hZ.2]⟩
      rw [legPlace_of_ge true (by norm_num [poleLevel]; linarith)]
      norm_num [Rect.sides, legTarget]

theorem level_ne_base (b : Bool) (c : Rect) :
    (pairLevel b ≠ c.sides.2.1 ∧ pairLevel b ≠ c.sides.2.2) ∧
      edgeLevel b ≠ c.sides.2.1 ∧ edgeLevel b ≠ c.sides.2.2 := by
  rcases c with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;> cases b <;>
    norm_num [pairLevel, edgeLevel, poleLevel, Rect.sides, scale]

/-- The rim of a rectangle. -/
def rim (c : Rect) : Set (ℝ × ℝ) :=
  {q ∈ box c | q.1 = c.sides.1.1 ∨ q.1 = c.sides.1.2 ∨ q.2 = c.sides.2.1 ∨ q.2 = c.sides.2.2}

/-- **The cycle meets the rim of a rectangle in finitely many points.** -/
theorem finite_cycle_inter_rim (c : Rect) : (cycle ∩ rim c).Finite := by
  set E : Set ℝ := {c.sides.2.1, c.sides.2.2}
  have hE : E.Finite := Set.toFinite _
  have hS : ({c.sides.1.1, c.sides.1.2} : Set ℝ).Finite := Set.toFinite _
  refine ((finite_iUnion fun b : Bool => ((hE.image fun Z => (path b Z, Z)).union
    (hE.image fun Z => (legPlace b Z, Z))).union ((hS.prod (finite_singleton (pairLevel b))).union
      (hS.prod (finite_singleton (edgeLevel b)))))).subset ?_
  rintro ⟨X, Z⟩ ⟨hq, ⟨hX, hZ⟩, hside⟩
  obtain ⟨b, hq⟩ := mem_iUnion.1 hq
  refine mem_iUnion.2 ⟨b, ?_⟩
  rcases hq with ((⟨Z', hZ', e⟩ | ⟨Z', hZ', e⟩) | ⟨X', -, e⟩) | ⟨X', -, e⟩ <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  · have := path_mem_Ioo b hZ' hZ hX
    refine Or.inl (Or.inl ⟨Z', ?_, rfl⟩)
    rcases hside with h | h | h | h <;> first
      | (exfalso; linarith [this.1, this.2, h])
      | exact Or.inl h
      | exact Or.inr h
  · have := legPlace_mem_Ioo b hZ' hZ hX
    refine Or.inl (Or.inr ⟨Z', ?_, rfl⟩)
    rcases hside with h | h | h | h <;> first
      | (exfalso; linarith [this.1, this.2, h])
      | exact Or.inl h
      | exact Or.inr h
  · refine Or.inr (Or.inl ⟨?_, rfl⟩)
    rcases hside with h | h | h | h
    exacts [Or.inl h, Or.inr h, absurd h (level_ne_base b c).1.1,
      absurd h (level_ne_base b c).1.2]
  · refine Or.inr (Or.inr ⟨?_, rfl⟩)
    rcases hside with h | h | h | h
    exacts [Or.inl h, Or.inr h, absurd h (level_ne_base b c).2.1,
      absurd h (level_ne_base b c).2.2]

theorem nonempty_cycle_inter_rim {c : Rect} (hc : ∀ u, c ≠ .cap u) :
    (cycle ∩ rim c).Nonempty := by
  have hε : scale = 1 / 100 := rfl
  rcases c with ⟨u⟩ | ⟨b⟩ | ⟨b⟩ | ⟨i⟩
  · exact absurd rfl (hc u)
  · refine ⟨_, mem_iUnion.2 ⟨b, .inl (.inl (.inl ⟨poleLevel b - 11 / 20, ?_, rfl⟩))⟩,
      ?_, .inr (.inr (.inr rfl))⟩
    · cases b <;> norm_num [pairLevel, edgeLevel, poleLevel]
    · simp only [box, Rect.sides, mem_prod, mem_Icc,
        path_of_le (b := b) (show poleLevel b - 11 / 20 ≤ poleLevel b + scale by
          linarith [scale_pos]),
        middlePlace_of_le b (show poleLevel b - 11 / 20 ≤ poleLevel b - 1 / 5 by linarith), hε]
      constructor <;> constructor <;> linarith
  · refine ⟨_, mem_iUnion.2 ⟨b, .inl (.inl (.inl ⟨poleLevel b + scale, ?_, rfl⟩))⟩,
      ?_, .inr (.inr (.inl rfl))⟩
    · cases b <;> norm_num [pairLevel, edgeLevel, poleLevel, hε]
    · simp only [box, Rect.sides, mem_prod, mem_Icc, path_of_le le_rfl, middlePlace_end]
      simp only [hε]
      constructor <;> constructor <;> linarith
  · refine ⟨_, mem_iUnion.2 ⟨!i, .inl (.inl (.inl ⟨(Rect.edge i).sides.2.1, ?_, rfl⟩))⟩,
      ?_, .inr (.inr (.inl rfl))⟩
    · cases i <;> norm_num [pairLevel, edgeLevel, poleLevel, Rect.sides]
    · cases i
      · simp only [box, Rect.sides, mem_prod, mem_Icc, Bool.not_false,
          (lines_north (Z := 17 / 10) (by norm_num [pairLevel, poleLevel])).2.2.2.2 (by norm_num)]
        norm_num [hε]
      · simp only [box, Rect.sides, mem_prod, mem_Icc, Bool.not_true,
          path_south_of_ge (Z := 7 / 5) (by norm_num)]
        norm_num

theorem Rect.square_image (c : Rect) (f : ℝ × ℝ → ℝ × ℝ)
    (hf : ∀ q, f q = (c.sides.1.1 + (c.sides.1.2 - c.sides.1.1) * q.1,
      c.sides.2.1 + (c.sides.2.2 - c.sides.2.1) * q.2)) :
    f '' RibbonGraphB.unitSquare = box c ∧
      f '' sphere Net.squareCentre (1 / 2) ⊆ rim c ∧ rim c ⊆ f '' sphere Net.squareCentre (1 / 2) ∧
      IsOpen (f '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
  obtain ⟨-, hw, -, hh⟩ := c.sides_mem
  have hW : 0 < c.sides.1.2 - c.sides.1.1 := sub_pos.2 hw
  have hH : 0 < c.sides.2.2 - c.sides.2.1 := sub_pos.2 hh
  set g := fun p : ℝ × ℝ => ((p.1 - c.sides.1.1) / (c.sides.1.2 - c.sides.1.1),
    (p.2 - c.sides.2.1) / (c.sides.2.2 - c.sides.2.1))
  have hgf : ∀ q, g (f q) = q := fun q => by
    rw [hf]
    ext <;> simp [g, hW.ne', hH.ne']
  have hfg : ∀ p, f (g p) = p := fun p => by
    rw [hf]
    ext <;> simp [g, mul_div_cancel₀ _ hW.ne', mul_div_cancel₀ _ hH.ne']
  have himg : ∀ S : Set (ℝ × ℝ), f '' S = g ⁻¹' S := fun S =>
    congrFun (image_eq_preimage_of_inverse hgf hfg) S
  have hsph : ∀ q : ℝ × ℝ, q ∈ sphere Net.squareCentre (1 / 2) ↔
      q ∈ RibbonGraphB.unitSquare ∧ (q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1) := fun q => by
    rw [← closedBall_sdiff_ball, Net.closedBall_squareCentre, Net.ball_squareCentre, Set.mem_sdiff]
    simp only [RibbonGraphB.unitSquare, mem_prod, mem_Icc, mem_Ioo, not_and, not_lt]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c, d⟩, h⟩
      refine ⟨⟨⟨a, b⟩, c, d⟩, ?_⟩
      rcases a.eq_or_lt with e | e
      · exact Or.inl e.symm
      rcases b.eq_or_lt with e' | e'
      · exact Or.inr (Or.inl e')
      rcases c.eq_or_lt with e'' | e''
      · exact Or.inr (Or.inr (Or.inl e''.symm))
      exact Or.inr (Or.inr (Or.inr (le_antisymm d (h ⟨e, e'⟩ e''))))
    · rintro ⟨hq, e | e | e | e⟩ <;> refine ⟨hq, fun h h' => ?_⟩ <;> linarith [h.1, h.2]
  have hbox : ∀ p, g p ∈ RibbonGraphB.unitSquare ↔ p ∈ box c := fun p => by
    simp only [g, RibbonGraphB.unitSquare, box, mem_prod, mem_Icc, le_div_iff₀ hW,
      div_le_iff₀ hW, le_div_iff₀ hH, div_le_iff₀ hH]
    constructor <;> intro h <;> obtain ⟨⟨a, b⟩, c', d⟩ := h <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hrim : ∀ p, g p ∈ sphere Net.squareCentre (1 / 2) ↔ p ∈ rim c := fun p => by
    rw [hsph, hbox]
    refine and_congr_right fun _ => ?_
    simp only [g, div_eq_zero_iff, hW.ne', hH.ne', or_false, div_eq_one_iff_eq hW.ne',
      div_eq_one_iff_eq hH.ne', sub_eq_zero, sub_left_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [himg]
    exact Set.ext hbox
  · rw [himg]
    exact fun p hp => (hrim p).1 hp
  · rw [himg]
    exact fun p hp => (hrim p).2 hp
  · rw [himg]
    exact (isOpen_Ioo.prod isOpen_Ioo).preimage (by fun_prop)

/-- **The cycle with the rectangles cuts the sphere into discs.** -/
theorem planeFaces_boxes (s : Finset Rect) (hs : ∀ c ∈ s, ∀ u, c ≠ .cap u) :
    ∀ x ∉ worldPt '' (cycle ∪ ⋃ c ∈ s, box c), Nonempty
      (connectedComponentIn (worldPt '' (cycle ∪ ⋃ c ∈ s, box c))ᶜ x ≃ₜ ℝ × ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show (cycle ∪ ⋃ c ∈ (∅ : Finset Rect), box c) = cycle by simp]
    exact planeFaces_cycle
  | insert c s hcs ih =>
    have ih' := ih fun d hd => hs d (Finset.mem_insert_of_mem hd)
    set f := fun q : ℝ × ℝ => (c.sides.1.1 + (c.sides.1.2 - c.sides.1.1) * q.1,
      c.sides.2.1 + (c.sides.2.2 - c.sides.2.1) * q.2) with hf
    obtain ⟨himg, hrim, hrim', hopen⟩ := Rect.square_image c f fun _ => rfl
    obtain ⟨-, hw, -, hh⟩ := c.sides_mem
    have hfi : Function.Injective f := fun q q' h => by
      simp only [hf, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, sub_eq_zero] at h
      exact Prod.ext (h.1.resolve_right hw.ne') (h.2.resolve_right hh.ne')
    have hmeet : (cycle ∪ ⋃ d ∈ s, box d) ∩ rim c = cycle ∩ rim c := by
      refine Subset.antisymm ?_ (inter_subset_inter_left _ subset_union_left)
      rintro q ⟨hq | hq, hr⟩
      · exact ⟨hq, hr⟩
      · obtain ⟨d, hd, hqd⟩ := mem_iUnion₂.1 hq
        exact absurd (Rect.eq_of_level hr.1.2 hqd.2) fun e => hcs (e ▸ hd)
    have hG : worldPt '' (cycle ∪ ⋃ d ∈ s, box d) ∩
        (worldPt ∘ f) '' sphere Net.squareCentre (1 / 2) = worldPt '' (cycle ∩ rim c) := by
      rw [image_comp, ← image_inter worldPt_injective,
        show f '' sphere Net.squareCentre (1 / 2) = rim c from Subset.antisymm hrim hrim', hmeet]
    have h := Net.planeFaces_union_square ih' (g := worldPt ∘ f)
      (contMDiff_worldPt.continuous.comp (by fun_prop : Continuous f)).continuousOn
      (worldPt_injective.comp hfi).injOn (image_comp worldPt f _ ▸ isOpenMap_worldPt _ hopen)
      (hG ▸ (finite_cycle_inter_rim c).image _)
      (hG ▸ (nonempty_cycle_inter_rim (hs c (Finset.mem_insert_self _ _))).image _)
    rw [image_comp, himg, ← image_union] at h
    rwa [Finset.set_biUnion_insert, ← union_assoc, union_comm cycle (box c), union_assoc,
      union_comm (box c)]

/-- The cycle lies in the rectangles and the ribbons of the slice, and they in it. -/
theorem cycle_subset {q : ℝ × ℝ} (hq : q ∈ cycle) :
    (∃ c, (∀ u, c ≠ Rect.cap u) ∧ q ∈ box c) ∨
      ∃ r : Ribbon, (∀ b a, r ≠ .column b a) ∧
        q ∈ (fun Z => (r.place Z, Z)) '' Icc r.ends.1 r.ends.2 := by
  have hε : scale = 1 / 100 := rfl
  obtain ⟨b, hq⟩ := mem_iUnion.1 hq
  rcases hq with ((⟨Z, hZ, rfl⟩ | ⟨Z, hZ, rfl⟩) | ⟨X, hX, rfl⟩) | ⟨X, hX, rfl⟩
  · rcases lt_or_ge Z (poleLevel b - 11 / 20) with h | h
    · refine .inl ⟨.pair b, fun _ => by simp, ?_⟩
      simp only [path_of_le (b := b) (show Z ≤ poleLevel b + scale by linarith [scale_pos]),
        middlePlace_of_le b (show Z ≤ poleLevel b - 1 / 5 by linarith), box, Rect.sides, mem_prod,
        mem_Icc, pairLevel, hε] at hZ ⊢
      constructor <;> constructor <;> linarith [hZ.1]
    rcases le_or_gt Z (poleLevel b + scale) with h' | h'
    · exact .inr ⟨.middle b, fun _ _ => by simp, Z, ⟨h, h'⟩,
        by simp only [Ribbon.place, path_of_le h']⟩
    rcases lt_or_ge Z (poleLevel b + 2 * scale) with h2 | h2
    · refine .inl ⟨.field b, fun _ => by simp, ?_⟩
      have : outPlace b Z = 2 * scale := by
        cases b
        · simp only [poleLevel, Bool.false_eq_true, if_false, hε] at h2
          simp only [outPlace, smoothStep_of_le (show (-(9 / 10) : ℝ) < -(4 / 5) by norm_num)
            (show Z ≤ -(9 / 10) by linarith)]
          ring
        · rw [outPlace_north]
      simp only [path_of_ge h'.le, this, box, Rect.sides, mem_prod, mem_Icc, hε] at h' h2 ⊢
      constructor <;> constructor <;> linarith
    rcases le_or_gt Z (if b then 17 / 10 else 7 / 5) with h3 | h3
    · exact .inr ⟨.out b, fun _ _ => by simp, Z, ⟨h2, h3⟩,
        by simp only [Ribbon.place, path_of_ge h'.le]⟩
    refine .inl ⟨.edge (!b), fun _ => by simp, ?_⟩
    cases b
    · simp only [edgeLevel, Bool.false_eq_true, if_false, mem_Icc] at hZ h3
      simp only [box, Bool.not_false, Rect.sides, mem_prod, mem_Icc,
        path_south_of_ge (show -(4 / 5) ≤ Z by linarith)]
      constructor <;> constructor <;> linarith
    · simp only [edgeLevel, if_true, mem_Icc] at hZ h3
      simp only [box, Bool.not_true, Rect.sides, mem_prod, mem_Icc, path_of_ge h'.le,
        outPlace_north, hε]
      constructor <;> constructor <;> linarith
  · rcases lt_or_ge Z (poleLevel b - 11 / 20) with h | h
    · refine .inl ⟨.pair b, fun _ => by simp, ?_⟩
      simp only [legPlace_of_le b (show Z ≤ poleLevel b - 9 / 20 by linarith), box, Rect.sides,
        mem_prod, mem_Icc, pairLevel, hε] at hZ ⊢
      constructor <;> constructor <;> linarith [hZ.1]
    rcases le_or_gt Z (if b then 7 / 5 else 17 / 10) with h3 | h3
    · exact .inr ⟨.leg b, fun _ _ => by simp, Z, ⟨h, h3⟩, rfl⟩
    refine .inl ⟨.edge b, fun _ => by simp, ?_⟩
    cases b
    · simp only [edgeLevel, Bool.not_false, if_true, Bool.false_eq_true, if_false, mem_Icc] at hZ h3
      simp only [box, Rect.sides, mem_prod, mem_Icc,
        legPlace_south_of_ge (show -(27 / 20) ≤ Z by linarith)]
      constructor <;> constructor <;> linarith
    · simp only [edgeLevel, Bool.not_true, Bool.false_eq_true, if_false, if_true, mem_Icc] at hZ h3
      simp only [box, Rect.sides, mem_prod, mem_Icc,
        legPlace_of_ge true (show poleLevel true - 7 / 20 ≤ Z by
          norm_num [poleLevel]; linarith), legTarget, if_true]
      constructor <;> constructor <;> linarith
  · refine .inl ⟨.pair b, fun _ => by simp, ?_⟩
    simp only [box, Rect.sides, mem_prod, mem_Icc, pairLevel, hε] at hX ⊢
    constructor <;> constructor <;> linarith [hX.1, hX.2]
  · refine .inl ⟨.edge (!b), fun _ => by simp, ?_⟩
    cases b <;>
      norm_num [box, Rect.sides, edgeLevel, hε] at hX ⊢ <;>
      constructor <;> linarith [hX.1, hX.2]

theorem graph_subset_cycle {r : Ribbon} (hr : ∀ b a, r ≠ .column b a) {Z : ℝ}
    (hZ : Z ∈ Icc r.ends.1 r.ends.2) : (r.place Z, Z) ∈ cycle := by
  have hε : scale = 1 / 100 := rfl
  rcases r with ⟨b, a⟩ | b | b | b
  · exact absurd rfl (hr b a)
  · refine mem_iUnion.2 ⟨b, .inl (.inl (.inl ⟨Z, ⟨?_, ?_⟩, ?_⟩))⟩
    · simp only [Ribbon.ends, mem_Icc, pairLevel] at hZ ⊢
      linarith
    · simp only [Ribbon.ends, mem_Icc] at hZ
      cases b <;> norm_num [edgeLevel, poleLevel, hε] at hZ ⊢ <;> linarith
    · simp only [Ribbon.place, path_of_le hZ.2]
  · refine mem_iUnion.2 ⟨b, .inl (.inl (.inr ⟨Z, ⟨?_, ?_⟩, rfl⟩))⟩
    · simp only [Ribbon.ends, mem_Icc, pairLevel] at hZ ⊢
      linarith
    · simp only [Ribbon.ends, mem_Icc] at hZ
      cases b <;> norm_num [edgeLevel] at hZ ⊢ <;> linarith
  · refine mem_iUnion.2 ⟨b, .inl (.inl (.inl ⟨Z, ⟨?_, ?_⟩, ?_⟩))⟩
    · simp only [Ribbon.ends, mem_Icc, pairLevel] at hZ ⊢
      linarith [hZ.1, scale_pos]
    · simp only [Ribbon.ends, mem_Icc] at hZ
      cases b <;> norm_num [edgeLevel] at hZ ⊢ <;> linarith
    · simp only [Ribbon.ends, mem_Icc] at hZ
      simp only [Ribbon.place, path_of_ge (show poleLevel b + scale ≤ Z by linarith [scale_pos])]

/-- The rectangles and the ribbons in the slice. -/
def figure : Set (ℝ × ℝ) :=
  (⋃ c : {c : Rect // ∀ u, c ≠ .cap u}, box c) ∪
    ⋃ r : {r : Ribbon // ∀ b a, r ≠ .column b a},
      (fun Z => (r.1.place Z, Z)) '' Icc r.1.ends.1 r.1.ends.2

/-- **The faces of the drawing of the two-point sphere are planes.** -/
theorem planeFaces_figure : ∀ x ∉ worldPt '' figure,
    Nonempty (connectedComponentIn (worldPt '' figure)ᶜ x ≃ₜ ℝ × ℝ) := by
  classical
  have h := planeFaces_boxes (Finset.univ.filter fun c => ∀ u, c ≠ Rect.cap u)
    fun c hc => (Finset.mem_filter.1 hc).2
  have e : cycle ∪ ⋃ c ∈ Finset.univ.filter (fun c => ∀ u, c ≠ Rect.cap u), box c = figure := by
    refine Subset.antisymm (union_subset (fun q hq => ?_) ?_) (union_subset ?_ ?_)
    · rcases cycle_subset hq with ⟨c, hc, hqc⟩ | ⟨r, hr, hqr⟩
      exacts [.inl (mem_iUnion.2 ⟨⟨c, hc⟩, hqc⟩), .inr (mem_iUnion.2 ⟨⟨r, hr⟩, hqr⟩)]
    · exact iUnion₂_subset fun c hc q hq =>
        .inl (mem_iUnion.2 ⟨⟨c, (Finset.mem_filter.1 hc).2⟩, hq⟩)
    · exact iUnion_subset fun c q hq =>
        .inr (mem_iUnion₂.2 ⟨c.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, c.2⟩, hq⟩)
    · refine iUnion_subset fun r q hq => ?_
      obtain ⟨Z, hZ, rfl⟩ := hq
      exact .inl (graph_subset_cycle r.2 hZ)
  rwa [e] at h

end DefectTQFT.FRS.SphereSketch

end
