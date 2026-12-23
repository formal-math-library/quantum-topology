/-
The circles and charts of a resolved code.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.GluedSquares
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CellModel

/-!
# The circles of a resolved code

A strip of squares is resolved by a crosscut of its first square between the arcs from the
crossings `0` and `k`: the first arc of the strip leaves the lower circles and the crosscut joins
them.  At a kept crossing a small chart sees the old circles, at a deleted one only the upper
circle.

## Main results

* `FloerAnalysis.BDC.IsResolution.mem_resolved_inter`: the crossings that stay.
* `FloerAnalysis.BDC.IsResolution.exists_charts`: the small charts.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode codeMap endColour)

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {γ : ℝ → Y} {t₀ t₁ : ℝ}

/-! ### Smaller charts -/

/-- The chart cut down to the radius `r` and stretched to the unit disc. -/
def shrinkChart (c : OpenPartialHomeomorph S ℂ) {r : ℝ} (hr : 0 < r) :
    OpenPartialHomeomorph S ℂ :=
  (c.trans (OpenPartialHomeomorph.ofSet (ball (0 : ℂ) r) isOpen_ball)).transHomeomorph
    (Homeomorph.mulLeft₀ ((r : ℂ)⁻¹) (inv_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')))

theorem shrinkChart_symm_apply (c : OpenPartialHomeomorph S ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (shrinkChart c hr).symm z = c.symm ((r : ℂ) * z) := by
  simp [shrinkChart]

theorem shrinkChart_target {c : OpenPartialHomeomorph S ℂ} (hc : c.target = ball 0 1) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) : (shrinkChart c hr).target = ball 0 1 := by
  ext z
  simp [shrinkChart, hc, abs_of_pos hr]
  constructor
  · intro hz
    nlinarith [hz.1, hz.2]
  · intro hz
    constructor <;> nlinarith [norm_nonneg z]

/-! ### The resolution -/

/-- The part of the lower circles that is left out: the first arc of the strip between the ends of
the crosscut. -/
def deletedPart (hc : IsDartCode edge circ) (o : Fin m × ZMod 4)
    (arc : Fin m × ZMod 4 → ℝ → Y) (k : ℕ) (t₀ t₁ : ℝ) : Set Y :=
  arc (pos hc o 0) '' Ioc t₀ 1 ∪ (⋃ i ∈ Ico 1 k, arc (pos hc o i) '' Icc 0 1) ∪
    arc (pos hc o k) '' Ico 0 t₁

/-- The lower circles after the resolution. -/
def resolvedLower (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (a : Fin g × Circle → Y)
    (arc : Fin m × ZMod 4 → ℝ → Y) (k : ℕ) (γ : ℝ → Y) (t₀ t₁ : ℝ) : Set Y :=
  range a \ deletedPart hc o arc k t₀ t₁ ∪ γ '' Icc 0 1

/-- All circles after the resolution. -/
def newCircles (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (a b : Fin g × Circle → Y)
    (arc : Fin m × ZMod 4 → ℝ → Y) (k : ℕ) (γ : ℝ → Y) (t₀ t₁ : ℝ) : Set Y :=
  resolvedLower hc o a arc k γ t₀ t₁ ∪ range b

/-- The circles after the resolution without the crossings that stay. -/
def newInner (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (a b : Fin g × Circle → Y)
    (arc : Fin m × ZMod 4 → ℝ → Y) (k : ℕ) (γ : ℝ → Y) (t₀ t₁ : ℝ) (pt : Fin m → Y) : Set Y :=
  newCircles hc o a b arc k γ t₀ t₁ \ pt '' outsideArc hc o k

/-- An end of an arc of the first arc of a strip. -/
def IsFirstArc (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (k : ℕ) (d : Fin m × ZMod 4) :
    Prop :=
  ∃ i ≤ k, d = corner hc o i 0 ∨ d = corner hc o (i + 1) 2

/-- The first arc is made of whole edges. -/
theorem IsFirstArc.flip {d : Fin m × ZMod 4} (hd : IsFirstArc hc o k d) :
    IsFirstArc hc o k (edge d) := by
  obtain ⟨i, hi, rfl | rfl⟩ := hd
  · exact ⟨i, hi, Or.inr (by rw [corner_zero, edge_pos hc o])⟩
  · exact ⟨i, hi, Or.inl (by rw [edge_corner_two hc o, corner_zero])⟩

omit [TopologicalSpace Y] in
/-- The new circles lie on the old ones and the crosscut. -/
theorem resolvedLower_union_subset :
    resolvedLower hc o a arc k γ t₀ t₁ ∪ range b ⊆ range a ∪ range b ∪ γ '' Icc 0 1 := by
  rintro y ((⟨h, -⟩ | h) | h)
  exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]

/-- A crosscut of the first square of a strip from an inner point of the arc at the crossing `0`
to one of the arc at the crossing `k`. -/
structure IsResolution (S : Set Y) (a b : Fin g × Circle → Y) (w : Y)
    (P : Finset (Fin m × ZMod 4)) (pt : Fin m → Y) (c : Fin m → OpenPartialHomeomorph S ℂ)
    (arc : Fin m × ZMod 4 → ℝ → Y) (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (L k N : ℕ)
    (γ : ℝ → Y) (t₀ t₁ : ℝ) : Prop where
  /-- The cells of the code. -/
  cells : CellModel S a b w edge circ P pt c arc
  /-- The strip. -/
  strip : Gadget.IsStrip hc o P L k N
  /-- The basepoint lies in whole regions. -/
  sat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P
  /-- The crosscut is a path. -/
  continuousOn : ContinuousOn γ (Icc 0 1)
  /-- It does not return. -/
  injOn : InjOn γ (Icc 0 1)
  /-- It starts inside the first arc. -/
  mem₀ : t₀ ∈ Ioo (0 : ℝ) 1
  /-- It ends inside the last arc. -/
  mem₁ : t₁ ∈ Ioo (0 : ℝ) 1
  /-- Its start. -/
  zero : γ 0 = arc (pos hc o 0) t₀
  /-- Its end. -/
  one : γ 1 = arc (pos hc o k) t₁
  /-- It runs in the first square. -/
  inner : ∀ t ∈ Ioo (0 : ℝ) 1,
    γ t ∈ cornerRegion (range a ∪ range b) c (corner hc o k 0)

/-- A strip of the resolved diagram from the end `d` to the end `u`, between the corner `d` and
the corner before `u`. -/
structure IsRun (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (a b : Fin g × Circle → Y)
    (arc : Fin m × ZMod 4 → ℝ → Y) (k : ℕ) (γ : ℝ → Y) (t₀ t₁ : ℝ) (pt : Fin m → Y)
    (χ : Fin m → OpenPartialHomeomorph S ℂ) (d u : Fin m × ZMod 4) (h : ℝ → ℝ → Y) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn (uncurry h) (Icc 0 1 ×ˢ Icc 0 1)
  /-- Its bottom starts at the crossing. -/
  zero : h 0 0 = pt d.1
  /-- Its bottom ends at the crossing. -/
  one : h 1 0 = pt u.1
  /-- The inner points of its bottom. -/
  bottom : ∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ newInner hc o a b arc k γ t₀ t₁ pt
  /-- It leaves along the end. -/
  start : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
    h t 0 = (((χ d.1).symm (r * Complex.I ^ d.2.val) : S) : Y)
  /-- It arrives along the end. -/
  finish : ∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
    h t 0 = (((χ u.1).symm (r * Complex.I ^ u.2.val) : S) : Y)
  /-- It starts in the corner. -/
  left : ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (χ d.1) d.2
  /-- It ends in the corner before the end. -/
  right : ∀ s ∈ Ioc (0 : ℝ) 1, h 1 s ∈ cornerSet (χ u.1) (u.2 - 1)
  /-- Its lines lie off the circles. -/
  off : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ S \ newCircles hc o a b arc k γ t₀ t₁

/-- The small charts of a resolution, with the radii of the charts of the code. -/
structure IsSmallCharts (a b : Fin g × Circle → Y) (K : Set (Fin m)) (A' : Set Y) (v : Set Y)
    (c χ : Fin m → OpenPartialHomeomorph S ℂ) : Prop where
  /-- They are charts cut down. -/
  shrink : ∀ p, ∃ (r : ℝ) (hr : 0 < r), r ≤ 1 ∧ χ p = shrinkChart (c p) hr
  /-- They avoid the crosscut. -/
  notMem : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, ((((χ p).symm z : S) : Y)) ∉ v
  /-- At a kept crossing the new circles are the old ones. -/
  kept : ∀ p ∈ K, ∀ z ∈ ball (0 : ℂ) 1,
    ((((χ p).symm z : S) : Y) ∈ A' ↔ (((χ p).symm z : S) : Y) ∈ range a)
  /-- At a deleted crossing there is no new circle of the family. -/
  deleted : ∀ p, p ∉ K → ∀ z ∈ ball (0 : ℂ) 1, ((((χ p).symm z : S) : Y)) ∉ A'

namespace IsResolution

variable (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁)
include R

theorem two_le : 2 ≤ k := by
  have := R.strip.one_le
  have := R.strip.lt_left
  omega

/-- The ends of the first arc are lower. -/
theorem colour_of_isFirstArc {d : Fin m × ZMod 4} (hd : IsFirstArc hc o k d) :
    endColour d = false := by
  obtain ⟨i, -, rfl | rfl⟩ := hd <;> rw [endColour_corner hc o R.strip.colour] <;> rfl

/-- A lower arc at a deleted crossing is in the first arc. -/
theorem isFirstArc_of_notMem {d : Fin m × ZMod 4} (hcol : endColour d = false)
    (hd : d.1 ∉ outsideArc hc o k) : IsFirstArc hc o k d := by
  obtain ⟨i, h1, h2, hi⟩ := not_mem_outsideArc hd
  rcases R.strip.lower_cases hcol hi with e | e
  · exact ⟨i, h2, Or.inl e⟩
  · exact ⟨i - 1, by omega, Or.inr (by rw [e, Nat.sub_add_cancel h1])⟩

/-- The deleted part lies on the first arc, apart from deleted crossings. -/
theorem mem_deletedPart {y : Y} (hy : y ∈ deletedPart hc o arc k t₀ t₁) :
    (∃ d, IsFirstArc hc o k d ∧ ∃ t ∈ Ioo (0 : ℝ) 1, y = arc d t) ∨
      ∃ p ∉ outsideArc hc o k, y = pt p := by
  have C := R.cells
  have h2 := R.two_le
  have hpos : ∀ i ≤ k, IsFirstArc hc o k (pos hc o i) := fun i hi =>
    ⟨i, hi, Or.inl (corner_zero hc o i).symm⟩
  have hzero : ∀ i, 1 ≤ i → i ≤ k → ∃ p ∉ outsideArc hc o k, arc (pos hc o i) 0 = pt p :=
    fun i h1 h2 => ⟨Gadget.pt hc o i, fun hm => hm i h1 h2 rfl, C.arc_zero _⟩
  have hone : ∀ i, i < k → ∃ p ∉ outsideArc hc o k, arc (pos hc o i) 1 = pt p := fun i hi => by
    refine ⟨Gadget.pt hc o (i + 1), fun hm => hm (i + 1) (by omega) (by omega) rfl, ?_⟩
    rw [C.arc_one, edge_pos hc o]
    rfl
  rcases hy with (⟨t, ht, rfl⟩ | hy) | ⟨t, ht, rfl⟩
  · rcases ht.2.eq_or_lt with rfl | h1
    · exact Or.inr (hone 0 (by omega))
    · exact Or.inl ⟨_, hpos 0 (by omega), t, ⟨by linarith [R.mem₀.1, ht.1], h1⟩, rfl⟩
  · simp only [mem_iUnion, exists_prop] at hy
    obtain ⟨i, hi, t, ht, rfl⟩ := hy
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inr (hzero i hi.1 hi.2.le)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact Or.inr (hone i hi.2)
    · exact Or.inl ⟨_, hpos i hi.2.le, t, ⟨h0, h1⟩, rfl⟩
  · rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inr (hzero k (by omega) le_rfl)
    · exact Or.inl ⟨_, hpos k le_rfl, t, ⟨h0, by linarith [R.mem₁.2, ht.2]⟩, rfl⟩

/-- A kept crossing stays. -/
theorem pt_notMem_deletedPart {p : Fin m} (hp : p ∈ outsideArc hc o k) :
    pt p ∉ deletedPart hc o arc k t₀ t₁ := by
  intro h
  rcases R.mem_deletedPart h with ⟨d, -, t, ht, e⟩ | ⟨q, hq, e⟩
  · exact R.cells.arc_notMem d t ht ⟨p, e⟩
  · exact hq (R.cells.readOff.crossings.1 e ▸ hp)

/-- The deleted crossings are in the deleted part. -/
theorem pt_mem_deletedPart {p : Fin m} (hp : p ∉ outsideArc hc o k) :
    pt p ∈ deletedPart hc o arc k t₀ t₁ := by
  obtain ⟨i, h1, h2, rfl⟩ := not_mem_outsideArc hp
  rcases h2.eq_or_lt with rfl | hlt
  · exact Or.inr ⟨0, ⟨le_rfl, R.mem₁.1⟩, R.cells.arc_zero _⟩
  · exact Or.inl (Or.inr (mem_biUnion (show i ∈ Ico 1 k from ⟨h1, hlt⟩)
      ⟨0, left_mem_Icc.2 zero_le_one, R.cells.arc_zero _⟩))

/-- The crosscut meets the circles only in its ends. -/
theorem crosscut_cases {y : Y} (hy : y ∈ γ '' Icc 0 1) :
    y = arc (pos hc o 0) t₀ ∨ y = arc (pos hc o k) t₁ ∨
      (y ∈ cornerRegion (range a ∪ range b) c (corner hc o k 0) ∧
        y ∉ range a ∪ range b) := by
  obtain ⟨t, ht, rfl⟩ := hy
  rcases ht.1.eq_or_lt with rfl | h0
  · exact Or.inl R.zero
  rcases ht.2.eq_or_lt with rfl | h1
  · exact Or.inr (Or.inl R.one)
  · exact Or.inr (Or.inr ⟨R.inner t ⟨h0, h1⟩,
      (connectedComponentIn_subset _ _ (R.inner t ⟨h0, h1⟩)).2⟩)

/-- No crossing is on the crosscut. -/
theorem pt_notMem_crosscut (p : Fin m) : pt p ∉ γ '' Icc 0 1 := by
  intro h
  rcases R.crosscut_cases h with e | e | ⟨-, e⟩
  · exact R.cells.arc_notMem _ t₀ R.mem₀ ⟨p, e⟩
  · exact R.cells.arc_notMem _ t₁ R.mem₁ ⟨p, e⟩
  · exact e (Or.inl ((R.cells.readOff.crossings.2 _).1 ⟨p, rfl⟩).1)

/-- The crosscut avoids the upper circles. -/
theorem crosscut_notMem_upper {y : Y} (hy : y ∈ γ '' Icc 0 1) : y ∉ range b := by
  have hlow : ∀ i, endColour (pos hc o i) = false := fun i =>
    (colour_pos hc o i).trans R.strip.colour
  rcases R.crosscut_cases hy with rfl | rfl | ⟨-, e⟩
  · have := R.cells.arc_notMem_other (d := pos hc o 0) R.mem₀
    rwa [hlow] at this
  · have := R.cells.arc_notMem_other (d := pos hc o k) R.mem₁
    rwa [hlow] at this
  · exact fun h => e (Or.inr h)

/-- An arc outside the first arc avoids the crosscut. -/
theorem arc_notMem_crosscut {d : Fin m × ZMod 4} (hd : ¬ IsFirstArc hc o k d) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : arc d t ∉ γ '' Icc 0 1 := by
  intro h
  rcases ht.1.eq_or_lt with rfl | h0
  · exact R.pt_notMem_crosscut _ (R.cells.arc_zero d ▸ h)
  rcases ht.2.eq_or_lt with rfl | h1
  · exact R.pt_notMem_crosscut _ (R.cells.arc_one d ▸ h)
  have hend : ∀ i ≤ k, ∀ s ∈ Ioo (0 : ℝ) 1, arc d t ≠ arc (pos hc o i) s := by
    intro i hi s hs e
    have hp : IsFirstArc hc o k (pos hc o i) := ⟨i, hi, Or.inl (corner_zero hc o i).symm⟩
    rcases R.cells.eq_of_arc_eq hs ⟨h0, h1⟩ e.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hd hp, hd (hp.flip)]
  rcases R.crosscut_cases h with e | e | ⟨-, e⟩
  · exact hend 0 (Nat.zero_le k) t₀ R.mem₀ e
  · exact hend k le_rfl t₁ R.mem₁ e
  · have := R.cells.arc_mem d t ⟨h0.le, h1.le⟩
    cases hcol : endColour d <;> rw [hcol] at this
    exacts [e (Or.inl this), e (Or.inr this)]

/-- An open arc outside the first arc stays. -/
theorem arc_mem_resolved {d : Fin m × ZMod 4} (hd : ¬ IsFirstArc hc o k d) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    arc d t ∈ (resolvedLower hc o a arc k γ t₀ t₁ ∪ range b) \ pt '' outsideArc hc o k := by
  refine ⟨?_, fun ⟨p, _, e⟩ => R.cells.arc_notMem d t ht ⟨p, e⟩⟩
  have hm := R.cells.arc_mem d t (Ioo_subset_Icc_self ht)
  cases hcol : endColour d <;> rw [hcol] at hm
  · refine Or.inl (Or.inl ⟨hm, fun h => ?_⟩)
    rcases R.mem_deletedPart h with ⟨d', hd', s, hs, e⟩ | ⟨q, -, e⟩
    · rcases R.cells.eq_of_arc_eq hs ht e.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [hd hd', hd (hd'.flip)]
    · exact R.cells.arc_notMem d t ht ⟨q, e.symm⟩
  · exact Or.inr hm

/-- The common points of the new circles are the kept crossings. -/
theorem mem_resolved_inter {y : Y} :
    y ∈ pt '' outsideArc hc o k ↔ y ∈ resolvedLower hc o a arc k γ t₀ t₁ ∧ y ∈ range b := by
  have hX := R.cells.readOff.crossings.2
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Or.inl ⟨((hX _).1 ⟨p, rfl⟩).1, R.pt_notMem_deletedPart hp⟩, ((hX _).1 ⟨p, rfl⟩).2⟩
  · rintro ⟨⟨ha, hd⟩ | hv, hb⟩
    · obtain ⟨p, rfl⟩ := (hX y).2 ⟨ha, hb⟩
      by_contra hp
      exact hd (R.pt_mem_deletedPart fun h => hp ⟨p, h, rfl⟩)
    · exact absurd hb (R.crosscut_notMem_upper hv)

/-- **Small charts**: at a kept crossing they see the old circles, at a deleted one no lower
circle. -/
theorem exists_charts [T2Space Y] : ∃ χ, IsSmallCharts a b (outsideArc hc o k)
    (resolvedLower hc o a arc k γ t₀ t₁) (γ '' Icc 0 1) c χ := by
  classical
  have C := R.cells
  have hγ : IsClosed (γ '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn R.continuousOn).isClosed
  have hI : ∀ d {u v : ℝ}, 0 ≤ u → v ≤ 1 → IsClosed (arc d '' Icc u v) := fun d u v hu hv =>
    (isCompact_Icc.image_of_continuousOn
      ((C.continuous_arc d).mono (Icc_subset_Icc hu hv))).isClosed
  -- what is deleted, closed up
  set D := deletedPart hc o arc k t₀ t₁
  set D₁ : Set Y :=
    arc (pos hc o 0) '' Icc t₀ 1 ∪ (⋃ i ∈ Finset.Ico 1 k, arc (pos hc o i) '' Icc 0 1) ∪
    arc (pos hc o k) '' Icc 0 t₁
  have hD₁ : IsClosed D₁ :=
    ((hI _ R.mem₀.1.le le_rfl).union (isClosed_biUnion_finset fun i _ => hI _ le_rfl le_rfl)).union
      (hI _ le_rfl R.mem₁.2.le)
  have hDD : D ⊆ D₁ := by
    refine union_subset_union (union_subset_union (image_mono Ioc_subset_Icc_self) ?_)
      (image_mono Ico_subset_Icc_self)
    exact iUnion₂_subset fun i hi =>
      subset_biUnion_of_mem (u := fun i => arc (pos hc o i) '' Icc 0 1)
        (Finset.mem_Ico.2 hi : i ∈ Finset.Ico 1 k)
  have hD1p : ∀ p ∈ outsideArc hc o k, pt p ∉ D₁ := by
    intro p hp h
    refine R.pt_notMem_deletedPart hp ?_
    rcases h with (⟨t, ht, e⟩ | h) | ⟨t, ht, e⟩
    · rcases ht.1.eq_or_lt with rfl | h0
      · exact absurd ⟨p, e.symm⟩ (C.arc_notMem _ t₀ R.mem₀)
      · exact Or.inl (Or.inl ⟨t, ⟨h0, ht.2⟩, e⟩)
    · simp only [mem_iUnion, exists_prop, Finset.mem_Ico] at h
      obtain ⟨i, hi, t, ht, e⟩ := h
      exact Or.inl (Or.inr (mem_biUnion (show i ∈ Ico 1 k from hi) ⟨t, ht, e⟩))
    · rcases ht.2.eq_or_lt with rfl | h1
      · exact absurd ⟨p, e.symm⟩ (C.arc_notMem _ _ R.mem₁)
      · exact Or.inr ⟨t, ⟨ht.1, h1⟩, e⟩
  -- what is kept, closed up
  let F := Finset.univ.filter fun d => endColour d = false ∧ ¬ IsFirstArc hc o k d
  set K₁ : Set Y := (⋃ d ∈ F, arc d '' Icc 0 1) ∪ arc (pos hc o 0) '' Icc 0 t₀ ∪
    arc (pos hc o k) '' Icc t₁ 1 ∪ γ '' Icc 0 1
  have hK₁ : IsClosed K₁ := (((isClosed_biUnion_finset fun d _ => hI d le_rfl le_rfl).union
    (hI _ le_rfl R.mem₀.2.le)).union (hI _ R.mem₁.1.le le_rfl)).union hγ
  have hFmem : ∀ d, d ∈ F ↔ endColour d = false ∧ ¬ IsFirstArc hc o k d := fun d => by simp [F]
  have hAK : resolvedLower hc o a arc k γ t₀ t₁ ⊆ K₁ := by
    rintro y (⟨hy, hnD⟩ | hy)
    swap
    · exact Or.inr hy
    obtain ⟨d, t, ht, hcol, rfl⟩ : ∃ d, ∃ t ∈ Icc (0 : ℝ) 1, endColour d = false ∧ arc d t = y := by
      rcases C.cover (Or.inl hy) with ⟨p, rfl⟩ | h
      · exact ⟨(p, 0), 0, left_mem_Icc.2 zero_le_one, rfl, C.arc_zero (p, 0)⟩
      · obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 h
        refine ⟨d, t, Ioo_subset_Icc_self ht, ?_, rfl⟩
        by_contra hcol
        have hd := C.arc_notMem_other (d := d) ht
        rw [Bool.not_eq_false] at hcol
        rw [hcol] at hd
        exact hd hy
    by_cases hd : IsFirstArc hc o k d
    · obtain ⟨i, hi, hd⟩ := hd
      obtain ⟨s, hs, e⟩ : ∃ s ∈ Icc (0 : ℝ) 1, arc d t = arc (pos hc o i) s := by
        rcases hd with rfl | rfl
        · exact ⟨t, ht, by rw [corner_zero]⟩
        · refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
          rw [← edge_pos hc o]
          exact C.arc_edge _ t ht
      rw [e] at hnD ⊢
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact Or.inl (Or.inl (Or.inr ⟨s, ⟨hs.1, not_lt.1 fun h =>
          hnD (Or.inl (Or.inl ⟨s, ⟨h, hs.2⟩, rfl⟩))⟩, rfl⟩))
      rcases hi.eq_or_lt with rfl | hik
      · exact Or.inl (Or.inr ⟨s, ⟨not_lt.1 fun h => hnD (Or.inr ⟨s, ⟨hs.1, h⟩, rfl⟩), hs.2⟩, rfl⟩)
      · exact absurd (Or.inl (Or.inr (mem_biUnion (show i ∈ Ico 1 k from ⟨hi0, hik⟩)
          (mem_image_of_mem _ hs)))) hnD
    · exact Or.inl (Or.inl (Or.inl (mem_biUnion ((hFmem d).2 ⟨hcol, hd⟩) ⟨t, ht, rfl⟩)))
  have hKp : ∀ p ∉ outsideArc hc o k, pt p ∉ K₁ := by
    intro p hp
    have hmid : ∀ {d : Fin m × ZMod 4} {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → arc d t ≠ pt p :=
      fun ht e => C.arc_notMem _ _ ht ⟨p, e.symm⟩
    rintro (((h | ⟨t, ht, e⟩) | ⟨t, ht, e⟩) | h)
    · simp only [mem_iUnion, exists_prop] at h
      obtain ⟨d, hd, t, ht, e⟩ := h
      obtain ⟨hcol, hfirst⟩ := (hFmem d).1 hd
      rcases ht.1.eq_or_lt with rfl | h0
      · rw [C.arc_zero] at e
        exact hfirst (R.isFirstArc_of_notMem hcol (C.readOff.crossings.1 e ▸ hp))
      rcases ht.2.eq_or_lt with rfl | h1
      · rw [C.arc_one] at e
        have := R.isFirstArc_of_notMem ((hc.colour_edge d).trans hcol)
          (C.readOff.crossings.1 e ▸ hp)
        have := this.flip
        rw [hc.edge_edge] at this
        exact hfirst this
      · exact hmid ⟨h0, h1⟩ e
    · rcases ht.1.eq_or_lt with rfl | h0
      · rw [C.arc_zero] at e
        refine hp (C.readOff.crossings.1 e ▸ ?_)
        exact (R.strip.mem_outsideArc R.strip.pos_pos).2 (Or.inl rfl)
      · exact hmid ⟨h0, by linarith [ht.2, R.mem₀.2]⟩ e
    · rcases ht.2.eq_or_lt with rfl | h1
      · rw [C.arc_one, edge_pos hc o] at e
        have hlt := R.strip.lt_right
        have := R.strip.one_le
        refine hp (C.readOff.crossings.1 e ▸ ?_)
        exact (R.strip.mem_outsideArc (show k + 1 < L by omega)).2 (Or.inr (by omega))
      · exact hmid ⟨by linarith [ht.1, R.mem₁.1], h1⟩ e
    · exact R.pt_notMem_crosscut p h
  -- the radii
  have hrad : ∀ p, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) r,
      (((c p).symm z : S) : Y) ∉ γ '' Icc 0 1 ∧
      (p ∈ outsideArc hc o k → (((c p).symm z : S) : Y) ∉ D₁) ∧
      (p ∉ outsideArc hc o k → (((c p).symm z : S) : Y) ∉ K₁) := by
    intro p
    obtain ⟨ht, h0, -⟩ := C.readOff.chart p
    have hcont : ContinuousAt (fun z => (((c p).symm z : S) : Y)) 0 :=
      continuous_subtype_val.continuousAt.comp
        ((c p).continuousAt_symm (by rw [ht]; exact mem_ball_self one_pos))
    let W : Set Y := γ '' Icc 0 1 ∪ if p ∈ outsideArc hc o k then D₁ else K₁
    have hW : IsClosed W := hγ.union (by split_ifs; exacts [hD₁, hK₁])
    have hpW : pt p ∉ W := fun h => h.elim (R.pt_notMem_crosscut p) fun h => by
      split_ifs at h with hp
      exacts [hD1p p hp h, hKp p hp h]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (hcont.preimage_mem_nhds (hW.isOpen_compl.mem_nhds (h0.symm ▸ hpW)))
    refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun z hz => ?_⟩
    have hz' := hball (ball_subset_ball (min_le_left _ _) hz)
    exact ⟨fun h => hz' (Or.inl h), fun hp h => hz' (Or.inr (by rwa [if_pos hp])),
      fun hp h => hz' (Or.inr (by rwa [if_neg hp]))⟩
  choose r hr hr1 hav using hrad
  have hmul : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, (r p : ℂ) * z ∈ ball (0 : ℂ) (r p) := fun p z hz => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr p).le]
    exact mul_lt_of_lt_one_right (hr p) (mem_ball_zero_iff.1 hz)
  refine ⟨fun p => shrinkChart (c p) (hr p), fun p => ⟨r p, hr p, hr1 p, rfl⟩,
    fun p z hz => ?_, fun p hp z hz => ?_, fun p hp z hz => ?_⟩ <;>
    rw [shrinkChart_symm_apply] <;>
    obtain ⟨h1, h2, h3⟩ := hav p _ (hmul p z hz)
  · exact h1
  · exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd h h1,
      fun h => Or.inl ⟨h, fun hD => h2 hp (hDD hD)⟩⟩
  · exact fun h => h3 hp (hAK h)

end IsResolution

end FloerAnalysis.BDC
