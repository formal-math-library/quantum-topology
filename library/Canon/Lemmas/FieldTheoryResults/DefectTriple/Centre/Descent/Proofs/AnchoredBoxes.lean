/-
Boxes in boxes as configurations of their anchors.
-/
import Canon.Lemmas.InfinityCat.LittleCubesOperad
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.Anchors
import Mathlib.Topology.Homotopy.Equiv

/-!
# Boxes in boxes as configurations of their anchors

Mark a point in each of `m` cubes and fix disjoint boxes `b` in the cube.  A morphism of little
cubes from `m` to as many cubes as there are boxes has anchors, the images of the marked points in
the boxes.  The morphisms are a retract over the anchors of the product of the anchors with the
scales: boxes with given anchors and scales shrink about their anchors until they lie in the boxes
and are disjoint.  So the anchors are a Serre fibration and a homotopy equivalence.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.boxAnchors`
* `FieldTheoryResults.DefectTriple.isSerreFibration_boxAnchors`
* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_boxAnchors`
-/

noncomputable section

open Set Topology InfinityCat
open scoped unitInterval

namespace FieldTheoryResults.DefectTriple

variable {d N m : ℕ}

/-- Boxes with disjoint images. -/
abbrev AreDisjointBoxes (b : Fin N → RectEmb d) : Prop :=
  ∀ k l, k ≠ l → Disjoint (b k).image (b l).image

/-- The union of some boxes. -/
def boxUnion (b : Fin N → RectEmb d) : Set (Fin d → ℝ) := ⋃ k, (b k).image

theorem isOpen_image_rectEmb (c : RectEmb d) : IsOpen c.image := by
  rw [RectEmb.image_eq]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_Ioo

theorem isOpen_boxUnion (b : Fin N → RectEmb d) : IsOpen (boxUnion b) :=
  isOpen_iUnion fun k => isOpen_image_rectEmb (b k)

variable (b : Fin N → RectEmb d) (x : Fin m → openCube d)

/-- The image in the boxes of the marked point of one cube. -/
def slotAnchor (j : Fin m) (s : CubeFam.Slot d N) : PUnit.{1} ⊕ (Fin d → ℝ) :=
  Sum.map id (fun s : Σ _ : Fin N, RectEmb d => (b s.1).toFun (s.2.toFun (x j).1)) s

theorem continuous_toFun_apply (z : Fin d → ℝ) : Continuous fun c : RectEmb d => c.toFun z :=
  continuous_pi fun i => (((continuous_apply i).comp RectEmb.continuous_scale).mul
    continuous_const).add ((continuous_apply i).comp RectEmb.continuous_shift)

theorem continuous_slotAnchor (j : Fin m) : Continuous (slotAnchor b x j) :=
  Continuous.sumMap continuous_id (continuous_sigma fun k =>
    (b k).isOpenEmbedding_toFun.continuous.comp (continuous_toFun_apply _))

variable {b} (hb : AreDisjointBoxes b)

include hb in
theorem boxUnion_eq_index {k l : Fin N} {y : Fin d → ℝ} (h : y ∈ (b k).image)
    (h' : y ∈ (b l).image) : k = l :=
  by_contra fun hne => disjoint_left.1 (hb k l hne) h h'

/-- The anchors of a morphism into the boxes. -/
def boxAnchors : C(CubeFam.Hom d m N, Anchors (Fin m) (boxUnion b)) :=
  ⟨fun g => ⟨fun j => slotAnchor b x j (g.1 j), fun j y h => by
      rcases hj : g.1 j with u | ⟨k, c⟩
      · simp [slotAnchor, hj] at h
      · obtain rfl : (b k).toFun (c.toFun (x j).1) = y := by simpa [slotAnchor, hj] using h
        exact mem_iUnion.2 ⟨k, _, c.toFun_mem (x j).2, rfl⟩,
    fun j j' y h h' => by
      rcases hj : g.1 j with u | ⟨k, c⟩
      · simp [slotAnchor, hj] at h
      rcases hj' : g.1 j' with u | ⟨k', c'⟩
      · simp [slotAnchor, hj'] at h'
      have e : (b k).toFun (c.toFun (x j).1) = y := by simpa [slotAnchor, hj] using h
      have e' : (b k').toFun (c'.toFun (x j').1) = y := by simpa [slotAnchor, hj'] using h'
      obtain rfl : k = k' := boxUnion_eq_index hb (y := y) ⟨_, c.toFun_mem (x j).2, e⟩
        ⟨_, c'.toFun_mem (x j').2, e'⟩
      by_contra hne
      exact disjoint_left.1 (g.2 j j' k c c' hne hj hj') ⟨_, (x j).2, rfl⟩
        ⟨_, (x j').2, (b k).toFun_injective (e'.trans e.symm)⟩⟩,
    (continuous_pi fun j => (continuous_slotAnchor b x j).comp
      ((continuous_apply j).comp continuous_subtype_val)).subtype_mk _⟩

/-! ### The data of a box containing a point -/

/-- The index of a box containing a point. -/
def boxIndex (b : Fin N → RectEmb d) (y : Fin d → ℝ) : Option (Fin N) := by
  classical
  exact if h : ∃ k, y ∈ (b k).image then some h.choose else none

include hb in
theorem boxIndex_eq {k : Fin N} {y : Fin d → ℝ} (h : y ∈ (b k).image) :
    boxIndex b y = some k := by
  unfold boxIndex
  rw [dif_pos ⟨k, h⟩]
  exact congrArg some (boxUnion_eq_index hb (Exists.choose_spec (⟨k, h⟩ : ∃ k, y ∈ (b k).image)) h)

/-- A value read in the box of a point, `1` where there is none. -/
def inBox {R : Type*} [One R] (b : Fin N → RectEmb d) (f : Fin N → (Fin d → ℝ) → R)
    (s : PUnit.{1} ⊕ (Fin d → ℝ)) : R :=
  s.elim (fun _ => 1) fun y => (boxIndex b y).elim 1 fun k => f k y

include hb in
theorem inBox_inr {R : Type*} [One R] (f : Fin N → (Fin d → ℝ) → R) {k : Fin N}
    {y : Fin d → ℝ} (h : y ∈ (b k).image) : inBox b f (Sum.inr y) = f k y := by
  show (boxIndex b y).elim 1 _ = _
  rw [boxIndex_eq hb h]
  rfl

include hb in
theorem continuous_inBox {R : Type*} [One R] [TopologicalSpace R]
    (f : Fin N → (Fin d → ℝ) → R) (hf : ∀ k, Continuous (f k)) (j : Fin m) :
    Continuous fun c : Anchors (Fin m) (boxUnion b) => inBox b f (c.1 j) := by
  refine continuous_iff_continuousAt.2 fun c => ContinuousAt.comp (g := inBox b f) ?_
    ((continuous_apply j).comp continuous_subtype_val).continuousAt
  show ContinuousAt (inBox b f) (c.1 j)
  rcases hc : c.1 j with u | y
  · refine (IsOpenEmbedding.inl.continuousAt_iff).1 ?_
    exact continuousAt_const
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (c.2.1 j y hc)
    refine (IsOpenEmbedding.inr.continuousAt_iff).1 ((hf k).continuousAt.congr ?_)
    filter_upwards [(isOpen_image_rectEmb (b k)).mem_nhds hk] with z hz
    exact (inBox_inr hb f hz).symm

/-! ### The shrinking -/

/-- The scales of boxes. -/
abbrev BoxScales (m d : ℕ) : Type := Fin m → Fin d → Ioi (0 : ℝ)

variable (b) in
/-- How far a box may be scaled about its anchor inside the box containing it, and about two
anchors apart. -/
def roomAt (p : Anchors (Fin m) (boxUnion b) × BoxScales m d) :
    Option ((Fin m × Fin d) ⊕ (Fin m × Fin m)) → ℝ
  | none => 1
  | some (Sum.inl (j, i)) =>
    min (inBox b (fun k y => y i - ((b k).shift i - (b k).scale i)) (p.1.1 j) /
        ((p.2 j i : ℝ) * (1 + (x j).1 i)))
      (inBox b (fun k y => (b k).shift i + (b k).scale i - y i) (p.1.1 j) /
        ((p.2 j i : ℝ) * (1 - (x j).1 i)))
  | some (Sum.inr (j, j')) =>
    ‖fun i => (max 0 ((anchorValue (p.1.1 j') i - anchorValue (p.1.1 j) i) /
        ((p.2 j i : ℝ) * (1 - (x j).1 i) + (p.2 j' i : ℝ) * (1 + (x j').1 i))),
      max 0 ((anchorValue (p.1.1 j) i - anchorValue (p.1.1 j') i) /
        ((p.2 j' i : ℝ) * (1 - (x j').1 i) + (p.2 j i : ℝ) * (1 + (x j).1 i))))‖ +
      if j ≠ j' ∧ (p.1.1 j).isRight = true ∧ (p.1.1 j').isRight = true then 0 else 1

variable (b) in
/-- The factor by which boxes are shrunk about their anchors. -/
def shrinkFactor (p : Anchors (Fin m) (boxUnion b) × BoxScales m d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (roomAt b x p)

theorem one_add_pos (j : Fin m) (i : Fin d) : 0 < 1 + (x j).1 i := by
  linarith [(mem_openCube_iff.1 (x j).2 i).1]

theorem one_sub_pos (j : Fin m) (i : Fin d) : 0 < 1 - (x j).1 i :=
  sub_pos.2 (mem_openCube_iff.1 (x j).2 i).2

theorem den_pos (a : BoxScales m d) (j j' : Fin m) (i : Fin d) :
    0 < (a j i : ℝ) * (1 - (x j).1 i) + (a j' i : ℝ) * (1 + (x j').1 i) :=
  add_pos (mul_pos (a j i).2 (one_sub_pos x j i)) (mul_pos (a j' i).2 (one_add_pos x j' i))

theorem mem_image_iff (c : RectEmb d) (y : Fin d → ℝ) :
    y ∈ c.image ↔ ∀ i, c.shift i - c.scale i < y i ∧ y i < c.shift i + c.scale i := by
  rw [RectEmb.image_eq]
  exact ⟨fun h i => h i trivial, fun h i _ => h i⟩

include hb in
theorem roomAt_pos (p : Anchors (Fin m) (boxUnion b) × BoxScales m d)
    (o : Option ((Fin m × Fin d) ⊕ (Fin m × Fin m))) : 0 < roomAt b x p o := by
  rcases o with _ | ⟨j, i⟩ | ⟨j, j'⟩
  · exact one_pos
  · have h : ∀ f : Fin N → (Fin d → ℝ) → ℝ, (∀ k y, y ∈ (b k).image → 0 < f k y) →
        0 < inBox b f (p.1.1 j) := fun f hf => by
      rcases hc : p.1.1 j with u | y
      · exact one_pos
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (p.1.2.1 j y hc)
        rw [inBox_inr hb f hk]
        exact hf k y hk
    exact lt_min (div_pos (h _ fun k y hy => sub_pos.2 ((mem_image_iff _ _).1 hy i).1)
        (mul_pos (p.2 j i).2 (one_add_pos x j i)))
      (div_pos (h _ fun k y hy => sub_pos.2 ((mem_image_iff _ _).1 hy i).2)
        (mul_pos (p.2 j i).2 (one_sub_pos x j i)))
  · show 0 < ‖_‖ + _
    split
    · rename_i h
      rw [add_zero, norm_pos_iff]
      intro h₀
      obtain ⟨hne, h₁, h₂⟩ := h
      rcases hc : p.1.1 j with u | y
      · simp [hc] at h₁
      rcases hc' : p.1.1 j' with u | y'
      · simp [hc'] at h₂
      refine hne (p.1.2.2 j j' y hc (hc'.trans (congrArg Sum.inr (funext fun i => ?_))))
      have e := congrFun h₀ i
      simp only [hc, hc', anchorValue, Sum.elim_inr, id, Pi.zero_apply, Prod.ext_iff,
        Prod.fst_zero, Prod.snd_zero, max_eq_left_iff] at e
      have e₁ := e.1
      have e₂ := e.2
      rw [div_nonpos_iff] at e₁ e₂
      have := den_pos x p.2 j j' i
      have := den_pos x p.2 j' j i
      rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂ <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2]
    · positivity

theorem continuous_roomAt (hb : AreDisjointBoxes b)
    (o : Option ((Fin m × Fin d) ⊕ (Fin m × Fin m))) :
    Continuous fun p : Anchors (Fin m) (boxUnion b) × BoxScales m d => roomAt b x p o := by
  have ha : ∀ j i, Continuous fun p : Anchors (Fin m) (boxUnion b) × BoxScales m d =>
      (p.2 j i : ℝ) := fun j i => continuous_subtype_val.comp
    ((continuous_apply i).comp ((continuous_apply j).comp continuous_snd))
  have hv : ∀ j i, Continuous fun p : Anchors (Fin m) (boxUnion b) × BoxScales m d =>
      anchorValue (p.1.1 j) i := fun j i => (continuous_apply i).comp (continuous_anchorValue.comp
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)))
  rcases o with _ | ⟨j, i⟩ | ⟨j, j'⟩
  · exact continuous_const
  · refine Continuous.min (Continuous.div₀ ?_ ((ha j i).mul continuous_const)
      fun p => (mul_pos (p.2 j i).2 (one_add_pos x j i)).ne')
      (Continuous.div₀ ?_ ((ha j i).mul continuous_const)
        fun p => (mul_pos (p.2 j i).2 (one_sub_pos x j i)).ne')
    · exact (continuous_inBox hb _ (fun k => by fun_prop) j).comp continuous_fst
    · exact (continuous_inBox hb _ (fun k => by fun_prop) j).comp continuous_fst
  · refine (continuous_norm.comp (continuous_pi fun i => Continuous.prodMk ?_ ?_)).add ?_
    · exact continuous_const.max (((hv j' i).sub (hv j i)).div₀
        (((ha j i).mul continuous_const).add ((ha j' i).mul continuous_const))
          fun p => (den_pos x p.2 j j' i).ne')
    · exact continuous_const.max (((hv j i).sub (hv j' i)).div₀
        (((ha j' i).mul continuous_const).add ((ha j i).mul continuous_const))
          fun p => (den_pos x p.2 j' j i).ne')
    · refine IsLocallyConstant.continuous ?_
      have hr : ∀ j, IsLocallyConstant fun p : Anchors (Fin m) (boxUnion b) × BoxScales m d =>
          (p.1.1 j).isRight := fun j => isLocallyConstant_isRight.comp_continuous
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))
      exact ((hr j).prodMk (hr j')).comp
        fun q : Bool × Bool => if j ≠ j' ∧ q.1 = true ∧ q.2 = true then (0 : ℝ) else 1

include hb in
theorem shrinkFactor_pos (p : Anchors (Fin m) (boxUnion b) × BoxScales m d) :
    0 < shrinkFactor b x p :=
  (Finset.lt_inf'_iff _).2 fun o _ => roomAt_pos x hb p o

theorem continuous_shrinkFactor (hb : AreDisjointBoxes b) :
    Continuous (shrinkFactor b x : Anchors (Fin m) (boxUnion b) × BoxScales m d → ℝ) :=
  Continuous.finset_inf'_apply _ fun o _ => continuous_roomAt x hb o

variable (b) in
/-- The scales of the shrunk box. -/
def shrunkScale (p : Anchors (Fin m) (boxUnion b) × BoxScales m d) (j : Fin m) (i : Fin d) : ℝ :=
  shrinkFactor b x p * p.2 j i

variable (b) in
/-- The coefficients of the shrunk box in its box. -/
def shrunkCoeff (p : Anchors (Fin m) (boxUnion b) × BoxScales m d) (j : Fin m) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i => shrunkScale b x p j i * inBox b (fun k _ => ((b k).scale i)⁻¹) (p.1.1 j),
    fun i => (anchorValue (p.1.1 j) i - shrunkScale b x p j i * (x j).1 i -
      inBox b (fun k _ => (b k).shift i) (p.1.1 j)) *
        inBox b (fun k _ => ((b k).scale i)⁻¹) (p.1.1 j))

include hb in
theorem shrunkCoeff_mem (p : Anchors (Fin m) (boxUnion b) × BoxScales m d) {j : Fin m} {k : Fin N}
    {y : Fin d → ℝ} (hy : p.1.1 j = Sum.inr y) (hk : y ∈ (b k).image) :
    (∀ i, 0 < (shrunkCoeff b x p j).1 i) ∧
      ∀ i, -1 ≤ (shrunkCoeff b x p j).2 i - (shrunkCoeff b x p j).1 i ∧
        (shrunkCoeff b x p j).2 i + (shrunkCoeff b x p j).1 i ≤ 1 := by
  have hs : ∀ i, 0 < shrunkScale b x p j i := fun i =>
    mul_pos (shrinkFactor_pos x hb p) (p.2 j i).2
  refine ⟨fun i => ?_, fun i => ?_⟩
  · show 0 < shrunkScale b x p j i * _
    rw [hy, inBox_inr hb _ hk]
    exact mul_pos (hs i) (inv_pos.2 ((b k).scale_pos i))
  · have h : shrinkFactor b x p ≤ roomAt b x p (some (Sum.inl (j, i))) :=
      Finset.inf'_le _ (Finset.mem_univ _)
    simp only [roomAt, hy, inBox_inr hb _ hk, le_min_iff,
      le_div_iff₀ (mul_pos (p.2 j i).2 (one_add_pos x j i)),
      le_div_iff₀ (mul_pos (p.2 j i).2 (one_sub_pos x j i))] at h
    simp only [shrunkCoeff, hy, inBox_inr hb _ hk, anchorValue, Sum.elim_inr, id,
      ← div_eq_mul_inv, ← sub_div, ← add_div, le_div_iff₀ ((b k).scale_pos i),
      div_le_iff₀ ((b k).scale_pos i), shrunkScale]
    constructor <;> nlinarith [h.1, h.2]

variable (b) in
/-- The box around an anchor. -/
def aroundSlot (hb : AreDisjointBoxes b)
    (p : Anchors (Fin m) (boxUnion b) × BoxScales m d) (j : Fin m) : CubeFam.Slot d N := by
  classical
  exact if h : ∃ q : Fin N × (Fin d → ℝ), p.1.1 j = Sum.inr q.2 ∧ q.2 ∈ (b q.1).image then
    Sum.inr ⟨h.choose.1, RectEmb.ofCoeff _ _ (shrunkCoeff_mem x hb p h.choose_spec.1
      h.choose_spec.2).1 (shrunkCoeff_mem x hb p h.choose_spec.1 h.choose_spec.2).2⟩
  else Sum.inl PUnit.unit

theorem aroundSlot_inr (p : Anchors (Fin m) (boxUnion b) × BoxScales m d) {j : Fin m}
    {k : Fin N} {y : Fin d → ℝ} (hy : p.1.1 j = Sum.inr y) (hk : y ∈ (b k).image) :
    ∃ c : RectEmb d, aroundSlot b x hb p j = Sum.inr ⟨k, c⟩ ∧ c.1 = shrunkCoeff b x p j := by
  have h : ∃ q : Fin N × (Fin d → ℝ), p.1.1 j = Sum.inr q.2 ∧ q.2 ∈ (b q.1).image :=
    ⟨(k, y), hy, hk⟩
  have e : h.choose.1 = k :=
    boxUnion_eq_index hb (Set.mem_of_eq_of_mem (Sum.inr.inj (hy.symm.trans h.choose_spec.1))
      h.choose_spec.2) hk
  unfold aroundSlot
  rw [dif_pos h]
  exact ⟨_, congrArg Sum.inr (Sigma.ext e HEq.rfl), rfl⟩

theorem aroundSlot_inl (p : Anchors (Fin m) (boxUnion b) × BoxScales m d) {j : Fin m}
    {u : PUnit.{1}} (hy : p.1.1 j = Sum.inl u) : aroundSlot b x hb p j = Sum.inl PUnit.unit := by
  unfold aroundSlot
  rw [dif_neg]
  rintro ⟨q, hq, -⟩
  simp [hy] at hq

theorem exists_of_aroundSlot_inr {p : Anchors (Fin m) (boxUnion b) × BoxScales m d} {j : Fin m}
    {k : Fin N} {c : RectEmb d} (h : aroundSlot b x hb p j = Sum.inr ⟨k, c⟩) :
    ∃ y, p.1.1 j = Sum.inr y ∧ y ∈ (b k).image ∧ c.1 = shrunkCoeff b x p j := by
  rcases hy : p.1.1 j with u | y
  · rw [aroundSlot_inl x hb p hy] at h
    exact absurd h Sum.inl_ne_inr
  · obtain ⟨k', hk'⟩ := mem_iUnion.1 (p.1.2.1 j y hy)
    obtain ⟨c', hc', e⟩ := aroundSlot_inr x hb p hy hk'
    obtain ⟨rfl, hcc⟩ := Sigma.mk.inj (Sum.inr.inj (hc'.symm.trans h))
    exact ⟨y, rfl, hk', eq_of_heq hcc ▸ e⟩

theorem disjoint_image_of_add_le {c c' : RectEmb d} {i : Fin d}
    (h : c.shift i + c.scale i ≤ c'.shift i - c'.scale i) : Disjoint c.image c'.image :=
  disjoint_left.2 fun _ hz hz' =>
    absurd ((mem_image_iff _ _).1 hz i).2 (not_lt.2 (h.trans ((mem_image_iff _ _).1 hz' i).1.le))

theorem isDisjoint_aroundSlot (p : Anchors (Fin m) (boxUnion b) × BoxScales m d) :
    CubeFam.Slot.IsDisjoint (aroundSlot b x hb p) := by
  intro j j' k c c' hne h h'
  obtain ⟨y, hy, hk, e⟩ := exists_of_aroundSlot_inr x hb h
  obtain ⟨y', hy', hk', e'⟩ := exists_of_aroundSlot_inr x hb h'
  have hle : shrinkFactor b x p ≤ roomAt b x p (some (Sum.inr (j, j'))) :=
    Finset.inf'_le _ (Finset.mem_univ _)
  simp only [roomAt, hy, hy', Sum.isRight_inr, hne, ne_eq, not_false_eq_true, and_self, if_true,
    add_zero, anchorValue, Sum.elim_inr, id] at hle
  have hl := shrinkFactor_pos x hb p
  obtain ⟨i, hi⟩ : ∃ i,
      shrinkFactor b x p ≤ (y' i - y i) /
          ((p.2 j i : ℝ) * (1 - (x j).1 i) + (p.2 j' i : ℝ) * (1 + (x j').1 i)) ∨
        shrinkFactor b x p ≤ (y i - y' i) /
          ((p.2 j' i : ℝ) * (1 - (x j').1 i) + (p.2 j i : ℝ) * (1 + (x j).1 i)) := by
    by_contra hcon
    simp only [not_exists, not_or, not_le] at hcon
    refine absurd hle (not_le.2 ((pi_norm_lt_iff hl).2 fun i => ?_))
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
      abs_of_nonneg (le_max_left _ _)]
    exact max_lt (max_lt hl (hcon i).1) (max_lt hl (hcon i).2)
  have hc : ∀ {j y} {c : RectEmb d}, p.1.1 j = Sum.inr y → y ∈ (b k).image →
      c.1 = shrunkCoeff b x p j →
      c.scale i = shrinkFactor b x p * (p.2 j i : ℝ) * ((b k).scale i)⁻¹ ∧
        c.shift i = (y i - shrinkFactor b x p * (p.2 j i : ℝ) * (x j).1 i - (b k).shift i) *
          ((b k).scale i)⁻¹ := fun {j y c} hy hk e => by
    constructor
    · rw [RectEmb.scale, e]
      simp only [shrunkCoeff, hy, inBox_inr hb _ hk, shrunkScale]
    · rw [RectEmb.shift, e]
      simp only [shrunkCoeff, hy, inBox_inr hb _ hk, anchorValue, Sum.elim_inr, id, shrunkScale]
  obtain ⟨e₁, e₂⟩ := hc hy hk e
  obtain ⟨e₁', e₂'⟩ := hc hy' hk' e'
  have hA := (b k).scale_pos i
  rcases hi with hi | hi
  · refine disjoint_image_of_add_le (i := i) ?_
    rw [le_div_iff₀ (den_pos x p.2 j j' i)] at hi
    rw [e₁, e₂, e₁', e₂']
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, ← add_div,
      ← sub_div, div_le_div_iff_of_pos_right hA]
    linarith
  · refine (disjoint_image_of_add_le (i := i) ?_).symm
    rw [le_div_iff₀ (den_pos x p.2 j' j i)] at hi
    rw [e₁, e₂, e₁', e₂']
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, ← add_div,
      ← sub_div, div_le_div_iff_of_pos_right hA]
    linarith

theorem continuous_aroundSlot (j : Fin m) :
    Continuous fun p : Anchors (Fin m) (boxUnion b) × BoxScales m d => aroundSlot b x hb p j := by
  have hs : ∀ i, Continuous fun p : Anchors (Fin m) (boxUnion b) × BoxScales m d =>
      shrunkScale b x p j i := fun i => (continuous_shrinkFactor x hb).mul
    (continuous_subtype_val.comp ((continuous_apply i).comp ((continuous_apply j).comp
      continuous_snd)))
  have hI : ∀ f : Fin N → (Fin d → ℝ) → ℝ, (∀ k, Continuous (f k)) →
      Continuous fun p : Anchors (Fin m) (boxUnion b) × BoxScales m d => inBox b f (p.1.1 j) :=
    fun f hf => (continuous_inBox hb f hf j).comp continuous_fst
  have hcoeff : Continuous fun p : Anchors (Fin m) (boxUnion b) × BoxScales m d =>
      shrunkCoeff b x p j :=
    (continuous_pi fun i => (hs i).mul (hI _ fun k => continuous_const)).prodMk
      (continuous_pi fun i => by
        have := hs i
        have := hI (fun k _ => (b k).shift i) fun k => continuous_const
        have := hI (fun k _ => ((b k).scale i)⁻¹) fun k => continuous_const
        have : Continuous fun p : Anchors (Fin m) (boxUnion b) × BoxScales m d =>
            anchorValue (p.1.1 j) i :=
          (continuous_apply i).comp (continuous_anchorValue.comp
            ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)))
        fun_prop)
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hev : ∀ {S : Set (PUnit.{1} ⊕ (Fin d → ℝ))}, IsOpen S → p.1.1 j ∈ S →
      ∀ᶠ q in 𝓝 p, q.1.1 j ∈ S := fun hS hp =>
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).continuousAt.eventually
      (hS.mem_nhds hp)
  rcases hy : p.1.1 j with u | y
  · refine (continuousAt_const (y := (Sum.inl PUnit.unit : CubeFam.Slot d N))).congr ?_
    filter_upwards [hev isOpen_range_inl ⟨u, hy.symm⟩] with q ⟨u', hu'⟩
    exact (aroundSlot_inl x hb q hu'.symm).symm
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (p.1.2.1 j y hy)
    obtain ⟨c₀, -, -⟩ := aroundSlot_inr x hb p hy hk
    let κ : Anchors (Fin m) (boxUnion b) × BoxScales m d → RectEmb d := fun q =>
      (aroundSlot b x hb q j).elim (fun _ => c₀) (·.2)
    have hnb : ∀ᶠ q in 𝓝 p, q.1.1 j ∈ Sum.inr '' (b k).image :=
      hev (IsOpenEmbedding.inr.isOpenMap _ (isOpen_image_rectEmb (b k))) ⟨y, hk, hy.symm⟩
    have hκ : ContinuousAt κ p := by
      refine IsInducing.subtypeVal.continuousAt_iff.2 (hcoeff.continuousAt.congr ?_)
      filter_upwards [hnb] with q ⟨z, hz, hzq⟩
      obtain ⟨c, hc, e⟩ := aroundSlot_inr x hb q hzq.symm hz
      show _ = (κ q).1
      simp only [κ, hc, Sum.elim_inr]
      exact e.symm
    refine ((continuous_inr.comp (continuous_sigmaMk (i := k))).continuousAt.comp hκ).congr ?_
    filter_upwards [hnb] with q ⟨z, hz, hzq⟩
    obtain ⟨c, hc, -⟩ := aroundSlot_inr x hb q hzq.symm hz
    show (Sum.inr (⟨k, κ q⟩ : Σ _ : Fin N, RectEmb d) : CubeFam.Slot d N) = _
    simp only [κ, hc, Sum.elim_inr]

/-- The boxes around anchors with scales. -/
def boxesAround : C(Anchors (Fin m) (boxUnion b) × BoxScales m d, CubeFam.Hom d m N) :=
  ⟨fun p => ⟨aroundSlot b x hb p, isDisjoint_aroundSlot x hb p⟩,
    (continuous_pi fun j => continuous_aroundSlot x hb j).subtype_mk _⟩

theorem boxAnchors_boxesAround (p : Anchors (Fin m) (boxUnion b) × BoxScales m d) :
    boxAnchors x hb (boxesAround x hb p) = p.1 := by
  refine Subtype.ext (funext fun j => ?_)
  show slotAnchor b x j (aroundSlot b x hb p j) = _
  rcases hy : p.1.1 j with u | y
  · rw [aroundSlot_inl x hb p hy]
    rfl
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (p.1.2.1 j y hy)
    obtain ⟨c, hc, e⟩ := aroundSlot_inr x hb p hy hk
    rw [hc]
    refine congrArg Sum.inr (funext fun i => ?_)
    show (b k).scale i * (c.scale i * (x j).1 i + c.shift i) + (b k).shift i = y i
    rw [show c.scale i = (shrunkCoeff b x p j).1 i from congrFun (congrArg Prod.fst e) i,
      show c.shift i = (shrunkCoeff b x p j).2 i from congrFun (congrArg Prod.snd e) i]
    simp only [shrunkCoeff, hy, inBox_inr hb _ hk, anchorValue, Sum.elim_inr, id]
    have := ((b k).scale_pos i).ne'
    field_simp
    ring

variable (b) in
/-- The scales in the cube of one box. -/
def slotScale (i : Fin d) (s : CubeFam.Slot d N) : Ioi (0 : ℝ) :=
  s.elim (fun _ => ⟨1 / 2, show (0 : ℝ) < 1 / 2 by norm_num⟩) fun s =>
    ⟨(b s.1).scale i * s.2.scale i, mul_pos ((b s.1).scale_pos i) (s.2.scale_pos i)⟩

variable (b) in
/-- The scales of a morphism into the boxes. -/
def boxScales : C(CubeFam.Hom d m N, BoxScales m d) :=
  ⟨fun g j i => slotScale b i (g.1 j),
    continuous_pi fun j => continuous_pi fun i =>
      Continuous.comp (g := slotScale b i) (continuous_sum_dom.2 ⟨continuous_const,
        continuous_sigma fun k => Continuous.subtype_mk (show Continuous fun c : RectEmb d =>
            (b k).scale i * c.scale i from continuous_const.mul
          ((continuous_apply i).comp RectEmb.continuous_scale)) _⟩)
        ((continuous_apply j).comp continuous_subtype_val)⟩

theorem exists_separated_of_disjoint {c c' : RectEmb d} (h : Disjoint c.image c'.image) :
    ∃ i, c.shift i + c.scale i ≤ c'.shift i - c'.scale i ∨
      c'.shift i + c'.scale i ≤ c.shift i - c.scale i := by
  by_contra hcon
  simp only [not_exists, not_or, not_le] at hcon
  have key : ∀ i, ∃ z, (c.shift i - c.scale i < z ∧ z < c.shift i + c.scale i) ∧
      (c'.shift i - c'.scale i < z ∧ z < c'.shift i + c'.scale i) := fun i => by
    obtain ⟨z, h₁, h₂⟩ := exists_between (show max (c.shift i - c.scale i)
        (c'.shift i - c'.scale i) < min (c.shift i + c.scale i) (c'.shift i + c'.scale i) from
      max_lt (lt_min (by linarith [c.scale_pos i]) (hcon i).2)
        (lt_min (hcon i).1 (by linarith [c'.scale_pos i])))
    exact ⟨z, ⟨(le_max_left _ _).trans_lt h₁, h₂.trans_le (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans_lt h₁, h₂.trans_le (min_le_right _ _)⟩⟩
  choose z hz hz' using key
  exact disjoint_left.1 h ((mem_image_iff _ _).2 hz) ((mem_image_iff _ _).2 hz')

theorem one_le_shrinkFactor (g : CubeFam.Hom d m N) :
    1 ≤ shrinkFactor b x (boxAnchors x hb g, boxScales b g) := by
  have hsc : ∀ j i, ((boxScales b g j i : Ioi (0 : ℝ)) : ℝ) = (slotScale b i (g.1 j) : ℝ) :=
    fun _ _ => rfl
  have hinl : ∀ {j u}, g.1 j = Sum.inl u → (boxAnchors x hb g).1 j = Sum.inl u :=
    fun {j u} hj => by show slotAnchor b x j (g.1 j) = _; rw [hj]; rfl
  have hinr : ∀ {j k c}, g.1 j = Sum.inr ⟨k, c⟩ →
      (boxAnchors x hb g).1 j = Sum.inr ((b k).toFun (c.toFun (x j).1)) :=
    fun {j k c} hj => by show slotAnchor b x j (g.1 j) = _; rw [hj]; rfl
  refine Finset.le_inf' _ _ fun o _ => ?_
  rcases o with _ | ⟨j, i⟩ | ⟨j, j'⟩
  · exact le_rfl
  · rcases hj : g.1 j with u | ⟨k, c⟩
    · simp only [roomAt, hinl hj, hsc, hj, slotScale, Sum.elim_inl, le_min_iff, inBox]
      constructor
      · rw [le_div_iff₀ (mul_pos (by norm_num) (one_add_pos x j i))]
        linarith [(mem_openCube_iff.1 (x j).2 i).2]
      · rw [le_div_iff₀ (mul_pos (by norm_num) (one_sub_pos x j i))]
        linarith [(mem_openCube_iff.1 (x j).2 i).1]
    · have hmem : (b k).toFun (c.toFun (x j).1) ∈ (b k).image :=
        ⟨_, c.toFun_mem (x j).2, rfl⟩
      simp only [roomAt, hinr hj, hsc, hj, slotScale, Sum.elim_inr, le_min_iff,
        inBox_inr hb _ hmem, RectEmb.toFun]
      have hA := (b k).scale_pos i
      constructor
      · rw [le_div_iff₀ (mul_pos (mul_pos hA (c.scale_pos i)) (one_add_pos x j i))]
        nlinarith [(c.shift_bounds i).1]
      · rw [le_div_iff₀ (mul_pos (mul_pos hA (c.scale_pos i)) (one_sub_pos x j i))]
        nlinarith [(c.shift_bounds i).2]
  · show 1 ≤ ‖_‖ + _
    split
    · rename_i h
      obtain ⟨hne, h₁, h₂⟩ := h
      rcases hj : g.1 j with u | ⟨k, c⟩
      · simp [hinl hj] at h₁
      rcases hj' : g.1 j' with u | ⟨k', c'⟩
      · simp [hinl hj'] at h₂
      have hd : Disjoint ((b k).comp c).image ((b k').comp c').image := by
        by_cases hk : k = k'
        · subst hk
          refine disjoint_left.2 ?_
          rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
          rw [RectEmb.toFun_comp, RectEmb.toFun_comp] at hzz
          exact disjoint_left.1 (g.2 j j' k c c' hne hj hj') ⟨z, hz, rfl⟩
            ⟨z', hz', (b k).toFun_injective hzz⟩
        · exact (hb k k' hk).mono (RectEmb.image_comp_subset _ _) (RectEmb.image_comp_subset _ _)
      obtain ⟨i, hi⟩ := exists_separated_of_disjoint hd
      rw [add_zero]
      refine le_trans ?_ (norm_le_pi_norm _ i)
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
        abs_of_nonneg (le_max_left _ _)]
      simp only [RectEmb.comp, RectEmb.scale, RectEmb.shift] at hi
      rcases hi with hi | hi
      · refine le_max_of_le_left (le_max_of_le_right ?_)
        rw [le_div_iff₀ (den_pos x _ j j' i)]
        simp only [hinr hj, hinr hj', hsc, hj, hj', slotScale, Sum.elim_inr, anchorValue, id,
          RectEmb.toFun, RectEmb.scale, RectEmb.shift]
        linarith
      · refine le_max_of_le_right (le_max_of_le_right ?_)
        rw [le_div_iff₀ (den_pos x _ j' j i)]
        simp only [hinr hj, hinr hj', hsc, hj, hj', slotScale, Sum.elim_inr, anchorValue, id,
          RectEmb.toFun, RectEmb.scale, RectEmb.shift]
        linarith
    · linarith [norm_nonneg (fun i => ((max 0 ((anchorValue ((boxAnchors x hb g).1 j') i -
        anchorValue ((boxAnchors x hb g).1 j) i) /
        ((boxScales b g j i : ℝ) * (1 - (x j).1 i) + (boxScales b g j' i : ℝ) * (1 + (x j').1 i))),
        max 0 ((anchorValue ((boxAnchors x hb g).1 j) i -
        anchorValue ((boxAnchors x hb g).1 j') i) /
        ((boxScales b g j' i : ℝ) * (1 - (x j').1 i) +
          (boxScales b g j i : ℝ) * (1 + (x j).1 i)))) : ℝ × ℝ))]

/-- A morphism is the boxes around its anchors with its scales, when these are not shrunk. -/
theorem boxesAround_boxAnchors (g : CubeFam.Hom d m N)
    (h : shrinkFactor b x (boxAnchors x hb g, boxScales b g) = 1) :
    boxesAround x hb (boxAnchors x hb g, boxScales b g) = g := by
  refine Subtype.ext (funext fun j => ?_)
  show aroundSlot b x hb _ j = g.1 j
  rcases hj : g.1 j with u | ⟨k, c⟩
  · refine (aroundSlot_inl x hb _ (u := u) ?_).trans rfl
    show slotAnchor b x j (g.1 j) = _
    rw [hj]
    rfl
  · have hy : (boxAnchors x hb g).1 j = Sum.inr ((b k).toFun (c.toFun (x j).1)) := by
      show slotAnchor b x j (g.1 j) = _
      rw [hj]
      rfl
    have hmem : (b k).toFun (c.toFun (x j).1) ∈ (b k).image := ⟨_, c.toFun_mem (x j).2, rfl⟩
    obtain ⟨c', hc', e⟩ := aroundSlot_inr x hb (boxAnchors x hb g, boxScales b g) hy hmem
    rw [hc']
    refine congrArg (fun c => (Sum.inr ⟨k, c⟩ : CubeFam.Slot d N)) (Subtype.ext (e.trans ?_))
    have hs : ∀ i, ((boxScales b g j i : Ioi (0 : ℝ)) : ℝ) = (b k).scale i * c.scale i :=
      fun i => by show ((slotScale b i (g.1 j) : Ioi (0 : ℝ)) : ℝ) = _; rw [hj]; rfl
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [shrunkCoeff, shrunkScale, h, hy, inBox_inr hb _ hmem, hs, one_mul]
      show _ = c.scale i
      have := ((b k).scale_pos i).ne'
      field_simp
    · simp only [shrunkCoeff, shrunkScale, h, hy, inBox_inr hb _ hmem, hs, one_mul, anchorValue,
        Sum.elim_inr, id, RectEmb.toFun]
      show _ = c.shift i
      have := ((b k).scale_pos i).ne'
      field_simp
      ring

theorem shrinkFactor_boxAnchors (g : CubeFam.Hom d m N) :
    shrinkFactor b x (boxAnchors x hb g, boxScales b g) = 1 :=
  le_antisymm (Finset.inf'_le _ (Finset.mem_univ none)) (one_le_shrinkFactor x hb g)

/-- The anchors are a Serre fibration. -/
theorem isSerreFibration_boxAnchors :
    DeltaGeneratedQuillen.IsSerreFibration (boxAnchors x hb) := by
  intro n g H hgH
  refine ⟨(boxesAround x hb).comp ⟨fun z => (H z, boxScales b (g z.1)),
    H.continuous.prodMk ((boxScales b).continuous.comp (g.continuous.comp continuous_fst))⟩,
    fun c => ?_, ContinuousMap.ext fun z => boxAnchors_boxesAround x hb _⟩
  show boxesAround x hb (H (c, 0), boxScales b (g c)) = g c
  rw [hgH]
  exact boxesAround_boxAnchors x hb _ (shrinkFactor_boxAnchors x hb _)

/-- The anchors are a homotopy equivalence. -/
theorem exists_homotopyEquiv_boxAnchors :
    ∃ e : ContinuousMap.HomotopyEquiv (CubeFam.Hom d m N) (Anchors (Fin m) (boxUnion b)),
      e.toFun = boxAnchors x hb := by
  let one : BoxScales m d := fun _ _ => ⟨1, show (0 : ℝ) < 1 from one_pos⟩
  let inv : C(Anchors (Fin m) (boxUnion b), CubeFam.Hom d m N) :=
    (boxesAround x hb).comp ⟨fun c => (c, one), continuous_id.prodMk continuous_const⟩
  let s : I → CubeFam.Hom d m N → BoxScales m d := fun t g j i =>
    ⟨(1 - t.1) * boxScales b g j i + t.1, by
      have h : (0 : ℝ) < boxScales b g j i := (boxScales b g j i).2
      show (0 : ℝ) < _
      rcases eq_or_lt_of_le t.2.2 with h₁ | h₁
      · rw [h₁]; norm_num
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h₁) h) t.2.1⟩
  have hs : Continuous fun q : I × CubeFam.Hom d m N => s q.1 q.2 :=
    continuous_pi fun j => continuous_pi fun i => Continuous.subtype_mk
      (show Continuous fun q : I × CubeFam.Hom d m N =>
          (1 - q.1.1) * (boxScales b q.2 j i : ℝ) + q.1.1 from
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp ((continuous_apply i).comp ((continuous_apply j).comp
          ((boxScales b).continuous.comp continuous_snd))))).add
        (continuous_subtype_val.comp continuous_fst)) _
  refine ⟨⟨boxAnchors x hb, inv, (ContinuousMap.Homotopic.symm ⟨⟨⟨fun q =>
      boxesAround x hb (boxAnchors x hb q.2, s q.1 q.2), (boxesAround x hb).continuous.comp
        (((boxAnchors x hb).continuous.comp continuous_snd).prodMk hs)⟩,
      fun g => ?_, fun g => ?_⟩⟩), ?_⟩, rfl⟩
  · show boxesAround x hb (boxAnchors x hb g, s 0 g) = g
    rw [show s 0 g = boxScales b g from funext fun j => funext fun i =>
      Subtype.ext (by simp [s])]
    exact boxesAround_boxAnchors x hb _ (shrinkFactor_boxAnchors x hb _)
  · show boxesAround x hb (boxAnchors x hb g, s 1 g) = boxesAround x hb (boxAnchors x hb g, one)
    rw [show s 1 g = one from funext fun j => funext fun i => Subtype.ext (by simp [s, one])]
  · have e : (boxAnchors x hb).comp inv = ContinuousMap.id _ :=
      ContinuousMap.ext fun c => boxAnchors_boxesAround x hb _
    rw [e]

end FieldTheoryResults.DefectTriple
