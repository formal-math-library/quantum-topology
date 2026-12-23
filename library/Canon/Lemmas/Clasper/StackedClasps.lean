/-
Disjoint claspers around the puncture of the thickened punctured plane, one above the other.
-/
import Canon.Lemmas.Clasper.ArcAngle
import Canon.Lemmas.Clasper.PuncturedWinding

/-!
# Clasps around a puncture, one above the other

The thickened punctured plane is cut into `l` slabs, and each of them gets a copy of the clasper
`Clasper.puncturedLeafEdge`, whose leaf runs around the puncture and whose disk-leaf meets the
vertical arc.  These claspers form an admissible graph scheme of `A`-degree `l`.  Surgery on `m` of
them makes the arc wind `m` times around the puncture.

## Main definitions and results

* `Clasper.slabLevel i`, `Clasper.slabMap i`: the map of the thickened punctured plane onto its
  `i`-th slab.
* `Clasper.slabSurgery i`: the surgery map of the clasper in the `i`-th slab.
* `Clasper.punctureAngle`: the angle by which the strings wind around the puncture, extended
  additively to the formal sums of classes of string links.
* `Clasper.exists_stackedClasps`: the scheme, its bracket and the angles of the links in it.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The slabs -/

variable {l : ℕ} (i : Fin l)

/-- The affine map of the interval onto the `i`-th of `l` equal parts of it. -/
def slabLevel (t : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one (((i : ℝ) + t) / l)

include i in
theorem natCast_pos_of_fin : (0 : ℝ) < l :=
  Nat.cast_pos.2 (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)

theorem fin_add_one_le : (i : ℝ) + 1 ≤ l := by exact_mod_cast i.2

theorem slab_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((i : ℝ) + t) / l ∈ Icc (0 : ℝ) 1 := by
  have h := natCast_pos_of_fin i
  have h' := fin_add_one_le i
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  exact ⟨div_nonneg (add_nonneg h0 ht.1) h.le, (div_le_one h).2 (by linarith [ht.2])⟩

theorem coe_slabLevel (t : unitInterval) : (slabLevel i t : ℝ) = ((i : ℝ) + t) / l :=
  coe_projIcc_of_mem (slab_mem_Icc i t.2)

theorem injective_slabLevel : Function.Injective (slabLevel i) := fun s t h => by
  have h1 := congrArg (Subtype.val : unitInterval → ℝ) h
  rw [coe_slabLevel, coe_slabLevel, div_left_inj' (natCast_pos_of_fin i).ne', add_right_inj] at h1
  exact Subtype.ext h1

theorem contMDiff_slabLevel : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (slabLevel i) :=
  (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff
    ((((contDiff_const (c := (i : ℝ))).add contDiff_id).div_const (l : ℝ)).contMDiff.comp
      contMDiff_subtypeVal_Icc) fun t => slab_mem_Icc i t.2

/-- The level of a height in the `i`-th slab lies strictly between the two ends of the slab. -/
theorem slabLevel_cylHeight_mem_Ioo (h : ℝ) :
    (slabLevel i (cylHeight h) : ℝ) ∈ Ioo ((i : ℝ) / l) (((i : ℝ) + 1) / l) := by
  rw [coe_slabLevel, coe_cylHeight]
  have h0 := natCast_pos_of_fin i
  exact ⟨div_lt_div_of_pos_right (by linarith [cylHeightReal_pos h]) h0,
    div_lt_div_of_pos_right (by linarith [cylHeightReal_lt_one h]) h0⟩

theorem slabLevel_cylHeight_pos (h : ℝ) : (0 : ℝ) < slabLevel i (cylHeight h) :=
  lt_of_le_of_lt (by positivity) (slabLevel_cylHeight_mem_Ioo i h).1

theorem slabLevel_cylHeight_lt_one (h : ℝ) : (slabLevel i (cylHeight h) : ℝ) < 1 :=
  lt_of_lt_of_le (slabLevel_cylHeight_mem_Ioo i h).2
    ((div_le_one (natCast_pos_of_fin i)).2 (fin_add_one_le i))

theorem preservesAt_slabLevel (h : ℝ) :
    (Manifold.Orientation.icc 0 1).PreservesAt (Manifold.Orientation.icc 0 1) (slabLevel i)
      (cylHeight h) := by
  have hl := natCast_pos_of_fin i
  have hpos := slabLevel_cylHeight_pos i h
  have hlt := slabLevel_cylHeight_lt_one i h
  rw [coe_slabLevel, coe_cylHeight] at hpos hlt
  have h1 : Manifold.lineOrientation.PreservesAt Manifold.lineOrientation
      (fun h => ((i : ℝ) + cylHeightReal h) / l) h :=
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
      (((hasDerivAt_cylHeightReal h).const_add _).div_const _) (by positivity) _
  have h2 := Manifold.Orientation.preservesAt_projIcc hpos hlt
  have hsm : ContDiff ℝ ∞ fun h => ((i : ℝ) + cylHeightReal h) / l :=
    (contDiff_const.add contDiff_cylHeightReal).div_const _
  have h3 : Manifold.lineOrientation.PreservesAt (Manifold.Orientation.icc 0 1)
      (slabLevel i ∘ cylHeight) h := by
    have h4 := Manifold.Orientation.PreservesAt.comp
      (f := fun h => ((i : ℝ) + cylHeightReal h) / l) h2 h1
      (((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞) _ ⟨hpos.le, hlt.le⟩).contMDiffAt
        (Icc_mem_nhds hpos hlt)).mdifferentiableAt (by simp))
      (hsm.contMDiff.mdifferentiableAt (by simp))
    have e : slabLevel i ∘ cylHeight =
        projIcc 0 1 zero_le_one ∘ fun h => ((i : ℝ) + cylHeightReal h) / l := by
      funext h
      simp only [Function.comp_apply, slabLevel, coe_cylHeight]
    rw [e]
    exact h4
  exact Manifold.Orientation.PreservesAt.of_comp_right (preservesAt_cylHeight h) h3
    ((contMDiff_slabLevel i).mdifferentiableAt (by simp))
    (contMDiff_cylHeight.mdifferentiableAt (by simp))

/-- The map of the complement of the axis onto the interior of the `i`-th slab of the thickened
punctured plane. -/
def slabMap (p : axisCompl) : puncturedPlane × unitInterval :=
  Prod.map id (slabLevel i) (puncturedCylinderMap p)

theorem contMDiff_slabMap :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) ∞ (slabMap i) :=
  (contMDiff_id.prodMap (contMDiff_slabLevel i)).comp contMDiff_puncturedCylinderMap

theorem injective_slabMap : Function.Injective (slabMap i) :=
  (Function.injective_id.prodMap (injective_slabLevel i)).comp injective_puncturedCylinderMap

theorem slabMap_mem_interior (p : axisCompl) :
    slabMap i p ∈ (𝓘(ℝ, ℂ).prod (𝓡∂ 1)).interior (puncturedPlane × unitInterval) := by
  rw [ModelWithCorners.interior_prod]
  refine ⟨by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _, ?_⟩
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_unitInterval_iff]
  rintro (h0 | h1)
  · exact (slabLevel_cylHeight_pos i p.1.1).ne' h0
  · exact (slabLevel_cylHeight_lt_one i p.1.1).ne h1

theorem preserves_slabMap :
    (stdOr.restrictOpens axisCompl).Preserves
      (puncturedOrientation.prod (Manifold.Orientation.icc 0 1)) (slabMap i) := fun p =>
  Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
      (preservesAt_slabLevel i p.1.1) mdifferentiableAt_id
      ((contMDiff_slabLevel i).mdifferentiableAt (by simp)))
    (preserves_puncturedCylinderMap p)
    ((contMDiff_id.prodMap (contMDiff_slabLevel i)).mdifferentiableAt (by simp))
    (contMDiff_puncturedCylinderMap.mdifferentiableAt (by simp))

/-- The slabs are disjoint. -/
theorem disjoint_range_slabMap {i j : Fin l} (h : i ≠ j) :
    Disjoint (range (slabMap i)) (range (slabMap j)) := by
  wlog hij : i < j generalizing i j
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hij) h.symm)).symm
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 := (slabLevel_cylHeight_mem_Ioo i p.1.1).2
  have h2 := (slabLevel_cylHeight_mem_Ioo j q.1.1).1
  have h3 : (slabLevel j (cylHeight q.1.1) : ℝ) = slabLevel i (cylHeight p.1.1) :=
    congrArg (fun z : puncturedPlane × unitInterval => (z.2 : ℝ)) hq
  have h4 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have h5 := div_le_div_of_nonneg_right h4 (natCast_pos_of_fin i).le
  linarith

/-! ### The clasper in a slab and its surgery map -/

/-- The surgery map of the clasper in the `i`-th slab. -/
def slabSurgery : puncturedPlane × unitInterval → puncturedPlane × unitInterval :=
  Function.extend (slabMap i) (slabMap i ∘ axisSurgery) id

theorem slabSurgery_slabMap (p : axisCompl) :
    slabSurgery i (slabMap i p) = slabMap i (axisSurgery p) :=
  (injective_slabMap i).extend_apply _ _ p

theorem slabSurgery_of_notMem {q : puncturedPlane × unitInterval} (hq : q ∉ range (slabMap i)) :
    slabSurgery i q = q :=
  Function.extend_apply' _ _ _ hq

/-- A point lies on the vertical arc exactly when it lies over the base point. -/
theorem mem_carrier_puncturedStrand {q : puncturedPlane × unitInterval} :
    q ∈ puncturedStrand.carrier ↔ q.1 = puncturedBase := by
  rw [Link.mem_carrier]
  constructor
  · rintro (⟨i, t, ht⟩ | ⟨j, -⟩)
    · rw [← ht, puncturedStrand_arc]
    · exact j.elim0
  · exact fun h => Or.inl ⟨0, q.2, by rw [puncturedStrand_arc, ← h]⟩

theorem slabMap_mem_carrier_iff (p : axisCompl) :
    slabMap i p ∈ puncturedStrand.carrier ↔ p ∈ (Subtype.val : axisCompl → ℝ × ℂ) ⁻¹' stdLines :=
  (mem_carrier_puncturedStrand (q := slabMap i p)).trans
    ((mem_carrier_puncturedStrand (q := puncturedCylinderMap p)).symm.trans
      (puncturedCylinderMap_mem_carrier_iff p))

/-- The clasper in the `i`-th slab. -/
def slabLeafEdge : GraphClasper (puncturedOrientation.prod (Manifold.Orientation.icc 0 1))
    puncturedStrand.carrier :=
  axisLeafEdge.map _ _ (slabMap i) (contMDiff_slabMap i) (injective_slabMap i)
    (preserves_slabMap i) (slabMap_mem_interior i) (slabMap_mem_carrier_iff i)

theorem isSurgeryMap_slabLeafEdge : (slabLeafEdge i).IsSurgeryMap (slabSurgery i) :=
  isSurgeryMap_axisLeafEdge.map _ _ _ _ _

theorem carrier_slabLeafEdge :
    (slabLeafEdge i).carrier = Prod.map id (slabLevel i) '' puncturedLeafEdge.carrier := by
  rw [slabLeafEdge, puncturedLeafEdge, GraphClasper.carrier_map, GraphClasper.carrier_map,
    image_image]
  rfl

theorem carrier_slabLeafEdge_subset : (slabLeafEdge i).carrier ⊆ range (slabMap i) := by
  rw [slabLeafEdge, GraphClasper.carrier_map]
  exact image_subset_range _ _

theorem isConnected_carrier_slabLeafEdge : IsConnected (slabLeafEdge i).carrier := by
  rw [carrier_slabLeafEdge]
  exact isConnected_carrier_puncturedLeafEdge.image _
    (continuous_id.prodMap (contMDiff_slabLevel i).continuous).continuousOn

/-! ### The winding after one clasp -/

/-- The height of the model space over the part `1/4 ≤ u ≤ 3/4` of the interval, constant on both
sides of it. -/
def cutHeight (u : ℝ) : ℝ := Real.tan (Real.pi * (max (1 / 4) (min (3 / 4) u) - 1 / 2))

theorem continuous_cutHeight : Continuous cutHeight := by
  refine Real.continuousOn_tan_Ioo.comp_continuous (by fun_prop) fun s => ?_
  have h1 : (1 : ℝ) / 4 ≤ max (1 / 4) (min (3 / 4) s) := le_max_left _ _
  have h2 : max (1 / 4) (min (3 / 4) s) ≤ (3 : ℝ) / 4 := max_le (by norm_num) (min_le_left _ _)
  constructor <;> nlinarith [Real.pi_pos]

theorem cutHeight_of_nonpos {u : ℝ} (hu : u ≤ 0) : cutHeight u = -1 := by
  rw [cutHeight, min_eq_right (by linarith), max_eq_left (by linarith),
    show Real.pi * ((1 : ℝ) / 4 - 1 / 2) = -(Real.pi / 4) by ring, Real.tan_neg,
    Real.tan_pi_div_four]

theorem cutHeight_of_one_le {u : ℝ} (hu : 1 ≤ u) : cutHeight u = 1 := by
  rw [cutHeight, min_eq_left (by linarith), max_eq_right (by norm_num),
    show Real.pi * ((3 : ℝ) / 4 - 1 / 2) = Real.pi / 4 by ring, Real.tan_pi_div_four]

/-- The plane coordinate of the image of the vertical arc under the surgery map of the clasper in
the `i`-th slab. -/
theorem coe_slabSurgery_fst (s : unitInterval) :
    ((slabSurgery i (puncturedBase, s)).1 : ℂ) = claspStrand (cutHeight (l * (s : ℝ) - i)) := by
  have hl := natCast_pos_of_fin i
  by_cases hs : (puncturedBase, s) ∈ range (slabMap i)
  · obtain ⟨p, hp⟩ := hs
    have h1 : (slabSurgery i (slabMap i p)).1 = (puncturedSurgery (puncturedCylinderMap p)).1 := by
      rw [slabSurgery_slabMap, puncturedSurgery, injective_puncturedCylinderMap.extend_apply]
      rfl
    have h0 : (slabMap i p).1 = puncturedBase := congrArg Prod.fst hp
    have h2 : puncturedCylinderMap p = (puncturedBase, cylHeight p.1.1) := Prod.ext h0 rfl
    have h3 : (slabLevel i (cylHeight p.1.1) : ℝ) = s :=
      congrArg (fun z : puncturedPlane × unitInterval => (z.2 : ℝ)) hp
    have h4 : (l : ℝ) * s - i = cylHeight p.1.1 := by
      rw [← h3, coe_slabLevel]
      field_simp
      ring
    rw [← hp, h1, h2, coe_puncturedSurgery_fst, h4, cutHeight]
  · have h1 : (l : ℝ) * s - i ≤ 0 ∨ 1 ≤ (l : ℝ) * s - i := by
      by_contra h
      rw [not_or, not_le, not_le] at h
      have hmem : (l : ℝ) * s - i ∈ Icc (0 : ℝ) 1 := ⟨h.1.le, h.2.le⟩
      refine hs ⟨⟨(Real.tan (Real.pi * ((l : ℝ) * s - i - 1 / 2)), 26 / 5), ?_⟩, ?_⟩
      · show (26 / 5 : ℂ) ≠ 0
        norm_num
      · refine Prod.ext rfl (Subtype.ext ?_)
        have h2 := cylHeight_tan (s := ⟨(l : ℝ) * s - i, hmem⟩) h.1 h.2
        show (slabLevel i (cylHeight _) : ℝ) = s
        rw [h2, coe_slabLevel]
        field_simp
        ring
    have h2 : cutHeight (l * (s : ℝ) - i) = -1 ∨ cutHeight (l * (s : ℝ) - i) = 1 :=
      h1.imp cutHeight_of_nonpos cutHeight_of_one_le
    rw [slabSurgery_of_notMem i hs,
      claspStrand_of_one_le_abs (by rcases h2 with h2 | h2 <;> simp [h2])]
    rfl

/-- After surgery on the clasper in one slab the vertical arc winds once around the puncture. -/
theorem pathAngle_slabSurgery :
    pathAngle puncturedDir (fun s => slabSurgery i (puncturedBase, s)) = 2 * Real.pi := by
  obtain ⟨θ, hθc, hθ, hθ1⟩ := exists_angle_claspStrand
  have h := fin_add_one_le i
  have hc : Continuous fun s : ℝ => θ (cutHeight (l * s - i)) :=
    hθc.comp (continuous_cutHeight.comp (by fun_prop))
  rw [pathAngle_eq hc fun s => ?_, cutHeight_of_one_le (by linarith), cutHeight_of_nonpos (by simp),
    hθ1]
  unfold puncturedDir
  rw [coe_slabSurgery_fst, hθ]

/-- The vertical arc does not wind around the puncture. -/
theorem pathAngle_puncturedStrand (j : Fin 1) :
    pathAngle puncturedDir (puncturedStrand.arc j) = 0 := by
  rw [pathAngle_eq (β := fun _ => 0) continuous_const fun s => ?_, sub_self]
  unfold puncturedDir
  rw [puncturedStrand_arc, Circle.exp_zero]
  have h1 : ((puncturedBase : puncturedPlane) : ℂ) = ((26 / 5 : ℝ) : ℂ) := by
    show (26 / 5 : ℂ) = _
    push_cast
    rfl
  rw [h1]
  exact dir_ofReal_of_pos (by norm_num)

/-! ### Surgery in several slabs -/

/-- The surgery map for the claspers in the slabs of a set of indices. -/
def stackSurgery (s : Finset (Fin l)) (q : puncturedPlane × unitInterval) :
    puncturedPlane × unitInterval :=
  open Classical in
  if h : ∃ i ∈ s, q ∈ range (slabMap i) then slabSurgery h.choose q else q

theorem stackSurgery_of_mem {s : Finset (Fin l)} {i : Fin l} (hi : i ∈ s)
    {q : puncturedPlane × unitInterval} (hq : q ∈ range (slabMap i)) :
    stackSurgery s q = slabSurgery i q := by
  have h : ∃ i ∈ s, q ∈ range (slabMap i) := ⟨i, hi, hq⟩
  have e : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_range_slabMap hne) h.choose_spec.2 hq
  rw [stackSurgery, dif_pos h, e]

theorem stackSurgery_of_notMem {s : Finset (Fin l)} {q : puncturedPlane × unitInterval}
    (hq : ∀ i ∈ s, q ∉ range (slabMap i)) : stackSurgery s q = q :=
  dif_neg fun ⟨i, hi, h⟩ => hq i hi h

/-- The surgery map of a slab keeps the slab. -/
theorem slabSurgery_mem_range {q : puncturedPlane × unitInterval} (hq : q ∈ range (slabMap i)) :
    slabSurgery i q ∈ range (slabMap i) := by
  obtain ⟨p, rfl⟩ := hq
  exact ⟨_, (slabSurgery_slabMap i p).symm⟩

/-- The surgery map for some slabs keeps every other slab pointwise, and nothing enters it. -/
theorem stackSurgery_mem_range_iff {s : Finset (Fin l)} {i : Fin l} (hi : i ∉ s)
    (q : puncturedPlane × unitInterval) :
    stackSurgery s q ∈ range (slabMap i) ↔ q ∈ range (slabMap i) := by
  by_cases h : ∃ k ∈ s, q ∈ range (slabMap k)
  · obtain ⟨k, hk, hq⟩ := h
    have hd := Set.disjoint_left.1 (disjoint_range_slabMap fun e : k = i => hi (e ▸ hk))
    rw [stackSurgery_of_mem hk hq]
    exact iff_of_false (hd (slabSurgery_mem_range k hq)) (hd hq)
  · rw [stackSurgery_of_notMem fun k hk hq => h ⟨k, hk, hq⟩]

theorem slabSurgery_stackSurgery {s : Finset (Fin l)} {i : Fin l} (hi : i ∉ s)
    (q : puncturedPlane × unitInterval) :
    slabSurgery i (stackSurgery s q) = stackSurgery (insert i s) q := by
  by_cases hq : q ∈ range (slabMap i)
  · rw [stackSurgery_of_mem (Finset.mem_insert_self i s) hq, stackSurgery_of_notMem fun k hk =>
      Set.disjoint_left.1 (disjoint_range_slabMap fun e : i = k => hi (e ▸ hk)) hq]
  · rw [slabSurgery_of_notMem i fun h => hq ((stackSurgery_mem_range_iff hi q).1 h)]
    by_cases h : ∃ k ∈ s, q ∈ range (slabMap k)
    · obtain ⟨k, hk, hqk⟩ := h
      rw [stackSurgery_of_mem hk hqk, stackSurgery_of_mem (Finset.mem_insert_of_mem hk) hqk]
    · rw [stackSurgery_of_notMem fun k hk hqk => h ⟨k, hk, hqk⟩, stackSurgery_of_notMem]
      intro k hk hqk
      rcases Finset.mem_insert.1 hk with rfl | hk
      exacts [hq hqk, h ⟨k, hk, hqk⟩]

/-- The image of the vertical arc under the surgery map for some slabs is a string link. -/
theorem exists_stringLink_stackSurgery (s : Finset (Fin l)) :
    ∃ γ' : StringLink 𝓘(ℝ, ℂ) (fun _ : Fin 1 => puncturedBase),
      ∀ j t, γ'.arc j t = stackSurgery s (puncturedStrand.arc j t) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨puncturedStrand, fun j t => (stackSurgery_of_notMem (by simp)).symm⟩
  | insert i s hi ih =>
    obtain ⟨γ', hγ'⟩ := ih
    have hcar : ∀ p, slabMap i p ∈ γ'.carrier ↔
        p ∈ (Subtype.val : axisCompl → ℝ × ℂ) ⁻¹' stdLines := by
      intro p
      rw [← slabMap_mem_carrier_iff i p, Link.mem_carrier, Link.mem_carrier]
      refine or_congr (exists_congr fun j => exists_congr fun t => ?_)
        (exists_congr fun j => j.elim0)
      rw [hγ']
      have hk : ∀ q ∈ range (slabMap i), stackSurgery s q = q := fun q hq =>
        stackSurgery_of_notMem fun k hk =>
          Set.disjoint_left.1 (disjoint_range_slabMap fun e : i = k => hi (e ▸ hk)) hq
      constructor
      · intro h
        rw [← h, hk]
        exact (stackSurgery_mem_range_iff hi _).1 (h ▸ mem_range_self p)
      · intro h
        rw [h, hk _ (mem_range_self p)]
    obtain ⟨γ'', -, h, -⟩ := Link.exists_isSurgery_of_isSurgeryMap (γ := γ')
      (isSurgeryMap_axisLeafEdge.map (contMDiff_slabMap i) (injective_slabMap i)
        (preserves_slabMap i) (slabMap_mem_interior i) hcar)
    exact ⟨γ'', fun j t => by rw [h, hγ']; exact slabSurgery_stackSurgery hi _⟩

/-- The angle by which the string of a string link on one string in the thickened punctured plane
winds around the puncture, extended additively to the formal sums of classes of such links. -/
def punctureAngle :
    FreeAbelianGroup (Quot (Link.Equivalent (I := 𝓘(ℝ, ℂ).prod (𝓡∂ 1))
      (M := puncturedPlane × unitInterval)
      (P := fun e : Fin 1 × Bool => (puncturedBase, if e.2 then 1 else 0)) (c := 0))) →+ ℝ :=
  Link.arcAngle ⟨puncturedDir, continuous_puncturedDir⟩ 0

/-- **Clasps around the puncture, one above the other**: an admissible graph scheme of `l`
claspers of `A`-degree one such that surgery on `m` of them makes the vertical arc wind `m` times
around the puncture. -/
theorem exists_stackedClasps (l : ℕ) :
    ∃ (S : Fin l → GraphClasper (puncturedOrientation.prod (Manifold.Orientation.icc 0 1))
        puncturedStrand.carrier)
      (R : Finset (Fin l) → StringLink 𝓘(ℝ, ℂ) fun _ : Fin 1 => puncturedBase),
      IsGraphScheme false true false S ∧ (∀ i, (S i).aDegree = 1) ∧
      puncturedStrand.IsSchemeBracket S
        (∑ s : Finset (Fin l), (-1 : ℤ) ^ (l - s.card) • FreeAbelianGroup.of (Quot.mk _ (R s))) ∧
      ∀ s, punctureAngle (FreeAbelianGroup.of (Quot.mk _ (R s))) = s.card * (2 * Real.pi) := by
  choose R hR using exists_stringLink_stackSurgery (l := l)
  have hN : Pairwise fun i j : Fin l => Disjoint (range (slabMap i)) (range (slabMap j)) :=
    fun i j h => disjoint_range_slabMap h
  refine ⟨slabLeafEdge, R, ⟨fun i j h => (hN h).mono (carrier_slabLeafEdge_subset i)
      (carrier_slabLeafEdge_subset j), fun i => ⟨isConnected_carrier_slabLeafEdge i, by simp,
      fun _ => GraphClasper.isAdmissible_of_isConnected (isConnected_carrier_slabLeafEdge i)
        (0 : Fin 1), by simp⟩⟩,
    fun i => (GraphClasper.aDegree_of_isConnected _ (isConnected_carrier_slabLeafEdge i)).trans rfl,
    ⟨fun i => range (slabMap i), slabSurgery, stackSurgery, R, hN,
      fun i => ⟨carrier_slabLeafEdge_subset i, isSurgeryMap_slabLeafEdge i,
        fun p hp => slabSurgery_of_notMem i hp⟩,
      fun s i hi p hp => stackSurgery_of_mem hi hp, fun s p hp => stackSurgery_of_notMem hp,
      fun s => ⟨hR s, fun j => j.elim0⟩, rfl⟩, fun s => ?_⟩
  have key := Link.pathAngle_surgeries ⟨puncturedDir, continuous_puncturedDir⟩ 0 hN
    (fun i p hp => slabSurgery_of_notMem i hp) (fun s i hi p hp => stackSurgery_of_mem hi hp)
    (fun s p hp => stackSurgery_of_notMem hp) (fun s t => hR s 0 t) s
  have hone : ∀ i : Fin l, pathAngle puncturedDir ((R {i}).arc 0) = 2 * Real.pi := fun i => by
    rw [← pathAngle_slabSurgery i]
    congr 1
    funext t
    rw [hR]
    exact Link.apply_singleton (fun p hp => slabSurgery_of_notMem i hp)
      (fun s i hi p hp => stackSurgery_of_mem hi hp) (fun s p hp => stackSurgery_of_notMem hp) _
  refine (Link.arcAngle_of _ _ _).trans (key.trans ?_)
  simp only [ContinuousMap.coe_mk, pathAngle_puncturedStrand, hone, zero_add, sub_zero,
    Finset.sum_const, nsmul_eq_mul]

end Clasper
