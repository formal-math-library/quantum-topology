import Canon.Lemmas.Blob.Arcs
import Canon.Lemmas.BlobComplex.CircleEvaluation
import Canon.Lemmas.CategoryTheory.Linear.SingleObj
import Canon.Lemmas.QuantisationTheory.BlobCircle.TwoMarks
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Tests for arcs, fields and evaluation on the circle

* The arcs are exactly the closed subsets homeomorphic to the unit interval, each given once;
  they start at every point, run forwards from it and have every length between `0` and `1`.
* An arc is Mathlib's closed interval of the circular order between its two ends.
* Evaluation along an arc with one mark gives its label, with none an identity, with two their
  composite in the order of the orientation, and keeps the marks outside.
* The composite stands at the middle of the arc.  Two labelled markings with the same evaluation
  agree outside the arc and at its two ends, so this position loses nothing.
* A field with two marks in the first quarter and one outside evaluates to the field with their
  composite at the middle and the outside mark unchanged.
* Evaluating twice along an arc is evaluating once.
* A field with no mark at an end of an arc has evaluation zero there exactly when it is a
  combination of differences `y - χ(e(y))`: the local relations of the source.
* Without marks the evaluation is the identity, so over the rationals it is not zero.
* A marking of an arc has its points, pairwise different, strictly inside, each labelled by any
  morphism between the objects beside it; one without points has one object; every set of interior
  points with objects between and morphisms at them gives one; they are a basis of the fields on
  the arc; the part of a circle marking in an arc has exactly the circle marking's points there.
* On the fields of one arc evaluation gives the identity without marks, the label of one mark and
  the composite of two in the order of the orientation; over the rationals `1`, `2` and `6`, and
  over matrices the product in that order and not in the other.  It
  has the one-mark fields as a section, and its kernel is spanned by the differences between a
  field and the one-mark field of its evaluation; making fields linear in each label is onto and
  takes away only such relations.  On the part of a circle field in an arc it is the composite
  along the segment.
* The fields are spanned by labelled markings, and evaluation is additive in each label inside the
  arc: so the difference of a sum of labels and the two summands is a local relation there, and
  taking fields linear in each label drops no more.
* Over the two by two matrices the marks `e₁₂`, then `e₂₁`, evaluate to `e₂₂`, not `e₁₁`.
* Three quarters of the circle, and a quarter not starting at the base point, are arcs.
* With an involution on the morphisms, the source's marks in either direction, modulo reversing a
  point with the starred label, are the markings of the arc.
-/

noncomputable section

namespace BlobComplex.Circle.EvaluationSanity

open CategoryTheory Set UnitAddCircle Classical
open CategoryTheory.ArrowWord (mk)

universe u v w

/-- An arc is closed and homeomorphic to the unit interval. -/
theorem toSet_isClosed_and_homeomorph (J : Arc) :
    IsClosed J.toSet ∧ Nonempty (Icc (0 : ℝ) 1 ≃ₜ J.toSet) := by
  have hc : Continuous fun t : Icc (0 : ℝ) 1 =>
      (⟨J.start + ((J.length * t.1 : ℝ) : UnitAddCircle), _, ⟨mul_nonneg J.length_pos.le t.2.1,
        mul_le_of_le_one_right J.length_pos.le t.2.2⟩, rfl⟩ : J.toSet) :=
    ((continuous_add_coe J.start).comp (continuous_const.mul continuous_subtype_val)).subtype_mk _
  refine ⟨((isCompact_Icc.image (continuous_add_coe J.start))).isClosed,
    ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨fun s t h => ?_, fun x => ?_⟩) hc⟩⟩
  · have e := congrArg (fun z : J.toSet => offset J.start z.1) h
    have hb : ∀ r : Icc (0 : ℝ) 1, 0 ≤ J.length * r.1 ∧ J.length * r.1 < 1 := fun r =>
      ⟨mul_nonneg J.length_pos.le r.2.1,
        (mul_le_of_le_one_right J.length_pos.le r.2.2).trans_lt J.length_lt_one⟩
    simp only [offset_add (hb s).1 (hb s).2, offset_add (hb t).1 (hb t).2] at e
    exact Subtype.ext (mul_left_cancel₀ J.length_pos.ne' e)
  · obtain ⟨_, t, ht, rfl⟩ := x
    refine ⟨⟨t / J.length, div_nonneg ht.1 J.length_pos.le, (div_le_one J.length_pos).2 ht.2⟩, ?_⟩
    simp [mul_div_cancel₀ _ J.length_pos.ne']

/-- Arcs start at every point and have every length strictly between `0` and `1`. -/
theorem exists_arc_start_length : ∀ (x : UnitAddCircle) (l : ℝ), 0 < l → l < 1 →
    ∃ J : Arc, J.start = x ∧ J.length = l :=
  fun x l h₀ h₁ => ⟨⟨x, l, h₀, h₁⟩, rfl, rfl⟩

/-- Every closed subset homeomorphic to the unit interval is an arc. -/
theorem exists_arc_of_homeomorph {S : Set UnitAddCircle} (hS : IsClosed S)
    (e : S ≃ₜ Icc (0 : ℝ) 1) : ∃ J : Arc, J.toSet = S := by
  obtain ⟨a, b, hab, hb, rfl⟩ := exists_Icc_of_homeomorph hS e
  refine ⟨⟨(a : UnitAddCircle), b - a, sub_pos.2 hab, by linarith⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨a + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, AddCircle.coe_add ..⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    show (a : UnitAddCircle) + ((t - a : ℝ) : UnitAddCircle) = (t : UnitAddCircle)
    rw [← AddCircle.coe_add, add_sub_cancel]

/-- An arc runs forwards from its first point: it has the points at offset at most its length. -/
theorem mem_arc_toSet_iff (J : Arc) (x : UnitAddCircle) :
    x ∈ J.toSet ↔ offset J.start x ≤ J.length :=
  Arc.mem_toSet

/-- An arc is determined by its points, so first point and length are no further datum. -/
theorem arc_toSet_injective : Function.Injective Arc.toSet :=
  fun _ _ => Arc.eq_of_toSet_eq

/-- Value. The quarter from the base point contains `1/8` and not `7/8`. -/
theorem quarterArc_points (J : Arc) (h₀ : J.start = 0) (hl : J.length = 1 / 4) :
    ((1 / 8 : ℝ) : UnitAddCircle) ∈ J.toSet ∧ ((7 / 8 : ℝ) : UnitAddCircle) ∉ J.toSet := by
  have h : ∀ t : ℝ, 0 ≤ t → t < 1 → ((t : UnitAddCircle) ∈ J.toSet ↔ t ≤ 1 / 4) := fun t ht ht' => by
    rw [mem_arc_toSet_iff, h₀, hl, offset_eq ht ht' (zero_add _)]
  rw [h _ (by norm_num) (by norm_num), h _ (by norm_num) (by norm_num)]
  norm_num

/-- Value. Three quarters of the circle from the base point form an arc. -/
theorem threeQuarters_isArc :
    ∃ J : Arc, J.toSet = (fun t : ℝ => (t : UnitAddCircle)) '' Icc 0 (3 / 4) :=
  ⟨⟨0, 3 / 4, by norm_num, by norm_num⟩, by simp [Arc.toSet]⟩

/-- Value. The third quarter of the circle forms an arc. -/
theorem thirdQuarter_isArc :
    ∃ J : Arc, J.toSet = (fun t : ℝ => (t : UnitAddCircle)) '' Icc (1 / 2) (3 / 4) := by
  refine ⟨⟨((1 / 2 : ℝ) : UnitAddCircle), 1 / 4, by norm_num, by norm_num⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 / 2 + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, AddCircle.coe_add ..⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - 1 / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    show ((1 / 2 : ℝ) : UnitAddCircle) + ((t - 1 / 2 : ℝ) : UnitAddCircle) = (t : UnitAddCircle)
    rw [← AddCircle.coe_add, add_sub_cancel]

section Unmarked

attribute [local instance] SingleObj.linearOfAlgebra

/-- The circle without marks. -/
def blankMarking : Marking (SingleObj ℚ) := ⟨∅, LocallyConstant.const _ ⟨⟩⟩

/-- The blank field, with coefficient one. -/
def blankField : Fields ℚ (SingleObj ℚ) := blankMarking.field ℚ fun _ => (1 : ℚ)

/-- Value. An arc without marks evaluates to an identity: the blank field does not evaluate to
zero. -/
theorem evaluateWithin_blank_ne_zero (J : Arc) : evaluateWithin ℚ J blankField ≠ 0 := fun hz => by
  have hJ : blankMarking.Avoids J := by constructor <;> simp [blankMarking]
  rw [blankField, evaluateWithin_field ℚ hJ] at hz
  have : Subsingleton ↥(blankMarking.collapse J hJ).points :=
    ⟨fun p q => Subtype.ext (by
      have h₁ := blankMarking.mem_collapsePoints.1 p.2
      have h₂ := blankMarking.mem_collapsePoints.1 q.2
      simp [blankMarking] at h₁ h₂
      exact h₁.trans h₂.symm)⟩
  let q : ↥(blankMarking.collapse J hJ).points := ⟨_, blankMarking.mid_mem_collapsePoints J⟩
  have hmid : blankMarking.collapseLabels J hJ (fun _ => (1 : ℚ)) q = (1 : ℚ) := by
    have hi : blankMarking.inner J.start J.length = [] := List.eq_nil_iff_forall_not_mem.2
      fun t ht => by
        obtain ⟨⟨p, hp, -⟩, -⟩ := blankMarking.mem_inner.1 ht
        simp [blankMarking] at hp
    have e := Marking.mk_collapseLabels_mid (J := J) (hJ := hJ) (fun _ => (1 : ℚ))
    rw [Marking.segmentWord, hi, List.map_nil, List.prod_nil, mul_one, Marking.wordAt,
      dif_pos q.2] at e
    exact ArrowWord.mk_injective e
  have := congrArg (fun x : Fields ℚ (SingleObj ℚ) => PiTensorProduct.lift
    (show MultilinearMap ℚ (fun _ : ↥(blankMarking.collapse J hJ).points => ℚ) ℚ from
      MultilinearMap.ofSubsingleton ℚ ℚ ℚ q LinearMap.id)
    (DirectSum.component ℚ _ _ (blankMarking.collapse J hJ) x)) hz
  simp [Marking.field] at this
  exact one_ne_zero (α := ℚ) (hmid.symm.trans this)

end Unmarked

variable {C : Type u} [Category.{v} C] {M : Marking C} {J : Arc} (hJ : M.Avoids J) (f : M.Labels)

/-- Without marks in the arc the label at the middle is the identity of the object on it. -/
theorem collapse_none (h : ∀ p ∈ M.points, J.length ≤ offset J.start p) :
    Marking.wordAt (M.collapseLabels J hJ f) J.mid = mk (𝟙 (M.after J.start)) := by
  have hi : M.inner J.start J.length = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht => by
    obtain ⟨⟨p, hp, rfl⟩, hlt⟩ := M.mem_inner.1 ht
    linarith [h p hp]
  rw [Marking.mk_collapseLabels_mid, Marking.segmentWord, hi, List.map_nil, List.prod_nil, mul_one]

/-- With one mark in the arc the label at the middle is the label of that mark. -/
theorem collapse_one (p : ↥M.points) (hp : offset J.start p.1 < J.length)
    (h : ∀ q ∈ M.points, offset J.start q < J.length → q = p.1) :
    Marking.wordAt (M.collapseLabels J hJ f) J.mid = mk (f p) := by
  have hi : M.inner J.start J.length = [offset J.start p.1] := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) (by simp)
      ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by simp)).2 fun t => ?_)
    show t ∈ M.inner J.start J.length ↔ t ∈ [offset J.start p.1]
    rw [Marking.mem_inner, List.mem_singleton]
    exact ⟨fun ⟨⟨q, hq, e⟩, hlt⟩ => by rw [← e, h q hq (e ▸ hlt)],
      fun e => ⟨⟨p.1, p.2, e.symm⟩, e ▸ hp⟩⟩
  have ha : M.after J.start = M.before p.1 := by
    have := M.after_eq_before (x := J.start) (a := 0) (b := offset J.start p.1)
      (offset_pos fun e => hJ.1 (e ▸ p.2)) fun t ht hm => by
        have := h _ hm (by rw [offset_add ht.1.le (by linarith [ht.2, offset_lt_one J.start p.1])]
                           exact ht.2.trans hp)
        have e := congrArg (offset J.start) this
        rw [offset_add ht.1.le (by linarith [ht.2, offset_lt_one J.start p.1])] at e
        linarith [ht.2]
    simpa [add_offset] using this
  rw [Marking.mk_collapseLabels_mid, Marking.segmentWord, hi, List.map_singleton,
    List.prod_singleton, add_offset, Marking.wordAt, dif_pos p.2, ha, ArrowWord.mk_mul_mk,
    Category.id_comp]

/-- With two marks in the arc the label at the middle is their composite, the earlier one in the
orientation first. -/
theorem collapse_two (p q : ↥M.points) (hpq : offset J.start p.1 < offset J.start q.1)
    (hq : offset J.start q.1 < J.length)
    (h : ∀ r ∈ M.points, offset J.start r < J.length → r = p.1 ∨ r = q.1) :
    ∃ (e₀ : M.after J.start = M.before p.1) (e₁ : M.after p.1 = M.before q.1),
      Marking.wordAt (M.collapseLabels J hJ f) J.mid =
        mk (eqToHom e₀ ≫ f p ≫ eqToHom e₁ ≫ f q) := by
  have hi : M.inner J.start J.length = [offset J.start p.1, offset J.start q.1] := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) (by simp [hpq.le])
      ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by simp [hpq.ne])).2 fun t => ?_)
    show t ∈ M.inner J.start J.length ↔ t ∈ [offset J.start p.1, offset J.start q.1]
    rw [Marking.mem_inner, List.mem_pair]
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, hlt⟩
      rcases h r hr hlt with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      exacts [⟨⟨p.1, p.2, rfl⟩, hpq.trans hq⟩, ⟨⟨q.1, q.2, rfl⟩, hq⟩]
  have hp0 : 0 < offset J.start p.1 := offset_pos fun e => hJ.1 (e ▸ p.2)
  have hfree : ∀ a b : ℝ, 0 ≤ a → b ≤ offset J.start q.1 →
      (b ≤ offset J.start p.1 ∨ offset J.start p.1 ≤ a) → M.Free J.start (Ioo a b) := by
    intro a b ha hb hab t ht hm
    have e : offset J.start (J.start + (t : UnitAddCircle)) = t :=
      offset_add (ha.trans ht.1.le) (by linarith [ht.2, offset_lt_one J.start q.1])
    rcases h _ hm (by rw [e]; linarith [ht.2]) with h' | h' <;> rw [h'] at e
    · rcases hab with hab | hab <;> linarith [ht.1, ht.2]
    · linarith [ht.2]
  have e₀ : M.after J.start = M.before p.1 := by
    simpa [add_offset] using
      M.after_eq_before hp0 (hfree 0 _ le_rfl hpq.le (Or.inl le_rfl))
  have e₁ : M.after p.1 = M.before q.1 := by
    simpa [add_offset] using
      M.after_eq_before hpq (hfree _ _ hp0.le le_rfl (Or.inr le_rfl))
  refine ⟨e₀, e₁, ?_⟩
  rw [Marking.mk_collapseLabels_mid, Marking.segmentWord, hi]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, add_offset]
  rw [show Marking.wordAt f p.1 = mk (f p) from dif_pos p.2,
    show Marking.wordAt f q.1 = mk (f q) from dif_pos q.2]
  rw [← ArrowWord.mk_eqToHom_comp e₁ (f q), ArrowWord.mk_mul_mk,
    ← ArrowWord.mk_eqToHom_comp e₀ (f p ≫ _), ArrowWord.mk_mul_mk, Category.id_comp]

/-- The marks outside the arc and their labels are kept. -/
theorem collapse_outside {x : UnitAddCircle} (hx : J.length < offset J.start x) :
    (x ∈ (M.collapse J hJ).points ↔ x ∈ M.points) ∧
      Marking.wordAt (M.collapseLabels J hJ f) x = Marking.wordAt f x :=
  ⟨Marking.mem_collapse_points_iff (Or.inr hx.le), Marking.mk_collapseLabels_of_lt f hx⟩

omit [Category.{v} C] in
/-- Two markings with one collapse have the same marks and objects outside the arc, and the same
objects at its two ends. -/
theorem eq_outside_of_collapse_eq {M' : Marking C} (hJ' : M'.Avoids J)
    (h : M.collapse J hJ = M'.collapse J hJ') {x : UnitAddCircle}
    (hx : x = J.start ∨ J.length ≤ offset J.start x) :
    (x ∈ M.points ↔ x ∈ M'.points) ∧
      ∀ (h₁ : x ∉ M.points) (h₂ : x ∉ M'.points), M.at' x h₁ = M'.at' x h₂ := by
  refine ⟨by rw [← Marking.mem_collapse_points_iff (hJ := hJ) hx,
    ← Marking.mem_collapse_points_iff (hJ := hJ') hx, h], fun h₁ h₂ => ?_⟩
  have hc₁ : x ∉ (M.collapse J hJ).points := fun hp => h₁ ((Marking.mem_collapse_points_iff hx).1 hp)
  have hc₂ : x ∉ (M'.collapse J hJ').points := fun hp => h₂ ((Marking.mem_collapse_points_iff hx).1 hp)
  rw [← Marking.collapse_at' hx hc₁, ← Marking.collapse_at' hx hc₂]
  congr 1

variable (k : Type w) [CommRing k] [Preadditive C] [CategoryTheory.Linear k C]

include hJ in
/-- Evaluating twice along an arc is evaluating once. -/
theorem evaluateWithin_evaluateWithin_self : evaluateWithin k J (evaluateWithin k J (M.field k f)) = evaluateWithin k J (M.field k f) :=
  evaluateWithin_evaluateWithin_field k (S := J) (T := J) subset_rfl hJ hJ f

omit hJ f in
/-- A field with no mark at an end of `J` evaluates to zero along `J` exactly when it lies in the
span of the differences between a field and the same field with its part in `J` replaced by one
point carrying the evaluation of that part. -/
theorem evaluateWithin_eq_zero_iff_mem_span {x : Fields k C}
    (hx : ∀ N : Marking C, x N ≠ 0 → N.Avoids J) :
    evaluateWithin k J x = 0 ↔ x ∈ Submodule.span k {z | ∃ (N : Marking C) (g : N.Labels),
      N.Avoids J ∧ z = N.field k g - evaluateWithin k J (N.field k g)} := by
  constructor
  · intro h
    suffices ∀ N : Marking C, N.Avoids J → ∀ t,
        DirectSum.lof k _ _ N t - evaluateWithin k J (DirectSum.lof k _ _ N t) ∈ Submodule.span k {z | ∃ (N : Marking C)
          (g : N.Labels), N.Avoids J ∧ z = N.field k g - evaluateWithin k J (N.field k g)} by
      have e : x = x - evaluateWithin k J x := by rw [h, sub_zero]
      rw [e, ← DirectSum.sum_support_of x, map_sum, ← Finset.sum_sub_distrib]
      refine sum_mem fun N hN => ?_
      rw [← DirectSum.lof_eq_of k]
      exact this N (hx N (DFinsupp.mem_support_iff.1 hN)) _
    intro N hN t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r g =>
      rw [map_smul, map_smul]
      erw [← smul_sub]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨N, g, hN, rfl⟩)
    | add a b ha hb => rw [map_add, map_add, add_sub_add_comm]; exact add_mem ha hb
  · intro h
    clear hx
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨N, g, hN, rfl⟩ := hz
      rw [map_sub, evaluateWithin_evaluateWithin_self (M := N) hN g k, sub_self]
    | zero => rw [map_zero]
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha => simp [ha]

omit hJ f in
/-- Every field is a combination of markings labelled by morphisms. -/
theorem span_labelled_markings :
    Submodule.span k {z : Fields k C | ∃ (N : Marking C) (g : N.Labels), z = N.field k g} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | of N t =>
    rw [← DirectSum.lof_eq_of k]
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r g =>
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨N, g, rfl⟩)
    | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)

omit k in
/-- The composite in an arc is additive in each label: replacing a label by `v + w` gives the sum
of the composites with `v` and with `w`. -/
theorem collapseLabels_update_add (p : ↥M.points) (v w : M.before p.1 ⟶ M.after p.1) :
    M.collapseLabels J hJ (Function.update f p (v + w)) (M.collapseMap J hJ p) =
      M.collapseLabels J hJ (Function.update f p v) (M.collapseMap J hJ p) +
        M.collapseLabels J hJ (Function.update f p w) (M.collapseMap J hJ p) := by
  obtain ⟨a, b, h⟩ := Marking.exists_collapseLabels_update (hJ := hJ) f p
  rw [h, h, h, Preadditive.add_comp, Preadditive.comp_add]

section Value

attribute [local instance] SingleObj.linearOfAlgebra

variable {A : Type} [Ring A] [Algebra ℚ A]

/-- Marks at `1/16`, `3/16` and `3/4` of the circle. -/
def threeMarks : Marking (SingleObj A) :=
  ⟨{((1 / 16 : ℝ) : UnitAddCircle), ((3 / 16 : ℝ) : UnitAddCircle), ((3 / 4 : ℝ) : UnitAddCircle)},
    LocallyConstant.const _ ⟨⟩⟩

/-- Marks at `1/8` and `3/4` of the circle. -/
def twoMarks : Marking (SingleObj A) :=
  ⟨{((1 / 8 : ℝ) : UnitAddCircle), ((3 / 4 : ℝ) : UnitAddCircle)}, LocallyConstant.const _ ⟨⟩⟩

/-- The first quarter of the circle. -/
def firstQuarter : Arc := ⟨0, 1 / 4, by norm_num, by norm_num⟩

/-- Value. Along the first quarter the marks at `1/16` and `3/16` labelled `a` and `b` become one
mark at `1/8` labelled by the composite `a` then `b`, which in the one-object category is the
product `b * a`; the mark at `3/4` keeps its label. -/
theorem evaluateWithin_threeMarks (a b c : A) :
    evaluateWithin ℚ firstQuarter ((threeMarks (A := A)).field ℚ fun p =>
        if p.1 = ((1 / 16 : ℝ) : UnitAddCircle) then a
        else if p.1 = ((3 / 16 : ℝ) : UnitAddCircle) then b else c) =
      (twoMarks (A := A)).field ℚ fun p =>
        if p.1 = ((1 / 8 : ℝ) : UnitAddCircle) then b * a else c := by
  have o : ∀ t : ℝ, 0 ≤ t → t < 1 → offset firstQuarter.start (t : UnitAddCircle) = t :=
    fun t h₀ h₁ => offset_eq h₀ h₁ (zero_add _)
  have ne : ∀ s t : ℝ, 0 ≤ s → s < 1 → 0 ≤ t → t < 1 → s ≠ t →
      (s : UnitAddCircle) ≠ (t : UnitAddCircle) := fun s t hs hs' ht ht' h e =>
    h (by rw [← o s hs hs', e, o t ht ht'])
  have hmid : firstQuarter.mid = ((1 / 8 : ℝ) : UnitAddCircle) := by
    show (0 : UnitAddCircle) + ((1 / 4 / 2 : ℝ) : UnitAddCircle) = _
    rw [zero_add]; norm_num
  have hJ : (threeMarks (A := A)).Avoids firstQuarter := by
    have h0 : firstQuarter.start = ((0 : ℝ) : UnitAddCircle) := rfl
    have h1 : firstQuarter.finish = ((1 / 4 : ℝ) : UnitAddCircle) := zero_add _
    constructor <;> intro h <;> simp only [threeMarks, h0, h1, Finset.mem_insert,
      Finset.mem_singleton] at h <;> rcases h with h | h | h <;>
      exact ne _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  have hpts : ((threeMarks (A := A)).collapse firstQuarter hJ).points = (twoMarks (A := A)).points := by
    ext x
    show x ∈ (threeMarks (A := A)).collapsePoints firstQuarter ↔ _
    simp only [Marking.mem_collapsePoints, hmid, twoMarks, threeMarks, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | ⟨rfl | rfl | rfl, h⟩)
      · exact Or.inl h
      all_goals first
        | exact Or.inr rfl
        | (rw [o _ (by norm_num) (by norm_num)] at h; norm_num [firstQuarter] at h)
    · rintro (h | rfl)
      · exact Or.inl h
      · refine Or.inr ⟨Or.inr (Or.inr rfl), ?_⟩
        rw [o _ (by norm_num) (by norm_num)]; norm_num [firstQuarter]
  rw [evaluateWithin_field ℚ hJ]
  refine Marking.field_ext ℚ hpts (fun _ _ _ => rfl) fun x hx => ?_
  rw [hpts] at hx
  have hw : ∀ {M : Marking (SingleObj A)} (f : M.Labels) (y : UnitAddCircle) (hy : y ∈ M.points),
      Marking.wordAt f y = mk (f ⟨y, hy⟩) := fun f y hy => dif_pos hy
  simp only [twoMarks, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · obtain ⟨e₀, e₁, e⟩ := collapse_two hJ
      (fun p => if p.1 = ((1 / 16 : ℝ) : UnitAddCircle) then a
        else if p.1 = ((3 / 16 : ℝ) : UnitAddCircle) then b else c)
      ⟨_, Finset.mem_insert_self _ _⟩ ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      (by rw [o _ (by norm_num) (by norm_num), o _ (by norm_num) (by norm_num)]; norm_num)
      (by rw [o _ (by norm_num) (by norm_num)]; norm_num [firstQuarter])
      (fun r hr h => by
        simp only [threeMarks, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [o _ (by norm_num) (by norm_num)] at h; norm_num [firstQuarter] at h)
    rw [← hmid, e, hw _ _ (by rw [hmid]; simp [twoMarks])]
    refine congrArg mk ?_
    rw [if_pos rfl, if_neg (ne (3 / 16) (1 / 16) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)), if_pos rfl, if_pos rfl]
    simp only [eqToHom_refl, Category.id_comp, SingleObj.comp_as_mul]
  · rw [(collapse_outside hJ _ (by
        rw [o _ (by norm_num) (by norm_num)]; norm_num [firstQuarter])).2,
      hw _ _ (by simp [threeMarks]), hw _ _ (by simp [twoMarks])]
    refine congrArg mk ?_
    rw [if_neg (ne (3 / 4) (1 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)), if_neg (ne (3 / 4) (3 / 16) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)), if_neg (ne (3 / 4) (1 / 8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))]

end Value

section OneArc

open Function TensorProduct
open scoped DirectSum

/-- The shape on an arc without marks, one object on it. -/
def noMark {C : Type u} (J : Arc) (a : C) : ArcShape J a a :=
  ⟨⟨0, Fin.elim0, fun _ => a⟩, fun i => i.elim0, fun i => i.elim0, rfl, rfl⟩

/-- One mark at the middle of an arc, between `a` and `b`. -/
def oneMark {C : Type u} (J : Arc) (a b : C) : ArcShape J a b :=
  ⟨⟨1, fun _ => J.length / 2, ![a, b]⟩,
    fun i j h => absurd h (by simp [Subsingleton.elim i j]),
    fun _ => ⟨half_pos J.length_pos, half_lt_self J.length_pos⟩, rfl, rfl⟩

/-- Two marks on an arc, at a third and two thirds of it, with `a`, `b`, `c` between. -/
def twoInArc {C : Type u} (J : Arc) (a b c : C) : ArcShape J a c :=
  ⟨⟨2, fun i => J.length * ((i : ℕ) + 1) / 3, ![a, b, c]⟩,
    (fun i j h => by
      have : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
      nlinarith [J.length_pos]),
    (fun i => by
      have : ((i : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast Nat.lt_succ_iff.1 i.isLt
      constructor <;> nlinarith [J.length_pos, Nat.cast_nonneg (α := ℝ) (i : ℕ)]),
    rfl, rfl⟩

/-- The points of a marking of an arc lie strictly inside, and are pairwise different. -/
theorem arcMarking_points_inside : ∀ {C : Type} [Category.{0} C] (J : Arc) (a b : C)
    (P : ArcMarking J a b),
    Function.Injective P.shape.pos ∧ ∀ i, P.shape.pos i ≠ 0 ∧ P.shape.pos i ≠ J.length :=
  fun {_} {_} _ _ _ P => ⟨P.shape.2.1.injective,
    fun i => ⟨(P.shape.2.2.1 i).1.ne', (P.shape.2.2.1 i).2.ne⟩⟩

/-- A marking without points carries one object: its boundary values agree. -/
theorem arcMarking_noPoints_iff : ∀ {C : Type} [Category.{0} C] (J : Arc) (a b : C),
    (∃ P : ArcMarking J a b, P.shape.num = 0) ↔ a = b := by
  intro C _ J a b
  refine ⟨?_, fun h => h ▸ ⟨⟨noMark J a, fun i => i.elim0⟩, rfl⟩⟩
  rintro ⟨P, hP⟩
  exact P.shape.obj_zero.symm.trans
    ((congrArg P.shape.obj (Fin.ext hP.symm)).trans P.shape.obj_last)

/-- Value. Marks at any two heights in the arc, with any three objects and any two morphisms
between them, form a marking. -/
theorem arcMarking_two : ∀ {C : Type} [Category.{0} C] (J : Arc) (a b c : C) (f : a ⟶ b)
    (g : b ⟶ c) (s t : ℝ), 0 < s → s < t → t < J.length →
      ∃ P : ArcMarking J a c, ∃ h : P.shape.num = 2,
        (∀ i, P.shape.pos i = ![s, t] (i.cast h)) ∧
        (∀ i, P.shape.obj i = ![a, b, c] (i.cast (congrArg (· + 1) h))) ∧
          HEq (P.label ⟨0, by omega⟩) f ∧ HEq (P.label ⟨1, by omega⟩) g := by
  intro C _ J a b c f g s t hs hst ht
  let S : ArcShape J a c := ⟨⟨2, ![s, t], ![a, b, c]⟩,
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all),
    (fun i => by fin_cases i <;> constructor <;> simp <;> linarith), rfl, rfl⟩
  refine ⟨⟨S, fun i => if h : i = (0 : Fin 2) then eqToHom (by subst h; rfl) ≫ f ≫
      eqToHom (by subst h; rfl) else eqToHom (by fin_cases i <;> first | exact absurd rfl h | rfl) ≫
        g ≫ eqToHom (by fin_cases i <;> first | exact absurd rfl h | rfl)⟩,
    rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · dsimp only
    erw [dif_pos rfl, eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
    exact HEq.rfl
  · dsimp only
    erw [dif_neg (Fin.succ_ne_zero (0 : Fin 1)), eqToHom_refl, Category.id_comp, eqToHom_refl,
      Category.comp_id]
    exact HEq.rfl

/-- The part of a circle marking in an arc has exactly the circle marking's points there. -/
theorem restrict_pos_iff {C : Type u} (M : Marking C) (J : Arc) (hJ : M.Avoids J) (t : ℝ) :
    (∃ i, (M.restrict J hJ).pos i = t) ↔
      0 < t ∧ t < J.length ∧ J.start + (t : UnitAddCircle) ∈ M.points := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨M.inner_get_pos hJ.1 i, M.inner_get_lt i,
      M.add_mem_points_of_mem_inner ((M.inner J.start J.length).get_mem i)⟩
  · rintro ⟨h₀, h₁, h⟩
    exact M.exists_get_eq h₀.le h₁ J.length_lt_one.le h

variable {C : Type u} [Category.{v} C] (k : Type w) [CommRing k] [Preadditive C]
  [CategoryTheory.Linear k C] (J : Arc) {a b c : C}

/-- Evaluation sends a marking to the composite of its labels along the arc. -/
theorem evaluate_marking (P : ArcMarking J a b) :
    evaluate k J a b (P.field k) =
      eqToHom P.shape.obj_zero.symm ≫ chainComp P.shape.obj P.label ≫
        eqToHom P.shape.obj_last :=
  evaluate_field k P

omit [Preadditive C] [CategoryTheory.Linear k C] in
/-- The fields on an arc are the linear combinations of its markings. -/
theorem span_field_eq_top :
    Submodule.span k (Set.range fun P : ArcMarking J a b => P.field k) = ⊤ :=
  by
    simpa [Finsupp.coe_basisSingleOne, ArcMarking.field] using
      (Finsupp.basisSingleOne (R := k) (ι := ArcMarking J a b)).span_eq

omit [Preadditive C] [CategoryTheory.Linear k C] in
/-- The fields are the formal combinations: labelled markings are linearly independent, also two
that differ in one label by a scalar only. -/
theorem linearIndependent_field :
    LinearIndependent k (fun P : ArcMarking J a b => P.field k) :=
  by
    simpa [Finsupp.coe_basisSingleOne, ArcMarking.field] using
      (Finsupp.basisSingleOne (R := k) (ι := ArcMarking J a b)).linearIndependent

/-- Without marks the evaluation on an arc is the identity of the object on it. -/
theorem evaluate_noMark (g : ∀ i : Fin (noMark J a).num,
      (noMark J a).obj i.castSucc ⟶ (noMark J a).obj i.succ) :
    evaluate k J a a (ArcMarking.field k ⟨noMark J a, g⟩) = 𝟙 a := by
  rw [evaluate_marking]
  simp [noMark, chainComp]
  rfl

/-- One mark evaluates to its label. -/
theorem evaluate_oneMark (g : ∀ i : Fin (oneMark J a b).num,
      (oneMark J a b).obj i.castSucc ⟶ (oneMark J a b).obj i.succ) :
    evaluate k J a b (ArcMarking.field k ⟨oneMark J a b, g⟩) = g (0 : Fin 1) := by
  rw [evaluate_marking]
  simp [oneMark, chainComp]
  erw [eqToHom_refl, Category.id_comp, Category.comp_id, Category.comp_id]

/-- Two marks evaluate to the composite of their labels, the first in the orientation first. -/
theorem evaluate_twoInArc (g : ∀ i : Fin (twoInArc J a b c).num,
      (twoInArc J a b c).obj i.castSucc ⟶ (twoInArc J a b c).obj i.succ) :
    evaluate k J a c (ArcMarking.field k ⟨twoInArc J a b c, g⟩) =
      g (0 : Fin 2) ≫ g (1 : Fin 2) := by
  rw [evaluate_marking]
  simp [twoInArc, chainComp]
  erw [eqToHom_refl, Category.id_comp, Category.comp_id, Category.comp_id]

/-- The field `χ m` on the arc: one mark at the middle, labelled `m`. -/
def markField (m : a ⟶ b) : ArcFields k J a b :=
  ArcMarking.field k ⟨oneMark J a b, update
    (0 : ∀ i : Fin (oneMark J a b).num,
      (oneMark J a b).obj i.castSucc ⟶ (oneMark J a b).obj i.succ) (0 : Fin 1) m⟩

/-- One-mark fields are a section of the evaluation, which is therefore onto. -/
theorem evaluate_markField (m : a ⟶ b) : evaluate k J a b (markField k J m) = m := by
  refine (evaluate_oneMark k J _).trans ?_
  exact update_self (β := fun i : Fin (oneMark J a b).num =>
    (oneMark J a b).obj i.castSucc ⟶ (oneMark J a b).obj i.succ) (0 : Fin 1) m _

/-- The fields on an arc that evaluate to zero are spanned by the differences `y - χ (e y)` over
the fields `y`: the local relations of the source. -/
theorem evaluate_eq_zero_iff_mem_span_markField (z : ArcFields k J a b) :
    evaluate k J a b z = 0 ↔ z ∈ Submodule.span k
      (Set.range fun y : ArcFields k J a b => y - markField k J (evaluate k J a b y)) := by
  constructor
  · intro h
    have hz : z = (z - markField k J (evaluate k J a b z)) -
        (0 - markField k J (evaluate k J a b 0)) := by
      rw [h, map_zero, zero_sub, sub_neg_eq_add, sub_add_cancel]
    rw [hz]
    exact sub_mem (Submodule.subset_span ⟨z, rfl⟩) (Submodule.subset_span ⟨0, rfl⟩)
  · intro h
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, rfl⟩ := hz
      rw [map_sub, evaluate_markField, sub_self]
    | zero => rw [map_zero]
    | add p q _ _ hp hq => simp [hp, hq]
    | smul r p _ hp => simp [hp]

/-- The combinations of markings made linear in each label: the part in the arc of the fields on
the circle. -/
def multilinearField : ArcFields k J a b →ₗ[k]
    ⨁ S : ArcShape J a b, ⨂[k] i : Fin S.num, (S.obj i.castSucc ⟶ S.obj i.succ) :=
  Finsupp.linearCombination k fun P => DirectSum.lof k _ _ P.shape (PiTensorProduct.tprod k P.label)

/-- Making a field linear in each label is onto and takes away local relations only: evaluation
factors through it, by a map linear in each label. -/
theorem evaluate_factors_multilinearField :
    Surjective ((multilinearField k J : ArcFields k J a b →ₗ[k] _)) ∧
      LinearMap.ker ((multilinearField k J : ArcFields k J a b →ₗ[k] _)) ≤
        LinearMap.ker (evaluate k J a b) := by
  constructor
  · intro z
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add p q hp hq =>
      obtain ⟨x, rfl⟩ := hp
      obtain ⟨y, rfl⟩ := hq
      exact ⟨x + y, map_add _ _ _⟩
    | of S t =>
      rw [← DirectSum.lof_eq_of k]
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r g =>
        exact ⟨Finsupp.single ⟨S, g⟩ r, by simp [multilinearField]⟩
      | add p q hp hq =>
        obtain ⟨x, hx⟩ := hp
        obtain ⟨y, hy⟩ := hq
        exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
  · let comp (S : ArcShape J a b) :
        MultilinearMap k (fun i : Fin S.num => S.obj i.castSucc ⟶ S.obj i.succ) (a ⟶ b) :=
      { toFun := fun g => eqToHom S.obj_zero.symm ≫ chainComp S.obj g ≫ eqToHom S.obj_last
        map_update_add' := fun {dec} g i v₁ v₂ => by
          obtain rfl : dec = instDecidableEqFin S.num := Subsingleton.elim _ _
          obtain ⟨p, q, h⟩ := exists_chainComp_update S.obj g i
          simp only [h, Preadditive.add_comp, Preadditive.comp_add]
        map_update_smul' := fun {dec} g i r v => by
          obtain rfl : dec = instDecidableEqFin S.num := Subsingleton.elim _ _
          obtain ⟨p, q, h⟩ := exists_chainComp_update S.obj g i
          simp only [h, CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul] }
    have key : DirectSum.toModule k _ _ (fun S => PiTensorProduct.lift (comp S)) ∘ₗ
        (multilinearField k J : ArcFields k J a b →ₗ[k] _) = evaluate k J a b := by
      refine Finsupp.lhom_ext' fun P => LinearMap.ext_ring ?_
      simp [multilinearField, evaluate, ArcMarking.composite, comp]
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    rw [← key, LinearMap.comp_apply, hz, map_zero]

/-- On the part of a labelled marking in an arc evaluation is the composite along the segment. -/
theorem evaluate_restrictField_segment (M : Marking C) (J : Arc) (hJ : M.Avoids J)
    (f : M.Labels) :
    Marking.wordAt (M.collapseLabels J hJ f) J.mid =
      mk (evaluate k J _ _ (M.restrictField k J hJ f)) := by
  rw [Marking.mk_collapseLabels_mid, Marking.evaluate_restrictField, Marking.mk_segment]

section Rationals

attribute [local instance] SingleObj.linearOfAlgebra

/-- Value. A point may be labelled by any morphism, zero included. -/
theorem arcMarking_zero_label_rat : ∀ J : Arc,
    ∃ P : ArcMarking J (SingleObj.star ℚ) (SingleObj.star ℚ), ∃ i, P.label i = (0 : ℚ) :=
  fun J => ⟨⟨oneMark J _ _, fun _ => (0 : ℚ)⟩, (0 : Fin 1), rfl⟩

/-- Value. Over the rationals no mark evaluates to `1`. -/
theorem evaluate_noMark_rat : ∀ J : Arc, evaluate ℚ J (SingleObj.star ℚ) (SingleObj.star ℚ)
    (ArcMarking.field ℚ ⟨noMark J (SingleObj.star ℚ), fun _ => (1 : ℚ)⟩) = (1 : ℚ) :=
  fun J => evaluate_noMark ℚ J _

/-- Value. Over the rationals one mark labelled `2` evaluates to `2`. -/
theorem evaluate_oneMark_rat : ∀ J : Arc, evaluate ℚ J (SingleObj.star ℚ) (SingleObj.star ℚ)
    (ArcMarking.field ℚ ⟨oneMark J (SingleObj.star ℚ) (SingleObj.star ℚ),
      fun _ => (2 : ℚ)⟩) = (2 : ℚ) :=
  fun J => evaluate_oneMark ℚ J _

/-- Value. Over the rationals marks labelled `2` and `3` evaluate to `6`. -/
theorem evaluate_twoInArc_rat : ∀ J : Arc, evaluate ℚ J (SingleObj.star ℚ) (SingleObj.star ℚ)
    (ArcMarking.field ℚ ⟨twoInArc J (SingleObj.star ℚ) (SingleObj.star ℚ) (SingleObj.star ℚ),
      fun i : Fin 2 => (if i = 0 then 2 else 3 : ℚ)⟩) = (6 : ℚ) := fun J => by
  refine (evaluate_twoInArc ℚ J _).trans ?_
  show (_ : ℚ) * _ = 6
  norm_num

/-- Value. Over the two by two matrices two marks labelled `e₁₂`, then `e₂₁` in the orientation,
evaluate to `e₂₂` and not to `e₁₁`. -/
theorem evaluate_matrix_two_marks : ∀ J : Arc,
    ∃ P : ArcMarking J (SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))
        (SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ)),
      P.shape.num = 2 ∧
      (∀ i : Fin P.shape.num, (i : ℕ) = 0 →
        P.label i = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)) ∧
      (∀ i : Fin P.shape.num, (i : ℕ) = 1 →
        P.label i = (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)) ∧
      evaluate ℚ J _ _ (P.field ℚ) = (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) ∧
      (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) ≠ !![1, 0; 0, 0] :=
  QuantisationTheory.BlobCircle.exists_evaluate_matrix_two_marks

/-- Value. Of two marks the one nearer to the first end comes first: over the two by two matrices,
if it is labelled `e₁₂` and the other one `e₂₁`, the arc evaluates to `e₂₂`. -/
theorem evaluate_nearer_mark_first : ∀ (J : Arc)
    (P : ArcMarking J (SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))
      (SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))) (i j : Fin P.shape.num),
    P.shape.num = 2 → P.shape.pos i < P.shape.pos j →
      P.label i = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) →
      P.label j = (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) →
        evaluate ℚ J _ _ (P.field ℚ) = (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) := by
  rintro J ⟨⟨⟨n, p, o⟩, hp, hin, ha, hb⟩, l⟩ i j hn hij hi hj
  obtain rfl : n = 2 := hn
  have hlt : (i : ℕ) < j := hp.lt_iff_lt.1 hij
  have hj2 : (j : ℕ) < 2 := j.isLt
  obtain rfl : i = (0 : Fin 2) := Fin.ext (show (i : ℕ) = 0 by omega)
  obtain rfl : j = (1 : Fin 2) := Fin.ext (show (j : ℕ) = 1 by omega)
  obtain rfl : o = fun _ => SingleObj.star _ := rfl
  rw [evaluate_field]
  change 1 * (1 * l (1 : Fin 2) * l (0 : Fin 2)) * 1 = (_ : Matrix (Fin 2) (Fin 2) ℚ)
  change l (0 : Fin 2) = _ at hi
  change l (1 : Fin 2) = _ at hj
  rw [hi, hj, one_mul, one_mul, mul_one]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

end Rationals

end OneArc

/-- An arc is Mathlib's closed interval of the circular order between its ends. -/
theorem arc_toSet_eq_cIcc : ∀ J : Arc,
    haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    letI : CircularOrder UnitAddCircle := QuotientAddGroup.circularOrder
    J.toSet = Set.cIcc J.start J.finish := by
  intro J
  ext x
  rw [Arc.mem_toSet]
  show offset J.start x ≤ J.length ↔
    (QuotientAddGroup.equivIcoMod (hp := one_pos) 0 (x - J.start) : ℝ) ≤
      QuotientAddGroup.equivIocMod (hp := one_pos) 0
        (J.start + (J.length : UnitAddCircle) - J.start)
  rw [add_sub_cancel_left, QuotientAddGroup.equivIocMod_coe]
  show _ ↔ _ ≤ toIocMod one_pos (0 : ℝ) J.length
  rw [(toIocMod_eq_self one_pos).2 ⟨J.length_pos, by linarith [J.length_lt_one]⟩]
  rfl

/-- **The source's marks back.** With an involution `*` reversing morphisms, a point of the
source carries a morphism in one of the two directions, and a reversed point labelled `f*` is the
point labelled `f`.  Turning the labels by `*` to point along the arc matches the markings of the
source, taken modulo this identification, one to one with the markings of the arc. -/
theorem bijective_turn_reversed {C : Type u} [Category.{v} C] (J : Arc) (a b : C)
    (star : ∀ {x y : C}, (x ⟶ y) → (y ⟶ x))
    (hstar : ∀ {x y : C} (f : x ⟶ y), star (star f) = f) :
    Function.Bijective fun P : (S : ArcShape J a b) × (∀ i : Fin S.num,
        Quot fun u w : (S.obj i.castSucc ⟶ S.obj i.succ) ⊕ (S.obj i.succ ⟶ S.obj i.castSucc) =>
          ∃ f, u = Sum.inl f ∧ w = Sum.inr (star f)) =>
      (⟨P.1, fun i => Quot.liftOn (P.2 i) (Sum.elim id star)
        (fun _ _ ⟨f, hu, hw⟩ => by simp [hu, hw, hstar])⟩ : ArcMarking J a b) := by
  constructor
  · rintro ⟨S, g⟩ ⟨T, g'⟩ h
    simp only [ArcMarking.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    have hi := congrFun (eq_of_heq h) i
    show g i = g' i
    revert hi
    induction g i using Quot.inductionOn with
    | h u => induction g' i using Quot.inductionOn with
      | h w =>
        have back : ∀ z : (S.obj i.castSucc ⟶ S.obj i.succ) ⊕ (S.obj i.succ ⟶ S.obj i.castSucc),
            Quot.mk (fun u w => ∃ f, u = Sum.inl f ∧ w = Sum.inr (star f))
              (Sum.inl (Sum.elim id star z)) = Quot.mk _ z := by
          rintro (f | f)
          · rfl
          · exact Quot.sound ⟨star f, rfl, by rw [hstar]⟩
        intro hi
        change Sum.elim id star u = Sum.elim id star w at hi
        rw [← back u, ← back w, hi]
  · exact fun P => ⟨⟨P.shape, fun i => Quot.mk _ (Sum.inl (P.label i))⟩, rfl⟩

end BlobComplex.Circle.EvaluationSanity

end
