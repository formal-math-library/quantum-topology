import Canon.Lemmas.Blob.Merge
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! # The module of markings

In a linear category the markings with given points and objects form a multilinear family in their
arrows. The free module on markings modulo these relations is the module of fields on the circle;
merging a window descends to an endomorphism of it, and so does the projection to the markings
avoiding a set of points.
-/

namespace BlobComplex

open CategoryTheory Set

universe u w v

variable (k : Type u) [CommRing k] {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Three parallel arrows, the third being `r` times the first plus the second. -/
def IsCombination (r : k) (f g h : Arrow C) : Prop :=
  ∃ (a b : C) (f' g' : a ⟶ b), f = Arrow.mk f' ∧ g = Arrow.mk g' ∧ h = Arrow.mk (r • f' + g')

variable {k}

/-- Composing on the left preserves combinations. -/
theorem IsCombination.comp_left {r : k} {f g h : Arrow C} (hc : IsCombination k r f g h)
    {e : Arrow C} (he : e.right = f.left) :
    IsCombination k r (arrowComp e f) (arrowComp e g) (arrowComp e h) := by
  obtain ⟨a, b, f', g', rfl, rfl, rfl⟩ := hc
  obtain ⟨c, d, e'⟩ := e
  obtain rfl : d = a := he
  refine ⟨c, b, (e' : c ⟶ d) ≫ f', (e' : c ⟶ d) ≫ g', arrowComp_mk _ _, arrowComp_mk _ _, ?_⟩
  refine (arrowComp_mk (e' : c ⟶ d) (r • f' + g')).trans ?_
  rw [Preadditive.comp_add, Linear.comp_smul]

/-- Composing on the right preserves combinations. -/
theorem IsCombination.comp_right {r : k} {f g h : Arrow C} (hc : IsCombination k r f g h)
    {e : Arrow C} (he : f.right = e.left) :
    IsCombination k r (arrowComp f e) (arrowComp g e) (arrowComp h e) := by
  obtain ⟨a, b, f', g', rfl, rfl, rfl⟩ := hc
  obtain ⟨c, d, e'⟩ := e
  obtain rfl : b = c := he
  refine ⟨a, d, f' ≫ (e' : b ⟶ d), g' ≫ (e' : b ⟶ d), arrowComp_mk _ _, arrowComp_mk _ _, ?_⟩
  refine (arrowComp_mk (r • f' + g') (e' : b ⟶ d)).trans ?_
  rw [Preadditive.add_comp, Linear.smul_comp]

/-- The ends of a combination agree with those of its terms. -/
theorem IsCombination.ends {r : k} {f g h : Arrow C} (hc : IsCombination k r f g h) :
    f.left = h.left ∧ g.left = h.left ∧ f.right = h.right ∧ g.right = h.right := by
  obtain ⟨a, b, f', g', rfl, rfl, rfl⟩ := hc
  exact ⟨rfl, rfl, rfl, rfl⟩

namespace Marking

variable (k) in
/-- Three markings differing at one marked point by a combination. -/
def IsCombinationAt (r : k) (X Y Z : Marking C) (p : UnitAddCircle) : Prop :=
  p ∈ Z.pts ∧ X.pts = Z.pts ∧ Y.pts = Z.pts ∧ (∀ x, x ≠ p → X.arr x = Z.arr x ∧ Y.arr x = Z.arr x) ∧
    IsCombination k r (X.arr p) (Y.arr p) (Z.arr p)

/-- Markings differing by a combination have the same objects after each point. -/
theorem IsCombinationAt.right_eq {r : k} {X Y Z : Marking C} {p : UnitAddCircle}
    (h : IsCombinationAt k r X Y Z p) (x : UnitAddCircle) :
    (X.arr x).right = (Z.arr x).right ∧ (Y.arr x).right = (Z.arr x).right := by
  by_cases hx : x = p
  · subst hx
    exact ⟨h.2.2.2.2.ends.2.2.1, h.2.2.2.2.ends.2.2.2⟩
  · rw [(h.2.2.2.1 x hx).1, (h.2.2.2.1 x hx).2]
    exact ⟨rfl, rfl⟩

/-- The composite over an interval holding the point where they differ is a combination, and
otherwise the composites agree. -/
theorem IsCombinationAt.composite {r : k} {X Y Z : Marking C} {p : UnitAddCircle}
    (h : IsCombinationAt k r X Y Z p) {u v : ℝ} (huv : u ≤ v) (hv : v ≤ u + 1) :
    (IsCombination k r (X.composite u v) (Y.composite u v) (Z.composite u v) ∧
      ∃ w ∈ Ioc u v, (w : UnitAddCircle) = p) ∨
    (X.composite u v = Z.composite u v ∧ Y.composite u v = Z.composite u v ∧
      ∀ w ∈ Ioc u v, (w : UnitAddCircle) ≠ p) := by
  obtain ⟨hp, hX, hY, hoff, hc⟩ := id h
  by_cases hw : ∃ w ∈ Ioc u v, (w : UnitAddCircle) = p
  swap
  · push Not at hw
    refine Or.inr ⟨X.composite_congr Z hv (h.right_eq _).1 (fun w _ ↦ by rw [hX])
      (fun w hw' _ ↦ (hoff _ (hw w hw')).1), Y.composite_congr Z hv (h.right_eq _).2
      (fun w _ ↦ by rw [hY]) (fun w hw' _ ↦ (hoff _ (hw w hw')).2), hw⟩
  refine Or.inl ⟨?_, hw⟩
  have hlX : X.lifts u v = Z.lifts u v := by
    ext w
    rw [X.mem_lifts hv, Z.mem_lifts hv, hX]
  have hlY : Y.lifts u v = Z.lifts u v := by
    ext w
    rw [Y.mem_lifts hv, Z.mem_lifts hv, hY]
  have key : ∀ (l : List ℝ) (c d : C), l.Nodup → (∀ w ∈ l, w ∈ Ioc u v) →
      IsPath c (l.map fun w : ℝ ↦ Z.arr (w : UnitAddCircle)) d → (∃ w ∈ l, (w : UnitAddCircle) = p) →
      IsCombination k r (listComposite c (l.map fun w : ℝ ↦ X.arr (w : UnitAddCircle)))
        (listComposite c (l.map fun w : ℝ ↦ Y.arr (w : UnitAddCircle)))
        (listComposite c (l.map fun w : ℝ ↦ Z.arr (w : UnitAddCircle))) := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      intro c d hnd hmem hpath hex
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, listComposite]
      by_cases hm : (m : UnitAddCircle) = p
      · have htail : ∀ w ∈ l, (w : UnitAddCircle) ≠ p := by
          intro w hw he
          have hI : ∀ z ∈ m :: l, z ∈ Ioc u (u + 1) := fun z hz ↦
            ⟨(hmem z hz).1, (hmem z hz).2.trans hv⟩
          have h1 := congrArg (fun x ↦ (AddCircle.equivIoc (1 : ℝ) u x : ℝ)) (hm.trans he.symm)
          simp only [AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (hI m (List.mem_cons_self ..)),
            AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (hI w (List.mem_cons_of_mem _ hw))] at h1
          exact hnd.1 (h1 ▸ hw)
        rw [List.map_congr_left (l := l) fun w hw ↦ (hoff _ (htail w hw)).1,
          List.map_congr_left (l := l) fun w hw ↦ (hoff _ (htail w hw)).2,
          (h.right_eq (m : UnitAddCircle)).1, (h.right_eq (m : UnitAddCircle)).2]
        simp only [List.map_cons, IsPath] at hpath
        rw [hm] at hpath ⊢
        exact hc.comp_right (hc.ends.2.2.1.trans hpath.2.composite_ends.1.symm)
      · rw [(hoff _ hm).1, (hoff _ hm).2]
        obtain ⟨w, hw', hwp⟩ := hex
        rcases List.mem_cons.1 hw' with rfl | hw'
        · exact absurd hwp hm
        have ih' := ih (Z.arr (m : UnitAddCircle)).right d hnd.2 (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz))
          hpath.2 ⟨w, hw', hwp⟩
        exact ih'.comp_left (hpath.2.composite_ends.1.symm.trans ih'.ends.1.symm)
  rw [Marking.composite, Marking.composite, Marking.composite, hlX, hlY, (h.right_eq _).1,
    (h.right_eq _).2]
  obtain ⟨w, hw', hwp⟩ := hw
  refine key _ _ _ (Finset.sort_nodup _ _) (fun z hz ↦ ?_) (Z.isPath_lifts huv hv)
    ⟨w, ?_, hwp⟩
  · rw [Finset.mem_sort, Z.mem_lifts hv] at hz
    exact hz.1
  · rw [Finset.mem_sort, Z.mem_lifts hv]
    exact ⟨hw', hwp ▸ hp⟩

/-- Merging a window carries combinations to combinations. -/
theorem IsCombinationAt.merge {r : k} {X Y Z : Marking C} {p : UnitAddCircle}
    (h : IsCombinationAt k r X Y Z p) (a b : ℝ) :
    ∃ q, IsCombinationAt k r (X.merge a b) (Y.merge a b) (Z.merge a b) q := by
  obtain ⟨hp, hX, hY, hoff, hc⟩ := id h
  by_cases hZ : Z.IsWindow a b
  swap
  · have hX' : ¬X.IsWindow a b := fun hw ↦
      hZ ⟨hw.lt, hw.lt_add_one, hX ▸ hw.left_notMem, hX ▸ hw.right_notMem⟩
    have hY' : ¬Y.IsWindow a b := fun hw ↦
      hZ ⟨hw.lt, hw.lt_add_one, hY ▸ hw.left_notMem, hY ▸ hw.right_notMem⟩
    exact ⟨p, by rw [Marking.merge, Marking.merge, Marking.merge, dif_neg hX', dif_neg hY',
      dif_neg hZ]; exact h⟩
  have hXw : X.IsWindow a b :=
    ⟨hZ.lt, hZ.lt_add_one, hX ▸ hZ.left_notMem, hX ▸ hZ.right_notMem⟩
  have hYw : Y.IsWindow a b :=
    ⟨hZ.lt, hZ.lt_add_one, hY ▸ hZ.left_notMem, hY ▸ hZ.right_notMem⟩
  have hlt := hZ.lt
  have hb := hZ.lt_add_one
  have hpts : ∀ (W : Marking C), W.IsWindow a b → W.pts = Z.pts →
      (W.merge a b).pts = (Z.merge a b).pts := by
    intro W hW he
    ext x
    rw [W.mem_merge_pts hW, Z.mem_merge_pts hZ, he]
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rcases h.composite hlt.le hb.le with ⟨hcomb, w, hw, hwp⟩ | ⟨hcX, hcY, hne⟩
  · have hpin : w ∈ Ioo a b := ⟨hw.1, lt_of_le_of_ne hw.2 fun he ↦
      hZ.right_notMem (he ▸ hwp ▸ hp)⟩
    refine ⟨(((a + b) / 2 : ℝ) : UnitAddCircle), (Z.mem_merge_pts hZ).2 (Or.inl rfl), hpts X hXw hX,
      hpts Y hYw hY, fun x hx ↦ ?_, ?_⟩
    · rcases isOutside_or_exists a b x with ho | ⟨y, hy, rfl⟩
      · rw [X.merge_arr_of_isOutside ho, Y.merge_arr_of_isOutside ho, Z.merge_arr_of_isOutside ho]
        exact hoff x fun he ↦ ho w hpin (hwp.trans he.symm)
      · have hym : y ≠ (a + b) / 2 := fun he ↦ hx (by rw [he])
        rw [X.merge_arr_coe hXw hy, Y.merge_arr_coe hYw hy, Z.merge_arr_coe hZ hy, if_neg hym,
          if_neg hym, if_neg hym, (h.right_eq _).1, (h.right_eq _).2, (h.right_eq _).1,
          (h.right_eq _).2]
        exact ⟨rfl, rfl⟩
    · rw [X.merge_arr_coe hXw hmid, Y.merge_arr_coe hYw hmid, Z.merge_arr_coe hZ hmid,
        if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_pos rfl, if_pos rfl,
        if_pos rfl]
      exact hcomb
  · have hpo : IsOutside a b p := fun y hy ↦ hne y ⟨hy.1, hy.2.le⟩
    refine ⟨p, (Z.mem_merge_pts_of_isOutside hpo).2 hp, hpts X hXw hX, hpts Y hYw hY,
      fun x hx ↦ ?_, ?_⟩
    · rcases isOutside_or_exists a b x with ho | ⟨y, hy, rfl⟩
      · rw [X.merge_arr_of_isOutside ho, Y.merge_arr_of_isOutside ho, Z.merge_arr_of_isOutside ho]
        exact hoff x hx
      · rw [X.merge_arr_coe hXw hy, Y.merge_arr_coe hYw hy, Z.merge_arr_coe hZ hy, hcX, hcY,
          (h.right_eq _).1, (h.right_eq _).2, (h.right_eq _).1, (h.right_eq _).2]
        exact ⟨rfl, rfl⟩
    · rw [X.merge_arr_of_isOutside hpo, Y.merge_arr_of_isOutside hpo,
        Z.merge_arr_of_isOutside hpo]
      exact hc

end Marking

variable (k C)

/-- The multilinearity relations between markings. -/
noncomputable def markingRelations : Submodule k (Marking C →₀ k) :=
  Submodule.span k {z | ∃ (r : k) (X Y Z : Marking C) (p : UnitAddCircle), Marking.IsCombinationAt k r X Y Z p ∧
    z = Finsupp.single Z 1 - r • Finsupp.single X 1 - Finsupp.single Y 1}

/-- The module of fields on the circle: markings, multilinear in their arrows. -/
abbrev MarkingModule := (Marking C →₀ k) ⧸ markingRelations k C

variable {k C}

variable (k) in
/-- The field of a marking. -/
noncomputable def Marking.field (X : Marking C) : MarkingModule k C :=
  Submodule.Quotient.mk (Finsupp.single X 1)

/-- The relation satisfied by fields of markings differing by a combination. -/
theorem Marking.IsCombinationAt.field_eq {r : k} {X Y Z : Marking C} {p : UnitAddCircle}
    (h : Marking.IsCombinationAt k r X Y Z p) : Z.field k = r • X.field k + Y.field k := by
  rw [Marking.field, Marking.field, Marking.field, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add, Submodule.Quotient.eq, ← sub_sub]
  exact Submodule.subset_span ⟨r, X, Y, Z, p, h, rfl⟩

/-- A map on markings respecting combinations gives a map on fields. -/
theorem exists_linearMap_of_combination {M : Type*} [AddCommGroup M] [Module k M]
    (f : Marking C → M) (hf : ∀ (r : k) (X Y Z : Marking C) (p : UnitAddCircle),
      Marking.IsCombinationAt k r X Y Z p → f Z = r • f X + f Y) :
    ∃ φ : MarkingModule k C →ₗ[k] M, ∀ X, φ (X.field k) = f X := by
  refine ⟨(markingRelations k C).liftQ (Finsupp.linearCombination k f)
    (Submodule.span_le.2 ?_), fun X ↦ ?_⟩
  · rintro _ ⟨r, X, Y, Z, p, h, rfl⟩
    simp [hf r X Y Z p h]
  · change Finsupp.linearCombination k f (Finsupp.single X 1) = f X
    simp

/-- Two linear maps on fields agreeing on markings are equal. -/
theorem MarkingModule.linearMap_ext {M : Type*} [AddCommGroup M] [Module k M]
    {φ ψ : MarkingModule k C →ₗ[k] M} (h : ∀ X : Marking C, φ (X.field k) = ψ (X.field k)) :
    φ = ψ := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun X r ↦ ?_)
  rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
  exact congrArg (r • ·) (h X)

variable (k C) in
/-- Merging a window, on fields. -/
noncomputable def mergeMap (a b : ℝ) : MarkingModule k C →ₗ[k] MarkingModule k C :=
  (exists_linearMap_of_combination (fun X : Marking C ↦ (X.merge a b).field k)
    fun r _ _ _ _ h ↦ (h.merge (r := r) a b).elim fun _ hq ↦ hq.field_eq).choose

/-- Merging a window on the field of a marking. -/
theorem mergeMap_field (a b : ℝ) (X : Marking C) :
    mergeMap k C a b (X.field k) = (X.merge a b).field k :=
  (exists_linearMap_of_combination (fun X : Marking C ↦ (X.merge a b).field k)
    fun r _ _ _ _ h ↦ (h.merge (r := r) a b).elim fun _ hq ↦ hq.field_eq).choose_spec X

open Classical in
variable (k C) in
/-- The projection keeping the markings that avoid a set of points. -/
noncomputable def avoidMap (A : Set UnitAddCircle) : MarkingModule k C →ₗ[k] MarkingModule k C :=
  (exists_linearMap_of_combination (fun X : Marking C ↦
      if ∀ x ∈ X.pts, x ∉ A then X.field k else 0) fun r X Y Z p h ↦ by
    rw [h.2.1, h.2.2.1]
    split_ifs
    · exact h.field_eq
    · simp).choose

open Classical in
/-- The projection on the field of a marking. -/
theorem avoidMap_field (A : Set UnitAddCircle) (X : Marking C) :
    avoidMap k C A (X.field k) = if ∀ x ∈ X.pts, x ∉ A then X.field k else 0 :=
  (exists_linearMap_of_combination (fun X : Marking C ↦
      if ∀ x ∈ X.pts, x ∉ A then X.field k else 0) fun r X Y Z p h ↦ by
    rw [h.2.1, h.2.2.1]
    split_ifs
    · exact h.field_eq
    · simp).choose_spec X

/-- Successive projections avoid the union. -/
theorem avoidMap_avoidMap (A B : Set UnitAddCircle) (x : MarkingModule k C) :
    avoidMap k C A (avoidMap k C B x) = avoidMap k C (A ∪ B) x := by
  refine LinearMap.congr_fun (MarkingModule.linearMap_ext
    (φ := (avoidMap k C A).comp (avoidMap k C B)) fun X ↦ ?_) x
  classical
  rw [LinearMap.comp_apply, avoidMap_field, avoidMap_field]
  simp only [mem_union, not_or]
  by_cases hB : ∀ x ∈ X.pts, x ∉ B
  · rw [if_pos hB, avoidMap_field]
    exact if_congr ⟨fun hA x hx ↦ ⟨hA x hx, hB x hx⟩, fun h x hx ↦ (h x hx).1⟩ rfl rfl
  · rw [if_neg hB, map_zero, if_neg fun h ↦ hB fun x hx ↦ (h x hx).2]

end BlobComplex
