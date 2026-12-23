import Canon.Geometry.Manifold.Bordism.TwoBordism.Core
import Canon.Lemmas.Manifold.CornerIndex
import Canon.Lemmas.Manifold.CornerWall
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph

open Set Topology Manifold
open scoped ContDiff

noncomputable section

universe u

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

namespace ChartedSpace

instance quadrantOneT2Space : T2Space (EuclideanQuadrant 1) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // ∀ i, 0 ≤ x i})

theorem quadrantOne_eq_zero_iff (x : EuclideanQuadrant 1) : x = 0 ↔ x.1 0 = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i
    exact h

theorem cornerIndex_quadrantOne (x : EuclideanQuadrant 1) :
    cornerIndex (m := 1) x = if x.1 0 = 0 then 1 else 0 := by
  simp only [cornerIndex, chartAt_self_eq, OpenPartialHomeomorph.cornerIndex,
    OpenPartialHomeomorph.refl_apply, id]
  split_ifs with h
  · rw [Finset.filter_true_of_mem fun i _ => by rwa [Subsingleton.elim i 0]]
    simp
  · rw [Finset.filter_false_of_mem fun i _ => by rwa [Subsingleton.elim i 0]]
    simp

theorem cornerIndex_quadrantOne_zero : cornerIndex (m := 1) (0 : EuclideanQuadrant 1) = 1 := by
  rw [cornerIndex_quadrantOne, if_pos ((quadrantOne_eq_zero_iff 0).1 rfl)]

theorem cornerIndex_quadrantOne_of_ne {x : EuclideanQuadrant 1} (h : x ≠ 0) :
    cornerIndex (m := 1) x = 0 := by
  rw [cornerIndex_quadrantOne, if_neg ((quadrantOne_eq_zero_iff x).not.1 h)]

theorem cornerIndex_eq_one_quadrantOne :
    {y : EuclideanQuadrant 1 | cornerIndex (m := 1) y = 1} = {0} := by
  ext y
  show cornerIndex (m := 1) y = 1 ↔ y = 0
  by_cases h : y = 0
  · subst h
    exact ⟨fun _ => rfl, fun _ => cornerIndex_quadrantOne_zero⟩
  · rw [cornerIndex_quadrantOne_of_ne h]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

theorem connectedFaces_quadrantOne :
    connectedFaces (m := 1) (EuclideanQuadrant 1) = {{0}} := by
  have hC : connectedComponentIn ({0} : Set (EuclideanQuadrant 1)) 0 = {0} :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (singleton_subset_iff.2 (mem_connectedComponentIn rfl))
  ext F
  show (∃ x : EuclideanQuadrant 1, cornerIndex (m := 1) x = 1 ∧
    F = closure (connectedComponentIn {y : EuclideanQuadrant 1 | cornerIndex (m := 1) y = 1} x)) ↔
      F = {0}
  rw [cornerIndex_eq_one_quadrantOne]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x ∈ ({0} : Set (EuclideanQuadrant 1)) := cornerIndex_eq_one_quadrantOne ▸ hx
    rw [mem_singleton_iff.1 hx0, hC, closure_singleton]
  · rintro rfl
    exact ⟨0, cornerIndex_quadrantOne_zero, by rw [hC, closure_singleton]⟩

theorem boundary_quadrantOne : (𝓠 1).boundary (EuclideanQuadrant 1) = {0} := by
  ext x
  have hI : (𝓠 1).IsInteriorPoint x ↔ 0 < x.1 0 := by
    rw [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply]
    change x.1 ∈ interior (range (Subtype.val : EuclideanQuadrant 1 → _)) ↔ _
    rw [range_euclideanQuadrant, interior_euclideanQuadrant]
    simp [Fin.forall_fin_one]
  change (𝓠 1).IsBoundaryPoint x ↔ x = 0
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hI,
    quadrantOne_eq_zero_iff]
  exact ⟨fun h h' => h.ne' h', fun h => lt_of_le_of_ne (x.2 0) (Ne.symm h)⟩

def janichStructureQuadrantOne : JanichStructure (m := 1) (EuclideanQuadrant 1) 1 :=
  JanichStructure.ofNotSubsetInter
    (face := fun _ => {0})
    (encard_connectedFaces := fun x => by
      rw [connectedFaces_quadrantOne]
      by_cases h : x = 0
      · subst h
        have hs : {F ∈ ({{0}} : Set (Set (EuclideanQuadrant 1))) | (0 : EuclideanQuadrant 1) ∈ F} =
            {{0}} := by
          ext F
          exact ⟨fun hF => hF.1, fun hF => ⟨hF, by rw [mem_singleton_iff.1 hF]; rfl⟩⟩
        rw [hs, encard_singleton, cornerIndex_quadrantOne_zero, Nat.cast_one]
      · have hs : {F ∈ ({{0}} : Set (Set (EuclideanQuadrant 1))) | x ∈ F} = ∅ := by
          ext F
          refine ⟨fun hF => ?_, fun hF => hF.elim⟩
          have hx := hF.2
          rw [mem_singleton_iff.1 hF.1] at hx
          exact h hx
        rw [hs, encard_empty, cornerIndex_quadrantOne_of_ne h, Nat.cast_zero])
    (isFace := fun _ => ⟨{{0}}, by rw [connectedFaces_quadrantOne], pairwiseDisjoint_singleton _ _,
      sUnion_singleton _ |>.symm⟩)
    (iUnion_face := by rw [iUnion_const, boundary_quadrantOne])
    (not_subset_inter := fun i j h => absurd (Subsingleton.elim i j) h)

theorem janichStructure_quadrantOne_face :
    ∃ J : JanichStructure (m := 1) (EuclideanQuadrant 1) 1, J.face 0 = {0} :=
  ⟨janichStructureQuadrantOne, rfl⟩

theorem isEmpty_janichStructure_quadrantOne_zero :
    IsEmpty (JanichStructure (m := 1) (EuclideanQuadrant 1) 0) :=
  ⟨fun J => by
    have h := J.iUnion_face
    rw [iUnion_of_empty, boundary_quadrantOne] at h
    exact singleton_ne_empty _ h.symm⟩

theorem not_janichStructure_quadrantOne_repeated :
    ¬∃ J : JanichStructure (m := 1) (EuclideanQuadrant 1) 2, J.face = fun _ => {0} := by
  rintro ⟨J, hJ⟩
  refine J.not_subset_inter 0 1 (by decide) {0} (by rw [connectedFaces_quadrantOne]; rfl) ?_
  rw [hJ]
  simp

theorem cornerIndex_quadrant {m : ℕ} (x : EuclideanQuadrant m) :
    cornerIndex (m := m) x = (Finset.univ.filter fun i => x.1 i = 0).card := by
  simp only [cornerIndex, chartAt_self_eq, OpenPartialHomeomorph.cornerIndex,
    OpenPartialHomeomorph.refl_apply, id]

theorem boundary_quadrant (m : ℕ) :
    (𝓠 m).boundary (EuclideanQuadrant m) = {x | ∃ i, x.1 i = 0} := by
  ext x
  have hI : (𝓠 m).IsInteriorPoint x ↔ ∀ i, 0 < x.1 i := by
    rw [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply]
    change x.1 ∈ interior (range (Subtype.val : EuclideanQuadrant m → _)) ↔ _
    rw [range_euclideanQuadrant, interior_euclideanQuadrant]
    exact Iff.rfl
  change (𝓠 m).IsBoundaryPoint x ↔ ∃ i, x.1 i = 0
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hI, not_exists]
  exact forall_congr' fun i => ⟨fun h => h.ne', fun h => lt_of_le_of_ne (x.2 i) (Ne.symm h)⟩

theorem fin_two_eq_or {k l : Fin 2} (h : k ≠ l) (i : Fin 2) : i = k ∨ i = l := by
  revert k l i
  decide

def quadrantTwoFace (l : Fin 2) : Set (EuclideanQuadrant 2) := {x | x.1 l = 0}

def quadrantTwoRay (k : Fin 2) (t : ℝ) : EuclideanQuadrant 2 :=
  ⟨max t 0 • EuclideanSpace.single k (1 : ℝ), fun i => by
    by_cases h : i = k
    · subst h
      simp
    · simp [h]⟩

theorem continuous_quadrantTwoRay (k : Fin 2) : Continuous (quadrantTwoRay k) :=
  Continuous.subtype_mk (by fun_prop) _

theorem quadrantTwoRay_apply_self (k : Fin 2) (t : ℝ) : (quadrantTwoRay k t).1 k = max t 0 := by
  simp [quadrantTwoRay]

theorem quadrantTwoRay_apply_of_ne {k l : Fin 2} (h : k ≠ l) (t : ℝ) :
    (quadrantTwoRay k t).1 l = 0 := by
  simp [quadrantTwoRay, h.symm]

theorem quadrantTwoRay_eq {k l : Fin 2} (h : k ≠ l) {y : EuclideanQuadrant 2} (hy : y.1 l = 0) :
    quadrantTwoRay k (y.1 k) = y := by
  apply EuclideanQuadrant.ext
  ext i
  rcases fin_two_eq_or h i with rfl | rfl
  · rw [quadrantTwoRay_apply_self, max_eq_left (y.2 i)]
  · rw [quadrantTwoRay_apply_of_ne h, hy]

theorem continuous_quadrantTwo_apply (k : Fin 2) :
    Continuous fun y : EuclideanQuadrant 2 => y.1 k := by
  fun_prop

theorem cornerIndex_quadrantTwo {k l : Fin 2} (h : k ≠ l) (x : EuclideanQuadrant 2) :
    cornerIndex (m := 2) x = (if x.1 k = 0 then 1 else 0) + (if x.1 l = 0 then 1 else 0) := by
  have hu : (Finset.univ : Finset (Fin 2)) = {k, l} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin_two_eq_or h i
  rw [cornerIndex_quadrant, Finset.card_filter, hu, Finset.sum_pair h]

theorem cornerIndex_eq_one_and_iff {k l : Fin 2} (h : k ≠ l) (x : EuclideanQuadrant 2) :
    cornerIndex (m := 2) x = 1 ∧ x.1 l = 0 ↔ x.1 l = 0 ∧ 0 < x.1 k := by
  rw [cornerIndex_quadrantTwo h]
  constructor
  · rintro ⟨hc, hl⟩
    refine ⟨hl, lt_of_le_of_ne (x.2 k) fun hk => ?_⟩
    rw [if_pos hk.symm, if_pos hl] at hc
    exact absurd hc (by decide)
  · rintro ⟨hl, hk⟩
    rw [if_neg hk.ne', if_pos hl]
    exact ⟨rfl, hl⟩

theorem cornerIndex_eq_one_subset {k l : Fin 2} (h : k ≠ l) :
    {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} ⊆
      {y | y.1 l = 0 ∧ 0 < y.1 k} ∪ {y | y.1 k = 0 ∧ 0 < y.1 l} := by
  intro y hy
  by_cases hl : y.1 l = 0
  · exact Or.inl ((cornerIndex_eq_one_and_iff h y).1 ⟨hy, hl⟩)
  · have hk : y.1 k = 0 := by
      by_contra hk
      have hy' : cornerIndex (m := 2) y = 1 := hy
      rw [cornerIndex_quadrantTwo h, if_neg hk, if_neg hl] at hy'
      exact absurd hy' (by decide)
    exact Or.inr ((cornerIndex_eq_one_and_iff h.symm y).1 ⟨hy, hk⟩)

theorem quadrantTwo_openRay_eq {k l : Fin 2} (h : k ≠ l) :
    {y : EuclideanQuadrant 2 | y.1 l = 0 ∧ 0 < y.1 k} = quadrantTwoRay k '' Ioi 0 := by
  ext y
  constructor
  · rintro ⟨hl, hk⟩
    exact ⟨y.1 k, hk, quadrantTwoRay_eq h hl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨quadrantTwoRay_apply_of_ne h t, ?_⟩
    rw [quadrantTwoRay_apply_self, max_eq_left (le_of_lt ht)]
    exact ht

theorem connectedComponentIn_quadrantTwo {k l : Fin 2} (h : k ≠ l) {x : EuclideanQuadrant 2}
    (hx : x.1 l = 0 ∧ 0 < x.1 k) :
    connectedComponentIn {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} x =
      {y | y.1 l = 0 ∧ 0 < y.1 k} := by
  have hxS : x ∈ {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} :=
    ((cornerIndex_eq_one_and_iff h x).2 hx).1
  apply Subset.antisymm
  · have hC := isPreconnected_connectedComponentIn (F := {y : EuclideanQuadrant 2 |
      cornerIndex (m := 2) y = 1}) (x := x)
    have hsub := connectedComponentIn_subset {y : EuclideanQuadrant 2 |
      cornerIndex (m := 2) y = 1} x
    have hcov : connectedComponentIn {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} x ⊆
        {y | 0 < y.1 k} ∪ {y | 0 < y.1 l} := by
      intro y hy
      rcases cornerIndex_eq_one_subset h (hsub hy) with hA | hA
      · exact Or.inl hA.2
      · exact Or.inr hA.2
    have hdisj : connectedComponentIn {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} x ∩
        ({y | 0 < y.1 k} ∩ {y | 0 < y.1 l}) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hy, hk, hl⟩
      rcases cornerIndex_eq_one_subset h (hsub hy) with hA | hA
      · exact hl.ne' hA.1
      · exact hk.ne' hA.1
    rcases isPreconnected_iff_subset_of_disjoint.1 hC {y | 0 < y.1 k} {y | 0 < y.1 l}
        (isOpen_lt continuous_const (continuous_quadrantTwo_apply k))
        (isOpen_lt continuous_const (continuous_quadrantTwo_apply l)) hcov hdisj with hu | hv
    · intro y hy
      rcases cornerIndex_eq_one_subset h (hsub hy) with hA | hA
      · exact hA
      · exact absurd hA.1 (hu hy).ne'
    · exact absurd hx.1 (hv (mem_connectedComponentIn hxS)).ne'
  · refine IsPreconnected.subset_connectedComponentIn ?_ hx fun y hy =>
      ((cornerIndex_eq_one_and_iff h y).2 hy).1
    rw [quadrantTwo_openRay_eq h]
    exact isPreconnected_Ioi.image _ (continuous_quadrantTwoRay k).continuousOn

theorem closure_quadrantTwo_openRay {k l : Fin 2} (h : k ≠ l) :
    closure {y : EuclideanQuadrant 2 | y.1 l = 0 ∧ 0 < y.1 k} = quadrantTwoFace l := by
  apply Subset.antisymm
  · exact closure_minimal (fun y hy => hy.1)
      (isClosed_eq (continuous_quadrantTwo_apply l) continuous_const)
  · intro y hy
    rw [quadrantTwo_openRay_eq h]
    refine image_closure_subset_closure_image (continuous_quadrantTwoRay k) ?_
    refine ⟨y.1 k, ?_, quadrantTwoRay_eq h hy⟩
    rw [closure_Ioi]
    exact y.2 k

theorem connectedFaces_quadrantTwo :
    connectedFaces (m := 2) (EuclideanQuadrant 2) = {quadrantTwoFace 0, quadrantTwoFace 1} := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext F
  show (∃ x : EuclideanQuadrant 2, cornerIndex (m := 2) x = 1 ∧ F = closure
    (connectedComponentIn {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} x)) ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases cornerIndex_eq_one_subset h10 hx with hA | hA
    · rw [connectedComponentIn_quadrantTwo h10 hA, closure_quadrantTwo_openRay h10]
      exact Or.inl rfl
    · rw [connectedComponentIn_quadrantTwo h10.symm hA, closure_quadrantTwo_openRay h10.symm]
      exact Or.inr rfl
  · have hray : ∀ {k l : Fin 2}, k ≠ l → quadrantTwoRay k 1 ∈
        {y : EuclideanQuadrant 2 | y.1 l = 0 ∧ 0 < y.1 k} := fun {k l} h =>
      ⟨quadrantTwoRay_apply_of_ne h 1, by rw [quadrantTwoRay_apply_self]; norm_num⟩
    rintro (rfl | rfl)
    · refine ⟨quadrantTwoRay 1 1, ((cornerIndex_eq_one_and_iff h10 _).2 (hray h10)).1, ?_⟩
      rw [connectedComponentIn_quadrantTwo h10 (hray h10), closure_quadrantTwo_openRay h10]
    · refine ⟨quadrantTwoRay 0 1,
        ((cornerIndex_eq_one_and_iff h10.symm _).2 (hray h10.symm)).1, ?_⟩
      rw [connectedComponentIn_quadrantTwo h10.symm (hray h10.symm),
        closure_quadrantTwo_openRay h10.symm]

theorem quadrantTwoRay_one_mem {k l : Fin 2} (h : k ≠ l) :
    quadrantTwoRay k 1 ∈ quadrantTwoFace l ∧ quadrantTwoRay k 1 ∉ quadrantTwoFace k := by
  refine ⟨quadrantTwoRay_apply_of_ne h 1, fun hk => ?_⟩
  have hk' : (quadrantTwoRay k 1).1 k = 0 := hk
  rw [quadrantTwoRay_apply_self] at hk'
  norm_num at hk'

theorem quadrantTwoFace_zero_ne_one : quadrantTwoFace 0 ≠ quadrantTwoFace 1 := fun h =>
  (quadrantTwoRay_one_mem (k := 1) (l := 0) (by decide)).2 (h ▸ (quadrantTwoRay_one_mem
    (k := 1) (l := 0) (by decide)).1)

open Classical in
theorem encard_sep_pair {α : Type*} {a b : Set α} (hab : a ≠ b) (x : α) :
    {F ∈ ({a, b} : Set (Set α)) | x ∈ F}.encard =
      (if x ∈ a then 1 else 0) + (if x ∈ b then 1 else 0) := by
  by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> simp only [ha, hb, if_true, if_false]
  · have : {F ∈ ({a, b} : Set (Set α)) | x ∈ F} = {a, b} := by
      ext F
      exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
    rw [this, encard_pair hab]
    norm_num
  · have : {F ∈ ({a, b} : Set (Set α)) | x ∈ F} = {a} := by
      ext F
      simp only [mem_sep_iff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hx⟩ => h.resolve_right (by rintro rfl; exact hb hx),
        fun h => ⟨Or.inl h, by rw [h]; exact ha⟩⟩
    rw [this, encard_singleton]
    norm_num
  · have : {F ∈ ({a, b} : Set (Set α)) | x ∈ F} = {b} := by
      ext F
      simp only [mem_sep_iff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hx⟩ => h.resolve_left (by rintro rfl; exact ha hx),
        fun h => ⟨Or.inr h, by rw [h]; exact hb⟩⟩
    rw [this, encard_singleton]
    norm_num
  · have : {F ∈ ({a, b} : Set (Set α)) | x ∈ F} = ∅ := by
      ext F
      simp only [mem_sep_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, hx⟩
      exacts [ha hx, hb hx]
    rw [this, encard_empty]
    norm_num

def janichStructureQuadrantTwo : JanichStructure (m := 2) (EuclideanQuadrant 2) 2 :=
  JanichStructure.ofNotSubsetInter
    (face := quadrantTwoFace)
    (encard_connectedFaces := fun x => by
      rw [connectedFaces_quadrantTwo, encard_sep_pair quadrantTwoFace_zero_ne_one,
        cornerIndex_quadrantTwo (k := 0) (l := 1) (by decide)]
      by_cases h0 : x.1 0 = 0 <;> by_cases h1 : x.1 1 = 0 <;>
        simp [quadrantTwoFace, h0, h1] <;> norm_num)
    (isFace := fun i => ⟨{quadrantTwoFace i}, by
      rw [connectedFaces_quadrantTwo, singleton_subset_iff]
      rcases fin_two_eq_or (k := 0) (l := 1) (by decide) i with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl, pairwiseDisjoint_singleton _ _, (sUnion_singleton _).symm⟩)
    (iUnion_face := by
      rw [boundary_quadrant]
      ext x
      simp only [mem_iUnion]
      exact Iff.rfl)
    (not_subset_inter := fun i j hij F hF hsub => by
      rw [connectedFaces_quadrantTwo] at hF
      have hkl : ∀ {k l : Fin 2}, k ≠ l → F = quadrantTwoFace l → False := fun {k l} h hF => by
        subst hF
        have hp := hsub (quadrantTwoRay_one_mem h).1
        rcases fin_two_eq_or hij k with rfl | rfl
        · exact (quadrantTwoRay_one_mem h).2 hp.1
        · exact (quadrantTwoRay_one_mem h).2 hp.2
      rcases hF with hF | hF
      · exact hkl (k := 1) (by decide) hF
      · exact hkl (k := 0) (by decide) hF)

theorem janichStructure_quadrantTwo_face :
    ∃ J : JanichStructure (m := 2) (EuclideanQuadrant 2) 2, ∀ i, J.face i = {x | x.1 i = 0} :=
  ⟨janichStructureQuadrantTwo, fun _ => rfl⟩

theorem encard_connectedFaces_quadrantTwo_zero :
    {F ∈ connectedFaces (m := 2) (EuclideanQuadrant 2) | (0 : EuclideanQuadrant 2) ∈ F}.encard =
      2 := by
  rw [janichStructureQuadrantTwo.encard_connectedFaces,
    cornerIndex_quadrantTwo (k := 0) (l := 1) (by decide)]
  simp only [show ∀ i, (0 : EuclideanQuadrant 2).1 i = 0 from fun _ => rfl, if_true]
  norm_num

def swapTwo : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv

def cornerToEdgeAffine (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  swapTwo y + EuclideanSpace.single 1 1

theorem cornerToEdgeAffine_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    cornerToEdgeAffine y 0 = y 1 := by
  simp [cornerToEdgeAffine, swapTwo, Equiv.piCongrLeft']

theorem cornerToEdgeAffine_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    cornerToEdgeAffine y 1 = y 0 + 1 := by
  simp [cornerToEdgeAffine, swapTwo, Equiv.piCongrLeft']

theorem hasFDerivAt_cornerToEdgeAffine (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt cornerToEdgeAffine
      (swapTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) y :=
  swapTwo.hasFDerivAt.add_const _

theorem contDiff_cornerToEdgeAffine : ContDiff ℝ ∞ cornerToEdgeAffine :=
  swapTwo.contDiff.add contDiff_const

def quadrantTwoCornerToEdge (x : EuclideanQuadrant 2) : EuclideanQuadrant 2 :=
  ⟨cornerToEdgeAffine x.1, fun i => by
    rcases fin_two_eq_or (k := 0) (l := 1) (by decide) i with rfl | rfl
    · rw [cornerToEdgeAffine_apply_zero]
      exact x.2 1
    · rw [cornerToEdgeAffine_apply_one]
      linarith [x.2 0]⟩

theorem continuous_quadrantTwoCornerToEdge : Continuous quadrantTwoCornerToEdge :=
  Continuous.subtype_mk (contDiff_cornerToEdgeAffine.continuous.comp continuous_subtype_val) _

theorem eqOn_writtenInExtChartAt_quadrantTwoCornerToEdge (x : EuclideanQuadrant 2) :
    EqOn (writtenInExtChartAt (𝓠 2) (𝓠 2) x quadrantTwoCornerToEdge) cornerToEdgeAffine
      (range (𝓠 2)) := by
  intro y hy
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
    mfld_simps]
  show cornerToEdgeAffine ((𝓠 2) ((𝓠 2).symm y)) = _
  rw [(𝓠 2).right_inv hy]

theorem contMDiff_quadrantTwoCornerToEdge :
    ContMDiff (𝓠 2) (𝓠 2) ∞ quadrantTwoCornerToEdge := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_quadrantTwoCornerToEdge.continuousAt, ?_⟩
  exact contDiff_cornerToEdgeAffine.contDiffWithinAt.congr
    (eqOn_writtenInExtChartAt_quadrantTwoCornerToEdge x)
    (eqOn_writtenInExtChartAt_quadrantTwoCornerToEdge x (mem_range_self _))

theorem isClosedEmbedding_quadrantTwoCornerToEdge :
    IsClosedEmbedding quadrantTwoCornerToEdge := by
  have hA : IsClosedEmbedding cornerToEdgeAffine :=
    (swapTwo.toHomeomorph.trans (Homeomorph.addRight _)).isClosedEmbedding
  have hV : IsClosedEmbedding (Subtype.val : EuclideanQuadrant 2 → EuclideanSpace ℝ (Fin 2)) := by
    refine IsClosed.isClosedEmbedding_subtypeVal ?_
    have : {y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ y i} = ⋂ i, {y | 0 ≤ y i} := by
      ext; simp
    have h : IsClosed (⋂ i, {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y i}) :=
      isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
    rw [← this] at h
    exact h
  exact IsClosedEmbedding.of_comp hV.isEmbedding (hA.comp hV)

theorem injective_mfderiv_quadrantTwoCornerToEdge (x : EuclideanQuadrant 2) :
    Function.Injective (mfderiv (𝓠 2) (𝓠 2) quadrantTwoCornerToEdge x) := by
  have h : HasMFDerivAt (𝓠 2) (𝓠 2) quadrantTwoCornerToEdge x
      (swapTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨continuous_quadrantTwoCornerToEdge.continuousAt,
      (hasFDerivAt_cornerToEdgeAffine _).hasFDerivWithinAt.congr
        (eqOn_writtenInExtChartAt_quadrantTwoCornerToEdge x)
        (eqOn_writtenInExtChartAt_quadrantTwoCornerToEdge x (mem_range_self _))⟩
  rw [h.mfderiv]
  exact swapTwo.injective

theorem cornerIndex_quadrantTwoCornerToEdge_zero :
    cornerIndex (m := 2) (0 : EuclideanQuadrant 2) = 2 ∧
      cornerIndex (m := 2) (quadrantTwoCornerToEdge 0) = 1 := by
  rw [cornerIndex_quadrantTwo (k := 0) (l := 1) (by decide),
    cornerIndex_quadrantTwo (k := 0) (l := 1) (by decide)]
  have h0 : (quadrantTwoCornerToEdge 0).1 0 = 0 := cornerToEdgeAffine_apply_zero _
  have h1 : (quadrantTwoCornerToEdge 0).1 1 = 1 := by
    show cornerToEdgeAffine _ 1 = 1
    rw [cornerToEdgeAffine_apply_one]
    exact zero_add (1 : ℝ)
  rw [h0, h1]
  simp [show ∀ i, (0 : EuclideanQuadrant 2).1 i = 0 from fun _ => rfl]

theorem exists_gluingMap_cornerIndex_two_to_one :
    ∃ q : EuclideanQuadrant 2 → EuclideanQuadrant 2,
      ContMDiff (𝓠 2) (𝓠 2) ∞ q ∧ IsClosedEmbedding q ∧
      (∀ x, Function.Injective (mfderiv (𝓠 2) (𝓠 2) q x)) ∧
      cornerIndex (m := 2) (0 : EuclideanQuadrant 2) = 2 ∧ cornerIndex (m := 2) (q 0) = 1 :=
  ⟨quadrantTwoCornerToEdge, contMDiff_quadrantTwoCornerToEdge,
    isClosedEmbedding_quadrantTwoCornerToEdge, injective_mfderiv_quadrantTwoCornerToEdge,
    cornerIndex_quadrantTwoCornerToEdge_zero⟩

/-! ### The depth of a point -/

section Depth

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- The corner of the quadrant of the plane has depth `2`. -/
theorem cornerIndex_quadrantTwo_zero : cornerIndex (m := 2) (0 : EuclideanQuadrant 2) = 2 :=
  cornerIndex_quadrantTwoCornerToEdge_zero.1

/-- The depth of a point `y` of the orthant of non-positive coordinates, read through the
reflection `y ↦ -y` onto the quadrant, is the number of vanishing coordinates of `y`. -/
theorem cornerIndex_neg (y : EuclideanSpace ℝ (Fin m)) (hy : ∀ i, y i ≤ 0) :
    cornerIndex (m := m) (X := EuclideanQuadrant m) ⟨-y, fun i => neg_nonneg.2 (hy i)⟩ =
      (Finset.univ.filter fun i : Fin m => y i = 0).card := by
  rw [cornerIndex_quadrant]
  congr 1
  ext i
  simp

/-- The depth of a point is at most the dimension. -/
theorem cornerIndex_le (x : X) : cornerIndex (m := m) x ≤ m := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin m))
    fun i => (chartAt (EuclideanQuadrant m) x x).1 i = 0
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- **The depth does not depend on the chart.**  On a manifold with corners of class `C^n`,
`n ≠ 0`, the depth of a point is the number of vanishing coordinates of its image under any
chart of the maximal atlas around it. -/
theorem cornerIndex_eq_card_of_mem_maximalAtlas {n : WithTop ℕ∞} [IsManifold (𝓠 m) n X]
    (hn : n ≠ 0) {e : OpenPartialHomeomorph X (EuclideanQuadrant m)}
    (he : e ∈ IsManifold.maximalAtlas (𝓠 m) n X) {x : X} (hx : x ∈ e.source) :
    cornerIndex (m := m) x = (Finset.univ.filter fun i : Fin m => (e x).1 i = 0).card :=
  OpenPartialHomeomorph.cornerIndex_eq_of_mem_maximalAtlas hn
    (IsManifold.chart_mem_maximalAtlas x) he (mem_chart_source _ x) hx

/-- **The depth is preserved by diffeomorphisms between open subsets of the quadrant**: a
transition map of class `C^n` with inverse of class `C^n`, `n ≠ 0`, between open subsets of the
quadrant carries each point of its domain to a point of the same depth. -/
theorem cornerIndex_apply_of_mem_contDiffGroupoid {n : WithTop ℕ∞} (hn : n ≠ 0)
    {f : OpenPartialHomeomorph (EuclideanQuadrant m) (EuclideanQuadrant m)}
    (hf : f ∈ contDiffGroupoid n (𝓠 m)) {y : EuclideanQuadrant m} (hy : y ∈ f.source) :
    cornerIndex (m := m) (f y) = cornerIndex (m := m) y := by
  rw [cornerIndex_quadrant, cornerIndex_quadrant]
  exact (OpenPartialHomeomorph.card_zero_eq_of_mem_contDiffGroupoid hn hf hy).symm

/-- **The depth is a diffeomorphism invariant**: a diffeomorphism of class `C^n`, `n ≠ 0`,
between manifolds with corners carries each point to a point of the same depth. -/
theorem cornerIndex_diffeomorph {n : WithTop ℕ∞} [IsManifold (𝓠 m) n X] {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace (EuclideanQuadrant m) Y] [IsManifold (𝓠 m) n Y]
    (hn : n ≠ 0) (Φ : X ≃ₘ^n⟮𝓠 m, 𝓠 m⟯ Y) (x : X) :
    cornerIndex (m := m) (Φ x) = cornerIndex (m := m) x := by
  set e' := chartAt (EuclideanQuadrant m) (Φ x) with he'
  have he'm : e' ∈ IsManifold.maximalAtlas (𝓠 m) n Y := IsManifold.chart_mem_maximalAtlas (Φ x)
  set e : OpenPartialHomeomorph X (EuclideanQuadrant m) :=
    Φ.toHomeomorph.toOpenPartialHomeomorph.trans e' with he
  have hem : e ∈ IsManifold.maximalAtlas (𝓠 m) n X := by
    refine e.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · refine (contMDiffOn_of_mem_maximalAtlas he'm).comp Φ.contMDiff.contMDiffOn ?_
      intro u hu
      simpa [he] using hu
    · refine Φ.symm.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas he'm).mono ?_)
      intro u hu
      simpa [he] using hu
  have hx : x ∈ e.source := by
    simp [he, he']
  rw [cornerIndex_eq_card_of_mem_maximalAtlas hn hem hx]
  rfl

/-- A point has depth zero exactly when it is an interior point. -/
theorem cornerIndex_eq_zero_iff (x : X) :
    cornerIndex (m := m) x = 0 ↔ (𝓠 m).IsInteriorPoint x := by
  have hrange : range (𝓠 m) = {u : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ u i} :=
    range_euclideanQuadrant m
  rw [ModelWithCorners.IsInteriorPoint, hrange, interior_euclideanQuadrant m 2 0]
  have hval : extChartAt (𝓠 m) x x = (chartAt (EuclideanQuadrant m) x x).1 := rfl
  rw [hval, cornerIndex, OpenPartialHomeomorph.cornerIndex, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro h i
    exact lt_of_le_of_ne ((chartAt (EuclideanQuadrant m) x x).2 i) (Ne.symm (h (Finset.mem_univ i)))
  · intro h i _
    exact (h i).ne'

/-- The boundary is the set of the points of positive depth. -/
theorem boundary_eq_setOf_cornerIndex_pos :
    (𝓠 m).boundary X = {x : X | 0 < cornerIndex (m := m) x} := by
  ext x
  rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  show ¬ (𝓠 m).IsInteriorPoint x ↔ 0 < cornerIndex (m := m) x
  rw [← cornerIndex_eq_zero_iff, Nat.pos_iff_ne_zero]

end Depth

/-- **The depth is the index with respect to a corner atlas.**  For the charted space whose
atlas is the family of charts of a corner atlas `A`, with the chosen charts of `A` as preferred
charts, the depth of a point is its index with respect to `A`. -/
theorem cornerIndex_eq_index {m : ℕ} {X : Type*} [TopologicalSpace X] (A : CornerAtlas X m)
    (x : X) :
    @cornerIndex m X _
      { atlas := A.charts
        chartAt := A.chartAt
        mem_chart_source := fun y => (A.exists_mem_source y).choose_spec.2
        chart_mem_atlas := fun y => (A.exists_mem_source y).choose_spec.1 } x = A.index x :=
  rfl


/-- The point of the quadrant of the plane with coordinates `a, b ≥ 0`. -/
def quadrantTwoPoint (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : EuclideanQuadrant 2 :=
  ⟨!₂[a, b], fun i => by
    rcases fin_two_eq_or (k := 0) (l := 1) (by decide) i with rfl | rfl
    · exact ha
    · exact hb⟩

theorem quadrantTwoPoint_apply_zero (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (quadrantTwoPoint a b ha hb).1 0 = a := rfl

theorem quadrantTwoPoint_apply_one (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (quadrantTwoPoint a b ha hb).1 1 = b := rfl

/-- A homeomorphism of the quadrant of the plane onto the open subset `0 < x₀` of itself that is
not differentiable: `(x, y) ↦ (exp (x - y), min x y)`, with inverse
`(a, b) ↦ (b + max (log a) 0, b + max (- log a) 0)`. It unfolds the corner onto an edge. -/
def quadrantTwoUnfold : OpenPartialHomeomorph (EuclideanQuadrant 2) (EuclideanQuadrant 2) where
  toFun p := quadrantTwoPoint (Real.exp (p.1 0 - p.1 1)) (min (p.1 0) (p.1 1))
    (Real.exp_pos _).le (le_min (p.2 0) (p.2 1))
  invFun p := quadrantTwoPoint (p.1 1 + max (Real.log (p.1 0)) 0)
    (p.1 1 + max (-Real.log (p.1 0)) 0) (add_nonneg (p.2 1) (le_max_right _ _))
    (add_nonneg (p.2 1) (le_max_right _ _))
  source := univ
  target := {p | 0 < p.1 0}
  map_source' p _ := Real.exp_pos _
  map_target' p _ := mem_univ _
  left_inv' p _ := by
    apply EuclideanQuadrant.ext
    ext i
    rcases fin_two_eq_or (k := 0) (l := 1) (by decide) i with rfl | rfl
    · show min (p.1 0) (p.1 1) + max (Real.log (Real.exp (p.1 0 - p.1 1))) 0 = p.1 0
      rw [Real.log_exp]
      rcases le_total (p.1 0) (p.1 1) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
      · rw [min_eq_right h, max_eq_left (by linarith)]
        ring
    · show min (p.1 0) (p.1 1) + max (-Real.log (Real.exp (p.1 0 - p.1 1))) 0 = p.1 1
      rw [Real.log_exp]
      rcases le_total (p.1 0) (p.1 1) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
        ring
      · rw [min_eq_right h, max_eq_right (by linarith), add_zero]
  right_inv' p hp := by
    have hp' : 0 < p.1 0 := hp
    apply EuclideanQuadrant.ext
    ext i
    rcases fin_two_eq_or (k := 0) (l := 1) (by decide) i with rfl | rfl
    · show Real.exp (p.1 1 + max (Real.log (p.1 0)) 0 - (p.1 1 + max (-Real.log (p.1 0)) 0)) = p.1 0
      have e : p.1 1 + max (Real.log (p.1 0)) 0 - (p.1 1 + max (-Real.log (p.1 0)) 0) =
          Real.log (p.1 0) := by
        rcases le_total (Real.log (p.1 0)) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]
          ring
        · rw [max_eq_left h, max_eq_right (by linarith)]
          ring
      rw [e, Real.exp_log hp']
    · show min (p.1 1 + max (Real.log (p.1 0)) 0) (p.1 1 + max (-Real.log (p.1 0)) 0) = p.1 1
      rcases le_total (Real.log (p.1 0)) 0 with h | h
      · rw [max_eq_right h, add_zero,
          min_eq_left (by linarith [le_max_right (-Real.log (p.1 0)) 0])]
      · rw [max_eq_right (by linarith : -Real.log (p.1 0) ≤ 0), add_zero,
          min_eq_right (by linarith [le_max_right (Real.log (p.1 0)) 0])]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (continuous_quadrantTwo_apply 0)
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    have h0 := continuous_quadrantTwo_apply 0
    have h1 := continuous_quadrantTwo_apply 1
    fun_prop
  continuousOn_invFun := by
    have hind : Topology.IsInducing
        (Subtype.val : EuclideanQuadrant 2 → EuclideanSpace ℝ (Fin 2)) :=
      Topology.IsInducing.subtypeVal
    rw [hind.continuousOn_iff]
    have h1 := (continuous_quadrantTwo_apply 1).continuousOn
      (s := {p : EuclideanQuadrant 2 | 0 < p.1 0})
    have hlog : ContinuousOn (fun p : EuclideanQuadrant 2 => Real.log (p.1 0))
        {p : EuclideanQuadrant 2 | 0 < p.1 0} :=
      ((continuous_quadrantTwo_apply 0).continuousOn).log
        fun p hp => (show (0 : ℝ) < p.1 0 from hp).ne'
    show ContinuousOn (fun p : EuclideanQuadrant 2 =>
      !₂[p.1 1 + max (Real.log (p.1 0)) 0, p.1 1 + max (-Real.log (p.1 0)) 0])
      {p : EuclideanQuadrant 2 | 0 < p.1 0}
    fun_prop

/-- **Without a differentiable structure the number of vanishing coordinates depends on the
chart.** The homeomorphism `quadrantTwoUnfold` of the quadrant of the plane onto an open subset
of itself takes the corner, of depth `2`, to a point with one vanishing coordinate; so the
hypothesis `n ≠ 0` of `cornerIndex_eq_card_of_mem_maximalAtlas` cannot be dropped. -/
theorem cornerIndex_quadrantTwoUnfold_zero :
    quadrantTwoUnfold.source = univ ∧ cornerIndex (m := 2) (0 : EuclideanQuadrant 2) = 2 ∧
      quadrantTwoUnfold.cornerIndex (0 : EuclideanQuadrant 2) = 1 := by
  refine ⟨rfl, cornerIndex_quadrantTwoCornerToEdge_zero.1, ?_⟩
  have h0 : (quadrantTwoUnfold (0 : EuclideanQuadrant 2)).1 0 = 1 := by
    show Real.exp ((0 : EuclideanQuadrant 2).1 0 - (0 : EuclideanQuadrant 2).1 1) = 1
    rw [show (0 : EuclideanQuadrant 2).1 0 = 0 from rfl,
      show (0 : EuclideanQuadrant 2).1 1 = 0 from rfl, sub_zero, Real.exp_zero]
  have h1 : (quadrantTwoUnfold (0 : EuclideanQuadrant 2)).1 1 = 0 := by
    show min ((0 : EuclideanQuadrant 2).1 0) ((0 : EuclideanQuadrant 2).1 1) = 0
    rw [show (0 : EuclideanQuadrant 2).1 0 = 0 from rfl,
      show (0 : EuclideanQuadrant 2).1 1 = 0 from rfl, min_self]
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin_two_eq_or (by decide) i
  rw [OpenPartialHomeomorph.cornerIndex, Finset.card_filter, hu, Finset.sum_pair (by decide), h0,
    h1]
  simp

/-- The empty set is a face: the union of the empty family of connected faces. -/
theorem isFace_empty {m : ℕ} (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X] : IsFace (m := m) X ∅ :=
  ⟨∅, empty_subset _, pairwiseDisjoint_empty, sUnion_empty.symm⟩

/-- A connected face is a face. -/
theorem isFace_of_mem_connectedFaces {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X] {F : Set X} (hF : F ∈ connectedFaces (m := m) X) :
    IsFace (m := m) X F :=
  ⟨{F}, singleton_subset_iff.2 hF, pairwiseDisjoint_singleton _ _, (sUnion_singleton _).symm⟩

/-- The faces of the half-line `[0, ∞)` are the empty set and its end point. -/
theorem isFace_quadrantOne_iff (F : Set (EuclideanQuadrant 1)) :
    IsFace (m := 1) (EuclideanQuadrant 1) F ↔ F = ∅ ∨ F = {0} := by
  constructor
  · rintro ⟨𝓕, h𝓕, -, rfl⟩
    rw [connectedFaces_quadrantOne] at h𝓕
    rcases subset_singleton_iff_eq.1 h𝓕 with rfl | rfl
    · exact Or.inl sUnion_empty
    · exact Or.inr (sUnion_singleton _)
  · rintro (rfl | rfl)
    · exact isFace_empty _
    · exact isFace_of_mem_connectedFaces (by rw [connectedFaces_quadrantOne]; rfl)

/-- The point `1` of the half-line `[0, ∞)`. -/
def quadrantOneOne : EuclideanQuadrant 1 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), fun i => by
    rw [Subsingleton.elim i 0]
    simp⟩

/-- The whole half-line is not a face of the half-line. -/
theorem not_isFace_univ_quadrantOne : ¬ IsFace (m := 1) (EuclideanQuadrant 1) univ := by
  intro h
  rcases (isFace_quadrantOne_iff _).1 h with h | h
  · exact (h ▸ mem_univ (0 : EuclideanQuadrant 1) : (0 : EuclideanQuadrant 1) ∈ (∅ : Set _))
  · have h1 : quadrantOneOne ∈ ({0} : Set (EuclideanQuadrant 1)) := h ▸ mem_univ _
    have h2 := (quadrantOne_eq_zero_iff _).1 (mem_singleton_iff.1 h1)
    simp [quadrantOneOne] at h2

/-- Each coordinate axis is a face of the quadrant. -/
theorem isFace_quadrantTwoFace (l : Fin 2) :
    IsFace (m := 2) (EuclideanQuadrant 2) (quadrantTwoFace l) := by
  refine isFace_of_mem_connectedFaces ?_
  rw [connectedFaces_quadrantTwo]
  rcases fin_two_eq_or (k := 0) (l := 1) (by decide) l with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The union of the two coordinate axes, the whole boundary of the quadrant, is not a face:
the axes are its only connected faces, and they meet at the corner. -/
theorem not_isFace_quadrantTwo_union :
    ¬ IsFace (m := 2) (EuclideanQuadrant 2) (quadrantTwoFace 0 ∪ quadrantTwoFace 1) := by
  rintro ⟨𝓕, h𝓕, hd, hF⟩
  rw [connectedFaces_quadrantTwo] at h𝓕
  have key : ∀ {k l : Fin 2}, k ≠ l → quadrantTwoFace l ∈ 𝓕 := by
    intro k l h
    have hp : quadrantTwoRay k 1 ∈ ⋃₀ 𝓕 := by
      rw [← hF]
      rcases fin_two_eq_or (k := 0) (l := 1) (by decide) l with rfl | rfl
      · exact Or.inl (quadrantTwoRay_one_mem h).1
      · exact Or.inr (quadrantTwoRay_one_mem h).1
    obtain ⟨G, hG, hpG⟩ := hp
    rcases fin_two_eq_or h.symm 0 with h0 | h0 <;> rcases h𝓕 hG with rfl | rfl
    · exact h0 ▸ hG
    · rcases fin_two_eq_or h 1 with h1 | h1
      · exact absurd (h1 ▸ hpG) (quadrantTwoRay_one_mem h).2
      · exact h1 ▸ hG
    · rcases fin_two_eq_or h 0 with h1 | h1
      · exact absurd (h1 ▸ hpG) (quadrantTwoRay_one_mem h).2
      · exact h1 ▸ hG
    · rcases fin_two_eq_or h 1 with h1 | h1
      · exact absurd (h1 ▸ hpG) (quadrantTwoRay_one_mem h).2
      · exact h1 ▸ hG
  have h0 : quadrantTwoFace 0 ∈ 𝓕 := key (k := 1) (by decide)
  have h1 : quadrantTwoFace 1 ∈ 𝓕 := key (k := 0) (by decide)
  exact disjoint_left.1 (hd h0 h1 quadrantTwoFace_zero_ne_one)
    (show (0 : EuclideanQuadrant 2) ∈ quadrantTwoFace 0 from rfl)
    (show (0 : EuclideanQuadrant 2) ∈ quadrantTwoFace 1 from rfl)

/-- The corner point alone is not a face of the quadrant: a face contains, with a point of a
connected face, that whole connected face. -/
theorem not_isFace_quadrantTwo_corner : ¬ IsFace (m := 2) (EuclideanQuadrant 2) {0} := by
  rintro ⟨𝓕, h𝓕, -, hF⟩
  rw [connectedFaces_quadrantTwo] at h𝓕
  have h0 : (0 : EuclideanQuadrant 2) ∈ ⋃₀ 𝓕 := hF ▸ rfl
  obtain ⟨G, hG, -⟩ := h0
  have key : ∀ {k l : Fin 2}, k ≠ l → quadrantTwoFace l ∈ 𝓕 → False := by
    intro k l h hl
    have hp : quadrantTwoRay k 1 ∈ ({0} : Set (EuclideanQuadrant 2)) :=
      hF ▸ ⟨_, hl, (quadrantTwoRay_one_mem h).1⟩
    exact (quadrantTwoRay_one_mem h).2 (mem_singleton_iff.1 hp ▸ rfl)
  rcases h𝓕 hG with rfl | rfl
  · exact key (k := 1) (by decide) hG
  · exact key (k := 0) (by decide) hG

/-- The depth of a point of a disjoint union is its depth in its summand. -/
theorem cornerIndex_sum_inl {m : ℕ} {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace (EuclideanQuadrant m) M] [ChartedSpace (EuclideanQuadrant m) M'] (x : M) :
    cornerIndex (m := m) (Sum.inl x : M ⊕ M') = cornerIndex (m := m) x := by
  simp only [cornerIndex, OpenPartialHomeomorph.cornerIndex, sum_chartAt_inl_apply]

theorem cornerIndex_sum_inr {m : ℕ} {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace (EuclideanQuadrant m) M] [ChartedSpace (EuclideanQuadrant m) M'] (x : M') :
    cornerIndex (m := m) (Sum.inr x : M ⊕ M') = cornerIndex (m := m) x := by
  simp only [cornerIndex, OpenPartialHomeomorph.cornerIndex, sum_chartAt_inr_apply]

/-- The points of depth `1` of the disjoint union of two half-lines are the two end points. -/
theorem cornerIndex_eq_one_quadrantOne_sum :
    {y : EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1 | cornerIndex (m := 1) y = 1} =
      {Sum.inl 0, Sum.inr 0} := by
  have h1 : ∀ y : EuclideanQuadrant 1, cornerIndex (m := 1) y = 1 ↔ y = 0 := fun y =>
    ⟨fun h => (cornerIndex_eq_one_quadrantOne ▸ h : y ∈ ({0} : Set (EuclideanQuadrant 1))),
      fun h => h ▸ cornerIndex_quadrantOne_zero⟩
  ext y
  rcases y with y | y
  · show cornerIndex (m := 1) (Sum.inl y : EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1) = 1 ↔ _
    rw [cornerIndex_sum_inl, h1]
    simp
  · show cornerIndex (m := 1) (Sum.inr y : EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1) = 1 ↔ _
    rw [cornerIndex_sum_inr, h1]
    simp

/-- In the two-point set of the end points of two disjoint half-lines each point is its own
connected component. -/
theorem connectedComponentIn_pair_quadrantOne_sum :
    connectedComponentIn
        ({Sum.inl 0, Sum.inr 0} : Set (EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1)) (Sum.inl 0) =
        {Sum.inl 0} ∧
      connectedComponentIn
        ({Sum.inl 0, Sum.inr 0} : Set (EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1)) (Sum.inr 0) =
        {Sum.inr 0} := by
  have hdisj : Disjoint (range (Sum.inl : EuclideanQuadrant 1 → EuclideanQuadrant 1 ⊕ _))
      (range (Sum.inr : EuclideanQuadrant 1 → _)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inr_ne_inl hb
  have hcov : ∀ s : Set (EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1),
      s ⊆ range Sum.inl ∪ range Sum.inr := fun s y _ => by
    rcases y with y | y
    exacts [Or.inl ⟨y, rfl⟩, Or.inr ⟨y, rfl⟩]
  constructor
  · refine Subset.antisymm (fun y hy => ?_)
      (singleton_subset_iff.2 (mem_connectedComponentIn (Or.inl rfl)))
    have hsub := IsPreconnected.subset_left_of_subset_union isOpen_range_inl isOpen_range_inr
      hdisj (hcov _) ⟨Sum.inl 0, mem_connectedComponentIn (Or.inl rfl), ⟨0, rfl⟩⟩
      isPreconnected_connectedComponentIn hy
    rcases connectedComponentIn_subset _ _ hy with h | h
    · exact h
    · obtain ⟨a, ha⟩ := hsub
      rw [mem_singleton_iff.1 h] at ha
      exact absurd ha Sum.inl_ne_inr
  · refine Subset.antisymm (fun y hy => ?_)
      (singleton_subset_iff.2 (mem_connectedComponentIn (Or.inr rfl)))
    have hsub := IsPreconnected.subset_right_of_subset_union isOpen_range_inl isOpen_range_inr
      hdisj (hcov _) ⟨Sum.inr 0, mem_connectedComponentIn (Or.inr rfl), ⟨0, rfl⟩⟩
      isPreconnected_connectedComponentIn hy
    rcases connectedComponentIn_subset _ _ hy with h | h
    · obtain ⟨a, ha⟩ := hsub
      rw [h] at ha
      exact absurd ha Sum.inr_ne_inl
    · exact h

/-- The connected faces of the disjoint union of two half-lines are its two end points. -/
theorem connectedFaces_quadrantOne_sum :
    connectedFaces (m := 1) (EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1) =
      {{Sum.inl 0}, {Sum.inr 0}} := by
  obtain ⟨hl, hr⟩ := connectedComponentIn_pair_quadrantOne_sum
  ext F
  show (∃ x : EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1, cornerIndex (m := 1) x = 1 ∧
    F = closure (connectedComponentIn
      {y : EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1 | cornerIndex (m := 1) y = 1} x)) ↔
      F = {Sum.inl 0} ∨ F = {Sum.inr 0}
  rw [cornerIndex_eq_one_quadrantOne_sum]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ ({Sum.inl 0, Sum.inr 0} :
        Set (EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1)) := cornerIndex_eq_one_quadrantOne_sum ▸ hx
    rcases hx' with rfl | hx'
    · exact Or.inl (by rw [hl, closure_singleton])
    · rw [mem_singleton_iff.1 hx']
      exact Or.inr (by rw [hr, closure_singleton])
  · rintro (rfl | rfl)
    · exact ⟨Sum.inl 0, by rw [cornerIndex_sum_inl, cornerIndex_quadrantOne_zero],
        by rw [hl, closure_singleton]⟩
    · exact ⟨Sum.inr 0, by rw [cornerIndex_sum_inr, cornerIndex_quadrantOne_zero],
        by rw [hr, closure_singleton]⟩

/-- **A face need not be connected.** The two end points of the disjoint union of two
half-lines form a face, the union of two disjoint connected faces, and this face is not a
connected face. -/
theorem isFace_quadrantOne_sum_pair :
    IsFace (m := 1) (EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1) {Sum.inl 0, Sum.inr 0} ∧
      ({Sum.inl 0, Sum.inr 0} : Set (EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1)) ∉
        connectedFaces (m := 1) (EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1) := by
  have hne : ∀ a b : EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1, a ≠ b →
      ({a, b} : Set (EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1)) ≠ {a} ∧
        ({a, b} : Set (EuclideanQuadrant 1 ⊕ EuclideanQuadrant 1)) ≠ {b} := fun a b hab =>
    ⟨fun h => hab (mem_singleton_iff.1 (h ▸ (Or.inr rfl : b ∈ ({a, b} : Set _)))).symm,
      fun h => hab (mem_singleton_iff.1 (h ▸ (Or.inl rfl : a ∈ ({a, b} : Set _))))⟩
  refine ⟨⟨{{Sum.inl 0}, {Sum.inr 0}}, by rw [connectedFaces_quadrantOne_sum], ?_, ?_⟩, ?_⟩
  · show Set.Pairwise _ _
    rw [Set.pairwise_pair]
    intro _
    simp [Function.onFun]
  · rw [sUnion_pair]
    rfl
  · rw [connectedFaces_quadrantOne_sum]
    rintro (h | h)
    · exact (hne _ _ Sum.inl_ne_inr).1 h
    · exact (hne _ _ Sum.inl_ne_inr).2 (mem_singleton_iff.1 h)

end ChartedSpace

section Examples

theorem ChartedSpace.isEmpty_janichStructure_quadrantTwo_one :
    IsEmpty (JanichStructure (m := 2) (EuclideanQuadrant 2) 1) := by
  refine ⟨fun J => ?_⟩
  obtain ⟨𝓕, h𝓕, hdisj, hface⟩ := J.isFace 0
  have hmem : ∀ x : EuclideanQuadrant 2, (∃ i, x.1 i = 0) → x ∈ ⋃₀ 𝓕 := by
    intro x hx
    have hb : x ∈ (𝓠 2).boundary (EuclideanQuadrant 2) := by
      rw [boundary_quadrant]
      exact hx
    rw [← J.iUnion_face, mem_iUnion] at hb
    obtain ⟨i, hi⟩ := hb
    rw [Subsingleton.elim i 0, hface] at hi
    exact hi
  have hin : ∀ {k l : Fin 2}, k ≠ l → quadrantTwoFace l ∈ 𝓕 := by
    intro k l h
    obtain ⟨F, hF, hx⟩ := hmem (quadrantTwoRay k 1) ⟨l, (quadrantTwoRay_one_mem h).1⟩
    have hF' := h𝓕 hF
    rw [connectedFaces_quadrantTwo] at hF'
    obtain ⟨j, rfl⟩ : ∃ j, F = quadrantTwoFace j := by
      rcases hF' with h0 | h1
      exacts [⟨0, h0⟩, ⟨1, h1⟩]
    rcases fin_two_eq_or h j with rfl | rfl
    · exact absurd hx (quadrantTwoRay_one_mem h).2
    · exact hF
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hd : Disjoint (quadrantTwoFace 0) (quadrantTwoFace 1) :=
    hdisj (hin h01.symm) (hin h01) quadrantTwoFace_zero_ne_one
  exact Set.disjoint_left.1 hd (show (0 : EuclideanQuadrant 2) ∈ quadrantTwoFace 0 from rfl)
    (show (0 : EuclideanQuadrant 2) ∈ quadrantTwoFace 1 from rfl)

theorem ChartedSpace.exists_janichStructure_quadrantTwo_three_face_empty :
    ∃ J : JanichStructure (m := 2) (EuclideanQuadrant 2) 3,
      J.face 0 = {x | x.1 0 = 0} ∧ J.face 1 = {x | x.1 1 = 0} ∧ J.face 2 = ∅ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨JanichStructure.ofNotSubsetInter ![quadrantTwoFace 0, quadrantTwoFace 1, ∅]
    janichStructureQuadrantTwo.encard_connectedFaces ?_ ?_ ?_, rfl, rfl, rfl⟩
  · intro i
    fin_cases i
    · exact ⟨{quadrantTwoFace 0}, by
        rw [connectedFaces_quadrantTwo, singleton_subset_iff]
        exact Or.inl rfl, pairwiseDisjoint_singleton _ _, (sUnion_singleton _).symm⟩
    · exact ⟨{quadrantTwoFace 1}, by
        rw [connectedFaces_quadrantTwo, singleton_subset_iff]
        exact Or.inr rfl, pairwiseDisjoint_singleton _ _, (sUnion_singleton _).symm⟩
    · exact ⟨∅, empty_subset _, pairwiseDisjoint_empty, sUnion_empty.symm⟩
  · rw [boundary_quadrant]
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      exacts [⟨0, hi⟩, ⟨1, hi⟩, absurd hi (notMem_empty x)]
    · rintro ⟨j, hj⟩
      rcases fin_two_eq_or h10.symm j with rfl | rfl
      exacts [⟨0, hj⟩, ⟨1, hj⟩]
  · intro i j hij F hF hsub
    rw [connectedFaces_quadrantTwo] at hF
    rcases hF with rfl | hF
    · have hp := hsub (quadrantTwoRay_one_mem h10).1
      have hn := (quadrantTwoRay_one_mem h10).2
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact absurd hp.1 (notMem_empty _)
        | exact absurd hp.2 (notMem_empty _)
        | exact hn hp.1
        | exact hn hp.2
    · rw [mem_singleton_iff.1 hF] at hsub
      have hp := hsub (quadrantTwoRay_one_mem h10.symm).1
      have hn := (quadrantTwoRay_one_mem h10.symm).2
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact absurd hp.1 (notMem_empty _)
        | exact absurd hp.2 (notMem_empty _)
        | exact hn hp.1
        | exact hn hp.2

end Examples

/-! ### Requirement (2) of a Jänich structure -/

namespace ChartedSpace

section Requirement

variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- Two different faces of the list of a Jänich structure meet in corner points only: a face of
a face consists of points of depth at least `2`. -/
theorem JanichStructure.two_le_cornerIndex (J : JanichStructure (m := m) X n) {i j : Fin n}
    (hij : i ≠ j) {x : X} (hx : x ∈ J.face i ∩ J.face j) : 2 ≤ cornerIndex (m := m) x := by
  haveI := J.isManifold
  obtain ⟨𝓖, h𝓖, -, hG⟩ := (J.isFaceOfFace_inter i j hij).1
  rw [hG] at hx
  obtain ⟨G, hGmem, hxG⟩ := hx
  obtain ⟨x₀, -, -, rfl⟩ := h𝓖 hGmem
  obtain ⟨ε, hB⟩ := exists_isCornerBox (m := m) x
  obtain ⟨y, hyU, hyC⟩ := mem_closure_iff.1 hxG _ isOpen_cornerBox
    (mem_cornerBox_self hB.mem_source hB.pos)
  have hy : cornerIndex (m := m) y = 2 := (connectedComponentIn_subset _ _ hyC).2
  exact hy ▸ hB.cornerIndex_le hyU

/-- A face that occurs twice in the list of a Jänich structure is empty: a face that is not
empty has a point of depth `1`. -/
theorem JanichStructure.face_eq_empty_of_eq (J : JanichStructure (m := m) X n) {i j : Fin n}
    (hij : i ≠ j) (h : J.face i = J.face j) : J.face i = ∅ := by
  obtain ⟨𝓕, h𝓕, -, hF⟩ := J.isFace i
  rw [hF, sUnion_eq_empty]
  intro F hFmem
  obtain ⟨x, hx, rfl⟩ := h𝓕 hFmem
  have hxF : x ∈ closure (connectedComponentIn {y : X | cornerIndex (m := m) y = 1} x) :=
    subset_closure (mem_connectedComponentIn hx)
  have hxi : x ∈ J.face i := hF ▸ mem_sUnion_of_mem hxF hFmem
  have h2 := J.two_le_cornerIndex hij ⟨hxi, h ▸ hxi⟩
  rw [hx] at h2
  exact absurd h2 (by decide)

/-- **The Jänich structures with a given list of faces.** In a manifold with faces, a list of
faces that covers the boundary is the list of a Jänich structure if and only if no connected
face of the manifold lies in two different faces of the list. -/
theorem exists_janichStructure_face_eq_iff
    [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X]
    (hX : ∀ x : X, {F ∈ connectedFaces (m := m) X | x ∈ F}.encard = cornerIndex (m := m) x)
    (face : Fin n → Set X) (hface : ∀ i, IsFace (m := m) X (face i))
    (hcover : ⋃ i, face i = (modelWithCornersEuclideanQuadrant m).boundary X) :
    (∃ J : JanichStructure (m := m) X n, J.face = face) ↔
      ∀ i j, i ≠ j → ∀ F ∈ connectedFaces (m := m) X, ¬F ⊆ face i ∩ face j := by
  constructor
  · rintro ⟨J, rfl⟩ i j hij
    exact J.not_subset_inter i j hij
  · intro h
    exact ⟨JanichStructure.ofNotSubsetInter face hX hface hcover h, rfl⟩

/-- A Jänich structure with an empty list of faces exists exactly on the manifolds with faces
that have no boundary. -/
theorem nonempty_janichStructure_zero_iff :
    Nonempty (JanichStructure (m := m) X 0) ↔
      IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X ∧
        (∀ x : X, {F ∈ connectedFaces (m := m) X | x ∈ F}.encard = cornerIndex (m := m) x) ∧
          (modelWithCornersEuclideanQuadrant m).boundary X = ∅ := by
  constructor
  · rintro ⟨J⟩
    refine ⟨J.isManifold, J.encard_connectedFaces, ?_⟩
    rw [← J.iUnion_face, iUnion_of_empty]
  · rintro ⟨hM, hX, hb⟩
    exact ⟨{ face := Fin.elim0
             encard_connectedFaces := hX
             isFace := fun i => i.elim0
             iUnion_face := by rw [iUnion_of_empty, hb]
             isFaceOfFace_inter := fun i => i.elim0 }⟩

end Requirement

/-- In a Jänich structure on the quadrant of the plane whose faces are the two axes, the faces
meet in the corner, and the corner is a connected face of each of the two axes. -/
theorem janichStructure_quadrantTwo_inter
    (J : JanichStructure (m := 2) (EuclideanQuadrant 2) 2)
    (hJ : ∀ i, J.face i = {x | x.1 i = 0}) :
    J.face 0 ∩ J.face 1 = {0} ∧
      ∀ i, ({0} : Set (EuclideanQuadrant 2)) ∈
        connectedFacesOfFace (m := 2) (EuclideanQuadrant 2) (J.face i) := by
  have hinter : J.face 0 ∩ J.face 1 = {0} := by
    rw [hJ 0, hJ 1]
    ext y
    constructor
    · rintro ⟨h0, h1⟩
      apply EuclideanQuadrant.ext
      ext i
      fin_cases i
      exacts [h0, h1]
    · rintro rfl
      exact ⟨rfl, rfl⟩
  refine ⟨hinter, fun i => ?_⟩
  have key : ∀ k : Fin 2, IsFaceOfFace (m := 2) (EuclideanQuadrant 2) (J.face k) {0} → 
      ({0} : Set (EuclideanQuadrant 2)) ∈
        connectedFacesOfFace (m := 2) (EuclideanQuadrant 2) (J.face k) := by
    rintro k ⟨𝓖, h𝓖, -, hG⟩
    have h0 : (0 : EuclideanQuadrant 2) ∈ ⋃₀ 𝓖 := hG ▸ rfl
    obtain ⟨G, hGmem, -⟩ := h0
    have hsub : G ⊆ {0} := hG ▸ subset_sUnion_of_mem hGmem
    obtain ⟨x, hxS, hx, rfl⟩ := h𝓖 hGmem
    have hxG : x ∈ closure (connectedComponentIn
        {y ∈ J.face k | cornerIndex (m := 2) y = 2} x) :=
      subset_closure (mem_connectedComponentIn ⟨hxS, hx⟩)
    have hG0 : closure (connectedComponentIn
        {y ∈ J.face k | cornerIndex (m := 2) y = 2} x) = {0} :=
      Subset.antisymm hsub (singleton_subset_iff.2 (mem_singleton_iff.1 (hsub hxG) ▸ hxG))
    exact ⟨x, hxS, hx, hG0.symm⟩
  have h := J.isFaceOfFace_inter 0 1 (by decide)
  rw [hinter] at h
  fin_cases i
  exacts [key 0 h.1, key 1 h.2]

end ChartedSpace
