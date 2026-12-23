import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

/-! # Arcs and gaps on the circle

A subset of `AddCircle 1` homeomorphic to a closed interval is the image of an interval of length
less than one. Finitely many cut points, given as increasing numbers in `[0,1)`, cut the circle
into open gaps; a connected set avoiding the cut points lies in one gap, and finitely many points
in a gap lie strictly inside one closed window in it.
-/

namespace BlobComplex

open Set

/-- The coordinate on `[a, a+1)` is a right inverse of the projection to the circle. -/
theorem coe_equivIco_one (a : ℝ) (x : UnitAddCircle) :
    ((AddCircle.equivIco (1 : ℝ) a x : ℝ) : UnitAddCircle) = x :=
  (AddCircle.equivIco (1 : ℝ) a).symm_apply_apply x

/-- A proper connected closed subset of the circle is the image of a closed interval. -/
theorem exists_Icc_of_notMem {C : Set UnitAddCircle} (hconn : IsConnected C) (hcl : IsClosed C) {q : UnitAddCircle}
    (hq : q ∉ C) : ∃ u v : ℝ, u ≤ v ∧ v < u + 1 ∧ ((↑) : ℝ → UnitAddCircle) '' Icc u v = C := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  let f : UnitAddCircle → ℝ := fun x ↦ AddCircle.equivIco (1 : ℝ) a x
  have hf : ContinuousOn f C := fun x hx ↦
    (continuous_subtype_val.continuousAt.comp
      (AddCircle.continuousAt_equivIco (1 : ℝ) a fun h ↦ hq (h ▸ hx))).continuousWithinAt
  have hD := eq_Icc_of_connected_compact (hconn.image f hf) (hcl.isCompact.image_of_continuousOn hf)
  refine ⟨sInf (f '' C), sSup (f '' C), ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hconn.nonempty
    have h := hD.subset (mem_image_of_mem f hx)
    exact h.1.trans h.2
  · have hne : (Icc (sInf (f '' C)) (sSup (f '' C))).Nonempty := hD ▸ hconn.nonempty.image f
    have h1 : sSup (f '' C) ∈ f '' C := hD.symm.subset (right_mem_Icc.2 (nonempty_Icc.1 hne))
    have h2 : sInf (f '' C) ∈ f '' C := hD.symm.subset (left_mem_Icc.2 (nonempty_Icc.1 hne))
    obtain ⟨x, -, hx⟩ := h1
    obtain ⟨y, -, hy⟩ := h2
    rw [← hx, ← hy]
    have hx' := (AddCircle.equivIco (1 : ℝ) a x).2.2
    have hy' := (AddCircle.equivIco (1 : ℝ) a y).2.1
    simp only [f]
    linarith
  · rw [← hD, ← image_comp]
    simp [f]

/-- The circle minus a point is connected. -/
theorem isPreconnected_compl_singleton (q : UnitAddCircle) : IsPreconnected ({q}ᶜ : Set UnitAddCircle) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  have h : ({(a : UnitAddCircle)}ᶜ : Set UnitAddCircle) = ((↑) : ℝ → UnitAddCircle) '' Ioo a (a + 1) := by
    ext x
    constructor
    · intro hx
      refine ⟨AddCircle.equivIco (1 : ℝ) a x, ⟨lt_of_le_of_ne
        (AddCircle.equivIco (1 : ℝ) a x).2.1 fun he ↦ hx ?_,
        (AddCircle.equivIco (1 : ℝ) a x).2.2⟩, coe_equivIco_one a x⟩
      rw [mem_singleton_iff, ← coe_equivIco_one a x, ← he]
    · rintro ⟨t, ht, rfl⟩ he
      have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a) ⟨ht.1.le, ht.2⟩
        ⟨le_refl a, by linarith⟩).1 he
      exact ht.1.ne this.symm
  rw [h]
  exact isPreconnected_Ioo.image _ (AddCircle.continuous_mk' 1).continuousOn

/-- A subset of the circle homeomorphic to a closed interval is the image of an interval of
positive length less than one. -/
theorem exists_Icc_of_homeomorph {C : Set UnitAddCircle} (hcl : IsClosed C)
    (e : C ≃ₜ Icc (0 : ℝ) 1) :
    ∃ u v : ℝ, u < v ∧ v < u + 1 ∧ ((↑) : ℝ → UnitAddCircle) '' Icc u v = C := by
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  have : ConnectedSpace C := e.symm.surjective.connectedSpace e.symm.continuous
  have hconn : IsConnected C := isConnected_iff_connectedSpace.2 inferInstance
  have hproper : C ≠ univ := by
    rintro rfl
    let m : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let g : UnitAddCircle ≃ₜ Icc (0 : ℝ) 1 := (Homeomorph.Set.univ UnitAddCircle).symm.trans e
    have h := (isPreconnected_compl_singleton (g.symm m)).image g g.continuous.continuousOn
    have himg : g '' {g.symm m}ᶜ = {m}ᶜ := by
      rw [image_compl_eq g.bijective, image_singleton, g.apply_symm_apply]
    rw [himg] at h
    have h0 : (⟨0, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ ({m}ᶜ : Set _) := by
      simp [m, Subtype.ext_iff]
    have h1 : (⟨1, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ ({m}ᶜ : Set _) := by
      simp [m, Subtype.ext_iff]
    exact h.ordConnected.out h0 h1 ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num,
      show (1 / 2 : ℝ) ≤ 1 by norm_num⟩ rfl
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem C).1 hproper
  obtain ⟨u, v, huv, hv, h⟩ := exists_Icc_of_notMem hconn hcl hq
  refine ⟨u, v, lt_of_le_of_ne huv fun he ↦ ?_, hv, h⟩
  subst he
  rw [Icc_self, image_singleton] at h
  subst h
  have : Subsingleton ({(u : UnitAddCircle)} : Set UnitAddCircle) := inferInstance
  have := congrArg Subtype.val (e.symm.subsingleton.elim
    (⟨0, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ⟨1, by norm_num, by norm_num⟩)
  simp at this

variable {p : ℕ} (t : Fin (p + 1) → ℝ)

/-- The number following `t i`, cyclically: the last one is followed by `t 0 + 1`. -/
def nextCut (i : Fin (p + 1)) : ℝ :=
  if h : (i : ℕ) + 1 < p + 1 then t ⟨i + 1, h⟩ else t 0 + 1

variable {t}

/-- A cut point precedes the next one. -/
theorem lt_nextCut (ht : StrictMono t) (hI : ∀ i, t i ∈ Ico (0 : ℝ) 1) (i : Fin (p + 1)) :
    t i < nextCut t i := by
  rw [nextCut]
  split_ifs with h
  · exact ht (Fin.lt_def.2 (Nat.lt_succ_self _))
  · linarith [(hI i).2, (hI 0).1]

/-- A gap has no later cut point before its end. -/
theorem nextCut_le_of_lt (ht : StrictMono t) {i j : Fin (p + 1)} (hij : i < j) :
    nextCut t i ≤ t j := by
  have h : (i : ℕ) + 1 < p + 1 := by omega
  rw [nextCut, dif_pos h]
  exact ht.monotone (Fin.le_def.2 (Nat.succ_le_of_lt hij))

/-- All gaps end by `t 0 + 1`. -/
theorem nextCut_le (hI : ∀ i, t i ∈ Ico (0 : ℝ) 1) (i : Fin (p + 1)) : nextCut t i ≤ t 0 + 1 := by
  rw [nextCut]
  split_ifs with h
  · linarith [(hI ⟨i + 1, h⟩).2, (hI 0).1]
  · rfl

/-- Every point off the cut points lies in some gap. -/
theorem exists_mem_gap {x : UnitAddCircle} (hx : ∀ i, x ≠ (t i : UnitAddCircle)) :
    ∃ i, ∃ y ∈ Ioo (t i) (nextCut t i), (y : UnitAddCircle) = x := by
  classical
  let y : ℝ := AddCircle.equivIco (1 : ℝ) (t 0) x
  have hy : y ∈ Ico (t 0) (t 0 + 1) := (AddCircle.equivIco (1 : ℝ) (t 0) x).2
  have hyx : (y : UnitAddCircle) = x := coe_equivIco_one (t 0) x
  let s := (Finset.univ : Finset (Fin (p + 1))).filter fun i ↦ t i ≤ y
  have hs : s.Nonempty := ⟨0, by simpa [s] using hy.1⟩
  have hi : t (s.max' hs) ≤ y := (Finset.mem_filter.1 (s.max'_mem hs)).2
  refine ⟨s.max' hs, y, ⟨lt_of_le_of_ne hi fun he ↦ hx _ (by rw [he, hyx]), ?_⟩, hyx⟩
  rw [nextCut]
  split_ifs with h
  · by_contra hle
    have : (⟨s.max' hs + 1, h⟩ : Fin (p + 1)) ∈ s := by simpa [s] using not_lt.1 hle
    have := Fin.le_def.1 (s.le_max' _ this)
    simp at this
  · exact hy.2

/-- Different gaps are disjoint. -/
theorem eq_of_mem_gap (ht : StrictMono t) (hI : ∀ i, t i ∈ Ico (0 : ℝ) 1) {i j : Fin (p + 1)}
    {y z : ℝ} (hy : y ∈ Ioo (t i) (nextCut t i)) (hz : z ∈ Ioo (t j) (nextCut t j))
    (h : (y : UnitAddCircle) = z) : i = j := by
  have hm : ∀ {l : Fin (p + 1)} {w : ℝ}, w ∈ Ioo (t l) (nextCut t l) →
      w ∈ Ico (t 0) (t 0 + 1) := fun {l w} hw ↦
    ⟨(ht.monotone (Fin.zero_le l)).trans hw.1.le, hw.2.trans_le (nextCut_le hI l)⟩
  have he : y = z :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := t 0) (hm hy) (hm hz)).1 h
  subst he
  rcases lt_trichotomy i j with hl | he | hl
  · linarith [nextCut_le_of_lt ht hl, hy.2, hz.1]
  · exact he
  · linarith [nextCut_le_of_lt ht hl, hz.2, hy.1]

/-- A gap contains no cut point. -/
theorem coe_ne_cut_of_mem_gap (ht : StrictMono t) (hI : ∀ i, t i ∈ Ico (0 : ℝ) 1)
    {i j : Fin (p + 1)} {y : ℝ} (hy : y ∈ Ioo (t i) (nextCut t i)) : (y : UnitAddCircle) ≠ t j := by
  intro h
  have he : y = t j := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := t 0)
    ⟨(ht.monotone (Fin.zero_le i)).trans hy.1.le, hy.2.trans_le (nextCut_le hI i)⟩
    ⟨ht.monotone (Fin.zero_le j), by linarith [(hI j).2, (hI 0).1]⟩).1 h
  subst he
  rcases lt_or_ge i j with hl | hl
  · linarith [nextCut_le_of_lt ht hl, hy.2]
  · linarith [ht.monotone hl, hy.1]

/-- A connected set avoiding the cut points lies in one gap. -/
theorem exists_subset_gap (ht : StrictMono t) (hI : ∀ i, t i ∈ Ico (0 : ℝ) 1) {C : Set UnitAddCircle}
    (hC : IsConnected C) (hQ : ∀ i, (t i : UnitAddCircle) ∉ C) :
    ∃ i, C ⊆ ((↑) : ℝ → UnitAddCircle) '' Ioo (t i) (nextCut t i) := by
  obtain ⟨x, hx⟩ := hC.nonempty
  obtain ⟨i, y, hy, rfl⟩ := exists_mem_gap (x := x) fun i h ↦ hQ i (h ▸ hx)
  refine ⟨i, ?_⟩
  have hopen : ∀ j, IsOpen (((↑) : ℝ → UnitAddCircle) '' Ioo (t j) (nextCut t j)) := fun j ↦
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hsub : C ⊆ ((↑) : ℝ → UnitAddCircle) '' Ioo (t i) (nextCut t i) ∪
      ⋃ j ∈ {j | j ≠ i}, ((↑) : ℝ → UnitAddCircle) '' Ioo (t j) (nextCut t j) := by
    intro z hz
    obtain ⟨j, w, hw, rfl⟩ := exists_mem_gap (x := z) fun j h ↦ hQ j (h ▸ hz)
    by_cases hj : j = i
    · exact Or.inl (hj ▸ mem_image_of_mem _ hw)
    · exact Or.inr (mem_biUnion (x := j) hj (mem_image_of_mem _ hw))
  refine hC.2.subset_left_of_subset_union (hopen i) (isOpen_biUnion fun j _ ↦ hopen j) ?_ hsub
    ⟨_, hx, mem_image_of_mem _ hy⟩
  refine disjoint_iUnion₂_right.2 fun j hj ↦ Set.disjoint_left.2 ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hb'⟩
  exact hj (eq_of_mem_gap ht hI hb ha hb')

/-- Finitely many points are at positive distance from the ends of their gaps. -/
theorem exists_window_margin (ht : StrictMono t) (hI : ∀ i, t i ∈ Ico (0 : ℝ) 1) (E : Finset UnitAddCircle) :
    ∃ ε > 0, (∀ i, t i + ε < nextCut t i - ε) ∧
      ∀ i, ∀ y ∈ Ioo (t i) (nextCut t i), (y : UnitAddCircle) ∈ E →
        y ∈ Ioo (t i + ε) (nextCut t i - ε) := by
  classical
  let M : Finset ℝ := (Finset.univ.image fun i ↦ (nextCut t i - t i) / 3) ∪
    (Finset.univ.biUnion fun i ↦ E.biUnion fun e ↦
      ({AddCircle.equivIco (1 : ℝ) (t i) e - t i,
        nextCut t i - AddCircle.equivIco (1 : ℝ) (t i) e} : Finset ℝ))
  let P := M.filter fun r ↦ 0 < r
  have hP : P.Nonempty := ⟨(nextCut t 0 - t 0) / 3, by
    simp only [P, M, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨Or.inl ⟨0, rfl⟩, by linarith [lt_nextCut ht hI 0]⟩⟩
  have hmin : 0 < P.min' hP := (Finset.mem_filter.1 (P.min'_mem hP)).2
  refine ⟨P.min' hP / 2, by linarith, fun i ↦ ?_, fun i y hy he ↦ ?_⟩
  · have hi : (nextCut t i - t i) / 3 ∈ P := by
      simp only [P, M, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨Or.inl ⟨i, rfl⟩, by linarith [lt_nextCut ht hI i]⟩
    linarith [P.min'_le _ hi, lt_nextCut ht hI i]
  · have hyI : y ∈ Ico (t i) (t i + 1) :=
      ⟨hy.1.le, hy.2.trans_le ((nextCut_le hI i).trans (by linarith [ht.monotone (Fin.zero_le i)]))⟩
    have hlift : (AddCircle.equivIco (1 : ℝ) (t i) (y : UnitAddCircle) : ℝ) = y := by
      rw [AddCircle.equivIco_coe_eq hyI]
    have h1 : y - t i ∈ P := by
      simp only [P, M, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      refine ⟨Or.inr ⟨i, y, he, ?_⟩, by linarith [hy.1]⟩
      simp [hlift]
    have h2 : nextCut t i - y ∈ P := by
      simp only [P, M, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      refine ⟨Or.inr ⟨i, y, he, ?_⟩, by linarith [hy.2]⟩
      simp [hlift]
    exact ⟨by linarith [P.min'_le _ h1], by linarith [P.min'_le _ h2]⟩

end BlobComplex
