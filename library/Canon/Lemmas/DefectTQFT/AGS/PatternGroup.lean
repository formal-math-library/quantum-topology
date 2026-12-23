import Canon.DefectTQFT.AGS.FatGraph
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# The fundamental group of the surface of a gluing pattern

The surface of a gluing pattern, cut open along the middle of the first leg of every band, is
simply connected: it is a strip with pieces that hang on it.  So its fundamental group is free on
the loops of the graph, and the word of a path is the product of its crossings of the bands.

## Main definitions

* `DefectTQFT.AGS.toPlane P`: the projection of the surface to the plane.
* `DefectTQFT.AGS.onSheet i A`: the part of the sheet of the band `i` over a set of the plane.
* `DefectTQFT.AGS.legPart P e c d`: the part of the leg at a foot between two heights.
* `DefectTQFT.AGS.cutSet P`: the surface cut open.

## Main results

* `DefectTQFT.AGS.exists_pathWord`: the words of paths.
* `DefectTQFT.AGS.bijective_graphClassHom`: the loops of the graph generate the fundamental group of
  the surface freely.
-/

open Function Set FundamentalGroup Topology MulOpposite
open scoped unitInterval

noncomputable section

namespace DefectTQFT.AGS

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- The projection of the surface of a gluing pattern to the plane. -/
def toPlane (m : GluingPattern.Carrier.{0} P) : EuclideanSpace ℝ (Fin 2) := m.down.1.1

theorem isLocalHomeomorph_toPlane : IsLocalHomeomorph (toPlane P) := by
  have ho : IsOpen {x : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ (∅ : Finset (Fin 2)), 0 ≤ x i} := by
    simp
  exact (IsOpen.isOpenEmbedding_subtypeVal ho).isLocalHomeomorph.comp
    (GluingPattern.isLocalHomeomorph_proj P)

variable {P}

theorem isOpen_sheet_domain (i : Fin n) : IsOpen (sheetSet P i) := by
  refine IsOpen.union ?_ (GluingPattern.isOpen_band P i)
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) => q 1 := PiLp.continuous_apply 2 _ 1
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)

theorem isOpenEmbedding_sheet (i : Fin n) : IsOpenEmbedding (sheet P i) :=
  (isLocalHomeomorph_toPlane P).isOpenEmbedding_of_comp
    (isOpen_sheet_domain i).isOpenEmbedding_subtypeVal (sheet P i).continuous

/-- The part of the sheet of the band `i` over a set of the plane. -/
def onSheet (i : Fin n) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (GluingPattern.Carrier.{0} P) :=
  sheet P i '' (Subtype.val ⁻¹' A)

theorem mem_onSheet {i : Fin n} {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : A ⊆ sheetSet P i)
    {m : GluingPattern.Carrier.{0} P} : m ∈ onSheet i A ↔
      toPlane P m ∈ A ∧ m.down.1.2 = ((i : ℕ) + 1 : ℝ) * min (toPlane P m 1) 0 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, hA h1⟩, h1, ULift.ext _ _ (Subtype.ext (Prod.ext rfl h2.symm))⟩

theorem isOpen_onSheet (i : Fin n) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsOpen A) :
    IsOpen (onSheet (P := P) i A) :=
  (isOpenEmbedding_sheet i).isOpenMap _ (hA.preimage continuous_subtype_val)

theorem isSimplyConnected_onSheet {i : Fin n} {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A ⊆ sheetSet P i) (h : IsSimplyConnected A) :
    IsSimplyConnected (onSheet (P := P) i A) := by
  rw [onSheet, (isOpenEmbedding_sheet i).isEmbedding.isSimplyConnected_image,
    ← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 hA]
  exact h

theorem isPathConnected_onSheet {i : Fin n} {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A ⊆ sheetSet P i) (h : IsPathConnected A) : IsPathConnected (onSheet (P := P) i A) := by
  rw [onSheet, ← (isOpenEmbedding_sheet i).isInducing.isPathConnected_iff,
    IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe, inter_eq_right.2 hA]
  exact h

/-- An open box of the plane. -/
def box (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 ∈ Ioo a b ∧ q 1 ∈ Ioo c d}

theorem isOpen_box (a b c d : ℝ) : IsOpen (box a b c d) :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))

theorem convex_box (a b c d : ℝ) : Convex ℝ (box a b c d) := by
  have h : ∀ j : Fin 2, IsLinearMap ℝ fun q : EuclideanSpace ℝ (Fin 2) => q j := fun j =>
    IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl
  exact ((convex_Ioo a b).is_linear_preimage (h 0)).inter
    ((convex_Ioo c d).is_linear_preimage (h 1))

theorem nonempty_box {a b c d : ℝ} (h : a < b) (h' : c < d) : (box a b c d).Nonempty :=
  ⟨!₂[(a + b) / 2, (c + d) / 2], ⟨by simp; linarith, by simp; linarith⟩,
    ⟨by simp; linarith, by simp; linarith⟩⟩

theorem isPathConnected_box {a b c d : ℝ} (h : a < b) (h' : c < d) :
    IsPathConnected (box a b c d) :=
  (convex_box a b c d).isPathConnected (nonempty_box h h')

theorem isSimplyConnected_box {a b c d : ℝ} (h : a < b) (h' : c < d) :
    IsSimplyConnected (box a b c d) := by
  have := (convex_box a b c d).contractibleSpace (nonempty_box h h')
  exact SimplyConnectedSpace.ofContractible _

variable (P)

/-- The part of the leg at the foot `e` between two heights. -/
def legPart (e : Fin n ⊕ Fin n) (c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  box ((P.toEquiv e : ℕ) + 1 / 4) ((P.toEquiv e : ℕ) + 3 / 4) c d

/-- The bar of the band `i`. -/
def barPart (i : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  box ((P.toEquiv (.inl i) : ℕ) + 1 / 4) ((P.toEquiv (.inr i) : ℕ) + 3 / 4) (-2) (-1)

variable {P}

theorem legPart_eq {e e' : Fin n ⊕ Fin n} {c d c' d' : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (h : q ∈ legPart P e c d) (h' : q ∈ legPart P e' c' d') : e = e' := by
  have h1 : ((P.toEquiv e : ℕ) : ℝ) < (P.toEquiv e' : ℕ) + 1 := by linarith [h.1.1, h'.1.2]
  have h2 : ((P.toEquiv e' : ℕ) : ℝ) < (P.toEquiv e : ℕ) + 1 := by linarith [h'.1.1, h.1.2]
  have h3 : (P.toEquiv e : ℕ) < (P.toEquiv e' : ℕ) + 1 := by exact_mod_cast h1
  have h4 : (P.toEquiv e' : ℕ) < (P.toEquiv e : ℕ) + 1 := by exact_mod_cast h2
  exact P.toEquiv.injective (Fin.ext (by omega))

theorem legPart_subset_band {e : Fin n ⊕ Fin n} {i : Fin n} (he : e = .inl i ∨ e = .inr i) {c d : ℝ}
    (hc : -2 ≤ c) (hd : d ≤ 1) : legPart P e c d ⊆ GluingPattern.markedInterval.band P i := by
  rintro q ⟨h0, h1⟩
  refine ⟨hc.trans_lt h1.1, Or.inl ⟨h1.2.trans_le hd, ?_⟩⟩
  rcases he with rfl | rfl
  exacts [Or.inl h0, Or.inr h0]

theorem legPart_subset {e : Fin n ⊕ Fin n} {i : Fin n} (he : e = .inl i ∨ e = .inr i) {c d : ℝ}
    (hc : -2 ≤ c) (hd : d ≤ 1) : legPart P e c d ⊆ sheetSet P i :=
  (legPart_subset_band he hc hd).trans subset_union_right

theorem barPart_subset (i : Fin n) : barPart P i ⊆ sheetSet P i := fun _ h =>
  Or.inr ⟨h.2.1, Or.inr ⟨h.2.2, h.1⟩⟩

/-- Above the bars the height is that of the one band over which the point lies. -/
theorem height_eq {m : GluingPattern.Carrier.{0} P} {i : Fin n}
    (h : toPlane P m ∈ GluingPattern.markedInterval.band P i) (h1 : -1 < toPlane P m 1) :
    m.down.1.2 = ((i : ℕ) + 1 : ℝ) * min (toPlane P m 1) 0 := by
  rcases m.down.2 with h2 | ⟨j, hj, h2⟩
  · rw [h2.2.2, toPlane, min_eq_right h2.1.le, mul_zero]
  · rwa [← GluingPattern.eq_of_mem_band P hj h h1]

variable (P)

/-- The surface cut open along the middle of the first leg of every band. -/
def cutSet : Set (GluingPattern.Carrier.{0} P) :=
  {m | ∀ i, toPlane P m ∈ legPart P (.inl i) (-1) 0 → toPlane P m 1 ≠ -1 / 2}

/-- The part of the surface around the cut across the band `i`. -/
def gate (i : Fin n) : Set (GluingPattern.Carrier.{0} P) :=
  {m | toPlane P m ∈ legPart P (.inl i) (-1) 0}

/-- The part of the band `i` below the cut. -/
def lowerBand (i : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  legPart P (.inl i) (-2) (-1 / 2) ∪ barPart P i ∪ legPart P (.inr i) (-2) 1

/-- The pieces that hang on the strip. -/
def hanging : Fin n ⊕ Fin n → Set (GluingPattern.Carrier.{0} P) :=
  Sum.elim (fun i => onSheet i (legPart P (.inl i) (-1 / 2) 1)) fun i => onSheet i (lowerBand P i)

variable {P}

theorem lowerBand_subset (i : Fin n) : lowerBand P i ⊆ sheetSet P i :=
  union_subset (union_subset (legPart_subset (Or.inl rfl) le_rfl (by norm_num)) (barPart_subset i))
    (legPart_subset (Or.inr rfl) le_rfl le_rfl)

theorem cutSet_eq : cutSet P = {m | 0 < toPlane P m 1} ∪ ⋃ e, hanging P e := by
  ext m
  constructor
  · intro h
    rcases m.down.2 with h2 | ⟨i, hi, h2⟩
    · exact Or.inl h2.1
    · by_cases hr : toPlane P m ∈ lowerBand P i
      · exact Or.inr (mem_iUnion.2 ⟨.inr i, (mem_onSheet (lowerBand_subset i)).2 ⟨hr, h2⟩⟩)
      · refine Or.inr (mem_iUnion.2 ⟨.inl i, (mem_onSheet (legPart_subset (Or.inl rfl) (by norm_num)
          le_rfl)).2 ⟨?_, h2⟩⟩)
        obtain ⟨h3, ⟨h4, h5 | h5⟩ | ⟨h4, h5⟩⟩ := hi
        · refine ⟨h5, ?_, h4⟩
          by_contra hn
          rcases (not_lt.1 hn).lt_or_eq with hlt | heq
          · exact hr (Or.inl (Or.inl ⟨h5, h3, hlt⟩))
          · refine h i ⟨h5, ?_, ?_⟩ heq
            · show -1 < toPlane P m 1
              linarith
            · show toPlane P m 1 < 0
              linarith
        · exact absurd (Or.inr ⟨h5, h3, h4⟩) hr
        · exact absurd (Or.inl (Or.inr ⟨h5, h3, h4⟩)) hr
  · rintro (h | h) i hi h2
    · exact absurd hi.2.2 (not_lt.2 (le_of_lt h))
    · obtain ⟨e, he⟩ := mem_iUnion.1 h
      rcases e with j | j
      · have := ((mem_onSheet (legPart_subset (Or.inl rfl) (by norm_num) le_rfl)).1 he).1.2.1
        linarith
      · rcases ((mem_onSheet (lowerBand_subset j)).1 he).1 with (h3 | h3) | h3
        · linarith [h3.2.2]
        · linarith [h3.2.2]
        · exact absurd (legPart_eq hi h3) (by simp)

theorem isOpen_hanging (e : Fin n ⊕ Fin n) : IsOpen (hanging P e) := by
  rcases e with i | i
  · exact isOpen_onSheet i (isOpen_box _ _ _ _)
  · exact isOpen_onSheet i (((isOpen_box _ _ _ _).union (isOpen_box _ _ _ _)).union
      (isOpen_box _ _ _ _))

theorem foot_lt (i : Fin n) : ((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 ≤ (P.toEquiv (.inr i) : ℕ) := by
  exact_mod_cast Fin.lt_def.1 (P.lt' i)

theorem isSimplyConnected_lowerBand (i : Fin n) : IsSimplyConnected (lowerBand P i) := by
  have hf := foot_lt (P := P) i
  refine isSimplyConnected_union ((isOpen_box _ _ _ _).union (isOpen_box _ _ _ _))
    (isOpen_box _ _ _ _) (isSimplyConnected_union (isOpen_box _ _ _ _) (isOpen_box _ _ _ _)
      (isSimplyConnected_box (by linarith) (by norm_num))
      (isSimplyConnected_box (by linarith) (by norm_num)) ?_)
    (isSimplyConnected_box (by linarith) (by norm_num)) ?_
  · convert isPathConnected_box (a := (P.toEquiv (.inl i) : ℕ) + 1 / 4)
      (b := (P.toEquiv (.inl i) : ℕ) + 3 / 4) (c := -2) (d := -1) (by linarith)
      (by norm_num) using 1
    ext q
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h.1, h'.2⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨h, h'.1, by linarith [h'.2]⟩, ⟨h.1, by linarith [h.2]⟩, h'⟩
  · convert isPathConnected_box (a := (P.toEquiv (.inr i) : ℕ) + 1 / 4)
      (b := (P.toEquiv (.inr i) : ℕ) + 3 / 4) (c := -2) (d := -1) (by linarith)
      (by norm_num) using 1
    ext q
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd (legPart_eq h h') (by simp)
      · exact ⟨h'.1, h.2⟩
    · rintro ⟨h, h'⟩
      exact ⟨Or.inr ⟨⟨by linarith [h.1], h.2⟩, h'⟩, h, h'.1, by linarith [h'.2]⟩

theorem isSimplyConnected_hanging (e : Fin n ⊕ Fin n) : IsSimplyConnected (hanging P e) := by
  rcases e with i | i
  · exact isSimplyConnected_onSheet (legPart_subset (Or.inl rfl) (by norm_num) le_rfl)
      (isSimplyConnected_box (by linarith) (by norm_num))
  · exact isSimplyConnected_onSheet (lowerBand_subset i) (isSimplyConnected_lowerBand i)

theorem disjoint_hanging {e e' : Fin n ⊕ Fin n} (h : e ≠ e') :
    Disjoint (hanging P e) (hanging P e') := by
  have key : ∀ i j : Fin n, Disjoint (hanging P (.inl i)) (hanging P (.inr j)) := fun i j => by
    refine disjoint_left.2 fun m hm hm' => ?_
    have h1 := ((mem_onSheet (legPart_subset (Or.inl rfl) (by norm_num) le_rfl)).1 hm).1
    rcases ((mem_onSheet (lowerBand_subset j)).1 hm').1 with (h3 | h3) | h3
    · linarith [h3.2.2, h1.2.1]
    · linarith [h3.2.2, h1.2.1]
    · exact absurd (legPart_eq h1 h3) (by simp)
  refine disjoint_left.2 fun m hm hm' => h ?_
  rcases e with i | i <;> rcases e' with j | j
  · exact legPart_eq ((mem_onSheet (legPart_subset (Or.inl rfl) (by norm_num) le_rfl)).1 hm).1
      ((mem_onSheet (legPart_subset (Or.inl rfl) (by norm_num) le_rfl)).1 hm').1
  · exact absurd hm' (disjoint_left.1 (key i j) hm)
  · exact absurd hm (disjoint_left.1 (key j i) hm')
  · obtain ⟨h1, h2⟩ := (mem_onSheet (lowerBand_subset i)).1 hm
    obtain ⟨h1', h2'⟩ := (mem_onSheet (lowerBand_subset j)).1 hm'
    rcases lt_or_ge (toPlane P m 1) 0 with h0 | h0
    · have h3 := h2.symm.trans h2'
      rw [min_eq_left h0.le, mul_left_inj' h0.ne, add_left_inj, Nat.cast_inj] at h3
      rw [Fin.ext h3]
    · have hr : ∀ k : Fin n, toPlane P m ∈ lowerBand P k →
          toPlane P m ∈ legPart P (.inr k) (-2) 1 := by
        rintro k ((h3 | h3) | h3)
        · linarith [h3.2.2]
        · linarith [h3.2.2]
        · exact h3
      exact legPart_eq (hr i h1) (hr j h1')

theorem isPathConnected_strip_inter_hanging (e : Fin n ⊕ Fin n) :
    IsPathConnected ({m | 0 < toPlane P m 1} ∩ hanging P e) := by
  have key : ∀ i : Fin n, ∀ f : Fin n ⊕ Fin n, (f = .inl i ∨ f = .inr i) →
      IsPathConnected (onSheet (P := P) i (legPart P f 0 1)) := fun i f hf =>
    isPathConnected_onSheet (legPart_subset hf (by norm_num) le_rfl)
      (isPathConnected_box (by linarith) one_pos)
  rcases e with i | i
  · convert key i (.inl i) (Or.inl rfl) using 1
    ext m
    rw [mem_inter_iff, show m ∈ hanging P (.inl i) ↔ _ from
      mem_onSheet (legPart_subset (Or.inl rfl) (by norm_num) le_rfl),
      mem_onSheet (legPart_subset (Or.inl rfl) (by norm_num) le_rfl)]
    exact ⟨fun h => ⟨⟨h.2.1.1, h.1, h.2.1.2.2⟩, h.2.2⟩,
      fun h => ⟨h.1.2.1, ⟨h.1.1, by linarith [h.1.2.1], h.1.2.2⟩, h.2⟩⟩
  · convert key i (.inr i) (Or.inr rfl) using 1
    ext m
    rw [mem_inter_iff, show m ∈ hanging P (.inr i) ↔ _ from mem_onSheet (lowerBand_subset i),
      mem_onSheet (legPart_subset (Or.inr rfl) (by norm_num) le_rfl)]
    constructor
    · rintro ⟨h0, (h3 | h3) | h3, h2⟩
      · linarith [h3.2.2, (show 0 < toPlane P m 1 from h0)]
      · linarith [h3.2.2, (show 0 < toPlane P m 1 from h0)]
      · exact ⟨⟨h3.1, h0, h3.2.2⟩, h2⟩
    · rintro ⟨h3, h2⟩
      exact ⟨h3.2.1, Or.inr ⟨h3.1, by linarith [h3.2.1], h3.2.2⟩, h2⟩

theorem isOpen_strip : IsOpen {m : GluingPattern.Carrier.{0} P | 0 < toPlane P m 1} :=
  isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp
    (isLocalHomeomorph_toPlane P).continuous)

theorem isSimplyConnected_strip :
    IsSimplyConnected {m : GluingPattern.Carrier.{0} P | 0 < toPlane P m 1} := by
  have hc : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | q 1 ∈ Ioo (0 : ℝ) 1} :=
    (convex_Ioo 0 1).is_linear_preimage (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl)
  have := hc.contractibleSpace ⟨baseVec, by norm_num [baseVec]⟩
  have := SimplyConnectedSpace.ofContractible {q : EuclideanSpace ℝ (Fin 2) | q 1 ∈ Ioo (0 : ℝ) 1}
  have h0 : ∀ m : GluingPattern.Carrier.{0} P, 0 < toPlane P m 1 → m.down.1.2 = 0 ∧
      toPlane P m 1 < 1 := fun m hm => by
    rcases m.down.2 with h | ⟨i, hi, h⟩
    · exact ⟨h.2.2, h.2.1⟩
    · refine ⟨h.trans ?_, ?_⟩
      · show _ * min (toPlane P m 1) 0 = 0
        rw [min_eq_right (le_of_lt hm), mul_zero]
      rcases hi.2 with h' | h'
      · exact h'.1
      · exact h'.1.trans (by norm_num)
  let e : {m : GluingPattern.Carrier.{0} P | 0 < toPlane P m 1} ≃ₜ
      {q : EuclideanSpace ℝ (Fin 2) | q 1 ∈ Ioo (0 : ℝ) 1} :=
    { toFun := fun m => ⟨toPlane P m, m.2, (h0 m m.2).2⟩
      invFun := fun q => ⟨ULift.up ⟨(q, 0), Or.inl ⟨q.2.1, q.2.2, rfl⟩⟩, q.2.1⟩
      left_inv := fun m => Subtype.ext (ULift.ext _ _
        (Subtype.ext (Prod.ext rfl (h0 m m.2).1.symm)))
      right_inv := fun q => rfl
      continuous_toFun := ((isLocalHomeomorph_toPlane P).continuous.comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_uliftUp.comp
        ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)).subtype_mk _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace

theorem isOpen_cutSet : IsOpen (cutSet P) := by
  rw [cutSet_eq]
  exact isOpen_strip.union (isOpen_iUnion isOpen_hanging)

theorem isSimplyConnected_cutSet : IsSimplyConnected (cutSet P) := by
  classical
  have key : ∀ s : Finset (Fin n ⊕ Fin n), IsSimplyConnected
      ({m : GluingPattern.Carrier.{0} P | 0 < toPlane P m 1} ∪ ⋃ e ∈ s, hanging P e) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isSimplyConnected_strip
    | insert e s he ih =>
      rw [Finset.set_biUnion_insert, union_comm (hanging P e), ← union_assoc]
      refine isSimplyConnected_union (isOpen_strip.union (isOpen_biUnion fun e _ =>
        isOpen_hanging e)) (isOpen_hanging e) ih (isSimplyConnected_hanging e) ?_
      convert isPathConnected_strip_inter_hanging (P := P) e using 1
      rw [union_inter_distrib_right, union_eq_left]
      rintro x ⟨hx, hxe⟩
      obtain ⟨e', he', hx'⟩ := mem_iUnion₂.1 hx
      exact absurd hxe (disjoint_left.1 (disjoint_hanging (ne_of_mem_of_not_mem he' he)) hx')
  have := key Finset.univ
  rw [cutSet_eq]
  simpa using this

theorem mem_onSheet_of_legPart {i : Fin n} {c d : ℝ} (hc : -1 ≤ c) (hd : d ≤ 1)
    {m : GluingPattern.Carrier.{0} P} :
    m ∈ onSheet i (legPart P (.inl i) c d) ↔ toPlane P m ∈ legPart P (.inl i) c d := by
  rw [mem_onSheet (legPart_subset (Or.inl rfl) (by linarith) hd)]
  exact ⟨fun h => h.1, fun h => ⟨h, height_eq (legPart_subset_band (Or.inl rfl) (by linarith) hd h)
    (hc.trans_lt h.2.1)⟩⟩

theorem gate_eq (i : Fin n) : gate P i = onSheet i (legPart P (.inl i) (-1) 0) :=
  Set.ext fun _ => (mem_onSheet_of_legPart le_rfl zero_le_one).symm

variable (P) in
theorem pathConnectedSpace_carrier : PathConnectedSpace (GluingPattern.Carrier.{0} P) := by
  have hc : IsPathConnected (cutSet P) := isSimplyConnected_cutSet.isPathConnected
  obtain ⟨x, hx, h⟩ := id hc
  refine pathConnectedSpace_iff_univ.2 ⟨x, mem_univ x, fun y _ => ?_⟩
  by_cases hy : y ∈ cutSet P
  · exact (h hy).mono (subset_univ _)
  · simp only [cutSet, mem_ofPred_eq, not_forall] at hy
    obtain ⟨i, hi, -⟩ := hy
    have hl : ∀ {c d : ℝ}, -1 ≤ c → d ≤ 0 → c < d →
        IsPathConnected (onSheet (P := P) i (legPart P (.inl i) c d)) := fun hc hd hcd =>
      isPathConnected_onSheet (legPart_subset (Or.inl rfl) (by linarith) (by linarith))
        (isPathConnected_box (by linarith) hcd)
    obtain ⟨z, hz⟩ := (hl (c := -1 / 2) (d := 0) (by norm_num) le_rfl (by norm_num)).nonempty
    rw [mem_onSheet_of_legPart (by norm_num) zero_le_one] at hz
    have hz' : z ∈ cutSet P := fun _ _ => hz.2.1.ne'
    refine ((h hz').mono (subset_univ _)).trans
      (((hl le_rfl le_rfl (by norm_num)).joinedIn z ?_ y ?_).mono (subset_univ _))
    · exact (mem_onSheet_of_legPart le_rfl zero_le_one).2 ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
    · exact (mem_onSheet_of_legPart le_rfl zero_le_one).2 hi

/-- Words for paths: the crossings of the bands. -/
theorem exists_crossings : ∃ (ψ : FundamentalGroup (GluingPattern.Carrier.{0} P) (basePoint P) ≃*
      FreeGroup (Fin n))
    (Ψ : ∀ a b : GluingPattern.Carrier.{0} P, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ),
    (∀ {a b c : GluingPattern.Carrier.{0} P} (p : Path a b) (q : Path b c),
      Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q) ∧
    (∀ {a b : GluingPattern.Carrier.{0} P} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q) ∧
    (∀ {a b : GluingPattern.Carrier.{0} P} (p : Path a b), (∀ t, p t ∈ cutSet P) → Ψ _ _ p = 1) ∧
    (∀ (i : Fin n) {a b : GluingPattern.Carrier.{0} P} (p : Path a b), (∀ t, p t ∈ gate P i) →
      -1 / 2 < toPlane P a 1 → toPlane P b 1 < -1 / 2 → Ψ _ _ p = op (FreeGroup.of i)) ∧
    ∀ l : Path (basePoint P) (basePoint P),
      ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l).unop := by
  let Sm : Fin n → Set (GluingPattern.Carrier.{0} P) := fun i =>
    onSheet i (legPart P (.inl i) (-1 / 2) 0)
  let Sp : Fin n → Set (GluingPattern.Carrier.{0} P) := fun i =>
    onSheet i (legPart P (.inl i) (-1) (-1 / 2))
  have hSm : ∀ {i m}, m ∈ Sm i ↔ toPlane P m ∈ legPart P (.inl i) (-1 / 2) 0 := fun {i m} =>
    mem_onSheet_of_legPart (by norm_num) zero_le_one
  have hSp : ∀ {i m}, m ∈ Sp i ↔ toPlane P m ∈ legPart P (.inl i) (-1) (-1 / 2) := fun {i m} =>
    mem_onSheet_of_legPart le_rfl (by norm_num)
  have hSpi : ∀ i j (x : GluingPattern.Carrier.{0} P), x ∈ Sp i → x ∈ Sp j → i = j :=
    fun i j x hi hj => Sum.inl_injective (legPart_eq (hSp.1 hi) (hSp.1 hj))
  obtain ⟨ψ, Ψ, h1, h2, h3, h4, h5, -⟩ := exists_mulEquiv_cocycle_of_sheets_univ
    (Y₀ := cutSet P) (O := gate P) (Sm := Sm) (Sp := Sp) isOpen_cutSet
    (fun i => by rw [gate_eq]; exact isOpen_onSheet i (isOpen_box _ _ _ _))
    (eq_univ_of_forall fun m => by
      by_cases hm : m ∈ cutSet P
      · exact Or.inl hm
      · simp only [cutSet, mem_ofPred_eq, not_forall] at hm
        obtain ⟨i, hi, -⟩ := hm
        exact Or.inr (mem_iUnion.2 ⟨i, hi⟩))
    isSimplyConnected_cutSet
    (fun i => by
      rw [gate_eq]
      exact isSimplyConnected_onSheet (legPart_subset (Or.inl rfl) (by norm_num) zero_le_one)
        (isSimplyConnected_box (by linarith) (by norm_num)))
    (fun i j hij => disjoint_left.2 fun m hi hj => hij (Sum.inl_injective (legPart_eq hi hj)))
    (fun i => isOpen_onSheet i (isOpen_box _ _ _ _))
    (fun i => isOpen_onSheet i (isOpen_box _ _ _ _))
    (fun i => by
      ext m
      rw [mem_union, hSm, hSp]
      constructor
      · rintro ⟨h, h'⟩
        rcases lt_or_gt_of_ne (h' i h) with h'' | h''
        · exact Or.inr ⟨h.1, h.2.1, h''⟩
        · exact Or.inl ⟨h.1, h'', h.2.2⟩
      · rintro (h | h)
        · exact ⟨⟨h.1, by linarith [h.2.1], h.2.2⟩, fun _ _ => h.2.1.ne'⟩
        · exact ⟨⟨h.1, h.2.1, by linarith [h.2.2]⟩, fun _ _ => h.2.2.ne⟩)
    (fun i => disjoint_left.2 fun m h h' => by linarith [(hSm.1 h).2.1, (hSp.1 h').2.2])
    (fun i => isPathConnected_onSheet (legPart_subset (Or.inl rfl) (by norm_num) zero_le_one)
      (isPathConnected_box (by linarith) (by norm_num)))
    (fun i => isPathConnected_onSheet (legPart_subset (Or.inl rfl) (by norm_num) (by norm_num))
      (isPathConnected_box (by linarith) (by norm_num)))
    (y₀ := basePoint P) (fun i h => absurd h.2.2 (by norm_num [toPlane, basePoint, baseVec]))
  refine ⟨ψ, Ψ, h1, h2, h3, fun i a b p hp ha hb => ?_, h5⟩
  have hb' : b ∈ gate P i := by simpa using hp 1
  rw [h4 i p hp, sideValue_of_mem hSpi (hSp.2 ⟨hb'.1, hb'.2.1, hb⟩), sideValue_of_forall_notMem,
    inv_one, mul_one]
  exact fun j hj => absurd (hSp.1 hj).2.2 (not_lt.2 ha.le)

/-- A free group is isomorphic to its opposite by an isomorphism that keeps the generators. -/
theorem exists_unop (α : Type*) : ∃ κ : (FreeGroup α)ᵐᵒᵖ ≃* FreeGroup α,
    ∀ i, κ (op (FreeGroup.of i)) = FreeGroup.of i := by
  let ν : FreeGroup α ≃* FreeGroup α := MonoidHom.toMulEquiv
    (FreeGroup.lift fun i => (FreeGroup.of i)⁻¹) (FreeGroup.lift fun i => (FreeGroup.of i)⁻¹)
    (by ext i; simp) (by ext i; simp)
  exact ⟨(MulEquiv.inv' (FreeGroup α)).symm.trans ν, fun i => by simp [ν]⟩

/-- **The word of a path.**  A path of the surface of a gluing pattern has a word in the loops of
the graph, the product of its crossings of the bands. -/
theorem exists_pathWord (P : Surface.GluingPattern n) :
    ∃ W : ∀ a b : GluingPattern.Carrier.{0} P, Path a b → FreeGroup (Fin n),
    (∀ {a b c : GluingPattern.Carrier.{0} P} (p : Path a b) (q : Path b c),
      W _ _ (p.trans q) = W _ _ p * W _ _ q) ∧
    (∀ {a b : GluingPattern.Carrier.{0} P} (p q : Path a b), p.Homotopic q → W _ _ p = W _ _ q) ∧
    (∀ {a b : GluingPattern.Carrier.{0} P} (p : Path a b), (∀ t, p t ∈ cutSet P) → W _ _ p = 1) ∧
    (∀ (i : Fin n) {a b : GluingPattern.Carrier.{0} P} (p : Path a b),
      (∀ t, p t ∈ onSheet i (legPart P (.inl i) (-2) 1)) →
      -1 / 2 < toPlane P a 1 → toPlane P b 1 < -1 / 2 → W _ _ p = FreeGroup.of i) ∧
    ∀ (l : Path (basePoint P) (basePoint P)) (w : FreeGroup (Fin n)),
      Concat.mk l = graphClassHom P w ↔ W _ _ l = w := by
  obtain ⟨ψ, Ψ, h1, h2, h3, h4, h5⟩ := exists_crossings (P := P)
  obtain ⟨κ, hκ⟩ := exists_unop (Fin n)
  let W : ∀ a b : GluingPattern.Carrier.{0} P, Path a b → FreeGroup (Fin n) := fun a b p =>
    κ (Ψ a b p)
  have hW1 : ∀ {a b c : GluingPattern.Carrier.{0} P} (p : Path a b) (q : Path b c),
      W _ _ (p.trans q) = W _ _ p * W _ _ q := fun p q => by simp only [W, h1, map_mul]
  have hW2 : ∀ {a b : GluingPattern.Carrier.{0} P} (p q : Path a b), p.Homotopic q →
      W _ _ p = W _ _ q := fun p q h => congrArg κ (h2 p q h)
  have hW3 : ∀ {a b : GluingPattern.Carrier.{0} P} (p : Path a b), (∀ t, p t ∈ cutSet P) →
      W _ _ p = 1 := fun p h => by simp only [W, h3 p h, map_one]
  have hhang : ∀ (e : Fin n ⊕ Fin n), hanging P e ⊆ cutSet P := fun e m hm => by
    rw [cutSet_eq]
    exact Or.inr (mem_iUnion.2 ⟨e, hm⟩)
  have hW4 : ∀ (i : Fin n) {a b : GluingPattern.Carrier.{0} P} (p : Path a b),
      (∀ t, p t ∈ onSheet i (legPart P (.inl i) (-2) 1)) →
      -1 / 2 < toPlane P a 1 → toPlane P b 1 < -1 / 2 → W _ _ p = FreeGroup.of i := by
    intro i a b p hp ha hb
    have hs : legPart P (.inl i) (-2) 1 ⊆ sheetSet P i := legPart_subset (Or.inl rfl) le_rfl le_rfl
    have ha' : a ∈ onSheet i (legPart P (.inl i) (-2) 1) := by simpa using hp 0
    have hb' : b ∈ onSheet i (legPart P (.inl i) (-2) 1) := by simpa using hp 1
    rw [mem_onSheet hs] at ha' hb'
    have hpc : ∀ c d : ℝ, -2 ≤ c → d ≤ 1 → c < d →
        IsPathConnected (onSheet (P := P) i (legPart P (.inl i) c d)) := fun c d hc hd hcd =>
      isPathConnected_onSheet (legPart_subset (Or.inl rfl) hc hd)
        (isPathConnected_box (by linarith) hcd)
    obtain ⟨a₁, ha₁⟩ := (hpc (-1 / 2) 0 (by norm_num) zero_le_one (by norm_num)).nonempty
    obtain ⟨b₁, hb₁⟩ := (hpc (-1) (-1 / 2) (by norm_num) (by norm_num) (by norm_num)).nonempty
    have hmono : ∀ {c d c' d' : ℝ}, c' ≤ c → d ≤ d' →
        onSheet (P := P) i (legPart P (.inl i) c d) ⊆ onSheet i (legPart P (.inl i) c' d') :=
      fun hc hd => image_mono fun q hq => ⟨hq.1, hc.trans_lt hq.2.1, hq.2.2.trans_le hd⟩
    obtain ⟨s₁, hs₁⟩ := (hpc (-1 / 2) 1 (by norm_num) le_rfl (by norm_num)).joinedIn a
      ((mem_onSheet (legPart_subset (Or.inl rfl) (by norm_num) le_rfl)).2
        ⟨⟨ha'.1.1, ha, ha'.1.2.2⟩, ha'.2⟩) a₁ (hmono le_rfl zero_le_one ha₁)
    obtain ⟨s₂, hs₂⟩ := (hpc (-1) 0 (by norm_num) zero_le_one (by norm_num)).joinedIn a₁
      (hmono (by norm_num) le_rfl ha₁) b₁ (hmono le_rfl (by norm_num) hb₁)
    obtain ⟨s₃, hs₃⟩ := (hpc (-2) (-1 / 2) le_rfl (by norm_num) (by norm_num)).joinedIn b₁
      (hmono (by norm_num) le_rfl hb₁) b
      ((mem_onSheet (legPart_subset (Or.inl rfl) le_rfl (by norm_num))).2
        ⟨⟨hb'.1.1, hb'.1.2.1, hb⟩, hb'.2⟩)
    have hhom := Path.Homotopic.of_forall_mem_of_isSimplyConnected
      (isSimplyConnected_onSheet hs (isSimplyConnected_box (by linarith) (by norm_num))) p
      (s₁.trans (s₂.trans s₃)) hp (Path.trans_mem (fun t => hmono (by norm_num) le_rfl (hs₁ t))
        (Path.trans_mem (fun t => hmono (by norm_num) zero_le_one (hs₂ t))
          fun t => hmono le_rfl (by norm_num) (hs₃ t)))
    have e1 : W _ _ s₁ = 1 := hW3 s₁ fun t => hhang (.inl i) (hs₁ t)
    have e3 : W _ _ s₃ = 1 := hW3 s₃ fun t => hhang (.inr i)
      (image_mono (fun q hq => Or.inl (Or.inl hq)) (hs₃ t))
    have e2 : W _ _ s₂ = FreeGroup.of i := by
      show κ _ = _
      rw [h4 i s₂ (fun t => by rw [gate_eq]; exact hs₂ t)
        (mem_onSheet_of_legPart (by norm_num) zero_le_one |>.1 ha₁).2.1
        (mem_onSheet_of_legPart le_rfl (by norm_num) |>.1 hb₁).2.2, hκ]
    rw [hW2 _ _ hhom, hW1, hW1, e1, e2, e3, one_mul, mul_one]
  -- the word of the loop of a handle
  have hcast : ∀ {a b a' b' : GluingPattern.Carrier.{0} P} (ha : a' = a) (hb : b' = b)
      (p : Path a b), W _ _ (p.cast ha hb) = W _ _ p := by
    rintro a b _ _ rfl rfl p
    rfl
  have hloop : ∀ i, W _ _ (handleLoop P i) = FreeGroup.of i := by
    intro i
    have hf := foot_lt (P := P) i
    let L : ∀ {a b : EuclideanSpace ℝ (Fin 2)} (p : Path a b) (hp : ∀ t, p t ∈ sheetSet P i),
        Path (sheet P i ⟨a, by simpa using hp 0⟩) (sheet P i ⟨b, by simpa using hp 1⟩) :=
      fun p hp => (p.subtypeMk hp).map (sheet P i).continuous
    have hL : ∀ {a b c : EuclideanSpace ℝ (Fin 2)} (p : Path a b) (q : Path b c)
        (hp : ∀ t, p t ∈ sheetSet P i) (hq : ∀ t, q t ∈ sheetSet P i) h,
        W _ _ (L (p.trans q) h) = W _ _ (L p hp) * W _ _ (L q hq) := by
      intro a b c p q hp hq h
      rw [← hW1]
      refine congrArg (W _ _) ?_
      simp only [L, Path.subtypeMk_trans p q hp hq h, Path.map_trans]
    have hseg : ∀ {C : Set (EuclideanSpace ℝ (Fin 2))} {a b : EuclideanSpace ℝ (Fin 2)},
        Convex ℝ C → a ∈ C → b ∈ C → ∀ t, Path.segment a b t ∈ C := fun hC ha hb t => by
      refine hC.segment_subset ha hb ?_
      rw [← Path.range_segment]
      exact mem_range_self t
    have hstrip : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | q 1 ∈ Ioo (0 : ℝ) 1} :=
      (convex_Ioo 0 1).is_linear_preimage (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl)
    have hb : baseVec ∈ {q : EuclideanSpace ℝ (Fin 2) | q 1 ∈ Ioo (0 : ℝ) 1} := by
      norm_num [baseVec]
    have hv : ∀ k : Fin (2 * n), footVec k (1 / 2) ∈
        {q : EuclideanSpace ℝ (Fin 2) | q 1 ∈ Ioo (0 : ℝ) 1} := fun k => by norm_num [footVec]
    have hleg : ∀ (e : Fin n ⊕ Fin n) (y : ℝ), -2 < y → y < 1 →
        footVec (P.toEquiv e) y ∈ legPart P e (-2) 1 := fun e y h h' =>
      ⟨⟨by simp [footVec]; linarith, by simp [footVec]; linarith⟩, by simpa [footVec] using h,
        by simpa [footVec] using h'⟩
    have hbar : ∀ e : Fin n ⊕ Fin n, (e = .inl i ∨ e = .inr i) →
        footVec (P.toEquiv e) (-3 / 2) ∈ barPart P i := by
      rintro e (rfl | rfl) <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [footVec, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] <;> linarith
    have m1 := hseg hstrip hb (hv (P.toEquiv (.inl i)))
    have m2 := hseg (convex_box _ _ _ _) (hleg (.inl i) (1 / 2) (by norm_num) (by norm_num))
      (hleg (.inl i) (-3 / 2) (by norm_num) (by norm_num))
    have m3 := hseg (convex_box _ _ _ _) (hbar _ (Or.inl rfl)) (hbar _ (Or.inr rfl))
    have m4 := hseg (convex_box _ _ _ _) (hleg (.inr i) (-3 / 2) (by norm_num) (by norm_num))
      (hleg (.inr i) (1 / 2) (by norm_num) (by norm_num))
    have m5 := hseg hstrip (hv (P.toEquiv (.inr i))) hb
    have hss : {q : EuclideanSpace ℝ (Fin 2) | q 1 ∈ Ioo (0 : ℝ) 1} ⊆ sheetSet P i :=
      fun q hq => Or.inl hq
    have n1 := fun t => hss (m1 t)
    have n2 := fun t => legPart_subset (Or.inl rfl) le_rfl le_rfl (m2 t)
    have n3 := fun t => barPart_subset i (m3 t)
    have n4 := fun t => legPart_subset (Or.inr rfl) le_rfl le_rfl (m4 t)
    have n5 := fun t => hss (m5 t)
    have h0 : basePoint P = sheet P i ⟨baseVec, hss hb⟩ := by
      refine ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_))
      show (0 : ℝ) = _ * min (baseVec 1) 0
      norm_num [baseVec]
    have e1 : handleLoop P i = (L (planeLoop P i) (planeLoop_mem P i)).cast h0 h0 := rfl
    have hS : ∀ {m : GluingPattern.Carrier.{0} P}, 0 < toPlane P m 1 → m ∈ cutSet P :=
      fun hm j hj => absurd hj.2.2 (not_lt.2 hm.le)
    rw [e1, hcast]
    refine (hL _ _ (Path.trans_mem (Path.trans_mem (Path.trans_mem n1 n2) n3) n4) n5 _).trans ?_
    rw [hL _ _ (Path.trans_mem (Path.trans_mem n1 n2) n3) n4, hL _ _ (Path.trans_mem n1 n2) n3,
      hL _ _ n1 n2, hW3 (L _ n1) fun t => hS (m1 t).1, hW3 (L _ n5) fun t => hS (m5 t).1,
      hW3 (L _ n3) fun t j hj => absurd hj.2.1 (not_lt.2 (m3 t).2.2.le),
      hW3 (L _ n4) fun t j hj => absurd (legPart_eq hj (m4 t)) (by simp),
      hW4 i (L _ n2) (fun t => ⟨⟨_, n2 t⟩, m2 t, rfl⟩), one_mul, mul_one, mul_one, mul_one]
    · show -1 / 2 < footVec _ (1 / 2) 1
      norm_num [footVec]
    · show footVec _ (-3 / 2) 1 < -1 / 2
      norm_num [footVec]
  -- the loops of the graph form a basis
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Concat (GluingPattern.Carrier.{0} P) (basePoint P) ≃* FreeGroup (Fin n),
      ∀ l, Θ (Concat.mk l) = W _ _ l :=
    ⟨(MulEquiv.op ψ).trans κ, fun l => congrArg κ (congrArg op (h5 l))⟩
  have hid : Θ.toMonoidHom.comp (graphClassHom P) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    rw [MonoidHom.comp_apply, graphClassHom, FreeGroup.lift_apply_of]
    exact (hΘ _).trans (hloop i)
  refine ⟨W, hW1, hW2, hW3, hW4, fun l w => ?_⟩
  rw [← hΘ, ← Θ.injective.eq_iff]
  exact Eq.congr_right (DFunLike.congr_fun hid w)

/-- **The loops of the graph generate the fundamental group of the surface of a gluing pattern
freely.** -/
theorem bijective_graphClassHom (P : Surface.GluingPattern n) : Bijective (graphClassHom P) := by
  obtain ⟨W, -, -, -, -, hW⟩ := exists_pathWord P
  have hmk : ∀ a : Concat (GluingPattern.Carrier.{0} P) (basePoint P),
      ∃ l, Concat.mk l = a := fun a => by
    induction a using MulOpposite.rec' with | _ a =>
    induction a using Quotient.inductionOn with | _ a =>
    exact ⟨a, rfl⟩
  refine ⟨fun w w' h => ?_, fun a => ?_⟩
  · obtain ⟨l, hl⟩ := hmk (graphClassHom P w)
    exact ((hW l w).1 hl).symm.trans ((hW l w').1 (hl.trans h))
  · obtain ⟨l, rfl⟩ := hmk a
    exact ⟨_, ((hW l _).2 rfl).symm⟩

end DefectTQFT.AGS
