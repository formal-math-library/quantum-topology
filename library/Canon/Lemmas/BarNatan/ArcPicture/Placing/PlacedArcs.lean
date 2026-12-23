/-
The arcs of a picture that is put together from pictures.
-/
import Canon.Lemmas.BarNatan.ArcPicture.ClosedArcs
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Curves
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Seams
import Canon.Lemmas.Topology.ConnectedParts

/-!
# The arcs of the result

Pictures are placed into the holes of a picture.  The arcs of the result are the closed arcs of all
these pictures and the curves made up of their other arcs, which are joined at the marked points of
the holes: both are the connected parts of the union of the arcs.

## Main definitions and results

* `BarNatan.ArcPicture.seamCurve`: the curve through a marked point.
* `BarNatan.ArcPicture.placedArcs`: the closed arcs and the curves.
* `BarNatan.ArcPicture.IsPlacing.arcs_eq`: the arcs of the result.
-/

open Set Metric Jordan

noncomputable section

namespace BarNatan

namespace ArcPicture

section Arcs

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k}

/-- An arc is closed or the arc at a marked point. -/
theorem isJordanCurve_or_exists_arcAt_eq {A : Set ℂ} (hA : A ∈ P.arcs) :
    IsJordanCurve A ∨ ∃ x, P.arcAt x = A := by
  rcases P.closed_or_ends A hA with h | ⟨x, y, h, -⟩
  exacts [.inl h.1, .inr ⟨x, arcAt_eq hA h.left_mem⟩]

/-- An arc is connected. -/
theorem isConnected_of_mem_arcs {A : Set ℂ} (hA : A ∈ P.arcs) : IsConnected A := by
  refine ⟨?_, isPreconnected_of_mem_arcs hA⟩
  rcases P.closed_or_ends A hA with h | ⟨x, y, h, -⟩
  exacts [h.1.nonempty, ⟨_, h.left_mem⟩]

/-- A closed arc contains no marked point. -/
theorem ne_arcAt_of_isJordanCurve {A : Set ℂ} (hA : A ∈ P.arcs) (hJ : IsJordanCurve A)
    (x : ArcEnd ι ks k) : A ≠ P.arcAt x := by
  rintro rfl
  exact (P.disjoint_inner_range _).le_bot
    ⟨subset_inner_of_isJordanCurve hA hJ (mark_mem_arcAt x), P.mark_mem x⟩

end Arcs

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ} {ι' : Type}
  {D : ArcPicture ι ks k} {E : ∀ i, ArcPicture (κ i) (ls i) (ks i)}
  {τ : (Σ i, κ i) ≃ ι'} {F : ArcPicture ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
  {G : ArcDiagram ι ks k} {K : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}

/-- The curve through a marked point of one of the pictures: the union of the arcs that are joined
to it at seams. -/
abbrev seamCurve (G : ArcDiagram ι ks k) (K : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (D : ArcPicture ι ks k) (E : ∀ i, ArcPicture (κ i) (ls i) (ks i))
    (z : ArcDiagram.SubstEnd ι ks k κ ls) : Set ℂ :=
  curveUnion (ArcDiagram.substArc_involutive G K) ArcDiagram.substSeam_involutive (seamArc D E) z

theorem seamArc_subset_seamCurve (z : ArcDiagram.SubstEnd ι ks k κ ls) :
    seamArc D E z ⊆ seamCurve G K D E z :=
  subset_curveUnion _ _ (Setoid.refl' _ z)

/-- Marked points of one curve. -/
theorem seamCurve_eq {z w : ArcDiagram.SubstEnd ι ks k κ ls}
    (h : curveSetoid (ArcDiagram.substArc_involutive G K) ArcDiagram.substSeam_involutive z w) :
    seamCurve G K D E z = seamCurve G K D E w := by
  refine congrArg (fun s => ⋃ x ∈ s, seamArc D E x) (Set.ext fun x => ?_)
  exact ⟨fun hx => Setoid.trans' _ (Setoid.symm' _ h) hx, fun hx => Setoid.trans' _ h hx⟩

/-- The closed arcs of all the pictures and the curves made up of their other arcs. -/
def placedArcs (G : ArcDiagram ι ks k) (K : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (D : ArcPicture ι ks k) (E : ∀ i, ArcPicture (κ i) (ls i) (ks i)) : Set (Set ℂ) :=
  {A ∈ D.arcs | IsJordanCurve A} ∪
    (⋃ i, (D.inHole i (E i).toHoledDisc '' ·) '' {A ∈ (E i).arcs | IsJordanCurve A}) ∪
      range (seamCurve G K D E)

theorem sUnion_placedArcs : ⋃₀ placedArcs G K D E =
    ⋃₀ D.arcs ∪ ⋃ i, D.inHole i (E i).toHoledDisc '' ⋃₀ (E i).arcs := by
  apply Subset.antisymm
  · rintro z ⟨A, (hA | hA) | ⟨w, rfl⟩, hz⟩
    · exact .inl ⟨A, hA.1, hz⟩
    · obtain ⟨i, A, hA', rfl⟩ := mem_iUnion.1 hA
      obtain ⟨w, hw, rfl⟩ := hz
      exact .inr (mem_iUnion.2 ⟨i, w, ⟨A, hA'.1, hw⟩, rfl⟩)
    · obtain ⟨w, -, hz⟩ := mem_iUnion₂.1 hz
      rcases w with x | ⟨i, x⟩
      · exact .inl ⟨_, arcAt_mem x, hz⟩
      · obtain ⟨w, hw, rfl⟩ := hz
        exact .inr (mem_iUnion.2 ⟨i, w, ⟨_, arcAt_mem x, hw⟩, rfl⟩)
  · rintro z (⟨A, hA, hz⟩ | hz)
    · rcases isJordanCurve_or_exists_arcAt_eq hA with hJ | ⟨x, rfl⟩
      · exact ⟨A, .inl (.inl ⟨hA, hJ⟩), hz⟩
      · exact ⟨_, .inr ⟨.inl x, rfl⟩, seamArc_subset_seamCurve _ hz⟩
    · obtain ⟨i, w, ⟨A, hA, hw⟩, rfl⟩ := mem_iUnion.1 hz
      rcases isJordanCurve_or_exists_arcAt_eq hA with hJ | ⟨x, rfl⟩
      · exact ⟨_, .inl (.inr (mem_iUnion.2 ⟨i, A, ⟨hA, hJ⟩, rfl⟩)), w, hw, rfl⟩
      · exact ⟨_, .inr ⟨.inr ⟨i, x⟩, rfl⟩, seamArc_subset_seamCurve _ ⟨w, hw, rfl⟩⟩

theorem finite_placedArcs [Finite ι] [∀ i, Finite (κ i)] : (placedArcs G K D E).Finite :=
  ((D.finite_arcs.subset (sep_subset _ _)).union
    (finite_iUnion fun i => ((E i).finite_arcs.subset (sep_subset _ _)).image _)).union
      (finite_range _)

variable (hθ : ∀ i p, (E i).angle (Sum.inl p) = D.angle (Sum.inr ⟨i, p⟩))
  (hG : ∀ x, ∃ A ∈ D.arcs, IsArc A (D.mark x) (D.mark (G.pair x)))
  (hK : ∀ i x, ∃ A ∈ (E i).arcs, IsArc A ((E i).mark x) ((E i).mark ((K i).pair x)))

include hθ hG hK

theorem pairwiseDisjoint_placedArcs : (placedArcs G K D E).PairwiseDisjoint id := by
  have hinj : ∀ i, Function.Injective (D.inHole i (E i).toHoledDisc) := fun i =>
    (D.isHomeomorph_inHole i _).injective
  have hball : ∀ {i A}, A ∈ (E i).arcs → D.inHole i (E i).toHoledDisc '' A ⊆
      closedBall (D.centre i) (D.radius i) := by
    rintro i A hA _ ⟨z, hz, rfl⟩
    exact (D.inHole_mem_closedBall i _).2 ((E i).sUnion_arcs_subset ⟨A, hA, hz⟩).1
  -- arcs in the holes are disjoint from inner arcs and from each other
  have hDE : ∀ {A i B}, A ⊆ D.inner → B ∈ (E i).arcs →
      Disjoint A (D.inHole i (E i).toHoledDisc '' B) := fun hA hB => disjoint_left.2 fun z hz hz' =>
    (hA hz).2 (mem_iUnion.2 ⟨_, hball hB hz'⟩)
  have hEE : ∀ {i j A B}, A ∈ (E i).arcs → B ∈ (E j).arcs →
      (i = j → D.inHole i (E i).toHoledDisc '' A ≠ D.inHole j (E j).toHoledDisc '' B) →
        Disjoint (D.inHole i (E i).toHoledDisc '' A) (D.inHole j (E j).toHoledDisc '' B) := by
    intro i j A B hA hB hne
    by_cases hij : i = j
    · subst hij
      exact (disjoint_image_iff (hinj i)).2 ((E i).disjoint_arcs hA hB fun h => hne rfl (by rw [h]))
    · exact (D.pairwise_disjoint hij).mono (hball hA) (hball hB)
  rw [placedArcs, pairwiseDisjoint_union, pairwiseDisjoint_union]
  refine ⟨⟨D.disjoint_arcs.subset fun A hA => hA.1, ?_, ?_⟩, ?_, ?_⟩
  · intro A hA B hB hne
    obtain ⟨i, A, hA', rfl⟩ := mem_iUnion.1 hA
    obtain ⟨j, B, hB', rfl⟩ := mem_iUnion.1 hB
    exact hEE hA'.1 hB'.1 fun _ => hne
  · intro A hA B hB hne
    obtain ⟨j, B, hB', rfl⟩ := mem_iUnion.1 hB
    exact hDE (subset_inner_of_isJordanCurve hA.1 hA.2) hB'.1
  · rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hne
    exact disjoint_curveUnion (ArcDiagram.substArc_involutive G K)
      ArcDiagram.substSeam_involutive (seamMark_substSeam hθ) (eq_or_of_seamMark_mem hθ hG hK)
      (seamArc_inter_subset hθ hG hK) fun h => hne (seamCurve_eq h)
  · rintro A (hA | hA) _ ⟨z, rfl⟩ -
    · refine disjoint_iUnion₂_right.2 fun w _ => ?_
      rcases w with x | ⟨i, x⟩
      · exact D.disjoint_arcs hA.1 (arcAt_mem x) (ne_arcAt_of_isJordanCurve hA.1 hA.2 x)
      · exact hDE (subset_inner_of_isJordanCurve hA.1 hA.2) (arcAt_mem x)
    · obtain ⟨i, A, hA', rfl⟩ := mem_iUnion.1 hA
      refine disjoint_iUnion₂_right.2 fun w _ => ?_
      rcases w with x | ⟨j, x⟩
      · refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ hz'
        obtain ⟨p, rfl⟩ := exists_mark_of_inHole_mem hθ (arcAt_mem x) hA'.1 hz hz'
        exact ne_arcAt_of_isJordanCurve hA'.1 hA'.2 _ (arcAt_eq hA'.1 hz).symm
      · refine hEE hA'.1 (arcAt_mem x) fun hij h => ?_
        subst hij
        exact ne_arcAt_of_isJordanCurve hA'.1 hA'.2 x ((hinj i).image_injective h)

variable [Fintype ι] [∀ i, Fintype (κ i)]

/-- A curve all of whose marked points are seams is closed. -/
theorem isJordanCurve_seamCurve {z : ArcDiagram.SubstEnd ι ks k κ ls}
    (hz : ∀ w, curveSetoid (ArcDiagram.substArc_involutive G K) ArcDiagram.substSeam_involutive z
      w → ArcDiagram.substSeam w ≠ w) : IsJordanCurve (seamCurve G K D E z) :=
  isJordanCurve_curveUnion (ArcDiagram.substArc_involutive G K) ArcDiagram.substSeam_involutive
    (isArc_seamArc hG hK) (seamArc_substArc hG hK) (seamMark_substSeam hθ)
    (eq_or_of_seamMark_mem hθ hG hK) (seamArc_inter_subset hθ hG hK) hz

variable [DecidableEq ι] [∀ i, DecidableEq (κ i)]

/-- The curve through a marked point that is no seam is an arc. -/
theorem isArc_seamCurve {z : ArcDiagram.SubstEnd ι ks k κ ls} (hz : ArcDiagram.substSeam z = z) :
    IsArc (seamCurve G K D E z) (seamMark D E z)
      (seamMark D E (through (ArcDiagram.substArc G K) ArcDiagram.substSeam z)) :=
  isArc_curveUnion (ArcDiagram.substArc_involutive G K) ArcDiagram.substSeam_involutive
    (isArc_seamArc hG hK) (seamArc_substArc hG hK) (seamMark_substSeam hθ)
    (eq_or_of_seamMark_mem hθ hG hK) (seamArc_inter_subset hθ hG hK) hz

/-- A curve is closed if and only if all of its marked points are seams. -/
theorem isJordanCurve_seamCurve_iff {z : ArcDiagram.SubstEnd ι ks k κ ls} :
    IsJordanCurve (seamCurve G K D E z) ↔ ∀ w, curveSetoid (ArcDiagram.substArc_involutive G K)
      ArcDiagram.substSeam_involutive z w → ArcDiagram.substSeam w ≠ w :=
  ⟨fun h _ hw hww => (seamCurve_eq hw ▸ h).not_isArc _ _ (isArc_seamCurve hθ hG hK hww),
    isJordanCurve_seamCurve hθ hG hK⟩

/-- The curves are closed sets and connected. -/
theorem isClosed_and_isConnected_seamCurve (z : ArcDiagram.SubstEnd ι ks k κ ls) :
    IsClosed (seamCurve G K D E z) ∧ IsConnected (seamCurve G K D E z) := by
  by_cases h : ∀ w, curveSetoid (ArcDiagram.substArc_involutive G K)
      ArcDiagram.substSeam_involutive z w → ArcDiagram.substSeam w ≠ w
  · have h1 := isJordanCurve_seamCurve hθ hG hK h
    refine ⟨h1.isCompact.isClosed, ?_⟩
    obtain ⟨γ, hγ, -, h2⟩ := h1
    exact h2 ▸ isConnected_range hγ
  · push Not at h
    obtain ⟨w, hw, hww⟩ := h
    rw [seamCurve_eq hw]
    have h1 := isArc_seamCurve hθ hG hK hww
    exact ⟨h1.isClosed, ⟨_, h1.left_mem⟩, h1.isPreconnected⟩

/-- The arcs of the result are closed sets and connected. -/
theorem isClosed_and_isConnected_of_mem_placedArcs {A : Set ℂ} (hA : A ∈ placedArcs G K D E) :
    IsClosed A ∧ IsConnected A := by
  rcases hA with (hA | hA) | ⟨z, rfl⟩
  · exact ⟨(isCompact_of_mem_arcs hA.1).isClosed, isConnected_of_mem_arcs hA.1⟩
  · obtain ⟨i, A, hA', rfl⟩ := mem_iUnion.1 hA
    have hcont := (D.isHomeomorph_inHole i (E i).toHoledDisc).continuous
    exact ⟨((isCompact_of_mem_arcs hA'.1).image hcont).isClosed,
      (isConnected_of_mem_arcs hA'.1).image _ hcont.continuousOn⟩
  · exact isClosed_and_isConnected_seamCurve hθ hG hK z

omit hθ hG hK in
/-- **The arcs of the result** are the closed arcs of the pictures and the curves made up of the
arcs that are joined at seams. -/
theorem IsPlacing.arcs_eq (h : D.IsPlacing E τ F)
    (hG : ∀ x, ∃ A ∈ D.arcs, IsArc A (D.mark x) (D.mark (G.pair x)))
    (hK : ∀ i x, ∃ A ∈ (E i).arcs, IsArc A ((E i).mark x) ((E i).mark ((K i).pair x))) :
    F.arcs = placedArcs G K D E :=
  eq_of_sUnion_eq_of_isConnected F.finite_arcs finite_placedArcs
    (fun _ hA => ⟨(isCompact_of_mem_arcs hA).isClosed, isConnected_of_mem_arcs hA⟩)
    (fun _ => isClosed_and_isConnected_of_mem_placedArcs h.angle_eq hG hK)
    F.disjoint_arcs (pairwiseDisjoint_placedArcs h.angle_eq hG hK)
    (h.sUnion_arcs.trans sUnion_placedArcs.symm)

end ArcPicture

end BarNatan
