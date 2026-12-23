/-
The pieces of a closed row of tangles, joined.
-/
import Canon.Knot.StateSurface.Proofs.FibreFaces
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Colouring
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Row.Code
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Row.Labels
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Tangle.Bands

/-!
# The strips of a closed row of tangles

The labels of the tangles of a closed row agree at the joins, so they make labels of the whole
code.  Two slots with one pair of nodes are then on joined strips: inside one tangle by its piece,
at two joins by the chain of tangles between them.

## Main results

* `SkeinStructure.Guts.UpperTangle.hasJoinedStrips_of_pieces`: the strips of such a code are
  joined.
-/

noncomputable section

namespace SkeinStructure.Guts.UpperTangle

open Diagram Sum Montesinos Relation Equiv.Perm Canon Canon.UnorientedDiagram StateMap
open SkeinStructure.StateSurface (acrossBand circleAt_acrossBand)

variable {D : Canon.UnorientedDiagram} {n : ℕ} {X : Fin (n + 1) → TangleB.PD 2 2}

/-- The relation between darts on one circle in a tangle of the row. -/
def rowCircle (pos : Bool) (T : TangleB.PD 2 2) : T.Dart → T.Dart → Prop :=
  if pos then CircleJoined T else TiedJoined T (ends false)

/-- An inner label of one tangle apart from those of the others. -/
def tag (A : Finset ℕ) (k : Fin (n + 1)) (v : ℕ) : ℕ ⊕ Fin (n + 1) × ℕ :=
  if v ∈ A then inl v else inr (k, v)

/-- Tags agree for one label, in one tangle or in common. -/
theorem tag_eq_tag {A : Finset ℕ} {j k : Fin (n + 1)} {v w : ℕ} (h : tag A j v = tag A k w) :
    v = w ∧ (j = k ∨ v ∈ A) := by
  by_cases hv : v ∈ A <;> by_cases hw : w ∈ A <;> simp [tag, hv, hw] at h
  · exact ⟨h, .inr hv⟩
  · exact ⟨h.2, .inl h.1⟩

namespace RowCode

variable (W : RowCode D X) (hX : ∀ k, IsLinked (X k))
include hX

/-- The slot of a dart; that of an end is the far end of its edge. -/
def dartSlot (k : Fin (n + 1)) : (X k).Dart → Fin D.numCrossings × Fin 4
  | inl (c, i) => W.slotAt k c (slotOf ((X k).oddOver c) i)
  | inr z =>
    let p := ((X k).edge (inr z)).getLeft (by
      rcases h : (X k).edge (inr z) with p | p
      · rfl
      · exact absurd h ((hX k).edge_ne_inr z p))
    D.edge (W.slotAt k p.1 (slotOf ((X k).oddOver p.1) p.2))

/-- The slot of a slot. -/
theorem dartSlot_slot (k : Fin (n + 1)) (c : Fin (X k).numCrossings) (j : ZMod 4) :
    W.dartSlot hX k (slot (X k) c j) = W.slotAt k c j := by
  show W.slotAt k c _ = _
  rw [slotOf_slotIndex]

omit W in
/-- An arc at an end goes to a crossing. -/
theorem exists_edge_end (k : Fin (n + 1)) (z : Fin 2 ⊕ Fin 2) :
    ∃ c j, (X k).edge (inr z) = slot (X k) c j := by
  rcases h : (X k).edge (inr z) with ⟨c, i⟩ | p
  · exact ⟨c, slotOf ((X k).oddOver c) i, by rw [slot, slotIndex_slotOf]⟩
  · exact absurd h ((hX k).edge_ne_inr z p)

/-- The slot of an end. -/
theorem dartSlot_end (k : Fin (n + 1)) (z : Fin 2 ⊕ Fin 2) {c : Fin (X k).numCrossings}
    {j : ZMod 4} (h : (X k).edge (inr z) = slot (X k) c j) :
    W.dartSlot hX k (inr z) = D.edge (W.slotAt k c j) := by
  simp only [dartSlot, h, slot, getLeft_inl, slotOf_slotIndex]

/-- Arcs are edges. -/
theorem dartSlot_edge (k : Fin (n + 1)) (d : (X k).Dart) :
    W.dartSlot hX k ((X k).edge d) = D.edge (W.dartSlot hX k d) := by
  rcases d with ⟨c, i⟩ | z
  · obtain ⟨j, rfl⟩ : ∃ j, i = slotIndex ((X k).oddOver c) j :=
      ⟨_, (slotIndex_slotOf _ i).symm⟩
    show W.dartSlot hX k ((X k).edge (slot (X k) c j)) = D.edge (W.dartSlot hX k (slot (X k) c j))
    rw [W.dartSlot_slot hX]
    rcases h : (X k).edge (slot (X k) c j) with ⟨c', i'⟩ | z
    · obtain ⟨j', rfl⟩ : ∃ j', i' = slotIndex ((X k).oddOver c') j' :=
        ⟨_, (slotIndex_slotOf _ i').symm⟩
      exact (W.dartSlot_slot hX k c' j').trans (W.inner k c j c' j' h).symm
    · exact W.dartSlot_end hX k z (by rw [← h, (X k).edge_edge])
  · obtain ⟨c, j, h⟩ := exists_edge_end hX k z
    rw [h, W.dartSlot_slot hX, W.dartSlot_end hX k z h, D.edge_edge]

/-- A right end is the left end of the next tangle. -/
theorem dartSlot_next (k : Fin (n + 1)) {z z' : Fin 2 ⊕ Fin 2}
    (hz : z = endNE ∧ z' = endNW ∨ z = endSE ∧ z' = endSW) :
    W.dartSlot hX k ((X k).edge (inr z)) = W.dartSlot hX (k + 1) (inr z') := by
  obtain ⟨c, j, h⟩ := exists_edge_end hX k z
  obtain ⟨c', j', h'⟩ := exists_edge_end hX (k + 1) z'
  have := W.join k c j z z' hz (by rw [← h, (X k).edge_edge]) c' j' h'
  rw [h, W.dartSlot_slot hX, W.dartSlot_end hX _ z' h']
  exact ((congrArg D.edge this).symm.trans (D.edge_edge _)).symm

/-- Labels of the tangles read on the code. -/
def glue (A : Finset ℕ) (L : ∀ k, (X k).Dart → ℕ) (x : Fin D.numCrossings × Fin 4) :
    ℕ ⊕ Fin (n + 1) × ℕ :=
  let p := (W.existsUnique_slotAt x).exists.choose
  tag A p.1 (L p.1 (slot (X p.1) p.2.1 p.2.2))

omit hX in
/-- Labels read at a slot. -/
theorem glue_slotAt (A : Finset ℕ) (L : ∀ k, (X k).Dart → ℕ) (k : Fin (n + 1))
    (c : Fin (X k).numCrossings) (j : ZMod 4) :
    W.glue A L (W.slotAt k c j) = tag A k (L k (slot (X k) c j)) := by
  have h := (W.existsUnique_slotAt (W.slotAt k c j)).unique
    (W.existsUnique_slotAt (W.slotAt k c j)).exists.choose_spec
    (y₂ := ⟨k, c, j⟩) rfl
  rw [glue, h]

/-- Labels that agree at the joins, read at any dart. -/
theorem glue_dartSlot (A : Finset ℕ) (L : ∀ k, (X k).Dart → ℕ)
    (hL : ∀ k z z', (z = endNE ∧ z' = endNW ∨ z = endSE ∧ z' = endSW) →
      (L k (inr z) = L (k + 1) ((X (k + 1)).edge (inr z')) ∧ L k (inr z) ∈ A) ∧
        L k ((X k).edge (inr z)) = L (k + 1) (inr z') ∧ L (k + 1) (inr z') ∈ A)
    (k : Fin (n + 1)) (d : (X k).Dart) : W.glue A L (W.dartSlot hX k d) = tag A k (L k d) := by
  have hinner : ∀ k c j, W.glue A L (W.dartSlot hX k (slot (X k) c j)) =
      tag A k (L k (slot (X k) c j)) := fun k c j => by rw [W.dartSlot_slot hX, W.glue_slotAt]
  have hright : ∀ k z z', (z = endNE ∧ z' = endNW ∨ z = endSE ∧ z' = endSW) →
      W.glue A L (W.dartSlot hX k (inr z)) = tag A k (L k (inr z)) ∧
        W.glue A L (W.dartSlot hX (k + 1) (inr z')) = tag A (k + 1) (L (k + 1) (inr z')) := by
    intro k z z' hz
    obtain ⟨⟨e, ha⟩, e', ha'⟩ := hL k z z' hz
    obtain ⟨c, j, h⟩ := exists_edge_end hX k z
    obtain ⟨c', j', h'⟩ := exists_edge_end hX (k + 1) z'
    refine ⟨?_, ?_⟩
    · have hd : W.dartSlot hX k (inr z) = W.dartSlot hX (k + 1) (slot (X (k + 1)) c' j') := by
        rw [← h', W.dartSlot_edge hX (k + 1), ← W.dartSlot_next hX k hz, ← W.dartSlot_edge hX k,
          (X k).edge_edge]
      rw [hd, hinner, ← h', ← e, tag, tag, if_pos ha, if_pos ha]
    · rw [← W.dartSlot_next hX k hz, h, hinner, ← h, e', tag, tag, if_pos ha', if_pos ha']
  rcases d with ⟨c, i⟩ | z
  · rw [← slotIndex_slotOf ((X k).oddOver c) i]
    exact hinner k c _
  · have hz : z = endNW ∨ z = endNE ∨ z = endSW ∨ z = endSE := by
      revert z; decide
    rcases hz with rfl | rfl | rfl | rfl
    · have := (hright (k - 1) endNE endNW (.inl ⟨rfl, rfl⟩)).2
      rwa [sub_add_cancel] at this
    · exact (hright k endNE endNW (.inl ⟨rfl, rfl⟩)).1
    · have := (hright (k - 1) endSE endSW (.inr ⟨rfl, rfl⟩)).2
      rwa [sub_add_cancel] at this
    · exact (hright k endSE endSW (.inr ⟨rfl, rfl⟩)).1

end RowCode

variable (K : RowKinds n) {A : Finset ℕ} {f : ∀ k, Labels (X k)} {Fr : Fin (n + 1) → Finset ℕ}

/-- The pieces of a row of given kinds. -/
def IsPieces (A : Finset ℕ) (f : ∀ k, Labels (X k)) (Fr : Fin (n + 1) → Finset ℕ) : Prop :=
  (∀ k, ∀ v ∈ [K.above k, K.below k, K.mid k, RowKinds.face k, (K.lead k : ℕ), 0, 1], v ∈ A) ∧
    ∀ k, IsPiece (ends (K.pos k)) A (K.boundary k) (K.middle k) (rowCircle (K.pos k) (X k))
      (f k) (Fr k)

variable {K} (h : IsPieces K A f Fr)
include h

/-- The labels at the right of a tangle and at the left of the next. -/
theorem IsPieces.right (k : Fin (n + 1)) :
    ((f k).face (inr endNE) = RowKinds.face k ∧ (f k).face ((X k).edge (inr endNE)) = 0 ∧
      (f k).face (inr endSE) = 1 ∧ (f k).face ((X k).edge (inr endSE)) = RowKinds.face k) ∧
    ((f k).value (inr endNE) = K.mid k ∧ (f k).value ((X k).edge (inr endNE)) = K.above k ∧
      (f k).value (inr endSE) = K.below k ∧ (f k).value ((X k).edge (inr endSE)) = K.mid k) ∧
    (f k).circle (inr endNE) = K.lead k ∧ (f k).circle (inr endSE) = K.lead k := by
  obtain ⟨v₁, v₂, f₁, f₂, c⟩ := (h.2 k).toHasEnds
  cases hp : K.pos k <;>
    simp [hp, ends, RowKinds.boundary] at v₁ v₂ f₁ f₂ c <;>
    simp [v₁, v₂, f₁, f₂, c]

/-- The labels at the left of a tangle are those at the right of the one before. -/
theorem IsPieces.left (k : Fin (n + 1)) :
    ((f k).face (inr endNW) = 0 ∧ (f k).face ((X k).edge (inr endNW)) = RowKinds.face (k - 1) ∧
      (f k).face (inr endSW) = RowKinds.face (k - 1) ∧ (f k).face ((X k).edge (inr endSW)) = 1) ∧
    ((f k).value (inr endNW) = K.above (k - 1) ∧
      (f k).value ((X k).edge (inr endNW)) = K.mid (k - 1) ∧
      (f k).value (inr endSW) = K.mid (k - 1) ∧
      (f k).value ((X k).edge (inr endSW)) = K.below (k - 1)) ∧
    (f k).circle (inr endNW) = K.lead (k - 1) ∧ (f k).circle (inr endSW) = K.lead (k - 1) := by
  obtain ⟨v₁, v₂, f₁, f₂, c⟩ := (h.2 k).toHasEnds
  cases hp : K.pos k <;> simp [hp, ends, RowKinds.boundary] at v₁ v₂ f₁ f₂ c
  · have hr := K.lead_of_not_pos (k := k) (by simp [hp])
    obtain ⟨ha, hb⟩ := K.congr_lead hr
    simp [v₁, v₂, f₁, f₂, c, ← hr, ← ha, ← hb]
  · simp [v₁, v₂, f₁, f₂, c]

/-- A dart of a piece has the pair of a join next to it, with the slot there, the further pair, or
an inner label. -/
theorem IsPieces.pair_cases (k : Fin (n + 1)) (d : (X k).Dart) :
    (∃ z, (z = endNE ∨ z = endSE ∨ z = endNW ∨ z = endSW) ∧
      (f k).pair d = (f k).pair (inr z)) ∨
    (f k).pair d = K.middle k ∨ (f k).value d ∈ Fr k ∨ (f k).value ((X k).edge d) ∈ Fr k := by
  refine ((h.2 k).spectrum d).imp_left fun ⟨i, hi⟩ => ⟨_, ?_, hi⟩
  cases K.pos k <;> fin_cases i <;> decide

/-- Over slots of two tangles with one face and one circle have one node. -/
theorem IsPieces.over_determined {j k : Fin (n + 1)} {z : (X j).Dart} {w : (X k).Dart}
    (hz : IsOver (X j) z) (hw : IsOver (X k) w)
    (hF : tag A j ((f j).face z) = tag A k ((f k).face w))
    (hC : tag A j ((f j).circle z) = tag A k ((f k).circle w)) :
    tag A j ((f j).value z) = tag A k ((f k).value w) := by
  obtain ⟨e₁, hF⟩ := tag_eq_tag hF
  obtain ⟨e₂, hC⟩ := tag_eq_tag hC
  by_cases hjk : j = k
  · subst hjk
    rw [(h.2 j).determined z w hz hw e₁ e₂]
  have a₁ := hF.resolve_left hjk
  have a₂ := hC.resolve_left hjk
  -- the two kinds of named slots
  have named : ∀ i (y : (X i).Dart), IsOver (X i) y → (f i).face y ∈ A → (f i).circle y ∈ A →
      ((f i).face y = 0 ∧ (f i).value y = K.above i ∧ (f i).circle y = K.lead i) ∨
      ((f i).face y = 1 ∧ (f i).value y = K.below (i - 1) ∧ (f i).circle y = K.lead (i - 1)) ∨
      ∃ l, (f i).face y = RowKinds.face l ∧ (f i).value y = K.mid l := by
    intro i y hy hf hc
    rcases (h.2 i).overLabels y hy with e | e | e | e
    · exact absurd hf (Finset.disjoint_left.1 (h.2 i).disjoint e)
    · exact absurd hc (Finset.disjoint_left.1 (h.2 i).disjoint e)
    all_goals
      cases hp : K.pos i <;> simp [hp, RowKinds.boundary] at e
    exacts [.inr (.inr ⟨_, e.1, e.2.2⟩), .inl ⟨e.1, e.2.2, e.2.1⟩,
      .inr (.inr ⟨_, e.1, e.2.2⟩), .inr (.inl ⟨e.1, e.2.2, e.2.1⟩)]
  have hA := h.1
  rcases named j z hz a₁ a₂ with ⟨f₁, g₁, c₁⟩ | ⟨f₁, g₁, c₁⟩ | ⟨l, f₁, g₁⟩ <;>
    rcases named k w hw (e₁ ▸ a₁) (e₂ ▸ a₂) with ⟨f₂, g₂, c₂⟩ | ⟨f₂, g₂, c₂⟩ | ⟨m, f₂, g₂⟩
  any_goals (exfalso; simp only [RowKinds.face] at *; omega)
  · have hr : K.lead j = K.lead k := Fin.ext (by rw [← c₁, e₂, c₂])
    rw [g₁, g₂, (K.congr_lead hr).1, tag, tag, if_pos (hA k _ (by simp)),
      if_pos (hA k _ (by simp))]
  · have hr : K.lead (j - 1) = K.lead (k - 1) := Fin.ext (by rw [← c₁, e₂, c₂])
    rw [g₁, g₂, (K.congr_lead hr).2, tag, tag, if_pos (hA (k - 1) _ (by simp)),
      if_pos (hA (k - 1) _ (by simp))]
  · obtain rfl : l = m := Fin.ext (by simp only [RowKinds.face] at f₁ f₂; omega)
    rw [g₁, g₂, tag, tag, if_pos (hA l _ (by simp)), if_pos (hA l _ (by simp))]

variable (W : RowCode D X) (hX : ∀ k, IsLinked (X k))
include hX

/-- The circle labels agree at the joins. -/
theorem IsPieces.glue_circle (k : Fin (n + 1)) (d : (X k).Dart) :
    W.glue A (fun k => (f k).circle) (W.dartSlot hX k d) = tag A k ((f k).circle d) := by
  refine W.glue_dartSlot hX A _ (fun k z z' hz => ?_) k d
  obtain ⟨-, -, r₁, r₂⟩ := h.right k
  obtain ⟨-, -, l₁, l₂⟩ := h.left (k + 1)
  rw [add_sub_cancel_right] at l₁ l₂
  have hA : (K.lead k : ℕ) ∈ A := h.1 k _ (by simp)
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [(h.2 k).valid.circle_edge, (h.2 (k + 1)).valid.circle_edge, r₁, r₂, l₁, l₂, hA]

/-- The face labels agree at the joins. -/
theorem IsPieces.glue_face (k : Fin (n + 1)) (d : (X k).Dart) :
    W.glue A (fun k => (f k).face) (W.dartSlot hX k d) = tag A k ((f k).face d) := by
  refine W.glue_dartSlot hX A _ (fun k z z' hz => ?_) k d
  obtain ⟨⟨r₁, r₂, r₃, r₄⟩, -, -⟩ := h.right k
  obtain ⟨⟨l₁, l₂, l₃, l₄⟩, -, -⟩ := h.left (k + 1)
  rw [add_sub_cancel_right] at l₂ l₃
  have hA := h.1 k
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [r₁, r₂, r₃, r₄, l₁, l₂, l₃, l₄] <;>
    exact ⟨hA _ (by simp), hA _ (by simp)⟩

/-- The node labels agree at the joins. -/
theorem IsPieces.glue_value (k : Fin (n + 1)) (d : (X k).Dart) :
    W.glue A (fun k => (f k).value) (W.dartSlot hX k d) = tag A k ((f k).value d) := by
  refine W.glue_dartSlot hX A _ (fun k z z' hz => ?_) k d
  obtain ⟨-, ⟨r₁, r₂, r₃, r₄⟩, -⟩ := h.right k
  obtain ⟨-, ⟨l₁, l₂, l₃, l₄⟩, -⟩ := h.left (k + 1)
  rw [add_sub_cancel_right] at l₁ l₂ l₃ l₄
  have hA := h.1 k
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [r₁, r₂, r₃, r₄, l₁, l₂, l₃, l₄] <;>
    exact ⟨hA _ (by simp), hA _ (by simp)⟩

/-- The labels of the upper ball of the code. -/
def IsPieces.colouring :
    UpperColouring D (ℕ ⊕ Fin (n + 1) × ℕ) (ℕ ⊕ Fin (n + 1) × ℕ) (ℕ ⊕ Fin (n + 1) × ℕ) where
  face := W.glue A fun k => (f k).face
  circle := W.glue A fun k => (f k).circle
  value := W.glue A fun k => (f k).value
  face_apply x := by
    obtain ⟨⟨k, c, j⟩, hy⟩ := (W.existsUnique_slotAt (D.edge x)).exists
    have hx : x = W.dartSlot hX k ((X k).edge (slot (X k) c j)) := by
      rw [W.dartSlot_edge hX, W.dartSlot_slot hX, hy, D.edge_edge]
    have hn : facePerm D x = W.dartSlot hX k (slot (X k) c (j - 1)) := by
      rw [W.dartSlot_slot hX, W.slotAt_sub_one, hy]
      rfl
    rw [hn, hx, h.glue_face W hX, h.glue_face W hX, (h.2 k).valid.face_edge]
  circle_edge x := by
    obtain ⟨⟨k, c, j⟩, rfl⟩ := (W.existsUnique_slotAt x).exists
    rw [← W.dartSlot_slot hX, ← W.dartSlot_edge hX, h.glue_circle W hX, h.glue_circle W hX,
      (h.2 k).valid.circle_edge]
  circle_arc x := by
    obtain ⟨⟨k, c, j⟩, rfl⟩ := (W.existsUnique_slotAt x).exists
    rw [W.arcPartner_false_slotAt, W.glue_slotAt, W.glue_slotAt]
    have v := (h.2 k).valid
    rcases slot_cases j with rfl | rfl | rfl | rfl
    exacts [congrArg _ (v.circle_arc c), congrArg _ (v.circle_arc c).symm,
      congrArg _ (v.circle_arc' c), congrArg _ (v.circle_arc' c).symm]
  value_of_not_facesBand x hx := by
    obtain ⟨⟨k, c, j⟩, hy⟩ := (W.existsUnique_slotAt (D.edge x)).exists
    have hx' : x = W.dartSlot hX k ((X k).edge (slot (X k) c j)) := by
      rw [W.dartSlot_edge hX, W.dartSlot_slot hX, hy, D.edge_edge]
    rw [nextSlot_apply, ← hy, W.arcPartner_false_slotAt] at hx ⊢
    rw [W.facesBand_slotAt] at hx
    rw [hx', h.glue_value W hX, ← W.dartSlot_slot hX, h.glue_value W hX]
    have v := (h.2 k).valid
    dsimp only at hx ⊢
    rcases slot_cases j with rfl | rfl | rfl | rfl
    exacts [absurd (.inl rfl) hx, congrArg _ (v.value_edge c).symm, absurd (.inr rfl) hx,
      congrArg _ (v.value_edge' c).symm]
  value_band x hx := by
    obtain ⟨⟨k, c, j⟩, rfl⟩ := (W.existsUnique_slotAt x).exists
    rw [W.facesBand_slotAt] at hx
    rw [W.arcPartner_true_slotAt, W.glue_slotAt, W.glue_slotAt]
    have v := (h.2 k).valid
    rcases hx with rfl | rfl
    exacts [congrArg _ (v.value_band' c), congrArg _ (v.value_band c)]
  value_eq x z hx hz hf hc := by
    obtain ⟨⟨j, c, i⟩, rfl⟩ := (W.existsUnique_slotAt x).exists
    obtain ⟨⟨k, c', i'⟩, rfl⟩ := (W.existsUnique_slotAt z).exists
    rw [W.facesBand_slotAt] at hx hz
    simp only [W.glue_slotAt] at hf hc ⊢
    exact h.over_determined ⟨c, i, hx, rfl⟩ ⟨c', i', hz, rfl⟩ hf hc

/-- Darts on one circle of a tangle are on one circle of the code. -/
theorem IsPieces.circleAt_eq (k : Fin (n + 1)) {u v : (X k).Dart}
    (e : rowCircle (K.pos k) (X k) u v) :
    D.circleAt (W.dartSlot hX k u) = D.circleAt (W.dartSlot hX k v) := by
  have hstep : ∀ i {u v : (X i).Dart}, CircleStep (X i) u v →
      D.circleAt (W.dartSlot hX i u) = D.circleAt (W.dartSlot hX i v) := by
    intro i u v e
    cases e with
    | edge => rw [W.dartSlot_edge hX, circleAt_edge]
    | arc c =>
      rw [W.dartSlot_slot hX, W.dartSlot_slot hX,
        show W.slotAt i c 1 = D.arcPartner false (W.slotAt i c 0) from
          (W.arcPartner_false_slotAt i c 0).symm, circleAt_arcPartner]
    | arc' c =>
      rw [W.dartSlot_slot hX, W.dartSlot_slot hX,
        show W.slotAt i c 3 = D.arcPartner false (W.slotAt i c 2) from
          (W.arcPartner_false_slotAt i c 2).symm, circleAt_arcPartner]
  have hplain : ∀ i {u v : (X i).Dart}, CircleJoined (X i) u v →
      D.circleAt (W.dartSlot hX i u) = D.circleAt (W.dartSlot hX i v) := fun i u v e => by
    induction e with
    | rel a b e => exact hstep i e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  have hleft : ∀ i {z z' : Fin 2 ⊕ Fin 2}, (z = endNE ∧ z' = endNW ∨ z = endSE ∧ z' = endSW) →
      D.circleAt (W.dartSlot hX i (inr z')) = D.circleAt (W.dartSlot hX (i - 1) (inr z)) := by
    intro i z z' hz
    have := W.dartSlot_next hX (i - 1) hz
    rw [sub_add_cancel] at this
    rw [← this, W.dartSlot_edge hX, circleAt_edge]
  -- the two right ends of every tangle
  have hright : ∀ i, D.circleAt (W.dartSlot hX i (inr endNE)) =
      D.circleAt (W.dartSlot hX i (inr endSE)) := by
    intro i
    induction i using back_induction K.exists_pos with
    | base i hi =>
      have := (h.2 i).circle_round.2
      rw [hi] at this
      exact (hplain i this).symm
    | step i hi ih =>
      have := (h.2 i).circle_round
      rw [Bool.eq_false_iff.2 hi] at this
      obtain ⟨a, b⟩ := this
      calc _ = D.circleAt (W.dartSlot hX i (inr endNW)) := hplain i b
        _ = D.circleAt (W.dartSlot hX (i - 1) (inr endSE)) :=
          (hleft i (.inl ⟨rfl, rfl⟩)).trans ih
        _ = D.circleAt (W.dartSlot hX i (inr endSW)) := (hleft i (.inr ⟨rfl, rfl⟩)).symm
        _ = _ := hplain i a
  cases hp : K.pos k <;> rw [hp] at e
  · suffices ∀ u v, TiedJoined (X k) (ends false) u v →
        D.circleAt (W.dartSlot hX k u) = D.circleAt (W.dartSlot hX k v) from this u v e
    intro u v e
    induction e with
    | rel a b e =>
      rcases e with e | ⟨rfl, rfl⟩
      · exact hstep k e
      · exact ((hleft k (.inr ⟨rfl, rfl⟩)).trans (hright _).symm).trans
          (hleft k (.inl ⟨rfl, rfl⟩)).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  · exact hplain k e

/-- Joined darts of one tangle are joined in the code. -/
theorem IsPieces.strandJoined {k : Fin (n + 1)} {u v : (X k).Dart}
    (e : Joined (f k) (Fr k) (rowCircle (K.pos k) (X k)) u v) :
    StrandJoined D (W.dartSlot hX k u) (W.dartSlot hX k v) := by
  induction e with
  | rel a b e =>
    cases e with
    | edge => rw [W.dartSlot_edge hX]; exact .rel _ _ (.edge _)
    | straightOn c =>
      rw [W.dartSlot_slot hX, W.dartSlot_slot hX,
        show (3 : ZMod 4) = 1 + 2 by decide, W.slotAt_add_two]
      exact .rel _ _ (.straightOn _ ((W.facesBand_slotAt k c 1).2 (.inl rfl)))
    | @bigon c j c' j' hb =>
      let g : Slot D := ⟨W.slotAt k c j, (W.facesBand_slotAt k c j).2 hb.isOver⟩
      let g' : Slot D := ⟨W.slotAt k c' j', (W.facesBand_slotAt k c' j').2 hb.isOver'⟩
      have hlo : ∀ x : Slot D, lo D (faceWalk D x) = D.circleAt (D.arcPartner true x.1) := fun x =>
        (circleAt_eq_of_side_eq (side_faceWalk x)).trans (circleAt_acrossBand x.1)
      have hc : ∀ {a : Fin (X k).numCrossings} {i : ZMod 4} {b : Fin (X k).numCrossings}
          {i' : ZMod 4}, rowCircle (K.pos k) (X k) (slot (X k) a i) (slot (X k) b i') →
            D.circleAt (W.slotAt k a i) = D.circleAt (W.slotAt k b i') := fun e => by
        simpa only [W.dartSlot_slot hX] using h.circleAt_eq W hX k e
      have hsame : (facePerm D).SameCycle g.1 g'.1 := by
        suffices ∀ a b, FaceJoined (X k) a b →
            (facePerm D).SameCycle (W.dartSlot hX k a) (W.dartSlot hX k b) by
          simpa only [W.dartSlot_slot hX] using this _ _ hb.face_joined
        intro a b e
        induction e with
        | rel a b e =>
          cases e with
          | turn c j =>
            have : facePerm D (W.dartSlot hX k ((X k).edge (slot (X k) c j))) =
                W.dartSlot hX k (slot (X k) c (j - 1)) := by
              rw [W.dartSlot_edge hX, W.dartSlot_slot hX, W.dartSlot_slot hX, W.slotAt_sub_one]
              simp only [facePerm, Equiv.trans_apply, D.edge_edge]
              rfl
            rw [← this]
            exact sameCycle_apply_right.2 SameCycle.rfl
        | refl => exact SameCycle.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ i j => exact i.trans j
      have hb' : BigonPartner D g g' := by
        refine ⟨(sameCycle_faceWalk_iff g g').2 hsame, ?_, ?_, fun w hw hlw => ?_⟩
        · rw [hlo, W.arcPartner_true_slotAt]
          exact hc hb.circle_joined
        · rw [hlo, W.arcPartner_true_slotAt]
          exact hc hb.circle_joined'
        · obtain ⟨⟨i, a, l⟩, hwa⟩ := (W.existsUnique_slotAt w.1).exists
          have hl : l = 1 ∨ l = 3 := (W.facesBand_slotAt i a l).1 (hwa ▸ w.2)
          let col := h.colouring W hX
          have hF : col.face w.1 = col.face g'.1 :=
            (col.face_eq_of_sameCycle ((sameCycle_faceWalk_iff g w).1 hw)).symm.trans
              (col.face_eq_of_sameCycle hsame)
          have hC : col.circle w.1 = col.circle g'.1 := col.circle_eq_of_circleAt_eq hlw
          simp only [col, g', IsPieces.colouring, ← hwa, W.glue_slotAt] at hF hC
          obtain ⟨e₁, hF⟩ := tag_eq_tag hF
          obtain ⟨e₂, hC⟩ := tag_eq_tag hC
          obtain rfl : i = k := by
            by_contra hik
            have hdis := Finset.disjoint_left.1 (h.2 k).disjoint
            rcases hb.mem with m | m
            exacts [hdis m (e₁ ▸ hF.resolve_left hik), hdis m (e₂ ▸ hC.resolve_left hik)]
          have := congrArg (W.dartSlot hX i) (hb.unique _ ⟨a, l, hl, rfl⟩ e₁ e₂)
          rw [W.dartSlot_slot hX, W.dartSlot_slot hX] at this
          exact Subtype.ext (hwa.symm.trans this)
      rw [show W.dartSlot hX k (slot (X k) c (3 - j)) = D.arcPartner true g.1 by
          rw [W.dartSlot_slot hX, W.arcPartner_true_slotAt],
        show W.dartSlot hX k (slot (X k) c' (3 - j')) = D.arcPartner true g'.1 by
          rw [W.dartSlot_slot hX, W.arcPartner_true_slotAt]]
      exact .rel _ _ (.bigon hb')
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

/-- Upper and lower joins with one face node are joined. -/
theorem IsPieces.joined_of_mid_eq {j k : Fin (n + 1)} (e : K.mid j = K.mid k) :
    StrandJoined D (W.dartSlot hX j (inr endNE)) (W.dartSlot hX k (inr endNE)) ∧
      StrandJoined D (W.dartSlot hX j (inr endSE)) (W.dartSlot hX k (inr endSE)) := by
  have key : ∀ i, StrandJoined D (W.dartSlot hX i (inr endNE))
        (W.dartSlot hX (back K.sep i) (inr endNE)) ∧
      StrandJoined D (W.dartSlot hX i (inr endSE))
        (W.dartSlot hX (back K.sep i) (inr endSE)) := by
    intro i
    induction i using back_induction K.exists_sep with
    | base i hi => rw [back_of_apply K.exists_sep hi]; exact ⟨.refl _, .refl _⟩
    | step i hi ih =>
      rw [(ago_of_not_apply K.exists_sep hi).1]
      obtain ⟨ha, hb⟩ := K.congr_lead (K.lead_of_not_pos (k := i) fun hp =>
        hi (by simp [RowKinds.sep, hp]))
      have hm := K.mid_of_not_sep hi
      obtain ⟨-, ⟨r₁, r₂, r₃, r₄⟩, -⟩ := h.right i
      obtain ⟨-, ⟨l₁, l₂, l₃, l₄⟩, -⟩ := h.left i
      have step : ∀ {z z' : Fin 2 ⊕ Fin 2}, (z = endNE ∧ z' = endNW ∨ z = endSE ∧ z' = endSW) →
          (f i).pair (inr z) = (f i).pair (inr z') →
            StrandJoined D (W.dartSlot hX i (inr z)) (W.dartSlot hX (i - 1) (inr z)) := by
        intro z z' hz hp
        have hn := W.dartSlot_next hX (i - 1) hz
        rw [sub_add_cancel, W.dartSlot_edge hX] at hn
        refine (h.strandJoined W hX ((h.2 i).joined _ _ hp)).trans _ _ _ ?_
        rw [← hn]
        exact .symm _ _ (.rel _ _ (.edge _))
      refine ⟨(step (.inl ⟨rfl, rfl⟩) ?_).trans _ _ _ ih.1,
        (step (.inr ⟨rfl, rfl⟩) ?_).trans _ _ _ ih.2⟩ <;>
        simp [Labels.pair, r₁, r₂, r₃, r₄, l₁, l₂, l₃, l₄, hm, ← ha, ← hb, Sym2.eq_swap]
  obtain ⟨j₁, j₂⟩ := key j
  obtain ⟨k₁, k₂⟩ := key k
  rw [Fin.ext e] at j₁ j₂
  exact ⟨j₁.trans _ _ _ (k₁.symm _ _), j₂.trans _ _ _ (k₂.symm _ _)⟩

/-- Two joins with one pair of nodes are joined. -/
theorem IsPieces.joined_of_join_eq {j k : Fin (n + 1)} {z w : Fin 2 ⊕ Fin 2}
    (hz : z = endNE ∨ z = endSE) (hw : w = endNE ∨ w = endSE)
    (e : (f j).pair (inr z) = (f k).pair (inr w)) :
    StrandJoined D (W.dartSlot hX j (inr z)) (W.dartSlot hX k (inr w)) := by
  have hpair : ∀ i, (f i).pair (inr endNE) = K.top i ∧ (f i).pair (inr endSE) = K.bottom i := by
    intro i
    obtain ⟨-, ⟨r₁, r₂, r₃, r₄⟩, -⟩ := h.right i
    exact ⟨by simp [Labels.pair, RowKinds.top, r₁, r₂, Sym2.eq_swap],
      by simp [Labels.pair, RowKinds.bottom, r₃, r₄]⟩
  have cross : ∀ {a b}, K.top a = K.bottom b →
      StrandJoined D (W.dartSlot hX a (inr endNE)) (W.dartSlot hX b (inr endSE)) := by
    intro a b e
    obtain ⟨q, hq, hpar, ha, hb⟩ := K.top_eq_bottom e
    refine ((h.joined_of_mid_eq W hX ha).1.trans _ _ _ ?_).trans _ _ _
      ((h.joined_of_mid_eq W hX hb).2.symm _ _)
    obtain ⟨-, ⟨l₁, l₂, l₃, l₄⟩, -⟩ := h.left q
    have hj : (f q).pair (inr endNE) = (f q).pair (inr endSW) := by
      rw [(hpair q).1, K.top_eq_bottom_of_par hq hpar]
      simp [Labels.pair, RowKinds.bottom, l₃, l₄, Sym2.eq_swap]
    have hn := W.dartSlot_next hX (q - 1) (z := endSE) (z' := endSW) (.inr ⟨rfl, rfl⟩)
    rw [sub_add_cancel, W.dartSlot_edge hX] at hn
    refine (h.strandJoined W hX ((h.2 q).joined _ _ hj)).trans _ _ _ ?_
    rw [← hn]
    exact .symm _ _ (.rel _ _ (.edge _))
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp only [(hpair j).1, (hpair j).2, (hpair k).1, (hpair k).2] at e
  exacts [(h.joined_of_mid_eq W hX (K.top_eq_top e)).1, cross e, (cross e.symm).symm _ _,
    (h.joined_of_mid_eq W hX (K.bottom_eq_bottom e)).2]

/-- A dart with an outside pair is joined to a join with that pair, or has the further pair. -/
theorem IsPieces.anchor (k : Fin (n + 1)) {d : (X k).Dart}
    (hd : (f k).value d ∈ A ∧ (f k).value ((X k).edge d) ∈ A) :
    (f k).pair d = K.middle k ∨ ∃ j z, (z = endNE ∨ z = endSE) ∧
      (f k).pair d = (f j).pair (inr z) ∧
        StrandJoined D (W.dartSlot hX k d) (W.dartSlot hX j (inr z)) := by
  have hdis := Finset.disjoint_left.1 (h.2 k).disjoint
  rcases h.pair_cases k d with ⟨z, hz, e⟩ | e | e | e
  · right
    have hj := h.strandJoined W hX ((h.2 k).joined _ _ e)
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨k, _, .inl rfl, e, hj⟩
    · exact ⟨k, _, .inr rfl, e, hj⟩
    all_goals
      obtain ⟨-, ⟨r₁, r₂, r₃, r₄⟩, -⟩ := h.right (k - 1)
      obtain ⟨-, ⟨l₁, l₂, l₃, l₄⟩, -⟩ := h.left k
    · refine ⟨k - 1, endNE, .inl rfl, e.trans (by simp [Labels.pair, r₁, r₂, l₁, l₂, Sym2.eq_swap]),
        hj.trans _ _ _ ?_⟩
      have hn := W.dartSlot_next hX (k - 1) (z := endNE) (z' := endNW) (.inl ⟨rfl, rfl⟩)
      rw [sub_add_cancel, W.dartSlot_edge hX] at hn
      rw [← hn]
      exact .symm _ _ (.rel _ _ (.edge _))
    · refine ⟨k - 1, endSE, .inr rfl, e.trans (by simp [Labels.pair, r₃, r₄, l₃, l₄, Sym2.eq_swap]),
        hj.trans _ _ _ ?_⟩
      have hn := W.dartSlot_next hX (k - 1) (z := endSE) (z' := endSW) (.inr ⟨rfl, rfl⟩)
      rw [sub_add_cancel, W.dartSlot_edge hX] at hn
      rw [← hn]
      exact .symm _ _ (.rel _ _ (.edge _))
  · exact .inl e
  · exact absurd hd.1 (hdis e)
  · exact absurd hd.2 (hdis e)

include W in
/-- **The strips of a closed row of pieces are joined.** -/
theorem hasJoinedStrips_of_pieces : HasJoinedStrips D := by
  refine (h.colouring W hX).hasJoinedStrips fun g g' e => ?_
  have hdart : ∀ x, ∃ k d, x = W.dartSlot hX k d := fun x => by
    obtain ⟨⟨k, c, i⟩, rfl⟩ := (W.existsUnique_slotAt x).exists
    exact ⟨k, _, (W.dartSlot_slot hX k c i).symm⟩
  obtain ⟨j, d, hd⟩ := hdart (D.arcPartner true g.1)
  obtain ⟨k, d', hd'⟩ := hdart (D.arcPartner true g'.1)
  rw [hd, hd', ← W.dartSlot_edge hX, ← W.dartSlot_edge hX] at e
  simp only [IsPieces.colouring, h.glue_value W hX] at e
  rw [hd, hd']
  -- the same labels, and in one tangle or all in common
  obtain ⟨hp, hin⟩ : (f j).pair d = (f k).pair d' ∧ (j = k ∨
      ((f j).value d ∈ A ∧ (f j).value ((X j).edge d) ∈ A)) := by
    rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> obtain ⟨v₁, a₁⟩ := tag_eq_tag e₁ <;>
      obtain ⟨v₂, a₂⟩ := tag_eq_tag e₂ <;>
      refine ⟨by simp [Labels.pair, v₁, v₂, Sym2.eq_swap], ?_⟩ <;>
      by_cases hjk : j = k <;>
      first
        | exact .inl hjk
        | exact .inr ⟨a₁.resolve_left hjk, a₂.resolve_left hjk⟩
  by_cases hjk : j = k
  · subst hjk
    exact h.strandJoined W hX ((h.2 j).joined _ _ hp)
  obtain ⟨hA₁, hA₂⟩ := hin.resolve_left hjk
  have hA' : (f k).value d' ∈ A ∧ (f k).value ((X k).edge d') ∈ A := by
    rcases Sym2.eq_iff.1 hp with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    exacts [⟨e₁ ▸ hA₁, e₂ ▸ hA₂⟩, ⟨e₂ ▸ hA₂, e₁ ▸ hA₁⟩]
  have hmid : ∀ {i} {u : (X i).Dart}, (f i).pair u = K.middle i → ¬(K.middle i).IsDiag :=
    fun {i} {u} e hdiag => (h.2 i).ne u (by
      rw [← e] at hdiag
      simpa [Labels.pair] using hdiag)
  have hend : ∀ {i} {z : Fin 2 ⊕ Fin 2}, (z = endNE ∨ z = endSE) →
      (f i).pair (inr z) = K.top i ∨ (f i).pair (inr z) = K.bottom i := by
    intro i z hz
    obtain ⟨-, ⟨r₁, r₂, r₃, r₄⟩, -⟩ := h.right i
    rcases hz with rfl | rfl
    · exact .inl (by simp [Labels.pair, RowKinds.top, r₁, r₂, Sym2.eq_swap])
    · exact .inr (by simp [Labels.pair, RowKinds.bottom, r₃, r₄])
  rcases h.anchor W hX j ⟨hA₁, hA₂⟩ with a | ⟨u, z, hz, a, ja⟩ <;>
    rcases h.anchor W hX k hA' with b | ⟨v, w, hw, b, jb⟩
  · exact absurd (K.eq_of_middle_eq (hmid b) (a.symm.trans (hp.trans b))) hjk
  · rcases hend (i := v) hw with c | c
    exacts [absurd (a.symm.trans (hp.trans (b.trans c))) (K.middle_ne (hmid a) v).1,
      absurd (a.symm.trans (hp.trans (b.trans c))) (K.middle_ne (hmid a) v).2]
  · rcases hend (i := u) hz with c | c
    exacts [absurd (b.symm.trans (hp.symm.trans (a.trans c))) (K.middle_ne (hmid b) u).1,
      absurd (b.symm.trans (hp.symm.trans (a.trans c))) (K.middle_ne (hmid b) u).2]
  · exact (ja.trans _ _ _ (h.joined_of_join_eq W hX hz hw (a.symm.trans (hp.trans b)))).trans _ _ _
      (jb.symm _ _)

end SkeinStructure.Guts.UpperTangle
