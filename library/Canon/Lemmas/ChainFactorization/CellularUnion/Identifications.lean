import Canon.Lemmas.ChainFactorization.CellularUnion.Symmetry

/-!
# Identifications of boundaries

Identifications of boundaries compose, and those of unions satisfy the equations of a symmetric
monoidal structure.  Relabelling cells along them is functorial and acts on chains.

## Main statements

* `ChainFactorization.BoundaryIso.assoc_pentagon`, `BoundaryIso.swap_hexagon`: the coherence
  equations of the identifications of unions.
* `ChainFactorization.CellList.reindex_reindex`: relabelling twice is relabelling once.
-/

universe w u

namespace ChainFactorization

variable {L : Type u}

namespace BoundaryIso

variable {α β γ δ α' β' : OpenClosedBoundary L}

/-- Two identifications with the same bijections agree. -/
theorem ext_apply {e f : BoundaryIso α β} (h : ∀ c, (e.closed c).val = (f.closed c).val)
    (h' : ∀ o, (e.intervals o).val = (f.intervals o).val) : e = f := by
  obtain ⟨ec, ei, _, _⟩ := e
  obtain ⟨fc, fi, _, _⟩ := f
  obtain rfl : ec = fc := Equiv.ext fun c => Fin.ext (h c)
  obtain rfl : ei = fi := Equiv.ext fun o => Fin.ext (h' o)
  rfl

theorem refl_trans (e : BoundaryIso α β) : (refl α).trans e = e :=
  ext_apply (fun _ => rfl) fun _ => rfl

theorem trans_refl (e : BoundaryIso α β) : e.trans (refl β) = e :=
  ext_apply (fun _ => rfl) fun _ => rfl

theorem trans_assoc (e : BoundaryIso α β) (f : BoundaryIso β γ) (g : BoundaryIso γ δ) :
    (e.trans f).trans g = e.trans (f.trans g) :=
  ext_apply (fun _ => rfl) fun _ => rfl

theorem symm_refl : (refl α).symm = refl α := ext_apply (fun _ => rfl) fun _ => rfl

theorem self_trans_symm (e : BoundaryIso α β) : e.trans e.symm = refl α :=
  ext_apply (fun c => congrArg Fin.val (e.closed.symm_apply_apply c))
    fun o => congrArg Fin.val (e.intervals.symm_apply_apply o)

theorem symm_trans_self (e : BoundaryIso α β) : e.symm.trans e = refl β :=
  ext_apply (fun c => congrArg Fin.val (e.closed.apply_symm_apply c))
    fun o => congrArg Fin.val (e.intervals.apply_symm_apply o)

/-- The value of a union of identifications at an open boundary. -/
theorem union_intervals_val (e : BoundaryIso α α') (e' : BoundaryIso β β')
    (o : Fin (α.union β).numOpen) :
    ((union e e').intervals o).val = if h : o.val < α.numOpen then (e.intervals ⟨o.val, h⟩).val
      else α'.numOpen + (e'.intervals ⟨o.val - α.numOpen, by
        have : o.val < α.numOpen + β.numOpen := o.isLt
        omega⟩).val := by
  induction o using Fin.addCases with
  | left i =>
    rw [union_intervals_castAdd, Fin.val_castAdd,
      dif_pos (show (Fin.castAdd _ i).val < _ from i.isLt)]
    rfl
  | right i =>
    rw [union_intervals_natAdd, Fin.val_natAdd, dif_neg (by simp)]
    simp

/-- The value of a union of identifications at a closed boundary. -/
theorem union_closed_val (e : BoundaryIso α α') (e' : BoundaryIso β β')
    (c : Fin (α.union β).numClosed) :
    ((union e e').closed c).val = if h : c.val < α.numClosed then (e.closed ⟨c.val, h⟩).val
      else α'.numClosed + (e'.closed ⟨c.val - α.numClosed, by
        have : c.val < α.numClosed + β.numClosed := c.isLt
        omega⟩).val := by
  induction c using Fin.addCases with
  | left i =>
    rw [union_closed_castAdd, Fin.val_castAdd, dif_pos (show (Fin.castAdd _ i).val < _ from i.isLt)]
    rfl
  | right i =>
    rw [union_closed_natAdd, Fin.val_natAdd, dif_neg (by simp)]
    simp

/-- The value of the exchange at an open boundary. -/
theorem swap_intervals_val (o : Fin (α.union β).numOpen) :
    ((swap α β).intervals o).val =
      if o.val < α.numOpen then β.numOpen + o.val else o.val - α.numOpen := by
  induction o using Fin.addCases with
  | left i =>
    rw [show (swap α β).intervals (Fin.castAdd _ i) = Fin.natAdd _ i from
      finAddFlip_apply_castAdd i β.numOpen, Fin.val_natAdd,
      if_pos (show (Fin.castAdd _ i).val < _ from i.isLt), Fin.val_castAdd]
  | right i =>
    rw [show (swap α β).intervals (Fin.natAdd _ i) = Fin.castAdd _ i from
      finAddFlip_apply_natAdd i α.numOpen, Fin.val_castAdd, if_neg (by simp)]
    simp

/-- The value of the exchange at a closed boundary. -/
theorem swap_closed_val (c : Fin (α.union β).numClosed) :
    ((swap α β).closed c).val =
      if c.val < α.numClosed then β.numClosed + c.val else c.val - α.numClosed := by
  induction c using Fin.addCases with
  | left i =>
    rw [show (swap α β).closed (Fin.castAdd _ i) = Fin.natAdd _ i from
      finAddFlip_apply_castAdd i β.numClosed, Fin.val_natAdd,
      if_pos (show (Fin.castAdd _ i).val < _ from i.isLt), Fin.val_castAdd]
  | right i =>
    rw [show (swap α β).closed (Fin.natAdd _ i) = Fin.castAdd _ i from
      finAddFlip_apply_natAdd i α.numClosed, Fin.val_castAdd, if_neg (by simp)]
    simp

/-- Rebracketing does not change the position of an open boundary. -/
theorem assoc_intervals_val (o : Fin ((α.union β).union γ).numOpen) :
    ((assoc α β γ).intervals o).val = o.val := rfl

/-- Rebracketing does not change the position of a closed boundary. -/
theorem assoc_closed_val (c : Fin ((α.union β).union γ).numClosed) :
    ((assoc α β γ).closed c).val = c.val := rfl

theorem union_refl_refl : (refl α).union (refl β) = refl (α.union β) := by
  refine ext_apply (fun c => ?_) fun o => ?_
  · rw [union_closed_val]
    split <;> simp [refl]
    omega
  · rw [union_intervals_val]
    split <;> simp [refl]
    omega

/-- The two ways of rebracketing a fourfold union agree. -/
theorem assoc_pentagon : (((assoc α β γ).union (refl δ)).trans (assoc α (β.union γ) δ)).trans
    ((refl α).union (assoc β γ δ)) = (assoc (α.union β) γ δ).trans (assoc α β (γ.union δ)) := by
  refine ext_apply (fun c => ?_) fun o => ?_ <;>
    simp only [trans, Equiv.trans_apply, union_closed_val, union_intervals_val, refl,
      assoc_closed_val, assoc_intervals_val, Equiv.refl_apply] <;>
    split_ifs <;> simp [OpenClosedBoundary.union] at * <;> omega

/-- The two ways of moving the first part of a threefold union to the end agree. -/
theorem swap_hexagon : ((assoc α β γ).trans (swap α (β.union γ))).trans (assoc β γ α) =
    (((swap α β).union (refl γ)).trans (assoc β α γ)).trans ((refl β).union (swap α γ)) := by
  refine ext_apply (fun c => ?_) fun o => ?_
  · simp only [trans, Equiv.trans_apply, union_closed_val, refl, swap_closed_val,
      assoc_closed_val, Equiv.refl_apply]
    simp only [OpenClosedBoundary.union]
    have : c.val < α.numClosed + β.numClosed + γ.numClosed := c.isLt
    by_cases h₁ : c.val < α.numClosed <;>
      by_cases h₂ : c.val < α.numClosed + β.numClosed <;>
      simp [h₁, h₂] <;> (repeat' split) <;> omega
  · simp only [trans, Equiv.trans_apply, union_intervals_val, refl, swap_intervals_val,
      assoc_intervals_val, Equiv.refl_apply]
    simp only [OpenClosedBoundary.union]
    have : o.val < α.numOpen + β.numOpen + γ.numOpen := o.isLt
    by_cases h₁ : o.val < α.numOpen <;>
      by_cases h₂ : o.val < α.numOpen + β.numOpen <;>
      simp [h₁, h₂] <;> (repeat' split) <;> omega

theorem swap_trans_swap : (swap α β).trans (swap β α) = refl (α.union β) := by
  refine ext_apply (fun c => ?_) fun o => ?_
  · have : c.val < α.numClosed + β.numClosed := c.isLt
    simp only [trans, refl, Equiv.trans_apply, swap_closed_val, Equiv.refl_apply]
    split_ifs <;> omega
  · have : o.val < α.numOpen + β.numOpen := o.isLt
    simp only [trans, refl, Equiv.trans_apply, swap_intervals_val, Equiv.refl_apply]
    split_ifs <;> omega

end BoundaryIso

namespace CellList

variable {α β α' β' α'' β'' : OpenClosedBoundary L}

/-- Relabelling twice is relabelling once. -/
theorem reindex_reindex (e : BoundaryIso α α') (f : BoundaryIso β β') (e' : BoundaryIso α' α'')
    (f' : BoundaryIso β' β'') (l : CellList α β) :
    (l.reindex e f).reindex e' f' = l.reindex (e.trans e') (f.trans f') := by
  rw [reindex, reindex, reindex, List.map_map]
  exact List.map_congr_left fun x _ => CellItem.transport_transport _ _ _ _ _ _ _ _ _ _ x

theorem reindex_refl (l : CellList α β) :
    l.reindex (BoundaryIso.refl α) (BoundaryIso.refl β) = l := by
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id l)
  cases x <;> simp [CellItem.transport, BoundaryIso.refl]

variable {K : Type w} [CommRing K] {d : ℤ}

/-- An equation between chains of cells is kept by relabelling. -/
theorem chainClass_reindex_congr (e : BoundaryIso α α') (f : BoundaryIso β β') {l l' : CellList α β}
    {c : K} (h : chainClass K d l = c • chainClass K d l') :
    chainClass K d (l.reindex e f) = c • chainClass K d (l'.reindex e f) := by
  have key : ∀ x : CellList α β, liftChains _ (respectsRelations_reindex (K := K) (d := d) e f)
      (chainClass K d x) = chainClass K d (x.reindex e f) := fun x => by
    by_cases hx : x.IsNodal
    · exact liftChains_chainClass _ hx
    · rw [chainClass_eq_zero hx, map_zero,
        chainClass_eq_zero ((isNodal_reindex_iff e f x).not.2 hx)]
  rw [← key, ← key, h, map_smul]

end CellList

end ChainFactorization
