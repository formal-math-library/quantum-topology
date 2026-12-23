/-
The writhe of the three diagrams of a skein triple.
-/
import Canon.Diagram.Skein

/-!
# The writhe of the diagrams of a skein triple

Changing a crossing changes its sign and no other; smoothing a crossing keeps the signs of the
other crossings.  Hence, for a skein triple `(L₊, L₋, L₀)`, the writhe of `L₋` is the writhe of
`L₊` minus `2`, and the writhe of `L₀` is the writhe of `L₊` minus `1`.
-/

namespace Diagram

namespace PD

/-- The label of the dart `1` of a crossing after a crossing change. -/
theorem oddOver_crossingChange (D : PD) (c c' : D.Crossing) :
    (D.crossingChange c).oddOver c' = if c' = c then !D.oddOver c' else D.oddOver c' :=
  rfl

/-- A crossing change reverses the sign of the crossing that is changed. -/
theorem sign_crossingChange_self (D : PD) (o : D.Orientation) (c : D.Crossing) :
    (D.crossingChange c).sign (o.crossingChange c) c = -D.sign o c := by
  have key : ∀ p q : Bool, (if (p != !q) = true then (1 : ℤ) else -1)
      = -(if (p != q) = true then (1 : ℤ) else -1) := by decide
  have h : (D.crossingChange c).oddOver c = !D.oddOver c := by
    rw [oddOver_crossingChange, if_pos rfl]
  unfold sign
  rw [h]
  exact key _ _

/-- A crossing change keeps the signs of the other crossings. -/
theorem sign_crossingChange_of_ne (D : PD) (o : D.Orientation) {c c' : D.Crossing}
    (h : c' ≠ c) : (D.crossingChange c).sign (o.crossingChange c) c' = D.sign o c' := by
  have h' : (D.crossingChange c).oddOver c' = D.oddOver c' := by
    rw [oddOver_crossingChange, if_neg h]
  unfold sign
  rw [h']
  rfl

/-- A crossing change lowers the writhe by twice the sign of the crossing. -/
theorem writhe_crossingChange (D : PD) (o : D.Orientation) (c : D.Crossing) :
    (D.crossingChange c).writhe (o.crossingChange c) = D.writhe o - 2 * D.sign o c := by
  unfold writhe
  have h1 : ∑ c' : D.Crossing, (D.crossingChange c).sign (o.crossingChange c) c'
      = (D.crossingChange c).sign (o.crossingChange c) c
        + ∑ c' ∈ Finset.univ.erase c, (D.crossingChange c).sign (o.crossingChange c) c' :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)).symm
  have h2 : ∑ c' : D.Crossing, D.sign o c'
      = D.sign o c + ∑ c' ∈ Finset.univ.erase c, D.sign o c' :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)).symm
  have h3 : ∑ c' ∈ Finset.univ.erase c, (D.crossingChange c).sign (o.crossingChange c) c'
      = ∑ c' ∈ Finset.univ.erase c, D.sign o c' :=
    Finset.sum_congr rfl fun c' hc' =>
      D.sign_crossingChange_of_ne o (Finset.ne_of_mem_erase hc')
  show ∑ c' : D.Crossing, (D.crossingChange c).sign (o.crossingChange c) c' = _
  rw [h1, h2, h3, sign_crossingChange_self]
  ring

/-- The crossings other than `c`, listed by `skip c`, are all the crossings but `c`. -/
theorem sum_skip {n : ℕ} {M : Type*} [AddCommMonoid M] (c : Fin n) (f : Fin n → M) :
    f c + ∑ x : Fin (n - 1), f (skip c x) = ∑ j : Fin n, f j := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ c)]
  congr 1
  refine Finset.sum_bij (fun x _ => skip c x) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_erase.mpr ⟨skip_ne c x, Finset.mem_univ _⟩
  · intro x _ y _ h
    exact skip_injective c h
  · intro j hj
    exact ⟨unskip c j (Finset.ne_of_mem_erase hj), Finset.mem_univ _, skip_unskip c j _⟩
  · intro x _
    rfl

/-- Smoothing a crossing keeps the signs of the other crossings, for an induced orientation. -/
theorem sign_resolve (D : PD) (o : D.Orientation) (c : D.Crossing) (b : Bool)
    (o' : (D.resolve c b).Orientation) (h : o.IsInduced c b o')
    (x : (D.resolve c b).Crossing) : (D.resolve c b).sign o' x = D.sign o (skip c x) := by
  unfold sign
  rw [h.1 (x, 0), h.1 (x, 1)]
  rfl

/-- Smoothing a crossing lowers the writhe by the sign of the crossing. -/
theorem writhe_resolve (D : PD) (o : D.Orientation) (c : D.Crossing) (b : Bool)
    (o' : (D.resolve c b).Orientation) (h : o.IsInduced c b o') :
    (D.resolve c b).writhe o' = D.writhe o - D.sign o c := by
  have h1 : (D.resolve c b).writhe o' = ∑ x : Fin (D.numCrossings - 1), D.sign o (skip c x) :=
    Finset.sum_congr rfl fun x _ => D.sign_resolve o c b o' h x
  have h2 := sum_skip c (D.sign o)
  rw [h1]
  unfold writhe
  rw [← h2]
  exact eq_sub_iff_add_eq'.2 rfl

/-- In a skein triple `(L₊, L₋, L₀)` the writhe of `L₋` is the writhe of `L₊` minus `2`. -/
theorem IsSkeinTriple.writhe_minus {P M Z : Σ D : PD, D.Orientation} (h : IsSkeinTriple P M Z) :
    M.1.writhe M.2 = P.1.writhe P.2 - 2 := by
  obtain ⟨c, hc, rfl, -⟩ := h
  rw [writhe_crossingChange, hc]
  rfl

/-- In a skein triple `(L₊, L₋, L₀)` the writhe of `L₀` is the writhe of `L₊` minus `1`. -/
theorem IsSkeinTriple.writhe_zero {P M Z : Σ D : PD, D.Orientation} (h : IsSkeinTriple P M Z) :
    Z.1.writhe Z.2 = P.1.writhe P.2 - 1 := by
  obtain ⟨c, hc, -, o', ho', rfl⟩ := h
  rw [writhe_resolve _ _ _ _ _ ho', hc]

end PD

end Diagram
