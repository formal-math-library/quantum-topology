/-
One slot at every line: a weighted grid complex plus a scalar.
-/
import Canon.Lemmas.Dowlin.WeightedMatrix
import Canon.Lemmas.FloerApplications.KhovanovRank.BoxSystem

/-!
# The blocks of one slot

At a tuple of slots the count of a grid with boxes, without parameters, is the weighted boundary
of the grid whose two columns of every box carry the marks as the slot says, plus a scalar
(`FarFloer.KhovanovRank.BoxGrid.totalMatrix_diag`).  Slot `0` has the marks `0`, `1` in the left
column, slot `1` the marks `1`, `2` and slot `2` the marks `1`, `3`.

## Main declarations

* `FarFloer.KhovanovRank.BoxGrid.slotWeight`, `FarFloer.KhovanovRank.BoxGrid.slotScalar`.
* `FarFloer.KhovanovRank.BoxGrid.totalMatrix_diag`.
-/

open Finset Matrix Grid

namespace Grid.LineTransport

variable {n : ℕ} {R : Type*} [CommSemiring R] (L : LineTransport n R R) (p : Fin n)

/-- In commutative coefficients a path is the product of its steps. -/
theorem path_eq_prod (a b : ℤ) : L.path p a b =
    (∏ j, L.up j ^ visits p (Ico a b) j) * ∏ j, L.down j ^ visits p (Ico b a) j := by
  have hU : ∀ m : ℕ, L.upProd p a m = ∏ i ∈ Ico a (a + m), L.up (shift i p) := fun m => by
    induction m with
    | zero => simp [upProd]
    | succ m ih =>
      have e : Ico a (a + ((m + 1 : ℕ) : ℤ)) = insert (a + (m : ℤ)) (Ico a (a + m)) := by
        ext i
        simp
        omega
      rw [upProd, ih, e, prod_insert (by simp), mul_comm]
  have hD : ∀ m : ℕ, L.downProd p a m = ∏ i ∈ Ico (a - m) a, L.down (shift i p) := fun m => by
    induction m with
    | zero => simp [downProd]
    | succ m ih =>
      have e : Ico (a - ((m + 1 : ℕ) : ℤ)) a = insert (a - m - 1) (Ico (a - (m : ℤ)) a) := by
        ext i
        simp
        omega
      rw [downProd, ih, e, prod_insert (by simp), mul_comm]
  rw [← prod_comp_shift, ← prod_comp_shift]
  unfold path
  split_ifs with h
  · rw [hU, show a + ((b - a).toNat : ℤ) = b by omega,
      Ico_eq_empty (a := b) (b := a) (by omega), prod_empty, mul_one]
  · rw [hD, show a - ((a - b).toNat : ℤ) = b by omega,
      Ico_eq_empty (a := a) (b := b) (by omega), prod_empty, one_mul]

/-- **The factor of a rectangle in commutative coefficients**: its cells to the right of the line
count with the steps up, those to the left with the steps down. -/
theorem factor_chain_eq_prod (r : EmptyRectB n) (c : Fin n) :
    L.factor r.rect.chain (r.src c) c = ∏ j, L.up j ^ (r.rect.chain (c, j)).toNat *
      L.down j ^ (r.rect.chain ((finRotate n).symm c, j)).toNat := by
  obtain ⟨hk, hk', -, hD⟩ := r.colJump_chain_spec c
  rw [factor, smul_eq_mul, path_eq_prod, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have hud : L.weight j = L.up j * L.down j := by
    rw [L.up_mul_down, smul_eq_mul, mul_one]
  have hj := hD j
  rw [crossings] at hj
  set k := colJump r.rect.chain c
  have hz : visits (r.src c) (Ico 0 k) j = 0 ∨ visits (r.src c) (Ico k 0) j = 0 := by
    rcases le_total 0 k with h | h
    · exact Or.inr (by rw [Ico_eq_empty (by omega)]; exact card_eq_zero.2 (filter_empty _))
    · exact Or.inl (by rw [Ico_eq_empty (by omega)]; exact card_eq_zero.2 (filter_empty _))
  have b₁ : 0 ≤ r.rect.chain (c, j) := by unfold RectB.chain; split_ifs <;> simp
  have b₂ : 0 ≤ r.rect.chain ((finRotate n).symm c, j) := by
    unfold RectB.chain; split_ifs <;> simp
  rw [hud, mul_pow]
  calc _ = L.up j ^ ((min (r.rect.chain (c, j)) (r.rect.chain ((finRotate n).symm c, j))).toNat +
          visits (r.src c) (Ico 0 k) j) *
        L.down j ^ ((min (r.rect.chain (c, j)) (r.rect.chain ((finRotate n).symm c, j))).toNat +
          visits (r.src c) (Ico k 0) j) := by rw [pow_add, pow_add]; ring
    _ = _ := by
      congr 2 <;> omega

end Grid.LineTransport

namespace FarFloer.KhovanovRank.BoxGrid

variable {n : ℕ} {R : Type*} [CommRing R] [CharP R 2] {ι : Type*} (G : BoxGrid n R ι)

/-- The line of one slot. -/
noncomputable def slotLine (c : Fin n) (s : Fin 3) : LineTransport n R R where
  up j := (G.line (0 : ι → R) c).up j s s
  down j := (G.line (0 : ι → R) c).down j s s
  weight j := (G.line (0 : ι → R) c).up j s s * (G.line (0 : ι → R) c).down j s s
  up_mul_down j := by rw [smul_eq_mul, mul_one]
  down_mul_up j := by rw [smul_eq_mul, mul_one, mul_comm]

/-- The weights of the cells for one slot at every line: at a box the weights of the marks that
the slot puts in that column. -/
noncomputable def slotWeight (σ : Fin n → Fin 3) (q : Fin n × Fin n) : R :=
  (G.slotLine q.1 (σ q.1)).up q.2 *
    (G.slotLine (finRotate n q.1) (σ (finRotate n q.1))).down q.2

/-- The scalar of one slot at every line: at a box the weights of two marks in one column plus
`T`. -/
noncomputable def slotScalar [Fintype ι] (σ : Fin n → Fin 3) : R :=
  ∑ i, ![G.wt i 0 + G.wt i 1 + G.deform, G.wt i 2 + G.wt i 1 + G.deform,
    G.wt i 0 + G.wt i 2 + G.deform] (σ (G.mid i))

/-- Steps without parameters are triangular. -/
theorem line_mem_upperMonoid (c : Fin n) (j : Fin n) :
    (G.line (0 : ι → R) c).up j ∈ LineSystem.upperMonoid (fun i : Fin 3 => i.val) ∧
      (G.line (0 : ι → R) c).down j ∈ LineSystem.upperMonoid (fun i : Fin 3 => i.val) := by
  by_cases hm : ∃ i, G.mid i = c
  · obtain ⟨i, rfl⟩ := hm
    rw [line_mid]
    constructor <;>
    · intro a b hab
      simp only [boxLine, FourMarks.transport, Pi.zero_apply]
      split_ifs
      · revert hab
        generalize (G.marks i).next j = k
        fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [boxUp, boxDown]
      · exact Matrix.one_apply_ne fun e => by rw [e] at hab; exact lt_irrefl _ hab
  · rw [G.line_of_ne _ fun i hi => hm ⟨i, hi⟩]
    constructor <;> intro a b hab <;>
      simp [plainLine, Matrix.one_apply_ne (show a ≠ b from fun e => by rw [e] at hab; omega)]

/-- A factor at one slot is the factor of the line of the slot. -/
theorem factor_apply_self (c : Fin n) (s : Fin 3) (C : Fin n × Fin n → ℤ) (p : Fin n) :
    (G.line (0 : ι → R) c).factor C p c s s = (G.slotLine c s).factor C p c := by
  set L := G.line (0 : ι → R) c
  set U : Submonoid (Matrix (Fin 3) (Fin 3) R) := LineSystem.upperMonoid fun i : Fin 3 => i.val
  have hmul : ∀ A B : Matrix (Fin 3) (Fin 3) R, A ∈ U → B ∈ U →
      (A * B) s s = A s s * B s s := fun A B hA hB => by
    rw [Matrix.mul_apply, Fintype.sum_eq_single s fun k hk => ?_]
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA s k h, zero_mul]
    · rw [hB k s h, mul_zero]
  have hu := fun j => (G.line_mem_upperMonoid c j).1
  have hd := fun j => (G.line_mem_upperMonoid c j).2
  have hw : ∀ j, L.weight j = (G.slotLine c s).weight j := fun j => by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M s s) (L.up_mul_down j)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    exact h.symm.trans (hmul _ _ (hu j) (hd j))
  have hup : ∀ a m, L.upProd p a m ∈ U ∧ L.upProd p a m s s = (G.slotLine c s).upProd p a m :=
    fun a m => by
      induction m with
      | zero => exact ⟨U.one_mem, Matrix.one_apply_eq s⟩
      | succ m ih =>
        exact ⟨U.mul_mem ih.1 (hu _), by
          rw [LineTransport.upProd, hmul _ _ ih.1 (hu _), ih.2]; rfl⟩
  have hdn : ∀ a m, L.downProd p a m ∈ U ∧ L.downProd p a m s s = (G.slotLine c s).downProd p a m :=
    fun a m => by
      induction m with
      | zero => exact ⟨U.one_mem, Matrix.one_apply_eq s⟩
      | succ m ih =>
        exact ⟨U.mul_mem ih.1 (hd _), by
          rw [LineTransport.downProd, hmul _ _ ih.1 (hd _), ih.2]; rfl⟩
  simp only [LineTransport.factor, LineTransport.path, Matrix.smul_apply, hw]
  split_ifs
  · rw [(hup _ _).2]
  · rw [(hdn _ _).2]

variable [Fintype ι]

/-- **The block of one slot at every line.** -/
theorem totalMatrix_diag (S : SignAssignment n) (σ : Fin n → Fin 3)
    (x y : Equiv.Perm (Fin n)) :
    (G.system 0).totalMatrix (x, σ) (y, σ) =
      weightedMatrix S (G.slotWeight σ) x y + if x = y then G.slotScalar σ else 0 := by
  rw [LineSystem.totalMatrix_apply, weightedMatrix, rectMatrix_apply]
  congr 1
  · refine sum_congr rfl fun r hr => ?_
    split_ifs
    · rw [← (mem_filter.1 hr).2]
      have hs : ((S.sign r : ℤ) • cellWeight (G.slotWeight σ) r.rect.chain) =
          cellWeight (G.slotWeight σ) r.rect.chain := by
        rcases Int.units_eq_one_or (S.sign r) with h | h <;> simp [h, CharTwo.neg_eq]
      rw [hs, cellWeight, Fintype.prod_prod_type]
      simp only [system, factor_apply_self, LineTransport.factor_chain_eq_prod, slotWeight, mul_pow,
        prod_mul_distrib]
      congr 1
      symm
      refine Fintype.prod_equiv (finRotate n) _ _ fun c => ?_
      rw [Equiv.symm_apply_apply]
    · rfl
  · refine if_congr Iff.rfl ?_ rfl
    have hsite : ∀ (c : Fin n) (A : Matrix (Fin 3) (Fin 3) R),
        site (S := fun _ : Fin n => Fin 3) c A σ σ = A (σ c) (σ c) := fun c A => by
      rw [site, piProd_apply, Fintype.prod_eq_single c fun i hi => by
        rw [Function.update_of_ne hi, Matrix.one_apply_eq], Function.update_self]
    simp only [hsite, system, slotScalar]
    classical
    rw [← sum_subset (subset_univ (univ.image G.mid)) fun c _ hc => by
      rw [G.conn_of_ne _ fun i hi => hc (mem_image.2 ⟨i, mem_univ _, hi⟩)]; rfl,
      sum_image fun i _ j _ h => G.mid_injective h]
    refine sum_congr rfl fun i _ => ?_
    rw [conn_mid, FourMarks.carried, Pi.zero_apply]
    generalize (G.marks i).next (x (G.mid i)) = k
    generalize σ (G.mid i) = s
    fin_cases k <;> fin_cases s <;> simp [boxConn]

/-- The marks in the left column of a box, by slots. -/
def leftMarks (s : Fin 3) : Finset (Fin 4) :=
  ![{0, 1}, {1, 2}, {1, 3}] s

omit [Fintype ι] in
/-- The cells of the right column of a box. -/
theorem slotWeight_mid (σ : Fin n → Fin 3) (i : ι) (j : Fin n) :
    G.slotWeight σ (G.mid i, j) =
      if (G.marks i).row ((G.marks i).next j) = j then
        if (G.marks i).next j ∈ leftMarks (σ (G.mid i)) then 1
        else boxWeight (G.wt i 0) (G.wt i 1) (G.wt i 2) ((G.marks i).next j)
      else 1 := by
  have hne : ∀ i', G.mid i' ≠ finRotate n (G.mid i) := fun i' h => G.mid_separated i i' h.symm
  simp only [slotWeight, slotLine, line_mid, G.line_of_ne _ hne, plainLine,
    Matrix.one_apply_eq, mul_one, boxLine, FourMarks.transport, Pi.zero_apply]
  split_ifs with h h'
  all_goals first | exact Matrix.one_apply_eq _ | skip
  all_goals
    revert h'
    generalize (G.marks i).next j = k
    generalize σ (G.mid i) = s
    fin_cases k <;> fin_cases s <;> simp [boxUp, boxWeight, leftMarks]

omit [Fintype ι] in
/-- The cells of the left column of a box. -/
theorem slotWeight_left (σ : Fin n → Fin 3) (i : ι) (j : Fin n) :
    G.slotWeight σ ((finRotate n).symm (G.mid i), j) =
      if (G.marks i).row ((G.marks i).next j) = j then
        if (G.marks i).next j ∈ leftMarks (σ (G.mid i)) then
          boxWeight (G.wt i 0) (G.wt i 1) (G.wt i 2) ((G.marks i).next j)
        else 1
      else 1 := by
  set c := (finRotate n).symm (G.mid i)
  have hc : finRotate n c = G.mid i := Equiv.apply_symm_apply _ _
  have hne : ∀ i', G.mid i' ≠ c := fun i' h => G.mid_separated i' i (by rw [h, hc])
  simp only [slotWeight, slotLine, hc, line_mid, G.line_of_ne _ hne, plainLine]
  rw [show G.plainWeight c j = 1 by rw [plainWeight, if_pos ⟨i, hc.symm⟩], one_smul,
    Matrix.one_apply_eq, one_mul]
  simp only [boxLine, FourMarks.transport, Pi.zero_apply]
  split_ifs with h h'
  all_goals first | exact Matrix.one_apply_eq _ | skip
  all_goals
    revert h'
    generalize (G.marks i).next j = k
    generalize σ (G.mid i) = s
    fin_cases k <;> fin_cases s <;> simp [boxDown, boxWeight, leftMarks]

omit [Fintype ι] in
/-- The other columns. -/
theorem slotWeight_of_ne (σ : Fin n → Fin 3) {c : Fin n}
    (h : ∀ i, G.mid i ≠ c ∧ G.mid i ≠ finRotate n c) (j : Fin n) :
    G.slotWeight σ (c, j) = G.cell c j := by
  have hp : G.plainWeight c j = G.cell c j := by
    rw [plainWeight, if_neg fun ⟨i, hi⟩ => (h i).2 hi]
  show (G.line (0 : ι → R) c).up j (σ c) (σ c) *
    (G.line (0 : ι → R) (finRotate n c)).down j (σ (finRotate n c)) (σ (finRotate n c)) = _
  rw [G.line_of_ne _ fun i => (h i).1, G.line_of_ne _ fun i => (h i).2]
  simp [plainLine, hp]

end FarFloer.KhovanovRank.BoxGrid
