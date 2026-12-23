/-
The relations of the standard loops of the torus, closed or punctured.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.LoopRelations

/-!
# Relations of the exchanges and the loops

The exchanges satisfy the braid relations, the exchanges away from the last point commute with
the two loops of the last point, and the exchange of the last two points satisfies the cross
relation `T Y T X = X T Y T⁻¹`. With the reflection equations these are all the relations of
`GenRel` in the braid group of the torus itself, closed or punctured.

Each identity compares two routes between the same coordinates inside a convex set of admissible
coordinates: `yOrdered 1` for positive braids, `xCross i` and `yCross i` for the commutation, and
`tiltSet` for the cross relation.
-/

namespace PuncturedTorusBraid

open EllipticBraid Function

variable {hole : Prop} {m : ℕ}

/-- The base coordinates have both coordinates in increasing order. -/
theorem baseCoord_mem_yOrdered : baseCoord m ∈ yOrdered (1 : Equiv.Perm (Fin (m + 1))) :=
  ⟨baseCoord_mem_Ioo, fun _ _ h => baseCoord_lt h⟩

/-- The straight motion that permutes the first turned coordinates of the base points. -/
noncomputable def permMotion (hole : Prop) (π : Equiv.Perm (Fin (m + 1))) :
    PuncturedTorusBraidGroup hole (m + 1) :=
  cls hole (baseCoord m) (pts (diag m ∘ π) (diag m))

/-- A positive step: the motion of `s π`, for a neighbour transposition `s` that raises the
number of inversions, is the exchange after the motion of `π`. -/
theorem permMotion_swap_mul (i : Fin m) (π : Equiv.Perm (Fin (m + 1)))
    (h : π.symm i.castSucc < π.symm i.succ) :
    permMotion hole (Equiv.swap i.castSucc i.succ * π) =
      exchange hole (n := m + 1) i * permMotion hole π := by
  set s := Equiv.swap i.castSucc i.succ with hs
  have hmem : ∀ τ : Equiv.Perm (Fin (m + 1)),
      pts (diag m ∘ τ) (diag m) ∈ yOrdered (1 : Equiv.Perm (Fin (m + 1))) := fun _ =>
    ⟨diag_mem, fun _ _ h => strictMono_diag h⟩
  rw [permMotion, permMotion, cls_trans (admissible_yOrdered 1) (convex_yOrdered 1)
    baseCoord_mem_yOrdered (hmem π) (hmem _)]
  congr 1
  have hr : ∀ τ : Equiv.Perm (Fin (m + 1)), pts (diag m ∘ τ) (diag m) ∘ π.symm =
      pts (diag m ∘ (τ * π⁻¹)) (diag m ∘ π.symm) := fun τ => by
    funext j; simp [pts]
  rw [cls_moveBy (admissible_yOrdered 1) (convex_yOrdered 1) (hmem π) (hmem (s * π)) π.symm 0 0,
    moveBy_zero, moveBy_zero, hr, hr, mul_inv_cancel, mul_inv_cancel_right, Equiv.Perm.coe_one,
    comp_id]
  have hlt : diag m i.castSucc < diag m i.succ := strictMono_diag Fin.castSucc_lt_succ
  set y := diag m ∘ π.symm with hy
  have hbox : ∀ j, 0 ≤ y j ∧ y j < 1 := fun j => ⟨(diag_mem _).1.le, (diag_mem _).2⟩
  have hord : y i.castSucc < y i.succ ∧ y i.succ < y i.castSucc + 1 :=
    ⟨strictMono_diag h, by linarith [(hbox i.succ).2, (hbox i.castSucc).1]⟩
  exact cls_eq_exchange (i := i) (a := pts (diag m) y) (b := pts (diag m ∘ s) y)
    ⟨diag_mem, hord, fun _ _ h _ => strictMono_diag h⟩
    ⟨fun j => diag_mem _, hord, (swappedBase_mem i).2.2⟩ hbox hbox hlt
    (by simpa [pts, hs] using hlt)

/-- The motion of a single neighbour transposition is the exchange. -/
theorem permMotion_swap (i : Fin m) :
    permMotion hole (Equiv.swap i.castSucc i.succ) = exchange hole (n := m + 1) i :=
  (exchange_eq_cls i).symm

/-- The braid relation of neighbouring exchanges. -/
theorem exchange_braid (i j : Fin m) (h : (i : ℕ) + 1 = j) :
    exchange hole (n := m + 1) i * exchange hole (n := m + 1) j * exchange hole (n := m + 1) i =
      exchange hole (n := m + 1) j * exchange hole (n := m + 1) i *
        exchange hole (n := m + 1) j := by
  obtain ⟨a, ha⟩ : ∃ a, a = i.castSucc := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = j.castSucc := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = j.succ := ⟨_, rfl⟩
  have hib : i.succ = b := hb ▸ Fin.ext (by simpa using h)
  have hab : a < b := by rw [ha, ← hib]; exact Fin.castSucc_lt_succ
  have hbc : b < c := by rw [hb, hc]; exact Fin.castSucc_lt_succ
  have hac : a < c := hab.trans hbc
  have hi : ∀ π : Equiv.Perm (Fin (m + 1)), π.symm a < π.symm b →
      permMotion hole (Equiv.swap a b * π) =
        exchange hole (n := m + 1) i * permMotion hole π := fun π hπ => by
    rw [ha, ← hib] at hπ ⊢
    exact permMotion_swap_mul i π hπ
  have hj : ∀ π : Equiv.Perm (Fin (m + 1)), π.symm b < π.symm c →
      permMotion hole (Equiv.swap b c * π) =
        exchange hole (n := m + 1) j * permMotion hole π := fun π hπ => by
    rw [hb, hc] at hπ ⊢
    exact permMotion_swap_mul j π hπ
  have h₁ : permMotion hole (Equiv.swap a b) = exchange hole (n := m + 1) i := by
    rw [ha, ← hib, permMotion_swap]
  have h₂ : permMotion hole (Equiv.swap b c) = exchange hole (n := m + 1) j := by
    rw [hb, hc, permMotion_swap]
  have hs : ∀ x y : Fin (m + 1), ∀ z, (Equiv.swap x y).symm z = Equiv.swap x y z :=
    fun _ _ _ => rfl
  have hm : ∀ (f g : Equiv.Perm (Fin (m + 1))) z, (f * g).symm z = g.symm (f.symm z) :=
    fun _ _ _ => rfl
  have e₁ : permMotion hole (Equiv.swap b c * Equiv.swap a b) =
      exchange hole (n := m + 1) j * exchange hole (n := m + 1) i := by
    rw [hj _ ?_, h₁]
    rw [hs, hs, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.ne' hbc.ne']
    exact hac
  have f₁ : permMotion hole (Equiv.swap a b * Equiv.swap b c) =
      exchange hole (n := m + 1) i * exchange hole (n := m + 1) j := by
    rw [hi _ ?_, h₂]
    rw [hs, hs, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.ne hac.ne]
    exact hac
  have key : permMotion hole (Equiv.swap a b * (Equiv.swap b c * Equiv.swap a b)) =
      permMotion hole (Equiv.swap b c * (Equiv.swap a b * Equiv.swap b c)) := by
    congr 1
    refine Equiv.ext fun x => ?_
    simp only [Equiv.Perm.mul_apply]
    rcases eq_or_ne x a with rfl | hxa
    · simp [Equiv.swap_apply_of_ne_of_ne, hab.ne, hac.ne, hac.ne', hbc.ne']
    rcases eq_or_ne x b with rfl | hxb
    · simp [Equiv.swap_apply_of_ne_of_ne, hab.ne, hac.ne, hac.ne', hbc.ne']
    rcases eq_or_ne x c with rfl | hxc
    · simp [Equiv.swap_apply_of_ne_of_ne, hab.ne, hac.ne, hac.ne', hbc.ne']
    simp [Equiv.swap_apply_of_ne_of_ne, hxa, hxb, hxc]
  rw [hi (Equiv.swap b c * Equiv.swap a b) ?_, hj (Equiv.swap a b * Equiv.swap b c) ?_, e₁,
    f₁] at key
  · simpa only [mul_assoc] using key
  all_goals simp [hm, Equiv.swap_apply_of_ne_of_ne, hab.ne, hac.ne, hac.ne', hbc.ne', hab,
    hbc]

/-- Exchanges of disjoint pairs of neighbours commute. -/
theorem exchange_comm (i j : Fin m) (h : (i : ℕ) + 2 ≤ j) :
    exchange hole (n := m + 1) i * exchange hole (n := m + 1) j =
      exchange hole (n := m + 1) j * exchange hole (n := m + 1) i := by
  have key : ∀ k l : Fin m, ((k : ℕ) + 2 ≤ l ∨ (l : ℕ) + 2 ≤ k) →
      permMotion hole (Equiv.swap k.castSucc k.succ * Equiv.swap l.castSucc l.succ) =
        exchange hole (n := m + 1) k * exchange hole (n := m + 1) l := fun k l hkl => by
    rw [permMotion_swap_mul k _ ?_, permMotion_swap]
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne]
    · exact Fin.castSucc_lt_succ
    all_goals simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] ; omega
  rw [← key i j (Or.inl h), ← key j i (Or.inr h)]
  refine congrArg (permMotion hole) (Equiv.Perm.Disjoint.commute fun x => ?_).eq
  by_cases hx : x = i.castSucc ∨ x = i.succ
  · right
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> rcases hx with rfl | rfl <;>
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega
  · left
    rw [not_or] at hx
    exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2

/-- A straight motion in a convex set of admissible coordinates, moved by integers. -/
theorem cls_eq_cls_moveBy {E : Set (Fin (m + 1) → ℝ × ℝ)} (hE : ∀ v ∈ E, Admissible hole v)
    (hc : Convex ℝ E) {a b : Fin (m + 1) → ℝ × ℝ} (ha : a ∈ E) (hb : b ∈ E)
    (k l : Fin (m + 1) → ℤ) : cls hole a b = cls hole (moveBy k l a) (moveBy k l b) :=
  cls_moveBy hE hc ha hb 1 k l

/-- An exchange away from the last point commutes with the loop of the last point along the
first coordinate. -/
theorem horizontalLoop_comm (i : Fin m) (hi : i.succ ≠ Fin.last m) :
    exchange hole (n := m + 1) i * horizontalLoop hole (Fin.last m) =
      horizontalLoop hole (Fin.last m) * exchange hole (n := m + 1) i := by
  set s := Equiv.swap i.castSucc i.succ with hs
  set l : Fin (m + 1) → ℤ := -Pi.single (Fin.last m) 1 with hl
  have hn : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
  have hla : l i.castSucc = 0 := by simp [hl, hn]
  have hlb : l i.succ = 0 := by simp [hl, hi]
  have hls : ∀ j, l (s j) = l j := fun j => by
    rcases eq_or_ne j i.castSucc with rfl | h₁
    · simp [hs, hla, hlb]
    rcases eq_or_ne j i.succ with rfl | h₂
    · simp [hs, hla, hlb]
    rw [hs, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hb := baseCoord_mem_xCross i
  have hw := swappedBase_mem i
  have shift : ∀ v ∈ xCross i, moveBy 0 l v ∈ xCross i := fun v hv => by
    simpa [xCross, hla, hlb] using hv
  set A := pts (diag m) (diag m ∘ s) with hA
  have h1 : baseCoord m ∈ xOrdered (1 : Equiv.Perm (Fin (m + 1))) := baseCoord_mem_yOrdered
  have hA1 : A ∈ xOrdered (1 : Equiv.Perm (Fin (m + 1))) := h1
  have shift1 : ∀ v ∈ xOrdered (1 : Equiv.Perm (Fin (m + 1))),
      moveBy 0 l v ∈ xOrdered (1 : Equiv.Perm (Fin (m + 1))) := fun v hv => by
    simpa [xOrdered] using hv
  have hA0 : cls hole A (baseCoord m) = 1 :=
    cls_eq_one hA1 h1 0
      (fun j => by simpa [hA, pts] using ⟨(diag_mem (s j)).1.le, (diag_mem _).2⟩)
      (fun j => by simpa using ⟨(baseCoord_mem_Ioo j).1.le, (baseCoord_mem_Ioo j).2⟩)
  have hX : cls hole (swappedBase i) (moveBy 0 l (swappedBase i)) =
      horizontalLoop hole (Fin.last m) := by
    rw [cls_moveBy (admissible_xCross i) (convex_xCross i) hw (shift _ hw) s 0 0, moveBy_zero,
      moveBy_zero, show swappedBase i ∘ s = A from funext fun j => by
        simp [swappedBase, hA, pts, hs],
      show moveBy 0 l (swappedBase i) ∘ s = moveBy 0 l A from funext fun j => by
        simp only [hA, swappedBase, pts, moveBy, comp_apply, Pi.zero_apply, Prod.ext_iff, hls j]
        simp [hs],
      cls_trans (admissible_xOrdered 1) (convex_xOrdered 1) hA1 h1 (shift1 _ hA1),
      cls_trans (admissible_xOrdered 1) (convex_xOrdered 1) h1 (shift1 _ h1) (shift1 _ hA1),
      hA0, mul_one, ← horizontalLoop_eq_cls]
    rw [← cls_eq_cls_moveBy (admissible_xOrdered 1) (convex_xOrdered 1) h1 hA1 0 l,
      cls_inv (fun v hv => admissible_xOrdered 1 v
      ((convex_xOrdered 1).segment_subset hA1 h1 hv)), hA0, inv_one, one_mul]
  have hT : cls hole (moveBy 0 l (baseCoord m)) (moveBy 0 l (swappedBase i)) =
      exchange hole (n := m + 1) i := by
    rw [exchange_eq_cls]
    exact (cls_eq_cls_moveBy (admissible_xCross i) (convex_xCross i) hb hw 0 l).symm
  have p₁ := cls_trans (hole := hole) (admissible_xCross i) (convex_xCross i) hb hw (shift _ hw)
  have p₂ := cls_trans (hole := hole) (admissible_xCross i) (convex_xCross i) hb (shift _ hb)
    (shift _ hw)
  rw [hX, ← exchange_eq_cls] at p₁
  rw [hT, ← horizontalLoop_eq_cls] at p₂
  exact p₂.symm.trans p₁

/-- An exchange away from the last point commutes with the loop of the last point along the
second coordinate. -/
theorem verticalLoop_comm (i : Fin m) (hi : i.succ ≠ Fin.last m) :
    exchange hole (n := m + 1) i * verticalLoop hole (Fin.last m) =
      verticalLoop hole (Fin.last m) * exchange hole (n := m + 1) i := by
  set s := Equiv.swap i.castSucc i.succ with hs
  set k : Fin (m + 1) → ℤ := Pi.single (Fin.last m) 1 with hk
  have hn : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
  have hka : k i.castSucc = 0 := by simp [hk, hn]
  have hkb : k i.succ = 0 := by simp [hk, hi]
  have hks : ∀ j, k (s j) = k j := fun j => by
    rcases eq_or_ne j i.castSucc with rfl | h₁
    · simp [hs, hka, hkb]
    rcases eq_or_ne j i.succ with rfl | h₂
    · simp [hs, hka, hkb]
    rw [hs, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  set E := yOrdered (1 : Equiv.Perm (Fin (m + 1))) with hE
  have hb : baseCoord m ∈ E := baseCoord_mem_yOrdered
  have hw : swappedBase i ∈ E := ⟨diag_mem, fun _ _ h => strictMono_diag h⟩
  have shift : ∀ v ∈ E, moveBy k 0 v ∈ E := fun v hv => by
    simpa [hE, yOrdered, xOrdered, flipCoord] using hv
  set A := pts (diag m) (diag m ∘ s) with hA
  have hbC : baseCoord m ∈ yCross i := baseCoord_mem_xCross i
  have hAC : A ∈ yCross i := swappedBase_mem i
  have shiftC : ∀ v ∈ yCross i, moveBy k 0 v ∈ yCross i := fun v hv => by
    simpa [yCross, xCross, flipCoord, hka, hkb] using hv
  have hA0 : cls hole A (baseCoord m) = 1 :=
    cls_eq_one (τ := 1) ⟨diag_mem, fun _ _ h => strictMono_diag h⟩ baseCoord_mem_yOrdered 0
      (fun j => by simpa [hA, pts] using ⟨(diag_mem (s j)).1.le, (diag_mem _).2⟩)
      (fun j => by simpa using ⟨(baseCoord_mem_Ioo j).1.le, (baseCoord_mem_Ioo j).2⟩)
  have hY : cls hole (swappedBase i) (moveBy k 0 (swappedBase i)) =
      verticalLoop hole (Fin.last m) := by
    rw [cls_moveBy (admissible_yOrdered 1) (convex_yOrdered 1) hw (shift _ hw) s 0 0, moveBy_zero,
      moveBy_zero, show swappedBase i ∘ s = A from funext fun j => by
        simp [swappedBase, hA, pts, hs],
      show moveBy k 0 (swappedBase i) ∘ s = moveBy k 0 A from funext fun j => by
        simp only [hA, swappedBase, pts, moveBy, comp_apply, Pi.zero_apply, Prod.ext_iff, hks j]
        simp [hs],
      cls_trans (admissible_yCross i) (convex_yCross i) hAC hbC (shiftC _ hAC),
      cls_trans (admissible_yCross i) (convex_yCross i) hbC (shiftC _ hbC) (shiftC _ hAC),
      hA0, mul_one, ← verticalLoop_eq_cls,
      ← cls_eq_cls_moveBy (admissible_yCross i) (convex_yCross i) hbC hAC k 0,
      cls_inv (fun v hv => admissible_yCross i v ((convex_yCross i).segment_subset hAC hbC hv)),
      hA0, inv_one, one_mul]
  have hT : cls hole (moveBy k 0 (baseCoord m)) (moveBy k 0 (swappedBase i)) =
      exchange hole (n := m + 1) i := by
    rw [exchange_eq_cls]
    exact (cls_eq_cls_moveBy (admissible_yOrdered 1) (convex_yOrdered 1) hb hw k 0).symm
  have p₁ := cls_trans (hole := hole) (admissible_yOrdered 1) (convex_yOrdered 1) hb hw (shift _ hw)
  have p₂ := cls_trans (hole := hole) (admissible_yOrdered 1) (convex_yOrdered 1) hb (shift _ hb)
    (shift _ hw)
  rw [hY, ← exchange_eq_cls] at p₁
  rw [hT, ← verticalLoop_eq_cls] at p₂
  exact p₂.symm.trans p₁

/-- The coordinates in which only the point `a` moves along the first coordinate and only the
point `b` along the second, staying within one period below `a`. -/
def tiltSet (a b : Fin (m + 1)) : Set (Fin (m + 1) → ℝ × ℝ) :=
  {v | (∀ j, j ≠ a → (v j).1 = diag m j) ∧ (∀ j, j ≠ b → (v j).2 = diag m j) ∧
    diag m a - 1 < (v b).2 ∧ (v b).2 < diag m a}

/-- The tilted coordinates form a convex set. -/
theorem convex_tiltSet (a b : Fin (m + 1)) : Convex ℝ (tiltSet a b) := by
  intro v hv w hw p q hp hq hpq
  refine ⟨fun j h => ?_, fun j h => ?_, ?_, ?_⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
  · rw [hv.1 j h, hw.1 j h, ← add_mul, hpq, one_mul]
  · rw [hv.2.1 j h, hw.2.1 j h, ← add_mul, hpq, one_mul]
  · simpa [← add_mul, hpq] using combo_lt hp hq hpq hv.2.2.1 hw.2.2.1
  · simpa [← add_mul, hpq] using combo_lt hp hq hpq hv.2.2.2 hw.2.2.2

/-- The tilted coordinates are admissible. -/
theorem admissible_tiltSet {a b : Fin (m + 1)} (hab : a ≠ b) :
    ∀ v ∈ tiltSet a b, Admissible hole v := by
  intro v hv
  have e₁ : ∀ i j, torusPoint (unturn v i) = torusPoint (unturn v j) →
      ((v i).1 : UnitAddCircle) = (v j).1 ∧ ((v i).2 : UnitAddCircle) = (v j).2 := fun i j e => by
    simpa [torusPoint, unturn, Prod.ext_iff, and_comm] using e
  have dne : ∀ i j, i ≠ j → ((diag m i : ℝ) : UnitAddCircle) ≠ diag m j := fun i j h =>
    coe_ne_coe (diag_mem i) (diag_mem j) fun e => h (strictMono_diag.injective e)
  refine ⟨fun _ i e => ?_, fun i j e => ?_⟩
  · have e' : ((v i).1 : UnitAddCircle) = 0 ∧ ((v i).2 : UnitAddCircle) = 0 := by
      simpa [torusPoint, unturn, Prod.ext_iff, and_comm] using e
    by_cases h : i = a
    · subst h
      exact coe_ne_zero (diag_mem i) (by rw [← hv.2.1 i hab]; exact e'.2)
    · exact coe_ne_zero (diag_mem i) (by rw [← hv.1 i h]; exact e'.1)
  · have key : ∀ i j, i ≠ a → i ≠ j →
        torusPoint (unturn v i) = torusPoint (unturn v j) → False := by
      intro i j hi hij e
      obtain ⟨ex, ey⟩ := e₁ i j e
      by_cases hj : j = a
      · subst hj
        by_cases hib : i = b
        · subst hib
          rw [hv.2.1 j hab] at ey
          refine coe_ne_zero_of_lt_one (r := (v i).2 - diag m j) ?_ ?_ ?_ ?_
          · linarith [hv.2.2.2]
          · linarith [hv.2.2.1]
          · linarith [hv.2.2.2]
          · rw [AddCircle.coe_sub, ey, sub_self]
        · exact dne i j hij (by rw [← hv.2.1 i hib, ← hv.2.1 j hab]; exact ey)
      · exact dne i j hij (by rw [← hv.1 i hi, ← hv.1 j hj]; exact ex)
    by_contra hne
    by_cases hi : i = a
    · exact key j i (fun h => hne (hi.trans h.symm)) (Ne.symm hne) e.symm
    · exact key i j hi hne e

/-- The cross relation of the exchange of the last two points and the two loops. -/
theorem verticalLoop_cross (i : Fin m) (hi : i.succ = Fin.last m) :
    exchange hole (n := m + 1) i * verticalLoop hole (Fin.last m) *
        exchange hole (n := m + 1) i * horizontalLoop hole (Fin.last m) =
      horizontalLoop hole (Fin.last m) * (exchange hole (n := m + 1) i *
        verticalLoop hole (Fin.last m) * (exchange hole (n := m + 1) i)⁻¹) := by
  set a := i.castSucc with ha
  set b := i.succ with hb
  set s := Equiv.swap a b with hs
  have hab : a ≠ b := Fin.castSucc_lt_succ.ne
  have hlt : diag m a < diag m b := strictMono_diag Fin.castSucc_lt_succ
  have hstep := EllipticBraid.step_pos (m + 1)
  set q : ℝ := diag m a - EllipticBraid.step (m + 1) with hq
  obtain ⟨hq0, -, hbelow, -⟩ := diag_pair_gap i
  set c := pts (diag m) (update (diag m) b q) with hc
  set k : Fin (m + 1) → ℤ := Pi.single a 1 with hk
  set kb : Fin (m + 1) → ℤ := Pi.single b 1 with hkb
  set l : Fin (m + 1) → ℤ := -Pi.single b 1 with hl
  set bX := moveBy 0 l (baseCoord m) with hbX
  set d := c ∘ s with hd
  have hF := admissible_tiltSet (hole := hole) hab
  have hC := convex_tiltSet a b
  have hcF : c ∈ tiltSet a b := by
    refine ⟨fun j _ => rfl, fun j h => by simp [hc, pts, h], ?_, ?_⟩ <;>
      simp [hc, pts, hq] <;> linarith [(diag_mem a).2]
  have hbXF : bX ∈ tiltSet a b := by
    refine ⟨fun j _ => by simp [hbX, baseCoord, diag], fun j h => by
      simp [hbX, hl, h, baseCoord, diag], ?_, ?_⟩ <;>
      simp [hbX, hl, ← pts_diag, pts] <;> linarith [(diag_mem b).2, (diag_mem a).1]
  have shiftF : ∀ v ∈ tiltSet a b, moveBy k 0 v ∈ tiltSet a b := fun v hv =>
    ⟨fun j h => by simpa [hk, h] using hv.1 j h, fun j h => by simpa using hv.2.1 j h,
      by simpa using hv.2.2.1, by simpa using hv.2.2.2⟩
  -- the loop along the first coordinate starts at `c`
  have h1 : baseCoord m ∈ xOrdered (1 : Equiv.Perm (Fin (m + 1))) := baseCoord_mem_yOrdered
  have hc1 : c ∈ xOrdered (1 : Equiv.Perm (Fin (m + 1))) := h1
  have hbX1 : bX ∈ xOrdered (1 : Equiv.Perm (Fin (m + 1))) := by
    simpa [hbX, xOrdered] using h1
  have hbox : ∀ j, 0 ≤ update (diag m) b q j ∧ update (diag m) b q j < 1 := fun j => by
    rcases eq_or_ne j b with rfl | h
    · rw [update_self]; constructor <;> linarith [(diag_mem a).2]
    · rw [update_of_ne h]; exact ⟨(diag_mem j).1.le, (diag_mem j).2⟩
  have hX : cls hole c bX = horizontalLoop hole (Fin.last m) := by
    rw [horizontalLoop_eq_cls, ← hi, ← hl, ← hbX,
      cls_trans (admissible_xOrdered 1) (convex_xOrdered 1) h1 hc1 hbX1,
      cls_eq_one h1 hc1 0
        (fun j => by simpa using ⟨(baseCoord_mem_Ioo j).1.le, (baseCoord_mem_Ioo j).2⟩)
        (fun j => by simpa [hc, pts] using hbox j), mul_one]
  -- the translation of the point before the last
  set E := yOrdered (1 : Equiv.Perm (Fin (m + 1))) with hE
  have hbE : baseCoord m ∈ E := baseCoord_mem_yOrdered
  have shiftE : ∀ (p : Fin (m + 1) → ℤ), ∀ v ∈ E, moveBy p 0 v ∈ E := fun p v hv => by
    simpa [hE, yOrdered, xOrdered, flipCoord] using hv
  have hYa : cls hole bX (moveBy k 0 bX) =
      exchange hole (n := m + 1) i * verticalLoop hole (Fin.last m) *
        exchange hole (n := m + 1) i := by
    have h := cls_translate_fst_castSucc (hole := hole) i
    rw [← ha, ← hk, ← hb, hi, ← verticalLoop_eq_cls (p := Fin.last m)] at h
    rw [← h, cls_moveBy (admissible_yOrdered 1) (convex_yOrdered 1) hbE (shiftE k _ hbE) 1 0 l]
    congr 1
    funext j
    simp [hbX, moveBy]
  -- the same translation seen from `c`
  have hdE : d ∈ E := by
    have hv : ∀ j, (flipCoord d j).1 =
        if j = a then q else if j = b then diag m a else diag m j := fun j => by
      simp only [hd, hs, hc, pts, flipCoord, comp_apply, Prod.fst_swap]
      rcases eq_or_ne j a with h₁ | h₁
      · simp [h₁]
      rcases eq_or_ne j b with h₂ | h₂
      · simp [h₂, hab, hab.symm]
      simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂, h₁, h₂]
    refine ⟨fun j => ?_, fun j j' hjj' => ?_⟩
    · rw [hv]
      split_ifs
      · exact ⟨hq0, by linarith [(diag_mem a).2]⟩
      · exact diag_mem a
      · exact diag_mem j
    · rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply, hv, hv]
      have hval : (b : ℕ) = (a : ℕ) + 1 := by simp [ha, hb]
      have hle : (j' : ℕ) ≤ b := by rw [hi]; exact Fin.le_last j'
      rw [Fin.lt_def] at hjj'
      have hja : (j : ℕ) ≤ a := by omega
      have hjb : j ≠ b := fun h => by rw [h] at hja; omega
      rcases eq_or_ne j' b with h | h
      · simp only [h, hjb, hab.symm, if_true, if_false]
        split_ifs with h₁
        · linarith
        · exact strictMono_diag (lt_of_le_of_ne (Fin.le_def.2 hja) h₁)
      · have hj'a : (j' : ℕ) ≤ a := by
          have := Fin.val_ne_of_ne h
          omega
        have hlt' : j < a := Fin.lt_def.2 (by omega)
        simp only [hlt'.ne, hjb, h, if_false]
        split_ifs
        · exact hbelow j hlt'
        · exact strictMono_diag (Fin.lt_def.2 hjj')
  have hwE : swappedBase i ∈ E := ⟨diag_mem, fun _ _ h => strictMono_diag h⟩
  have hD : cls hole (baseCoord m) d = exchange hole (n := m + 1) i := by
    rw [cls_trans (admissible_yOrdered 1) (convex_yOrdered 1) hbE hwE hdE, ← exchange_eq_cls,
      cls_eq_one (mem_xOrdered_of_gt (swappedBase_mem i)
          (by simpa [swappedBase, pts, ha, hb] using hlt))
        (τ := Equiv.swap i.castSucc i.succ) ?_ 0
        (fun j => by simpa [swappedBase, pts] using ⟨(diag_mem j).1.le, (diag_mem j).2⟩)
        (fun j => by simpa [hd, hc, pts] using hbox (s j)), one_mul]
    exact ⟨fun j => diag_mem _, fun j j' h => by
      simpa [hd, hc, pts, hs, ha, hb] using strictMono_diag h⟩
  have hZ : cls hole c (moveBy k 0 c) =
      exchange hole (n := m + 1) i * verticalLoop hole (Fin.last m) *
        (exchange hole (n := m + 1) i)⁻¹ := by
    rw [cls_moveBy hF hC hcF (shiftF _ hcF) s 0 0, moveBy_zero, moveBy_zero, ← hd,
      show moveBy k 0 c ∘ s = moveBy kb 0 d from funext fun j => by
        simp only [hd, comp_apply, moveBy, hk, hkb]
        rcases eq_or_ne j b with rfl | h
        · simp [hs]
        · have : s j ≠ a := fun e => h (by
            rw [hs, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at e; exact e)
          simp [h, this],
      cls_trans (admissible_yOrdered 1) (convex_yOrdered 1) hdE hbE (shiftE kb _ hdE),
      cls_trans (admissible_yOrdered 1) (convex_yOrdered 1) hbE (shiftE kb _ hbE)
        (shiftE kb _ hdE),
      show cls hole (moveBy kb 0 (baseCoord m)) (moveBy kb 0 d) = cls hole (baseCoord m) d from
        (cls_eq_cls_moveBy (admissible_yOrdered 1) (convex_yOrdered 1) hbE hdE kb 0).symm,
      cls_inv (fun v hv => admissible_yOrdered 1 v
        ((convex_yOrdered 1).segment_subset hbE hdE hv)), hD,
      show cls hole (baseCoord m) (moveBy kb 0 (baseCoord m)) = verticalLoop hole (Fin.last m) by
        rw [verticalLoop_eq_cls, hkb, hi]]
  -- the two routes from `c`
  have p₁ := cls_trans hF hC hcF hbXF (shiftF _ hbXF)
  have p₂ := cls_trans hF hC hcF (shiftF _ hcF) (shiftF _ hbXF)
  have hshift : cls hole (moveBy k 0 c) (moveBy k 0 bX) = cls hole c bX :=
    (cls_eq_cls_moveBy hF hC hcF hbXF k 0).symm
  rw [hYa, hX] at p₁
  rw [hshift, hX, hZ] at p₂
  exact p₁.symm.trans p₂

end PuncturedTorusBraid
