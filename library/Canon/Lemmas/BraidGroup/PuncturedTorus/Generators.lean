/-
From braiding and loop relations to the relations of the elementary moves on a torus.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Moves
import Canon.Lemmas.QuantumGroup.EllipticBraidRelations

/-!
# The elementary moves from the three kinds of generators

Let `c i`, `i < m`, satisfy the braid relations, let `x` and `y` commute with every `c i` but the
last, `d`, and let `d x d x = x d x d`, `d y d y = y d y d` and `d y d x = x d y d⁻¹`
(`GenRel`). Then `moveT c = c⁻¹`, `moveP c y = c 0 ⋯ c (m - 1) y` and the elements `moveH c x j`,
made from `x⁻¹` by conjugating it outwards with the exchanges, satisfy the relations of the
elementary moves of `m + 1` points on a punctured torus (`GenRel.moveRel`). If `x⁻¹ y x y⁻¹` is the
loop of the last point around the others, they satisfy those of the closed torus.
-/

open EllipticBraidRelations

namespace PuncturedTorusBraid

variable {G : Type*} [Group G] {m : ℕ}

/-- The relations between braidings `c i` and the two loop operators `x`, `y` at the last
point. -/
structure GenRel (c : Fin m → G) (x y : G) : Prop where
  /-- The braidings satisfy the braid relations. -/
  braid : Garside.Perm.BraidRel c
  /-- The first loop commutes with the braidings away from the last point. -/
  comm_x : ∀ i : Fin m, (i : ℕ) + 1 < m → Commute (c i) x
  /-- The second loop commutes with the braidings away from the last point. -/
  comm_y : ∀ i : Fin m, (i : ℕ) + 1 < m → Commute (c i) y
  /-- The reflection equation of the first loop. -/
  refl_x : ∀ i : Fin m, (i : ℕ) + 1 = m → c i * x * c i * x = x * c i * x * c i
  /-- The reflection equation of the second loop. -/
  refl_y : ∀ i : Fin m, (i : ℕ) + 1 = m → c i * y * c i * y = y * c i * y * c i
  /-- The cross relation. -/
  cross : ∀ i : Fin m, (i : ℕ) + 1 = m → c i * y * c i * x = x * c i * y * (c i)⁻¹

/-- A family on `Fin m` extended by `1` to all natural numbers. -/
def extendOne (c : Fin m → G) (i : ℕ) : G :=
  if h : i < m then c ⟨i, h⟩ else 1

/-- The extension at an index in range. -/
theorem extendOne_val (c : Fin m → G) (i : Fin m) : extendOne c i = c i := by
  simp [extendOne]

/-- The braidings numbered from the last point, extended by `1`. -/
def fromLast (c : Fin m → G) (i : ℕ) : G :=
  if h : i < m then c ⟨m - 1 - i, by omega⟩ else 1

/-- `fromLast` at an index in range. -/
theorem fromLast_of_lt (c : Fin m → G) {i : ℕ} (h : i < m) :
    fromLast c i = c ⟨m - 1 - i, by omega⟩ :=
  dif_pos h

/-- An ascending product splits into its beginning and its end, read from behind. -/
theorem ascProd_mul_reverse (f : ℕ → G) {i : ℕ} (hi : i ≤ m) :
    ascProd f (m - i) * ((List.range i).map fun k => f (m - 1 - k)).reverse.prod =
      ascProd f m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih (by omega), List.range_succ, List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.prod_cons,
      ← mul_assoc, show m - i = m - (i + 1) + 1 by omega, ascProd_succ,
      show m - 1 - i = m - (i + 1) by omega]

/-- The loop of the last point around the others: the inverse of the ascending product of the
inverse braidings times the ascending product of the braidings. -/
theorem pointLoop_fromLast (c : Fin m → G) :
    pointLoop (fromLast c) m =
      (ascProd (fun k => (extendOne c k)⁻¹) m)⁻¹ * ascProd (extendOne c) m := by
  have e : (List.range m).map (fromLast c) =
      (List.range m).map fun k => extendOne c (m - 1 - k) := List.map_congr_left fun k hk => by
    rw [List.mem_range] at hk
    rw [fromLast_of_lt c hk, extendOne, dif_pos (by omega)]
  have hasc : ∀ i, ascProd (fromLast c) i = ((List.range i).map (fromLast c)).prod := fun i => by
    induction i with
    | zero => simp
    | succ i ih => simp [ascProd_succ, ih, List.range_succ]
  have h1 := ascProd_mul_reverse (extendOne c) (le_refl m)
  have h2 := ascProd_mul_reverse (fun k => (extendOne c k)⁻¹) (le_refl m)
  rw [Nat.sub_self, ascProd_zero, one_mul] at h1 h2
  rw [pointLoop_eq_mul, hasc, e, h1, ← h2, ← inv_inj, mul_inv_rev, mul_inv_rev, inv_inv,
    List.prod_inv_reverse]
  simp [List.map_map, Function.comp_def]

/-- The exchange of two neighbouring points: the inverse of the braiding. -/
def moveT (c : Fin m → G) : Fin m → G := fun i => (c i)⁻¹

/-- The rotation: the braidings in ascending order and the second loop. -/
def moveP (c : Fin m → G) (y : G) : G := ascProd (extendOne c) m * y

/-- The inverse braidings, numbered from the last point. -/
def revInv (c : Fin m → G) (k : ℕ) : G :=
  (extendOne c (m - 1 - k))⁻¹

/-- The crossing of the bottom by the point `j`. -/
def moveH (c : Fin m → G) (x : G) (j : Fin (m + 1)) : G :=
  loopGen (revInv c) x⁻¹ (m - j)

/-- The crossing of the bottom by the last point is the inverse of the first loop. -/
theorem moveH_last (c : Fin m → G) (x : G) : moveH c x (Fin.last m) = x⁻¹ := by
  simp [moveH]

/-- The crossing by a point from the crossing by its right neighbour. -/
theorem moveH_castSucc (c : Fin m → G) (x : G) (i : Fin m) :
    moveH c x i.castSucc = moveT c i * moveH c x i.succ * moveT c i := by
  simp only [moveH, Fin.val_castSucc, Fin.val_succ]
  rw [show m - (i : ℕ) = (m - ((i : ℕ) + 1)) + 1 by omega, loopGen_succ]
  simp only [revInv, moveT]
  rw [show m - 1 - (m - ((i : ℕ) + 1)) = (i : ℕ) by omega, extendOne_val]

namespace GenRel

variable {c : Fin m → G} {x y : G} (h : GenRel c x y)
include h

/-- The inverse braidings satisfy the braid relations. -/
theorem braid_moveT : Garside.Perm.BraidRel (moveT c) where
  comm i j hij := by
    simp only [moveT, ← mul_inv_rev, h.braid.comm i j hij]
  braid i j hij := by
    simp only [moveT, ← mul_inv_rev, ← mul_assoc, h.braid.braid i j hij]

/-- Far braidings commute, for the extended family. -/
theorem commute_extendOne {i j : ℕ} (hij : i + 2 ≤ j) :
    Commute (extendOne c i) (extendOne c j) := by
  unfold extendOne
  split_ifs with h1 h2
  · exact h.braid.comm ⟨i, h1⟩ ⟨j, h2⟩ hij
  all_goals first | exact Commute.one_right _ | exact Commute.one_left _

/-- The braid relation, for the extended family. -/
theorem braid_extendOne {i : ℕ} (hi : i + 1 < m) :
    extendOne c i * extendOne c (i + 1) * extendOne c i =
      extendOne c (i + 1) * extendOne c i * extendOne c (i + 1) := by
  simp only [extendOne, dif_pos hi, dif_pos (show i < m by omega)]
  exact h.braid.braid _ _ rfl

/-- The ascending product shifts the braidings. -/
theorem ascProd_mul_extendOne :
    ∀ {i j : ℕ}, i + 1 < j → j ≤ m →
      ascProd (extendOne c) j * extendOne c i = extendOne c (i + 1) * ascProd (extendOne c) j
  | i, j + 1, hij, hj => by
    rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt
    · have hc : Commute (extendOne c (i + 1)) (ascProd (extendOne c) i) :=
        commute_ascProd fun k hk => (h.commute_extendOne (by omega)).symm
      rw [ascProd_succ, ascProd_succ, mul_assoc _ (extendOne c i), mul_assoc, mul_assoc,
        ← mul_assoc (extendOne c i), h.braid_extendOne hj]
      simp only [mul_assoc]
      rw [← mul_assoc (ascProd (extendOne c) i), ← hc.eq, mul_assoc]
    · rw [ascProd_succ, mul_assoc, (h.commute_extendOne (by omega : i + 2 ≤ j)).symm.eq,
        ← mul_assoc, ascProd_mul_extendOne hlt (by omega), mul_assoc]

/-- The square of the full ascending product, without its last factor, carries the last braiding
to the first. -/
theorem ascProd_mul_ascProd_mul_last {n : ℕ} (hn : n + 1 = m) :
    extendOne c 0 * (ascProd (extendOne c) m * ascProd (extendOne c) n) =
      ascProd (extendOne c) m * ascProd (extendOne c) n * extendOne c n := by
  have hs : ∀ j ≤ n, ascProd (extendOne c) m * ascProd (extendOne c) j =
      ascProd (fun k => extendOne c (k + 1)) j * ascProd (extendOne c) m := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascProd_succ, ascProd_succ, ← mul_assoc, ih (by omega), mul_assoc,
        h.ascProd_mul_extendOne (by omega) le_rfl, mul_assoc]
  have hsplit : ∀ j, ascProd (extendOne c) (j + 1) =
      extendOne c 0 * ascProd (fun k => extendOne c (k + 1)) j := by
    intro j
    induction j with
    | zero => simp [ascProd_succ]
    | succ j ih => rw [ascProd_succ, ih, ascProd_succ (fun k => extendOne c (k + 1)), mul_assoc]
  have hm : ascProd (extendOne c) m = extendOne c 0 * ascProd (fun k => extendOne c (k + 1)) n := by
    have e := hsplit n
    simp only [hn] at e
    exact e
  rw [hs n le_rfl, ← mul_assoc, ← hm, ← hs n le_rfl, mul_assoc, ← ascProd_succ]
  simp only [hn]

/-- The relations of the elementary moves. -/
theorem moveRel {hole : Prop} (hp : ¬ hole → x⁻¹ * y * x * y⁻¹ = pointLoop (fromLast c) m) :
    MoveRel hole (moveT c) (moveP c y) (moveH c x) := by
  have hT := h.braid_moveT
  have hb : ∀ i, i + 1 < m → revInv c i * revInv c (i + 1) * revInv c i =
      revInv c (i + 1) * revInv c i * revInv c (i + 1) := fun i hi => by
    have e := h.braid_extendOne (i := m - 1 - (i + 1)) (by omega)
    rw [show m - 1 - (i + 1) + 1 = m - 1 - i by omega] at e
    simp only [revInv, ← mul_inv_rev, ← mul_assoc, e]
  have hc : ∀ i j, i + 2 ≤ j → j < m → Commute (revInv c i) (revInv c j) := fun i j hij hj =>
    (h.commute_extendOne (i := m - 1 - j) (j := m - 1 - i) (by omega)).symm.inv_inv
  have hx : ∀ i, 1 ≤ i → i < m → Commute (revInv c i) x⁻¹ := fun i h1 h2 => by
    simp only [revInv, extendOne, dif_pos (show m - 1 - i < m by omega)]
    exact (h.comm_x _ (by simp; omega)).inv_inv
  have hx0 : 0 < m → revInv c 0 * x⁻¹ * revInv c 0 * x⁻¹ =
      x⁻¹ * revInv c 0 * x⁻¹ * revInv c 0 := fun h0 => by
    simp only [revInv, extendOne, dif_pos (show m - 1 - 0 < m by omega), ← mul_inv_rev, inv_inj]
    have e := h.refl_x ⟨m - 1 - 0, by omega⟩ (by simp; omega)
    simp only [← mul_assoc] at e ⊢
    exact e.symm
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_, fun i => ?_, fun h0 => ?_⟩
  · intro i j hij
    have hy := h.comm_y i (by omega)
    have hsh := h.ascProd_mul_extendOne (i := i) (j := m) (by omega) le_rfl
    rw [extendOne_val, hij, extendOne_val] at hsh
    show ascProd (extendOne c) m * y * (c i)⁻¹ = (c j)⁻¹ * (ascProd (extendOne c) m * y)
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul, ← mul_assoc, ← hsh,
      mul_assoc _ (c i), hy.eq, ← mul_assoc]
  · intro i j hi hj
    obtain ⟨n, hn⟩ : ∃ n, n + 1 = m := ⟨i, hi⟩
    have hin : (i : ℕ) = n := by omega
    have hyA : Commute y (ascProd (extendOne c) n) := commute_ascProd fun k hk => by
      simp only [extendOne, dif_pos (show k < m by omega)]
      exact (h.comm_y _ (by simp; omega)).symm
    have hdy := h.refl_y i hi
    have h0 := h.ascProd_mul_ascProd_mul_last hn
    rw [← hin, extendOne_val, ← hj, extendOne_val] at h0
    have hD : ascProd (extendOne c) m = ascProd (extendOne c) i * c i := by
      rw [← extendOne_val c i, ← ascProd_succ]; simp only [hi]
    rw [← hin] at hyA
    show ascProd (extendOne c) m * y * (ascProd (extendOne c) m * y) * (c i)⁻¹ =
      (c j)⁻¹ * (ascProd (extendOne c) m * y) * (ascProd (extendOne c) m * y)
    rw [mul_assoc ((c j)⁻¹), eq_inv_mul_iff_mul_eq, ← mul_assoc (c j), mul_inv_eq_iff_eq_mul]
    set A := ascProd (extendOne c) (i : ℕ)
    set D := ascProd (extendOne c) m
    have e : D * y * (D * y) = D * A * (y * c i * y) := by
      calc D * y * (D * y) = D * (y * A) * (c i * y) := by
            conv_lhs => rw [show D * y * (D * y) = D * y * D * y from (mul_assoc _ _ _).symm]
            conv_lhs => arg 1; arg 2; rw [hD]
            simp only [mul_assoc]
        _ = D * A * (y * c i * y) := by rw [hyA.eq]; simp only [mul_assoc]
    calc c j * (D * y * (D * y)) = c j * (D * A) * (y * c i * y) := by
          rw [e]; simp only [mul_assoc]
      _ = D * A * (c i * y * c i * y) := by rw [h0]; simp only [mul_assoc]
      _ = D * A * (y * c i * y) * c i := by rw [hdy]; simp only [mul_assoc]
      _ = D * y * (D * y) * c i := by rw [e]
  · intro i
    induction hd : m - 1 - (i : ℕ) generalizing i with
    | zero =>
      have hi : (i : ℕ) + 1 = m := by omega
      have hxA : Commute x⁻¹ (ascProd (extendOne c) i) := commute_ascProd fun k hk => by
        simp only [extendOne, dif_pos (show k < m by omega)]
        exact (h.comm_x _ (by simp; omega)).symm.inv_left
      have hD : ascProd (extendOne c) m = ascProd (extendOne c) i * c i := by
        rw [← extendOne_val c i, ← ascProd_succ]; simp only [hi]
      have hlast : i.succ = Fin.last m := Fin.ext (by simp; omega)
      rw [moveH_castSucc, hlast, moveH_last, moveP, hD, moveT]
      have key : c i * y * ((c i)⁻¹ * x⁻¹ * (c i)⁻¹) = x⁻¹ * (c i * y) := by
        rw [eq_inv_mul_iff_mul_eq]
        calc x * (c i * y * ((c i)⁻¹ * x⁻¹ * (c i)⁻¹))
            = x * c i * y * (c i)⁻¹ * x⁻¹ * (c i)⁻¹ := by simp only [mul_assoc]
          _ = c i * y * c i * x * x⁻¹ * (c i)⁻¹ := by rw [h.cross i hi]
          _ = c i * y := by group
      rw [mul_assoc _ (c i), mul_assoc _ (c i * y), key, ← mul_assoc, ← hxA.eq, mul_assoc]
    | succ d ih =>
      have hi : (i : ℕ) + 1 < m := by omega
      let j : Fin m := ⟨i + 1, hi⟩
      have hsh : moveP c y * moveT c i = moveT c j * moveP c y := by
        have hy := h.comm_y i hi
        have e := h.ascProd_mul_extendOne (i := i) (j := m) (by omega) le_rfl
        rw [extendOne_val, show (i : ℕ) + 1 = (j : ℕ) from rfl, extendOne_val] at e
        rw [moveP, moveT, moveT, mul_assoc, ← hy.inv_left.eq, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← e, mul_inv_cancel_right]
      have ih' := ih j (show m - 1 - ((i : ℕ) + 1) = d by omega)
      rw [show j.castSucc = i.succ from rfl] at ih'
      calc moveP c y * moveH c x i.castSucc
          = (moveP c y * moveT c i) * moveH c x i.succ * moveT c i := by
            rw [moveH_castSucc]; simp only [mul_assoc]
        _ = moveT c j * (moveP c y * moveH c x i.succ) * moveT c i := by
            rw [hsh]; simp only [mul_assoc]
        _ = moveT c j * moveH c x j.succ * (moveP c y * moveT c i) := by
            rw [ih']; simp only [mul_assoc]
        _ = moveH c x i.succ * moveP c y := by
            rw [hsh, show i.succ = j.castSucc from rfl, moveH_castSucc c x j]
            simp only [mul_assoc]
  · intro i j
    exact commute_loopGen_loopGen hb hc hx hx0 (by omega) (by omega)
  · intro j i h1 h2
    have e : moveT c i = revInv c (m - 1 - i) := by
      rw [revInv, show m - 1 - (m - 1 - (i : ℕ)) = (i : ℕ) by omega, extendOne_val, moveT]
    have h1' : (j : ℕ) ≠ i := fun hh => h1 (Fin.ext hh)
    have h2' : (j : ℕ) ≠ (i : ℕ) + 1 := fun hh => h2 (Fin.ext (by simp [hh]))
    rw [e]
    rcases lt_or_gt_of_ne h1' with hlt | hgt
    · exact (commute_T_loopGen_of_add_two_le hb hc hx (by omega) (by omega)).symm
    · exact (commute_T_loopGen_of_lt hc hx (by omega) (by omega)).symm
  · rw [moveH_castSucc, mul_assoc (moveT c i), inv_mul_cancel_left]
  · have key : ∀ i (hi : i ≤ m), moveH c x 0 * ascProd (extendOne c) i =
        ascProd (fun k => (extendOne c k)⁻¹) i * moveH c x ⟨i, by omega⟩ := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have e : moveH c x ⟨i, by omega⟩ = (extendOne c i)⁻¹ * moveH c x ⟨i + 1, by omega⟩ *
            (extendOne c i)⁻¹ := by
          rw [show extendOne c i = c ⟨i, hi⟩ from extendOne_val c ⟨i, hi⟩]
          exact moveH_castSucc c x ⟨i, hi⟩
        rw [ascProd_succ, ← mul_assoc, ih (by omega), ascProd_succ, e]
        group
    have h1 := key m le_rfl
    have h2 := hp h0
    rw [pointLoop_fromLast] at h2
    rw [show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl, moveH_last] at h1
    rw [moveH_last, moveP, ← mul_assoc, h1]
    have h3 : ascProd (extendOne c) m =
        ascProd (fun k => (extendOne c k)⁻¹) m * (x⁻¹ * y * x * y⁻¹) := by
      rw [h2, mul_inv_cancel_left]
    rw [h3]
    group

end GenRel

end PuncturedTorusBraid
