/-
Positions of the points near an edge of glued tetrahedra.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Flags
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Topology.Instances.Complex

/-!
# Points near an edge of glued tetrahedra

The tetrahedra around an edge, one for each step of the walk around it, are laid out as equal
sectors around the origin of the plane.  A point near the edge gets a position: a point of the plane
and its two coordinates at the ends of the edge.  Points with one position are glued, and glued
points have one position unless the walk comes back with the ends of the edge exchanged.

## Main definitions and results

* `ComparisonTheorems.IdealTriangulation.position`: the position of a point near an edge.
* `ComparisonTheorems.IdealTriangulation.edgePoint_eq_of_position_eq`: points with one position are glued.
* `ComparisonTheorems.IdealTriangulation.position_eq_or`: positions of glued points.
* `ComparisonTheorems.IdealTriangulation.isOpen_setOf_position`: open sets near an edge.
-/

open Equiv TuraevViro Complex Topology
open scoped Real

noncomputable section

namespace ComparisonTheorems.IdealTriangulation

/-- The point of the plane in the `k`-th of `N` equal sectors with the coordinates `a` and `d`. -/
def planar (N : ℕ) (k : ℤ) (a d : ℝ) : ℂ :=
  (a + d : ℝ) * exp ((2 * π * (k + d / (a + d)) / N : ℝ) * I)

/-- The distance from the origin. -/
theorem norm_planar (N : ℕ) (k : ℤ) {a d : ℝ} (h : 0 ≤ a + d) : ‖planar N k a d‖ = a + d := by
  rw [planar, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg h]

/-- The last ray of a sector is the first of the next one. -/
theorem planar_zero_left (N : ℕ) (k : ℤ) (d : ℝ) : planar N k 0 d = planar N (k + 1) d 0 := by
  rcases eq_or_ne d 0 with rfl | h
  · simp [planar]
  · simp [planar, h]

/-- The points of a sector depend continuously on their coordinates. -/
theorem continuous_planar (N : ℕ) (k : ℤ) {Y : Type*} [TopologicalSpace Y] {a d : Y → ℝ}
    (ha : Continuous a) (hd : Continuous d) : Continuous fun y => planar N k (a y) (d y) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases eq_or_ne (a y + d y) 0 with h | h
  · have h0 : planar N k (a y) (d y) = 0 := by simp [planar, h]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have h1 : ∀ y, ‖planar N k (a y) (d y)‖ = ‖a y + d y‖ := fun y => by
      rw [planar, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real]
    simp only [h1]
    have := ((ha.add hd).norm.tendsto y)
    simpa [h] using this
  · unfold planar
    have h2 : ContinuousAt (fun y => d y / (a y + d y)) y :=
      hd.continuousAt.div (ha.add hd).continuousAt h
    fun_prop

/-- Points of the plane that agree have one distance from the origin. -/
theorem add_eq_of_planar_eq {N : ℕ} {k k' : ℤ} {a d a' d' : ℝ} (h1 : 0 ≤ a + d) (h2 : 0 ≤ a' + d')
    (h : planar N k a d = planar N k' a' d') : a + d = a' + d' := by
  rw [← norm_planar N k h1, h, norm_planar N k' h2]

/-- Points of the plane that agree, off the origin, have one angle up to full turns. -/
theorem exists_eq_of_planar_eq {N : ℕ} (hN : N ≠ 0) {k k' : ℤ} {a d a' d' : ℝ} (h1 : 0 < a + d)
    (h2 : 0 ≤ a' + d') (h : planar N k a d = planar N k' a' d') :
    ∃ m : ℤ, k + d / (a + d) = k' + d' / (a + d) + m * N := by
  have h3 := add_eq_of_planar_eq h1.le h2 h
  have h4 : ((a + d : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
  rw [planar, planar, ← h3] at h
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h4 h)
  refine ⟨m, ?_⟩
  have h5 := congrArg im hm
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, add_im,
    intCast_re, intCast_im, zero_mul, mul_re, re_ofNat, im_ofNat, sub_zero] at h5
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hpi := Real.pi_ne_zero
  field_simp at h5 ⊢
  linarith

/-- The coordinates of a point in another order. -/
def permute (w : Piece) (τ : Perm (Fin 4)) : Piece :=
  ⟨w.1 ∘ τ, mem_piece.2 ⟨fun _ => (mem_piece.1 w.2).1 _,
    (Equiv.sum_comp τ w.1).trans (mem_piece.1 w.2).2.1, fun _ => (mem_piece.1 w.2).2.2 _⟩⟩

/-- The barycentric coordinates add up to one. -/
theorem add_eq_one (w : Piece) : w.1 0 + w.1 1 + (w.1 2 + w.1 3) = 1 := by
  rw [← (mem_piece.1 w.2).2.1, Fin.sum_univ_four, add_assoc (w.1 0 + w.1 1)]

/-- Near an edge the coordinates of its ends are large. -/
theorem quarter_le (w : Piece) (h : w.1 2 + w.1 3 ≤ 1 / 12) : 1 / 4 ≤ w.1 0 ∧ 1 / 4 ≤ w.1 1 := by
  have h1 := add_eq_one w
  have h2 := (mem_piece.1 w.2).2.2
  constructor <;> linarith [h2 0, h2 1]

/-- The last two coordinates have a nonnegative sum. -/
theorem add_nonneg' (w : Piece) : 0 ≤ w.1 2 + w.1 3 :=
  add_nonneg ((mem_piece.1 w.2).1 2) ((mem_piece.1 w.2).1 3)

variable {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4} {perm : Face → Perm (Fin 4)}

/-- Reordering the vertices and the coordinates keeps the point. -/
theorem flagPoint_reorder (φ : Tet × Perm (Fin 4)) (w : Piece) (τ : Perm (Fin 4)) :
    flagPoint (reorder Tet τ φ) (permute w τ) = flagPoint φ w := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => congrArg w.1 ?_)))
  exact τ.apply_symm_apply _

/-- The position of a point near an edge in the `k`-th of `N` sectors around it: a point of the
plane and the coordinates of the ends of the edge. -/
def position (N : ℕ) (k : ℤ) (w : Piece) : ℂ × ℝ × ℝ :=
  (planar N k (w.1 2) (w.1 3), w.1 0, w.1 1)

variable (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)
  (φ : Tet × Perm (Fin 4)) (N : ℕ)

/-- The point `p` lies in a sector around the edge of the flag `φ`, at the position `e`. -/
def IsAt (e : ℂ × ℝ × ℝ) (p : Σ _ : Tet, Piece) : Prop :=
  ∃ (k : ℤ) (w : Piece), flagPoint ((turn hperm ^ k) φ) w = p ∧ position N k w = e

/-- The point across a side has the same positions near an edge. -/
theorem isAt_of_isAcross {e : ℂ × ℝ × ℝ} (he : ‖e.1‖ ≤ 1 / 12) {p q : Σ _ : Tet, Piece}
    (h : IsAcross side perm p q) (hp : IsAt hperm φ N e p) : IsAt hperm φ N e q := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨k, w, rfl, rfl⟩ := hp
  set ψ := (turn hperm ^ k) φ with hψ
  obtain ⟨i, rfl⟩ := ψ.2.surjective a
  have hi : w.1 i = 0 := by
    refine Eq.trans (congrArg w.1 ?_) ha
    exact (ψ.2.symm_apply_apply i).symm
  change ‖planar N k (w.1 2) (w.1 3)‖ ≤ 1 / 12 at he
  rw [norm_planar N k (add_nonneg' w)] at he
  obtain ⟨h0, h1⟩ := quarter_le w he
  have hi' : i = 2 ∨ i = 3 := by
    have h0' : i ≠ 0 := fun h => by rw [h] at hi; linarith
    have h1' : i ≠ 1 := fun h => by rw [h] at hi; linarith
    omega
  rcases hi' with rfl | rfl
  · refine ⟨k + 1, permute w (swap 2 3), ?_, ?_⟩
    · rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, ← hψ, ← h ψ w rfl rfl]
      exact flagPoint_reorder (cross hperm ψ) w (swap 2 3)
    · refine Prod.ext ?_ rfl
      change planar N (k + 1) (w.1 3) (w.1 2) = planar N k (w.1 2) (w.1 3)
      rw [hi, planar_zero_left]
  · refine ⟨k - 1, permute w (swap 2 3), ?_, ?_⟩
    · rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, ← hψ, inv_turn]
      exact h (reorder Tet (swap 2 3) ψ) (permute w (swap 2 3)) rfl (flagPoint_reorder ψ w _)
    · refine Prod.ext ?_ rfl
      change planar N (k - 1) (w.1 3) (w.1 2) = planar N k (w.1 2) (w.1 3)
      rw [hi, planar_zero_left, sub_add_cancel]

variable (side perm) in
/-- The point of the glued space that a point of a tetrahedron gives. -/
def toGluedSpace (p : Σ _ : Tet, Piece) : GluedSpace side perm fun _ _ => True :=
  Quot.mk _ p

/-- The glued space is a quotient. -/
theorem isQuotientMap_toGluedSpace : IsQuotientMap (toGluedSpace side perm) :=
  isQuotientMap_quot_mk

/-- The point of the glued space in the `k`-th sector around the edge of the flag `φ`. -/
def edgePoint (k : ℤ) (w : Piece) : GluedSpace side perm fun _ _ => True :=
  toGluedSpace side perm (flagPoint ((turn hperm ^ k) φ) w)

/-- A point of the side between two sectors belongs to both. -/
theorem edgePoint_succ (k : ℤ) {w : Piece} (hw : w.1 2 = 0) :
    edgePoint hperm φ k w = edgePoint hperm φ (k + 1) (permute w (swap 2 3)) := by
  refine (mk_flagPoint_cross hperm _ hw).trans (congrArg _ ?_)
  rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
  exact (flagPoint_reorder (cross hperm ((turn hperm ^ k) φ)) w (swap 2 3)).symm

/-- Points with the same four coordinates agree. -/
theorem piece_eq_of_coord_eq {w w' : Piece} (h0 : w.1 0 = w'.1 0) (h1 : w.1 1 = w'.1 1)
    (h2 : w.1 2 = w'.1 2) (h3 : w.1 3 = w'.1 3) : w = w' := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- Exchanging the last two coordinates. -/
theorem permute_eq {w w' : Piece} (h0 : w.1 0 = w'.1 0) (h1 : w.1 1 = w'.1 1) (h2 : w.1 3 = w'.1 2)
    (h3 : w.1 2 = w'.1 3) : permute w (swap 2 3) = w' :=
  piece_eq_of_coord_eq h0 h1 h2 h3

/-- The points of the edge belong to all sectors. -/
theorem edgePoint_eq_of_axis {w : Piece} (h2 : w.1 2 = 0) (h3 : w.1 3 = 0) (k : ℤ) :
    edgePoint hperm φ k w = edgePoint hperm φ 0 w := by
  have h : ∀ k, edgePoint hperm φ k w = edgePoint hperm φ (k + 1) w := fun k => by
    conv_rhs => rw [← permute_eq (w := w) (w' := w) rfl rfl (h3.trans h2.symm) (h2.trans h3.symm)]
    exact edgePoint_succ hperm φ k h2
  induction k with
  | zero => rfl
  | succ n ih => rw [← h, ih]
  | pred n ih => rw [h, sub_add_cancel, ih]

/-- After a full turn the sectors repeat. -/
theorem edgePoint_add_mul {φ : Tet × Perm (Fin 4)} {N : ℕ} (hN : (turn hperm ^ N) φ = φ) (k m : ℤ)
    (w : Piece) : edgePoint hperm φ (k + m * N) w = edgePoint hperm φ k w := by
  have h : (turn hperm ^ (m * N)) φ = φ := by
    rw [mul_comm, zpow_mul, zpow_natCast]
    exact Perm.zpow_apply_eq_self_of_apply_eq_self hN m
  rw [edgePoint, zpow_add, Perm.mul_apply, h]
  rfl

/-- Points near an edge with the same position are glued. -/
theorem edgePoint_eq_of_position_eq {φ : Tet × Perm (Fin 4)} {N : ℕ} (hN0 : N ≠ 0)
    (hN : (turn hperm ^ N) φ = φ) {k k' : ℤ} {w w' : Piece}
    (h : position N k w = position N k' w') : edgePoint hperm φ k w = edgePoint hperm φ k' w' := by
  have hz : planar N k (w.1 2) (w.1 3) = planar N k' (w'.1 2) (w'.1 3) := congrArg (fun e => e.1) h
  have h0 : w.1 0 = w'.1 0 := congrArg (fun e => e.2.1) h
  have h1 : w.1 1 = w'.1 1 := congrArg (fun e => e.2.2) h
  have hr := add_eq_of_planar_eq (add_nonneg' w) (add_nonneg' w') hz
  have p2 := (mem_piece.1 w.2).1 2
  have p3 := (mem_piece.1 w.2).1 3
  have p2' := (mem_piece.1 w'.2).1 2
  have p3' := (mem_piece.1 w'.2).1 3
  rcases (add_nonneg' w).eq_or_lt with hr0 | hr0
  · obtain rfl : w = w' := piece_eq_of_coord_eq h0 h1 (by linarith) (by linarith)
    rw [edgePoint_eq_of_axis hperm φ (by linarith) (by linarith) k,
      edgePoint_eq_of_axis hperm φ (by linarith) (by linarith) k']
  · obtain ⟨m, hm⟩ := exists_eq_of_planar_eq hN0 hr0 (add_nonneg' w') hz
    rw [← edgePoint_add_mul hperm hN k' m]
    set l := k' + m * N with hl
    have hkl : ((k - l : ℤ) : ℝ) * (w.1 2 + w.1 3) = w'.1 3 - w.1 3 := by
      rw [hl]
      push_cast
      field_simp at hm
      linarith
    have hk1 : k - l = 0 ∨ k - l = 1 ∨ k - l = -1 := by
      have : ((k - l : ℤ) : ℝ) ≤ 1 := by
        by_contra hlt
        nlinarith
      have : -1 ≤ ((k - l : ℤ) : ℝ) := by
        by_contra hlt
        nlinarith
      have h3 : k - l ≤ 1 := by exact_mod_cast ‹((k - l : ℤ) : ℝ) ≤ 1›
      have h4 : -1 ≤ k - l := by exact_mod_cast this
      omega
    rcases hk1 with hk | hk | hk
    · rw [hk] at hkl
      push_cast at hkl
      rw [piece_eq_of_coord_eq h0 h1 (by linarith) (by linarith), sub_eq_zero.1 hk]
    · rw [hk] at hkl
      push_cast at hkl
      rw [show k = l + 1 by omega, ← permute_eq (w := w') (w' := w) h0.symm h1.symm (by linarith)
        (by linarith)]
      exact (edgePoint_succ hperm φ l (by linarith)).symm
    · rw [hk] at hkl
      push_cast at hkl
      rw [show l = k + 1 by omega, ← permute_eq (w := w) (w' := w') h0 h1 (by linarith)
        (by linarith)]
      exact edgePoint_succ hperm φ k (by linarith)

/-- The number of sectors around the edge of a flag: the length of the walk around it. -/
def sectors : ℕ :=
  Function.minimalPeriod (turn hperm) φ

/-- The walk around an edge is back after multiples of its length. -/
theorem zpow_turn_eq_iff (k : ℤ) : (turn hperm ^ k) φ = φ ↔ (sectors hperm φ : ℤ) ∣ k :=
  MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := turn hperm) (b := φ)

/-- There is at least one sector. -/
theorem sectors_ne_zero [Finite Tet] : sectors hperm φ ≠ 0 := by
  have h := (turn hperm).injective.mem_periodicPts φ
  exact (Function.minimalPeriod_pos_of_mem_periodicPts h).ne'

/-- After a full turn the sectors of the plane repeat. -/
theorem planar_add_mul {N : ℕ} (hN : N ≠ 0) (k m : ℤ) (a d : ℝ) :
    planar N (k + m * N) a d = planar N k a d := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [planar, planar]
  congr 1
  refine exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  have : (2 * π * ((k + m * N : ℤ) + d / (a + d)) / N : ℝ) =
      2 * π * (k + d / (a + d)) / N + m * (2 * π) := by
    push_cast
    field_simp
    ring
  rw [this]
  push_cast
  ring

/-- The flag of a point near an edge is known up to the order of the ends of the edge and of the
last two vertices. -/
theorem reorder_of_flagPoint_eq {ψ ψ' : Tet × Perm (Fin 4)} {v w : Piece}
    (hv : v.1 2 + v.1 3 ≤ 1 / 12) (hw : w.1 2 + w.1 3 ≤ 1 / 12)
    (h : flagPoint ψ v = flagPoint ψ' w) :
    ∃ τ : Perm (Fin 4), (τ = 1 ∨ τ = swap 0 1 ∨ τ = swap 2 3 ∨ τ = swap 0 1 * swap 2 3) ∧
      ψ = reorder Tet τ ψ' ∧ v = permute w τ := by
  have h1 : ψ.1 = ψ'.1 := congrArg Sigma.fst h
  have h2 : v.1 ∘ ψ.2.symm = w.1 ∘ ψ'.2.symm := congrArg (fun p => p.2.1) h
  have h3 : v = permute w (ψ'.2⁻¹ * ψ.2) := by
    refine Subtype.ext (funext fun i => ?_)
    have := congrFun h2 (ψ.2 i)
    simpa [permute] using this
  refine ⟨ψ'.2⁻¹ * ψ.2, ?_, Prod.ext h1 (by simp [reorder_apply]), h3⟩
  set τ := ψ'.2⁻¹ * ψ.2
  obtain ⟨v0, v1⟩ := quarter_le v hv
  have w2 := (mem_piece.1 w.2).1 2
  have w3 := (mem_piece.1 w.2).1 3
  have e : ∀ i, v.1 i = w.1 (τ i) := fun i => by rw [h3]; rfl
  have small : ∀ i, i = 2 ∨ i = 3 → w.1 i ≤ 1 / 12 := by
    rintro i (rfl | rfl) <;> linarith
  have t0 : τ 0 = 0 ∨ τ 0 = 1 := by
    by_contra hne
    have := small (τ 0) (by omega)
    rw [← e] at this
    linarith
  have t1 : τ 1 = 0 ∨ τ 1 = 1 := by
    by_contra hne
    have := small (τ 1) (by omega)
    rw [← e] at this
    linarith
  have cases : ∀ τ : Perm (Fin 4), (τ 0 = 0 ∨ τ 0 = 1) → (τ 1 = 0 ∨ τ 1 = 1) →
      (τ = 1 ∨ τ = swap 0 1 ∨ τ = swap 2 3 ∨ τ = swap 0 1 * swap 2 3) := by decide
  exact cases τ t0 t1

/-- Glued points near an edge have the same position, or the edge is glued to itself with its ends
exchanged. -/
theorem position_eq_or [Finite Tet] {k k' : ℤ} {w w' : Piece} (hw : w.1 2 + w.1 3 ≤ 1 / 12)
    (hw' : w'.1 2 + w'.1 3 ≤ 1 / 12) (h : edgePoint hperm φ k w = edgePoint hperm φ k' w') :
    position (sectors hperm φ) k w = position (sectors hperm φ) k' w' ∨
      ∃ j : ℤ, (turn hperm ^ j) φ = reorder Tet (swap 0 1) φ ∧
        position (sectors hperm φ) k w =
          position (sectors hperm φ) (k' + j) (permute w' (swap 0 1)) := by
  set N := sectors hperm φ with hN
  have he : ‖(position N k w).1‖ ≤ 1 / 12 := by
    change ‖planar N k (w.1 2) (w.1 3)‖ ≤ 1 / 12
    rwa [norm_planar N k (add_nonneg' w)]
  obtain ⟨l, v, hv, hl⟩ := (iff_of_mk_eq hperm (fun p q => isAt_of_isAcross hperm φ N he) h).1
    ⟨k, w, rfl, rfl⟩
  have hv' : v.1 2 + v.1 3 ≤ 1 / 12 := by
    rw [← hl] at he
    change ‖planar N l (v.1 2) (v.1 3)‖ ≤ 1 / 12 at he
    rwa [norm_planar N l (add_nonneg' v)] at he
  obtain ⟨τ, hτ, h1, rfl⟩ := reorder_of_flagPoint_eq hv' hw' hv
  have h2 : (turn hperm ^ l) φ = (turn hperm ^ (l - k')) ((turn hperm ^ k') φ) := by
    rw [← Perm.mul_apply, ← zpow_add, sub_add_cancel]
  rcases hτ with rfl | rfl | rfl | rfl
  · left
    rw [← hl]
    have h3 : (turn hperm ^ (l - k')) φ = φ := by
      rw [reorder_one, Perm.one_apply] at h1
      rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, h1, ← Perm.mul_apply, ← zpow_add,
        neg_add_cancel, zpow_zero, Perm.one_apply]
    obtain ⟨m, hm⟩ := (zpow_turn_eq_iff hperm φ _).1 h3
    rw [← hN] at hm
    have h4 : l = k' + m * N := by rw [mul_comm]; omega
    rw [h4]
    exact Prod.ext (planar_add_mul (sectors_ne_zero hperm φ) k' m _ _) rfl
  · right
    refine ⟨l - k', ?_, by rw [← hl, add_sub_cancel]⟩
    rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, h1]
    have h5 := ((commute_turn hperm).zpow_right (-k')).eq
    rw [← Perm.mul_apply, ← h5, Perm.mul_apply, ← Perm.mul_apply (turn hperm ^ (-k')), ← zpow_add,
      neg_add_cancel, zpow_zero, Perm.one_apply]
  · exact absurd (h2.symm.trans h1) (zpow_turn_ne hperm _ _)
  · exact absurd (h2.symm.trans h1) (zpow_turn_ne' hperm _ _)

/-- Reordering the coordinates is continuous. -/
theorem continuous_permute (τ : Perm (Fin 4)) : Continuous fun w => permute w τ :=
  Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_apply (τ i)).comp continuous_subtype_val :
      Continuous fun w : Piece => (w.1 ∘ τ : Fin 4 → ℝ)) _

/-- The coordinates of a flag give an open map. -/
theorem isOpenMap_flagPoint (ψ : Tet × Perm (Fin 4)) : IsOpenMap (flagPoint ψ) := by
  have h : IsOpenMap fun w => permute w ψ.2.symm :=
    (Homeomorph.mk ⟨fun w => permute w ψ.2.symm, fun w => permute w ψ.2,
      fun w => Subtype.ext (funext fun i => congrArg w.1 (ψ.2.symm_apply_apply i)),
      fun w => Subtype.ext (funext fun i => congrArg w.1 (ψ.2.apply_symm_apply i))⟩
      (continuous_permute _) (continuous_permute _)).isOpenMap
  exact isOpenMap_sigmaMk.comp h

/-- The coordinates of a flag give a continuous map. -/
theorem continuous_flagPoint (ψ : Tet × Perm (Fin 4)) : Continuous (flagPoint ψ) :=
  continuous_sigmaMk.comp (continuous_permute ψ.2.symm)

/-- The position is continuous. -/
theorem continuous_position (N : ℕ) (k : ℤ) : Continuous (position N k) := by
  have h : ∀ i, Continuous fun w : Piece => w.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  exact (continuous_planar N k (h 2) (h 3)).prodMk ((h 0).prodMk (h 1))

/-- The points near an edge with positions in an open set form an open set. -/
theorem isOpen_setOf_position {A : Set (ℂ × ℝ × ℝ)} (hA : IsOpen A)
    (hA' : ∀ e ∈ A, ‖e.1‖ ≤ 1 / 12) :
    IsOpen {x | ∃ k w, position N k w ∈ A ∧ edgePoint hperm φ k w = x} := by
  refine isQuotientMap_toGluedSpace.isOpen_preimage.1 ?_
  have h : toGluedSpace side perm ⁻¹'
      {x | ∃ k w, position N k w ∈ A ∧ edgePoint hperm φ k w = x} =
      ⋃ k : ℤ, flagPoint ((turn hperm ^ k) φ) '' (position N k ⁻¹' A) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, w, hw, h⟩
      obtain ⟨l, v, hv, hl⟩ := (iff_of_mk_eq hperm
        (fun p q => isAt_of_isAcross hperm φ N (hA' _ hw)) h).1 ⟨k, w, rfl, rfl⟩
      exact ⟨l, v, by rwa [hl], hv⟩
    · rintro ⟨k, w, hw, rfl⟩
      exact ⟨k, w, hw, rfl⟩
  rw [h]
  exact isOpen_iUnion fun k => isOpenMap_flagPoint _ _ (hA.preimage (continuous_position N k))

end ComparisonTheorems.IdealTriangulation
