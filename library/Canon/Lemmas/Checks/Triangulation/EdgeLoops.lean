/-
The closed normal path around an edge of an ordered gluing.
-/
import Canon.Topology.Triangulation.NormalPath
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Sign

/-!
# The closed normal path around an edge

From a tetrahedron edge one can walk around the edge of the glued space to which it belongs, by
leaving each tetrahedron through the other triangle at the edge.  In an oriented gluing this closed
normal path runs in the link of an end of the edge, passes every tetrahedron edge identified with
the first one exactly once, and passes all of them on the same side.

## Main results

* `Checks.OrderedGluing.isLinkCurve_around`
* `Checks.OrderedGluing.sum_edgeGlued`
-/

namespace Checks.OrderedGluing

/-- The correspondence of the vertices of two tetrahedra glued along the triangles opposite to `i`
and `i'`, which also takes `i` to `i'`. -/
def across (i i' : Fin 4) : Equiv.Perm (Fin 4) :=
  (finSuccEquiv' i).trans (finSuccEquiv' i').symm

/-- The vertex `i` goes to `i'`. -/
@[simp]
theorem across_self (i i' : Fin 4) : across i i' i = i' := by simp [across]

/-- The other vertices correspond in their order. -/
@[simp]
theorem across_succAbove (i i' : Fin 4) (l : Fin 3) :
    across i i' (i.succAbove l) = i'.succAbove l := by simp [across]

/-- The correspondences in the two directions are inverse to each other. -/
theorem across_mul_across (i i' : Fin 4) : across i' i * across i i' = 1 :=
  Equiv.ext fun k => by simp [across]

/-- The sign of the correspondence is `(-1) ^ (i + i')`. -/
theorem sign_across : ∀ i i' : Fin 4,
    (Equiv.Perm.sign (across i i') : ℤ) = (-1) ^ (i : ℕ) * (-1) ^ (i' : ℕ) := by decide

variable (K : OrderedGluing)

/-- A tetrahedron with its vertices in an order: the first two are the ends of an edge, and the
triangles at this edge are those opposite to the last two. -/
abbrev Flag : Type := Fin K.numTet × Equiv.Perm (Fin 4)

variable {K}

/-- The edge between the first two vertices. -/
def Flag.edge (x : Flag K) : Fin K.numTet × Fin 4 × Fin 4 := (x.1, x.2 0, x.2 1)

/-- The tetrahedron on the other side of the triangle opposite to the last vertex. -/
def Flag.cross (x : Flag K) : Flag K :=
  ((K.partner (x.1, x.2 3)).1, across (x.2 3) (K.partner (x.1, x.2 3)).2 * x.2)

/-- The exchange of the two triangles at the edge. -/
def Flag.turn (x : Flag K) : Flag K := (x.1, x.2 * Equiv.swap 2 3)

/-- Exchanging the two triangles twice changes nothing. -/
theorem Flag.turn_turn (x : Flag K) : x.turn.turn = x := by
  simp [Flag.turn, mul_assoc]

/-- Crossing the same triangle twice leads back. -/
theorem Flag.cross_cross (x : Flag K) : x.cross.cross = x := by
  have h : K.partner (x.cross.1, x.cross.2 3) = (x.1, x.2 3) := by
    simp [Flag.cross, K.partner_partner]
  rw [Flag.cross, h]
  refine Prod.ext rfl ?_
  show across (x.cross.2 3) (x.2 3) * x.cross.2 = x.2
  simp [Flag.cross, ← mul_assoc, across_mul_across]

/-- One step around the edge: through the triangle opposite to the last vertex into the next
tetrahedron, which is to be left through its other triangle at the edge. -/
def around : Equiv.Perm (Flag K) where
  toFun x := x.cross.turn
  invFun x := x.turn.cross
  left_inv x := by
    show x.cross.turn.turn.cross = x
    rw [Flag.turn_turn, Flag.cross_cross]
  right_inv x := by
    show x.turn.cross.cross.turn = x
    rw [Flag.cross_cross, Flag.turn_turn]

/-- The triangle through which a step goes is the entry triangle of the next tetrahedron. -/
theorem partner_eq_around (x : Flag K) :
    K.partner (x.1, x.2 3) = ((around x).1, (around x).2 2) := by
  simp [around, Flag.turn, Flag.cross]

/-- The ends of the edge correspond under the gluing. -/
theorem around_succAbove (x : Flag K) {n : Fin 4} (h₂ : n ≠ 2) (h₃ : n ≠ 3) {l : Fin 3}
    (h : x.2 n = (x.2 3).succAbove l) : (around x).2 n = ((around x).2 2).succAbove l := by
  simp [around, Flag.turn, Flag.cross, Equiv.swap_apply_of_ne_of_ne h₂ h₃, h]

/-- Crossing a triangle at the edge takes the edge to the corresponding one. -/
theorem edge_cross {x : Flag K} {k l : Fin 3} (hk : x.2 0 = (x.2 3).succAbove k)
    (hl : x.2 1 = (x.2 3).succAbove l) : x.cross.edge = ((K.partner (x.1, x.2 3)).1,
      (K.partner (x.1, x.2 3)).2.succAbove k, (K.partner (x.1, x.2 3)).2.succAbove l) := by
  simp [Flag.cross, Flag.edge, hk, hl]

/-- Exchanging the two triangles keeps the edge. -/
theorem edge_turn (x : Flag K) : x.turn.edge = x.edge := by
  simp [Flag.turn, Flag.edge, Equiv.swap_apply_of_ne_of_ne]

/-- An edge of a paired triangle is the one of the next or of the previous flag. -/
theorem edge_eq_of_edgeStep {x : Flag K} {e : Fin K.numTet × Fin 4 × Fin 4}
    (h : K.EdgeStep x.edge e) : e = (around x).edge ∨ e = (around.symm x).edge := by
  obtain ⟨i, k, l, hk, hl, rfl⟩ := h
  have key : ∀ (σ : Equiv.Perm (Fin 4)) (i : Fin 4), σ 0 ≠ i → σ 1 ≠ i → i = σ 3 ∨ i = σ 2 := by
    decide
  rcases key x.2 i (fun h => Fin.succAbove_ne i k (hk.symm.trans h))
    (fun h => Fin.succAbove_ne i l (hl.symm.trans h)) with rfl | rfl
  · exact .inl ((edge_cross hk hl).symm.trans (edge_turn x.cross).symm)
  · refine .inr (.symm ((edge_cross (x := x.turn) (k := k) (l := l) ?_ ?_).trans ?_))
    · simpa [Flag.turn, Flag.edge, Equiv.swap_apply_of_ne_of_ne] using hk
    · simpa [Flag.turn, Flag.edge, Equiv.swap_apply_of_ne_of_ne] using hl
    · simp [Flag.turn, Flag.edge]

/-- The steps between flags identify their edges. -/
theorem edgeStep_around (x : Flag K) : K.EdgeStep x.edge (around x).edge := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x.2.injective.ne (show (0 : Fin 4) ≠ 3 by decide))
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (x.2.injective.ne (show (1 : Fin 4) ≠ 3 by decide))
  exact ⟨x.2 3, k, l, hk.symm, hl.symm, (edge_turn x.cross).trans (edge_cross hk.symm hl.symm)⟩

/-- The identification of two edges in paired triangles is mutual. -/
theorem edgeStep_symm {e e' : Fin K.numTet × Fin 4 × Fin 4} (h : K.EdgeStep e e') :
    K.EdgeStep e' e := by
  obtain ⟨i, k, l, hk, hl, rfl⟩ := h
  exact ⟨(K.partner (e.1, i)).2, k, l, rfl, rfl, by simp [K.partner_partner, ← hk, ← hl]⟩

/-- In an oriented gluing a step keeps the side on which the edge is passed. -/
theorem sign_around {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε) (x : Flag K) :
    ε (around x).1 * Equiv.Perm.sign (around x).2 = ε x.1 * Equiv.Perm.sign x.2 := by
  have h := hε.2 (x.1, x.2 3)
  have h2 : ((-1 : ℤ) ^ ((x.2 3 : Fin 4) : ℕ)) * (-1) ^ ((x.2 3 : Fin 4) : ℕ) = 1 := by
    rw [← mul_pow]; simp
  simp only [around, Flag.turn, Flag.cross, Equiv.coe_fn_mk, map_mul, Units.val_mul, sign_across,
    Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide)]
  simp only [Units.val_neg, Units.val_one]
  linear_combination -((-1 : ℤ) ^ ((x.2 3 : Fin 4) : ℕ)) * Equiv.Perm.sign x.2 * h +
    ε x.1 * Equiv.Perm.sign x.2 * h2

/-- An edge and the side on which it is passed determine the flag. -/
theorem eq_of_edge_eq {x y : Flag K} (h : x.edge = y.edge)
    (hs : Equiv.Perm.sign x.2 = Equiv.Perm.sign y.2) : x = y := by
  have key : ∀ σ τ : Equiv.Perm (Fin 4), σ 0 = τ 0 → σ 1 = τ 1 →
      Equiv.Perm.sign σ = Equiv.Perm.sign τ → σ = τ := by decide
  simp only [Flag.edge, Prod.mk.injEq] at h
  exact Prod.ext h.1 (key _ _ h.2.1 h.2.2 hs)

/-- Walking around the edge one comes back, after passing different flags. -/
theorem exists_around (x : Flag K) : ∃ (m : ℕ) (y : Fin (m + 1) → Flag K), y 0 = x ∧
    (∀ k, y (k + 1) = around (y k)) ∧ Function.Injective y := by
  have hx : x ∈ Function.periodicPts around :=
    Function.Injective.mem_periodicPts around.injective x
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Function.minimalPeriod_pos_of_mem_periodicPts hx).ne'
  refine ⟨m, fun k => around^[k] x, rfl, fun k => ?_, fun k l h => ?_⟩
  · rw [← Function.iterate_succ_apply' around, ← Function.iterate_mod_minimalPeriod_eq (n := _ + 1),
      hm]
    simp [Fin.val_add]
  · exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (hm ▸ k.2)
      (hm ▸ l.2)).1 h)

variable {m : ℕ} {y : Fin (m + 1) → Flag K}

/-- **The walk around an edge is a closed normal path in the link of its first end.** -/
theorem isLinkCurve_around (h : ∀ k, y (k + 1) = around (y k)) :
    K.IsLinkCurve (fun k => ((y k).1, (y k).2 2, (y k).2 3)) fun k => (y k).2 0 := by
  refine ⟨fun k => ?_, fun k => ⟨(y k).2.injective.ne (by decide), ?_⟩⟩
  · show K.partner ((y k).1, (y k).2 3) = ((y (finRotate _ k)).1, (y (finRotate _ k)).2 2)
    rw [finRotate_apply, h]
    exact partner_eq_around _
  · obtain ⟨l, hl⟩ :=
      Fin.exists_succAbove_eq ((y k).2.injective.ne (show (0 : Fin 4) ≠ 3 by decide))
    refine ⟨l, hl.symm, ?_⟩
    show (y (k + 1)).2 0 = ((y (k + 1)).2 2).succAbove l
    rw [h]
    exact around_succAbove _ (by decide) (by decide) hl.symm

/-- **The edges passed are those identified with the first one.** -/
theorem edgeGlued_iff_exists_around (h : ∀ k, y (k + 1) = around (y k))
    (e : Fin K.numTet × Fin 4 × Fin 4) : K.EdgeGlued (y 0).edge e ↔ ∃ k, (y k).edge = e := by
  constructor
  · have step : ∀ {e e'}, K.EdgeStep e e' → (∃ k, (y k).edge = e) → ∃ k, (y k).edge = e' := by
      rintro _ e' he ⟨k, rfl⟩
      rcases edge_eq_of_edgeStep he with rfl | rfl
      · exact ⟨k + 1, by rw [h]⟩
      · exact ⟨k - 1, by rw [← around.symm_apply_apply (y (k - 1)), ← h, sub_add_cancel]⟩
    have key : ∀ {e e'}, K.EdgeGlued e e' → ((∃ k, (y k).edge = e) ↔ ∃ k, (y k).edge = e') := by
      intro e e' he
      induction he with
      | rel e e' he => exact ⟨step he, step (edgeStep_symm he)⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact fun he => (key he).1 ⟨0, rfl⟩
  · rintro ⟨k, rfl⟩
    induction k using Fin.induction with
    | zero => exact .refl _
    | succ k ih =>
      rw [← Fin.coeSucc_eq_succ, h]
      exact ih.trans _ _ _ (.rel _ _ (edgeStep_around _))

/-- All edges are passed on the same side. -/
theorem sign_eq_of_around {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε)
    (h : ∀ k, y (k + 1) = around (y k)) (k : Fin (m + 1)) :
    ε (y k).1 * Equiv.Perm.sign (y k).2 = ε (y 0).1 * Equiv.Perm.sign (y 0).2 := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih => rw [← Fin.coeSucc_eq_succ, h, sign_around hε, ih]

open Classical in
/-- **Each of these edges is passed once.** -/
theorem sum_edgeGlued {A : Type*} [AddCommMonoid A] {ε : Fin K.numTet → ℤ}
    (hε : K.IsOrientation ε) (h : ∀ k, y (k + 1) = around (y k)) (hy : Function.Injective y)
    (g : Fin K.numTet × Fin 4 × Fin 4 → A) :
    ∑ e with K.EdgeGlued (y 0).edge e, g e = ∑ k, g (y k).edge := by
  have hi : Function.Injective fun k => (y k).edge := fun k l hkl => by
    have h₁ : (y k).1 = (y l).1 := (Prod.ext_iff.1 hkl).1
    have hs := (sign_eq_of_around hε h k).trans (sign_eq_of_around hε h l).symm
    have h₀ : ε (y l).1 ≠ 0 := by rcases hε.1 (y l).1 with e | e <;> simp [e]
    rw [h₁] at hs
    exact hy (eq_of_edge_eq hkl (Units.ext (mul_left_cancel₀ h₀ hs)))
  have he : Finset.univ.filter (K.EdgeGlued (y 0).edge) =
      Finset.univ.image fun k => (y k).edge := by
    ext e
    simp [edgeGlued_iff_exists_around h]
  rw [he, Finset.sum_image hi.injOn]

end Checks.OrderedGluing
