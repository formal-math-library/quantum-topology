/-
Flags of glued tetrahedra and the walk around an edge.
-/
import Canon.TuraevViro.IdealTriangulation
import Mathlib.Data.Fintype.Perm

/-!
# Walking around an edge of glued tetrahedra

A flag is a tetrahedron with an order of its four vertices: the first two are the ends of an edge
and the last two are opposite to the two sides that contain this edge.  Crossing the side opposite
to the third vertex and then exchanging the last two vertices is a step of the walk around the edge.
Such a walk never comes back with its last two vertices exchanged, whether or not the ends of the
edge are exchanged too.  So an edge is glued to itself with its ends exchanged exactly when the
walk around it comes back with only its ends exchanged.

## Main definitions and results

* `ComparisonTheorems.IdealTriangulation.flagPoint`: points of a tetrahedron in the order of a flag.
* `ComparisonTheorems.IdealTriangulation.iff_of_mk_eq`: properties that glued points share.
* `ComparisonTheorems.IdealTriangulation.turn`: the step of the walk around an edge.
* `ComparisonTheorems.IdealTriangulation.eqvGen_swap_iff`: the edges that are glued to themselves with
  their ends exchanged.
-/

open Equiv TuraevViro

namespace ComparisonTheorems.IdealTriangulation

/-- Two involutions without fixed points generate a walk that never undoes the first of them. -/
theorem zpow_apply_ne_of_involutive {α : Type*} (s c : Perm α) (hs : s * s = 1) (hc : c * c = 1)
    (hs' : ∀ x, s x ≠ x) (hc' : ∀ x, c x ≠ x) (k : ℤ) (x : α) : ((s * c) ^ k) x ≠ s x := by
  have hinv : ∀ k : ℤ, s * (s * c) ^ k = (s * c) ^ (-k) * s := fun k => by
    have h1 : s * (s * c) * s⁻¹ = (s * c)⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left hs, inv_eq_of_mul_eq_one_left hc, ← mul_assoc, hs,
        one_mul]
    have h2 : s * (s * c) ^ k * s⁻¹ = (s * c) ^ (-k) := by
      rw [← conj_zpow, h1, inv_zpow, zpow_neg]
    rw [← h2, inv_mul_cancel_right]
  intro h
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · apply hs' (((s * c) ^ m) x)
    have : ((s * c) ^ (-m) * (s * c) ^ (2 * m)) x = ((s * c) ^ (-m) * s) x := congrArg _ h
    rw [← hinv, ← zpow_add] at this
    rw [← Perm.mul_apply, ← this]
    congr 2
    ring
  · apply hc' (((s * c) ^ m) x)
    have : ((s * c) ^ (-m) * (s * c) ^ (2 * m + 1)) x = ((s * c) ^ (-m) * s) x := congrArg _ h
    rw [← hinv, ← zpow_add, show -m + (2 * m + 1) = 1 + m by ring, zpow_add, zpow_one, mul_assoc,
      Perm.mul_apply, Perm.mul_apply, Perm.mul_apply] at this
    exact s.injective this

section Flags

variable {Tet Face : Type} (side : Face × Bool ≃ Tet × Fin 4) (perm : Face → Perm (Fin 4))

/-- The side across which a flag is left. -/
def exitSide (φ : Tet × Perm (Fin 4)) : Face × Bool :=
  side.symm (φ.1, φ.2 2)

/-- Crossing the side opposite to the third vertex of a flag. -/
def crossFun (φ : Tet × Perm (Fin 4)) : Tet × Perm (Fin 4) :=
  ((side ((exitSide side φ).1, !(exitSide side φ).2)).1,
    (if (exitSide side φ).2 then (perm (exitSide side φ).1)⁻¹ else perm (exitSide side φ).1) * φ.2)

variable {side perm}

/-- Crossing from the first side of a face. -/
theorem crossFun_of_false {φ : Tet × Perm (Fin 4)} {f : Face} (h : side (f, false) = (φ.1, φ.2 2)) :
    crossFun side perm φ = ((side (f, true)).1, perm f * φ.2) := by
  have : exitSide side φ = (f, false) := by rw [exitSide, ← h, side.symm_apply_apply]
  simp [crossFun, this]

/-- Crossing from the second side of a face. -/
theorem crossFun_of_true {φ : Tet × Perm (Fin 4)} {f : Face} (h : side (f, true) = (φ.1, φ.2 2)) :
    crossFun side perm φ = ((side (f, false)).1, (perm f)⁻¹ * φ.2) := by
  have : exitSide side φ = (f, true) := by rw [exitSide, ← h, side.symm_apply_apply]
  simp [crossFun, this]

/-- The side across which a flag is left belongs to a face. -/
theorem exists_side (side : Face × Bool ≃ Tet × Fin 4) (φ : Tet × Perm (Fin 4)) :
    ∃ f, side (f, false) = (φ.1, φ.2 2) ∨ side (f, true) = (φ.1, φ.2 2) := by
  obtain ⟨⟨f, b⟩, h⟩ := side.surjective (φ.1, φ.2 2)
  exact ⟨f, by cases b <;> simp [h]⟩

variable (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)
include hperm

/-- Crossing back. -/
theorem crossFun_crossFun (φ : Tet × Perm (Fin 4)) :
    crossFun side perm (crossFun side perm φ) = φ := by
  obtain ⟨f, h | h⟩ := exists_side side φ
  · rw [crossFun_of_false h, crossFun_of_true (f := f)]
    · simp [h]
    · rw [Perm.mul_apply, ← show (side (f, false)).2 = φ.2 2 by rw [h], hperm]
  · rw [crossFun_of_true h, crossFun_of_false (f := f)]
    · simp [h]
    · rw [Perm.mul_apply, ← show (side (f, true)).2 = φ.2 2 by rw [h], ← hperm]
      simp


/-- Crossing keeps no side. -/
theorem crossFun_ne {φ : Tet × Perm (Fin 4)} (h1 : (crossFun side perm φ).1 = φ.1)
    (h2 : (crossFun side perm φ).2 (2 : Fin 4) = φ.2 2) : False := by
  obtain ⟨f, h | h⟩ := exists_side side φ
  · rw [crossFun_of_false h] at h1 h2
    have h3 : (side (f, true)).2 = φ.2 2 := by
      rw [← hperm, h]
      exact h2
    have := side.injective ((Prod.ext h1 h3 : side (f, true) = (φ.1, φ.2 2)).trans h.symm)
    simp at this
  · rw [crossFun_of_true h] at h1 h2
    have h3 : (side (f, false)).2 = φ.2 2 := by
      rw [← h2, Perm.mul_apply, ← show (side (f, true)).2 = φ.2 2 by rw [h], ← hperm]
      simp
    have := side.injective ((Prod.ext h1 h3 : side (f, false) = (φ.1, φ.2 2)).trans h.symm)
    simp at this

end Flags

section Points

variable {Tet Face : Type}

/-- The tetrahedron with its four corners cut off. -/
abbrev Piece : Set (Fin 4 → ℝ) :=
  truncatedTetrahedron fun _ => True

/-- The points of the tetrahedron with its corners cut off. -/
theorem mem_piece {x : Fin 4 → ℝ} : x ∈ Piece ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, x i ≤ 2 / 3 :=
  ⟨fun h => ⟨h.1.1, h.1.2, fun i => h.2 i trivial⟩, fun h => ⟨⟨h.1, h.2.1⟩, fun i _ => h.2.2 i⟩⟩

/-- The point whose coordinates, read in the order of the flag, are the given ones. -/
def flagPoint (φ : Tet × Perm (Fin 4)) (x : Piece) : Σ _ : Tet, Piece :=
  ⟨φ.1, x.1 ∘ φ.2.symm, mem_piece.2 ⟨fun _ => (mem_piece.1 x.2).1 _,
    (Equiv.sum_comp φ.2.symm x.1).trans (mem_piece.1 x.2).2.1, fun _ => (mem_piece.1 x.2).2.2 _⟩⟩

variable {side : Face × Bool ≃ Tet × Fin 4} {perm : Face → Perm (Fin 4)}

/-- The point `q` lies opposite to `p` across a side that contains `p`. -/
def IsAcross (side : Face × Bool ≃ Tet × Fin 4) (perm : Face → Perm (Fin 4))
    (p q : Σ _ : Tet, Piece) : Prop :=
  ∃ a, p.2.1 a = 0 ∧ ∀ (ψ : Tet × Perm (Fin 4)) (w : Piece), ψ.2 2 = a → flagPoint ψ w = p →
    flagPoint (crossFun side perm ψ) w = q

/-- A gluing step goes across a side. -/
theorem isAcross_of_glueStep {p q : Σ _ : Tet, Piece}
    (h : GlueStep side perm (fun _ _ => True) p q) : IsAcross side perm p q := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  refine ⟨_, h2, fun ψ w ha hw => ?_⟩
  subst hw
  have h5 : side (f, false) = (ψ.1, ψ.2 2) := Prod.ext h1.symm ha.symm
  rw [crossFun_of_false h5]
  obtain ⟨t, q, hq⟩ := q
  subst h3
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  change _ = _ at h4
  rw [h4]
  rfl

/-- A gluing step read backwards goes across a side. -/
theorem isAcross_of_glueStep' (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)
    {p q : Σ _ : Tet, Piece} (h : GlueStep side perm (fun _ _ => True) p q) :
    IsAcross side perm q p := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  change (q.2 : Fin 4 → ℝ) = _ at h4
  refine ⟨(side (f, true)).2, ?_, fun ψ w ha hw => ?_⟩
  · rw [h4, ← hperm]
    simpa using h2
  · subst hw
    have h5 : side (f, true) = (ψ.1, ψ.2 2) := Prod.ext h3.symm ha.symm
    rw [crossFun_of_true h5]
    obtain ⟨t, p, hp⟩ := p
    subst h1
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    funext i
    refine (congrFun h4 (perm f i)).trans ?_
    simp

/-- A property that passes from each point to those across a side is the same for glued points. -/
theorem iff_of_mk_eq (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)
    {P : (Σ _ : Tet, Piece) → Prop} (hP : ∀ p q, IsAcross side perm p q → P p → P q)
    {p q : Σ _ : Tet, Piece}
    (h : (Quot.mk _ p : GluedSpace side perm fun _ _ => True) = Quot.mk _ q) : P p ↔ P q := by
  have key := Quot.eqvGen_exact h
  clear h
  induction key with
  | rel p q h => exact ⟨hP _ _ (isAcross_of_glueStep h), hP _ _ (isAcross_of_glueStep' hperm h)⟩
  | refl => exact Iff.rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- A point of the side across which a flag is left is glued to the point across it. -/
theorem mk_flagPoint_cross (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)
    (φ : Tet × Perm (Fin 4)) {x : Piece} (hx : x.1 2 = 0) :
    (Quot.mk _ (flagPoint φ x) : GluedSpace side perm fun _ _ => True) =
      Quot.mk _ (flagPoint (crossFun side perm φ) x) := by
  obtain ⟨f, h | h⟩ := exists_side side φ
  · rw [crossFun_of_false h]
    refine Quot.sound ⟨f, congrArg Prod.fst h.symm, ?_, rfl, rfl⟩
    rw [h]
    simpa [flagPoint] using hx
  · rw [crossFun_of_true h]
    refine (Quot.sound ⟨f, rfl, ?_, congrArg Prod.fst h.symm, ?_⟩).symm
    · have h6 : (perm f).symm (φ.2 2) = (side (f, false)).2 := by
        rw [Equiv.symm_apply_eq, hperm, h]
      rw [← h6]
      refine (congrArg x.1 ?_).trans hx
      change φ.2.symm (perm f ((perm f).symm (φ.2 2))) = 2
      simp
    · funext i
      change x.1 (φ.2.symm i) = x.1 (φ.2.symm (perm f ((perm f).symm i)))
      simp

end Points

section Walk

variable {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4} {perm : Face → Perm (Fin 4)}
  (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)

/-- Crossing the side opposite to the third vertex, as a permutation of the flags. -/
def cross : Perm (Tet × Perm (Fin 4)) where
  toFun := crossFun side perm
  invFun := crossFun side perm
  left_inv := crossFun_crossFun hperm
  right_inv := crossFun_crossFun hperm

/-- Listing the vertices of all flags in another order. -/
def reorder (Tet : Type) (τ : Perm (Fin 4)) : Perm (Tet × Perm (Fin 4)) :=
  (Equiv.refl _).prodCongr (Equiv.mulRight τ)

/-- One step of the walk around the edge of the first two vertices. -/
def turn : Perm (Tet × Perm (Fin 4)) :=
  reorder Tet (swap 2 3) * cross hperm

/-- The vertices of a flag in another order. -/
theorem reorder_apply (τ : Perm (Fin 4)) (φ : Tet × Perm (Fin 4)) :
    reorder Tet τ φ = (φ.1, φ.2 * τ) :=
  rfl

/-- Reordering twice. -/
theorem reorder_mul (τ τ' : Perm (Fin 4)) :
    reorder Tet τ * reorder Tet τ' = reorder Tet (τ' * τ) :=
  Equiv.ext fun φ => Prod.ext rfl (mul_assoc φ.2 τ' τ)

/-- Keeping the order. -/
theorem reorder_one : reorder Tet 1 = 1 :=
  Equiv.ext fun _ => rfl

/-- Crossing does not depend on the order of the first two vertices. -/
theorem commute_cross : Commute (reorder Tet (swap 0 1)) (cross hperm) := by
  refine Equiv.ext fun φ => ?_
  have h2 : (φ.2 * swap 0 1 : Perm (Fin 4)) 2 = φ.2 2 := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by decide) (by decide)]
  obtain ⟨f, h | h⟩ := exists_side side φ
  · have h' : side (f, false) = ((reorder Tet (swap 0 1) φ).1, (reorder Tet (swap 0 1) φ).2 2) :=
      h.trans (Prod.ext rfl h2.symm)
    change reorder Tet (swap 0 1) (crossFun side perm φ) = crossFun side perm _
    rw [crossFun_of_false h, crossFun_of_false h']
    rfl
  · have h' : side (f, true) = ((reorder Tet (swap 0 1) φ).1, (reorder Tet (swap 0 1) φ).2 2) :=
      h.trans (Prod.ext rfl h2.symm)
    change reorder Tet (swap 0 1) (crossFun side perm φ) = crossFun side perm _
    rw [crossFun_of_true h, crossFun_of_true h']
    rfl

/-- Crossing twice leads back. -/
theorem cross_mul_cross : cross hperm * cross hperm = 1 :=
  Equiv.ext (crossFun_crossFun hperm)

/-- The walk does not depend on the order of the ends of the edge. -/
theorem commute_turn : Commute (reorder Tet (swap 0 1)) (turn hperm) := by
  refine Commute.mul_right ?_ (commute_cross hperm)
  rw [Commute, SemiconjBy, reorder_mul, reorder_mul]
  congr 1
  decide

/-- The walk around an edge does not come back with its last two vertices exchanged. -/
theorem zpow_turn_ne (k : ℤ) (φ : Tet × Perm (Fin 4)) :
    (turn hperm ^ k) φ ≠ reorder Tet (swap 2 3) φ := by
  refine zpow_apply_ne_of_involutive _ _ ?_ (cross_mul_cross hperm) (fun φ h => ?_)
    (fun φ h => ?_) k φ
  · rw [reorder_mul, swap_mul_self, reorder_one]
  · have h2 : φ.2 (swap 2 3 2) = φ.2 2 := congrArg (fun ψ : Tet × Perm (Fin 4) => ψ.2 2) h
    exact absurd (φ.2.injective h2) (by decide)
  · exact crossFun_ne hperm (congrArg Prod.fst h)
      (congrArg (fun ψ : Tet × Perm (Fin 4) => ψ.2 2) h)

/-- The walk around an edge does not come back with its first two and its last two vertices
exchanged. -/
theorem zpow_turn_ne' (k : ℤ) (φ : Tet × Perm (Fin 4)) :
    (turn hperm ^ k) φ ≠ reorder Tet (swap 0 1 * swap 2 3) φ := by
  have h1 : turn hperm = reorder Tet (swap 0 1 * swap 2 3) *
      (reorder Tet (swap 0 1) * cross hperm) := by
    rw [← mul_assoc, reorder_mul, turn]
    congr 2
    decide
  rw [h1]
  refine zpow_apply_ne_of_involutive _ _ ?_ ?_ (fun φ h => ?_) (fun φ h => ?_) k φ
  · rw [reorder_mul, ← reorder_one]
    congr 1
    decide
  · rw [(commute_cross hperm).symm.mul_mul_mul_comm, reorder_mul, swap_mul_self, reorder_one,
      cross_mul_cross, one_mul]
  · have h2 : φ.2 ((swap 0 1 * swap 2 3 : Perm (Fin 4)) 2) = φ.2 2 :=
      congrArg (fun ψ : Tet × Perm (Fin 4) => ψ.2 2) h
    exact absurd (φ.2.injective h2) (by decide)
  · have h1 := congrArg (fun ψ => ψ.1) h
    have h2 := congrArg (fun ψ => ψ.2 2) h
    change (crossFun side perm φ).2 (swap 0 1 2) = φ.2 2 at h2
    rw [swap_apply_of_ne_of_ne (by decide) (by decide)] at h2
    exact crossFun_ne hperm h1 h2

/-- A step back of the walk around an edge. -/
theorem inv_turn : (turn hperm)⁻¹ = cross hperm * reorder Tet (swap 2 3) := by
  rw [turn, mul_inv_rev, inv_eq_of_mul_eq_one_left (cross_mul_cross hperm),
    inv_eq_of_mul_eq_one_left]
  rw [reorder_mul, swap_mul_self, reorder_one]

/-- The directed edge of a flag, from its first to its second vertex. -/
def flagEdge (φ : Tet × Perm (Fin 4)) : Tet × Fin 4 × Fin 4 :=
  (φ.1, φ.2 0, φ.2 1)

/-- The last two vertices of a flag do not matter for its directed edge. -/
theorem flagEdge_reorder_swap (φ : Tet × Perm (Fin 4)) :
    flagEdge (reorder Tet (swap 2 3) φ) = flagEdge φ := by
  have h0 : (swap 2 3 : Perm (Fin 4)) 0 = 0 := by decide
  have h1 : (swap 2 3 : Perm (Fin 4)) 1 = 1 := by decide
  simp [flagEdge, reorder_apply, h0, h1]

/-- Crossing a side that contains the edge of a flag is a step of the walk or of its inverse. -/
theorem exists_zpow_turn (φ : Tet × Perm (Fin 4)) {a : Fin 4} (h0 : a ≠ φ.2 0) (h1 : a ≠ φ.2 1) :
    ∃ (k : ℤ) (χ : Tet × Perm (Fin 4)), flagEdge χ = flagEdge φ ∧ χ.2 2 = a ∧
      flagEdge ((turn hperm ^ k) φ) = flagEdge (crossFun side perm χ) := by
  obtain ⟨i, rfl⟩ := φ.2.surjective a
  have hi : i = 2 ∨ i = 3 := by
    have h0' : i ≠ 0 := fun h => h0 (by rw [h])
    have h1' : i ≠ 1 := fun h => h1 (by rw [h])
    omega
  rcases hi with rfl | rfl
  · refine ⟨1, φ, rfl, rfl, ?_⟩
    rw [zpow_one]
    exact flagEdge_reorder_swap _
  · refine ⟨-1, reorder Tet (swap 2 3) φ, flagEdge_reorder_swap _, ?_, ?_⟩
    · exact congrArg φ.2 (by decide)
    · rw [zpow_neg_one, inv_turn]
      rfl

end Walk

section Reversed

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- A gluing step of directed edges is made by the walk around the edge. -/
theorem exists_flagEdge_eq_of_step {x y : T.Tet × Fin 4 × Fin 4} (h : T.DirectedEdgeStep x y)
    (φ : T.Tet × Perm (Fin 4)) (hφ : flagEdge φ = x) :
    ∃ k : ℤ, flagEdge ((turn T.perm_apex ^ k) φ) = y := by
  obtain ⟨f, h1, h2, h3, rfl⟩ := h
  subst hφ
  obtain ⟨k, χ, hχ, ha, h⟩ := exists_zpow_turn T.perm_apex φ h2.symm h3.symm
  refine ⟨k, h.trans ?_⟩
  have h4 : T.side (f, false) = (χ.1, χ.2 2) :=
    Prod.ext (h1.symm.trans (congrArg Prod.fst hχ).symm) ha.symm
  rw [crossFun_of_false h4, ← hχ]
  rfl

/-- A gluing step of directed edges is undone by the walk around the edge. -/
theorem exists_flagEdge_eq_of_step' {x y : T.Tet × Fin 4 × Fin 4} (h : T.DirectedEdgeStep x y)
    (φ : T.Tet × Perm (Fin 4)) (hφ : flagEdge φ = y) :
    ∃ k : ℤ, flagEdge ((turn T.perm_apex ^ k) φ) = x := by
  obtain ⟨f, h1, h2, h3, rfl⟩ := h
  have e0 : φ.2 0 = T.perm f x.2.1 := congrArg (fun z => z.2.1) hφ
  have e1 : φ.2 1 = T.perm f x.2.2 := congrArg (fun z => z.2.2) hφ
  obtain ⟨k, χ, hχ, ha, h⟩ := exists_zpow_turn T.perm_apex φ (a := (T.side (f, true)).2)
    (by rw [e0, ← T.perm_apex]; exact fun h => h2 ((T.perm f).injective h).symm)
    (by rw [e1, ← T.perm_apex]; exact fun h => h3 ((T.perm f).injective h).symm)
  refine ⟨k, h.trans ?_⟩
  have h4 : T.side (f, true) = (χ.1, χ.2 2) :=
    Prod.ext ((congrArg Prod.fst hφ).symm.trans (congrArg Prod.fst hχ).symm) ha.symm
  have c0 : χ.2 0 = T.perm f x.2.1 := (congrArg (fun z => z.2.1) hχ).trans e0
  have c1 : χ.2 1 = T.perm f x.2.2 := (congrArg (fun z => z.2.2) hχ).trans e1
  rw [crossFun_of_true h4]
  refine Prod.ext h1.symm (Prod.ext ?_ ?_)
  · change (T.perm f).symm (χ.2 0) = _
    rw [c0, symm_apply_apply]
  · change (T.perm f).symm (χ.2 1) = _
    rw [c1, symm_apply_apply]

/-- Crossing a side glues the directed edge of a flag to the next one. -/
theorem eqvGen_cross (φ : T.Tet × Perm (Fin 4)) :
    Relation.EqvGen T.DirectedEdgeStep (flagEdge φ) (flagEdge (crossFun T.side T.perm φ)) := by
  have h0 : φ.2 0 ≠ φ.2 2 := fun h => absurd (φ.2.injective h) (by decide)
  have h1 : φ.2 1 ≠ φ.2 2 := fun h => absurd (φ.2.injective h) (by decide)
  obtain ⟨f, h | h⟩ := exists_side T.side φ
  · rw [crossFun_of_false h]
    exact .rel _ _ ⟨f, by rw [h]; rfl, by rw [h]; exact h0, by rw [h]; exact h1, rfl⟩
  · rw [crossFun_of_true h]
    have h2 : (T.side (f, false)).2 = (T.perm f).symm (φ.2 2) := by
      rw [eq_symm_apply, T.perm_apex, h]
    refine .symm _ _ (.rel _ _ ⟨f, rfl, ?_, ?_, ?_⟩)
    · rw [h2]
      exact fun e => h0 ((T.perm f).symm.injective e)
    · rw [h2]
      exact fun e => h1 ((T.perm f).symm.injective e)
    · refine Prod.ext (congrArg Prod.fst h).symm (Prod.ext ?_ ?_)
      · exact ((T.perm f).apply_symm_apply (φ.2 0)).symm
      · exact ((T.perm f).apply_symm_apply (φ.2 1)).symm

/-- The walk around an edge passes through glued directed edges. -/
theorem eqvGen_zpow (k : ℤ) (φ : T.Tet × Perm (Fin 4)) :
    Relation.EqvGen T.DirectedEdgeStep (flagEdge φ) (flagEdge ((turn T.perm_apex ^ k) φ)) := by
  have h1 : ∀ φ : T.Tet × Perm (Fin 4),
      Relation.EqvGen T.DirectedEdgeStep (flagEdge φ) (flagEdge (turn T.perm_apex φ)) := fun φ =>
    (flagEdge_reorder_swap (crossFun T.side T.perm φ)).symm ▸ eqvGen_cross T φ
  induction k generalizing φ with
  | zero => exact .refl _
  | succ n ih =>
    rw [zpow_add_one, Perm.mul_apply]
    exact .trans _ _ _ (h1 φ) (ih _)
  | pred n ih =>
    rw [zpow_sub_one, Perm.mul_apply]
    refine .trans _ _ _ (.symm _ _ ?_) (ih _)
    have := h1 ((turn T.perm_apex)⁻¹ φ)
    rwa [← Perm.mul_apply, mul_inv_cancel] at this

/-- The walk around an edge comes back with only the ends of the edge exchanged exactly when the
edge is glued to itself with its ends exchanged. -/
theorem eqvGen_swap_iff (φ : T.Tet × Perm (Fin 4)) :
    Relation.EqvGen T.DirectedEdgeStep (φ.1, φ.2 0, φ.2 1) (φ.1, φ.2 1, φ.2 0) ↔
      ∃ k : ℤ, (turn T.perm_apex ^ k) φ = reorder T.Tet (swap 0 1) φ := by
  constructor
  · intro h
    have key : ∀ x y, Relation.EqvGen T.DirectedEdgeStep x y →
        (∀ φ : T.Tet × Perm (Fin 4), flagEdge φ = x →
          ∃ k : ℤ, flagEdge ((turn T.perm_apex ^ k) φ) = y) ∧
        ∀ φ : T.Tet × Perm (Fin 4), flagEdge φ = y →
          ∃ k : ℤ, flagEdge ((turn T.perm_apex ^ k) φ) = x := by
      intro x y h
      induction h with
      | rel x y h => exact ⟨exists_flagEdge_eq_of_step T h, exists_flagEdge_eq_of_step' T h⟩
      | refl x => exact ⟨fun φ h => ⟨0, h⟩, fun φ h => ⟨0, h⟩⟩
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' =>
        refine ⟨fun φ h => ?_, fun φ h => ?_⟩
        · obtain ⟨k, hk⟩ := ih.1 φ h
          obtain ⟨l, hl⟩ := ih'.1 _ hk
          exact ⟨l + k, by rw [zpow_add]; exact hl⟩
        · obtain ⟨k, hk⟩ := ih'.2 φ h
          obtain ⟨l, hl⟩ := ih.2 _ hk
          exact ⟨l + k, by rw [zpow_add]; exact hl⟩
    obtain ⟨k, hk⟩ := (key _ _ h).1 φ rfl
    refine ⟨k, ?_⟩
    set ψ := (turn T.perm_apex ^ k) φ with hψ
    have e : ψ = reorder T.Tet (φ.2⁻¹ * ψ.2) φ :=
      Prod.ext (congrArg (fun z => z.1) hk) (by simp [reorder_apply])
    have e0 : (φ.2⁻¹ * ψ.2) 0 = 1 := by
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
      exact congrArg (fun z => z.2.1) hk
    have e1 : (φ.2⁻¹ * ψ.2) 1 = 0 := by
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
      exact congrArg (fun z => z.2.2) hk
    have cases : ∀ τ : Perm (Fin 4), τ 0 = 1 → τ 1 = 0 →
      τ = swap 0 1 ∨ τ = swap 0 1 * swap 2 3 := by decide
    rcases cases _ e0 e1 with h | h
    · rw [e, h]
    · exact absurd (e.trans (by rw [h])) (zpow_turn_ne' T.perm_apex k φ)
  · rintro ⟨k, hk⟩
    have := eqvGen_zpow T k φ
    rw [hk] at this
    exact this

end Reversed

end ComparisonTheorems.IdealTriangulation
