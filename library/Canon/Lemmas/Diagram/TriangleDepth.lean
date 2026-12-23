/-
The faces of a code after a strand is moved across a triangle, and its depth functions.
-/
import Canon.Lemmas.Diagram.TrianglePlanar

/-!
# Faces and depth functions after a triangle flip

Let a code `D` have a triangular face with corners at the darts `a`, `b`, `c` at three different
crossings, and let `D' = D.flipTriangle a b c` be the code with a strand moved across it.  The
exchange of passages `D.trianglePerm a b c` carries the face permutation of `D'` to the
permutation `Diagram.PD.flipFace` of the darts of `D`, which differs from the face permutation of
`D` only at the twelve darts whose arcs end at the three crossings.

* `Diagram.PD.flipFace_triDart_zero`, `flipFace_triDart_one`, `flipFace_edge_triDart_two`,
  `flipFace_edge_triDart_three`, `flipFace_of_edge_notMem`: the table of `flipFace`, on the model
  `Goeritz.triDart` of the twelve darts at the triangle.
* `Diagram.PD.sameCycle_flipFace_iff`: two darts off the sides of the triangle lie on one cycle
  of `flipFace` exactly when they lie on one face of `D`; `Diagram.PD.sameCycle_flipTriangle_iff`
  translates the faces of `D'` into cycles of `flipFace`.
* `Diagram.PD.reflTransGen_adj_flipTriangle_iff`: `D'` and `D` have the same connected pieces.
* `Diagram.PD.IsPlanar.flipTriangle`: the flipped code of a planar code is planar.
* `Diagram.PD.exists_depth_flipTriangle`: a depth function on the faces of `D` for which the
  triangle has a top corner gives a depth function on the faces of `D'` with a smaller sum.

The last statement is the step that makes the triangle flips terminate in the reduction of a
planar code to one with a curl or a face with two sides.
-/

namespace Equiv.Perm

variable {α : Type*}

/-- Let `φ` and `ψ` be permutations of a finite type and `T` a set of points such that, from
every point `t` of `T`, the first return of `φ` to `T` lies on the cycle of `ψ` through `t`.  Then
two points of `T` on one cycle of `φ` lie on one cycle of `ψ`. -/
theorem SameCycle.of_forall_return [Finite α] {φ ψ : Perm α} {T : Set α}
    (h : ∀ t ∈ T, ∃ k : ℕ, 0 < k ∧ (φ ^ k) t ∈ T ∧ ψ.SameCycle t ((φ ^ k) t) ∧
      ∀ j : ℕ, 0 < j → j < k → (φ ^ j) t ∉ T)
    {t u : α} (ht : t ∈ T) (hu : u ∈ T) (htu : φ.SameCycle t u) : ψ.SameCycle t u := by
  obtain ⟨m, hm⟩ := htu.exists_nat_pow_eq
  induction m using Nat.strong_induction_on generalizing t with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have : t = u := by simpa using hm
      rw [this]
    · obtain ⟨k, hk0, hkT, hk, hmin⟩ := h t ht
      by_cases hkm : k ≤ m
      · have h1 : (φ ^ (m - k)) ((φ ^ k) t) = u := by
          rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkm]
          exact hm
        have h2 : φ.SameCycle ((φ ^ k) t) u := ⟨(m - k : ℕ), by rw [zpow_natCast]; exact h1⟩
        exact hk.trans (ih (m - k) (by omega) hkT h2 h1)
      · exact absurd (hm ▸ hu) (hmin m hpos (by omega))

/-- The form of `Equiv.Perm.SameCycle.of_forall_return` in which every return takes one or two
steps. -/
theorem SameCycle.of_forall_return_le_two [Finite α] {φ ψ : Perm α} {T : Set α}
    (h : ∀ t ∈ T, ∃ r ∈ T, (φ t = r ∨ (φ t ∉ T ∧ φ (φ t) = r)) ∧ ψ.SameCycle t r)
    {t u : α} (ht : t ∈ T) (hu : u ∈ T) (htu : φ.SameCycle t u) : ψ.SameCycle t u := by
  refine SameCycle.of_forall_return (fun t ht => ?_) ht hu htu
  obtain ⟨r, hr, hφ, hψ⟩ := h t ht
  rcases hφ with h1 | ⟨h1, h2⟩
  · refine ⟨1, Nat.one_pos, ?_, ?_, fun j hj hj' => by omega⟩
    · rw [pow_one, h1]; exact hr
    · rw [pow_one, h1]; exact hψ
  · refine ⟨2, Nat.succ_pos 1, ?_, ?_, fun j hj hj' => ?_⟩
    · rw [pow_two, Perm.mul_apply, h2]; exact hr
    · rw [pow_two, Perm.mul_apply, h2]; exact hψ
    · have hj1 : j = 1 := by omega
      rw [hj1, pow_one]
      exact h1

end Equiv.Perm

namespace Diagram

namespace PD

open Goeritz

variable {D : PD} {a b c : D.Dart}

/-- The crossings at the two ends of an arc are adjacent. -/
theorem adj_fst_edge (D : PD) (d : D.Dart) : D.Adj d.1 (D.edge d).1 :=
  ⟨d.2, rfl⟩

/-- The quarter turn of the code with a strand moved across a triangle is that of the given
code. -/
theorem flipTriangle_rot (D : PD) (a b c : D.Dart) (d : D.Dart) :
    (D.flipTriangle a b c).rot d = D.rot d := by
  unfold PD.rot
  rfl

/-- The face permutation of the code with a strand moved across a triangle, carried back to the
darts of the given code by the exchange of passages: follow an arc, exchange, turn, exchange. -/
def flipFace (D : PD) (a b c : D.Dart) : Equiv.Perm D.Dart :=
  D.trianglePerm a b c * D.rotPerm * D.trianglePerm a b c * D.edgePerm

/-- The carried-back face permutation of the flipped code, written out. -/
theorem flipFace_apply (d : D.Dart) :
    D.flipFace a b c d = D.trianglePerm a b c (D.rot (D.trianglePerm a b c (D.edge d))) := by
  rw [flipFace, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, edgePerm_apply,
    rotPerm_apply]

/-- The darts that are not on a side of the triangle: the complement of the six darts at the
positions `(j, 0)` and `(j, 1)`. -/
def offSides (D : PD) (a b c : D.Dart) : Set D.Dart :=
  {x | ∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 → x ≠ triDart D a b c p}

/-- The darts at the positions `(j, 2)` and `(j, 3)` are off the sides of the triangle. -/
theorem triDart_mem_offSides (hτ : Function.Injective (triDart D a b c)) {p : Fin 3 × ZMod 4}
    (hp : ¬ (p.2 = 0 ∨ p.2 = 1)) : triDart D a b c p ∈ D.offSides a b c :=
  fun _ hq h => hp (hτ h ▸ hq)

/-- The dart across the crossing from a corner is off the sides of the triangle. -/
theorem triDart_two_mem_offSides (hτ : Function.Injective (triDart D a b c)) (j : Fin 3) :
    triDart D a b c (j, 2) ∈ D.offSides a b c :=
  triDart_mem_offSides hτ fun h =>
    h.elim (absurd · (by decide : (2 : ZMod 4) ≠ 0)) (absurd · (by decide : (2 : ZMod 4) ≠ 1))

/-- The dart before a corner is off the sides of the triangle. -/
theorem triDart_three_mem_offSides (hτ : Function.Injective (triDart D a b c)) (j : Fin 3) :
    triDart D a b c (j, 3) ∈ D.offSides a b c :=
  triDart_mem_offSides hτ fun h =>
    h.elim (absurd · (by decide : (3 : ZMod 4) ≠ 0)) (absurd · (by decide : (3 : ZMod 4) ≠ 1))

/-- The corners and the darts after them are on the sides of the triangle. -/
theorem triDart_notMem_offSides {p : Fin 3 × ZMod 4} (hp : p.2 = 0 ∨ p.2 = 1) :
    triDart D a b c p ∉ D.offSides a b c :=
  fun h => h p hp rfl

/-- A dart at none of the three crossings is off the sides of the triangle. -/
theorem mem_offSides_of_notMem_range {x : D.Dart} (hx : x ∉ Set.range (triDart D a b c)) :
    x ∈ D.offSides a b c :=
  fun p _ h => hx ⟨p, h.symm⟩

/-- A dart on a side of the triangle is a corner or the dart after a corner. -/
theorem exists_of_notMem_offSides {y : D.Dart} (hy : y ∉ D.offSides a b c) :
    (∃ j : Fin 3, y = triDart D a b c (j, 0)) ∨ ∃ j : Fin 3, y = triDart D a b c (j, 1) := by
  have h : ∃ p : Fin 3 × ZMod 4, (p.2 = 0 ∨ p.2 = 1) ∧ y = triDart D a b c p := by
    by_contra hcon
    exact hy fun p hp h => hcon ⟨p, hp, h⟩
  obtain ⟨⟨j, k⟩, hk | hk, rfl⟩ := h
  · obtain rfl : k = 0 := hk
    exact Or.inl ⟨j, rfl⟩
  · obtain rfl : k = 1 := hk
    exact Or.inr ⟨j, rfl⟩

section Table

variable (hτ : Function.Injective (triDart D a b c)) (h₁ : D.edge (D.rot a) = b)
  (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)

include h₁ h₂ h₃ in
/-- An arc that starts off the sides of the triangle ends off the sides. -/
theorem edge_mem_offSides {x : D.Dart} (hx : x ∈ D.offSides a b c) :
    D.edge x ∈ D.offSides a b c :=
  fun p hp => pair_ne_triDart D.edge_edge h₁ h₂ h₃ hx p hp

include hτ h₁ h₂ h₃

/-- The carried-back face permutation of the flipped code at the corners of the triangle: they
form a cycle of length three. -/
theorem flipFace_triDart_zero (j : Fin 3) :
    D.flipFace a b c (triDart D a b c (j, 0)) = triDart D a b c (j + 1, 0) := by
  have hm : ∀ j : Fin 3,
      triSwap ((triSwap (triEdge (j, 0))).1, (triSwap (triEdge (j, 0))).2 + 1) = (j + 1, 0) := by
    decide
  rw [flipFace_apply, pair_triDart D.edge_edge h₁ h₂ h₃ _ (Or.inl rfl), trianglePerm_triDart hτ,
    rot_triDart, trianglePerm_triDart hτ, hm]

/-- The carried-back face permutation of the flipped code at the darts after the corners. -/
theorem flipFace_triDart_one (j : Fin 3) :
    D.flipFace a b c (triDart D a b c (j, 1)) = triDart D a b c (j - 1, 3) := by
  have hm : ∀ j : Fin 3,
      triSwap ((triSwap (triEdge (j, 1))).1, (triSwap (triEdge (j, 1))).2 + 1) = (j - 1, 3) := by
    decide
  rw [flipFace_apply, pair_triDart D.edge_edge h₁ h₂ h₃ _ (Or.inr rfl), trianglePerm_triDart hτ,
    rot_triDart, trianglePerm_triDart hτ, hm]

omit h₁ h₂ h₃ in
/-- The carried-back face permutation of the flipped code at the dart whose arc ends across the
crossing from a corner. -/
theorem flipFace_edge_triDart_two (j : Fin 3) :
    D.flipFace a b c (D.edge (triDart D a b c (j, 2))) = triDart D a b c (j + 1, 1) := by
  have hm : ∀ j : Fin 3,
      triSwap ((triSwap (j, 2)).1, (triSwap (j, 2)).2 + 1) = (j + 1, 1) := by
    decide
  rw [flipFace_apply, D.edge_edge, trianglePerm_triDart hτ, rot_triDart, trianglePerm_triDart hτ,
    hm]

omit h₁ h₂ h₃ in
/-- The carried-back face permutation of the flipped code at the dart whose arc ends at the dart
before a corner. -/
theorem flipFace_edge_triDart_three (j : Fin 3) :
    D.flipFace a b c (D.edge (triDart D a b c (j, 3))) = triDart D a b c (j - 1, 2) := by
  have hm : ∀ j : Fin 3,
      triSwap ((triSwap (j, 3)).1, (triSwap (j, 3)).2 + 1) = (j - 1, 2) := by
    decide
  rw [flipFace_apply, D.edge_edge, trianglePerm_triDart hτ, rot_triDart, trianglePerm_triDart hτ,
    hm]

omit hτ h₁ h₂ h₃ in
/-- Away from the arcs that end at the triangle, the carried-back face permutation of the flipped
code is the face permutation of the given code. -/
theorem flipFace_of_edge_notMem {x : D.Dart} (hx : D.edge x ∉ Set.range (triDart D a b c)) :
    D.flipFace a b c x = D.rot (D.edge x) := by
  rw [flipFace_apply, trianglePerm_of_notMem hx, trianglePerm_of_notMem (rot_notMem_range hx)]

omit hτ in
/-- The face permutation of the given code at the corners of the triangle. -/
theorem rot_edge_triDart_zero (j : Fin 3) :
    D.rot (D.edge (triDart D a b c (j, 0))) = triDart D a b c (j - 1, 2) := by
  rw [pair_triDart D.edge_edge h₁ h₂ h₃ _ (Or.inl rfl), rot_triDart]
  rfl

omit hτ in
/-- The face permutation of the given code at the darts after the corners: they form a cycle of
length three, the triangle. -/
theorem rot_edge_triDart_one (j : Fin 3) :
    D.rot (D.edge (triDart D a b c (j, 1))) = triDart D a b c (j + 1, 1) := by
  rw [pair_triDart D.edge_edge h₁ h₂ h₃ _ (Or.inr rfl), rot_triDart]
  rfl

omit hτ in
/-- A dart off the sides of the triangle whose arc ends at one of the three crossings: the arc
ends across the crossing from a corner, or at the dart before a corner. -/
theorem offSides_cases {y : D.Dart} (hy : y ∈ D.offSides a b c) :
    D.edge y ∉ Set.range (triDart D a b c) ∨
      (∃ j : Fin 3, y = D.edge (triDart D a b c (j, 2))) ∨
        ∃ j : Fin 3, y = D.edge (triDart D a b c (j, 3)) := by
  by_cases he : D.edge y ∈ Set.range (triDart D a b c)
  · obtain ⟨⟨j, m⟩, hp⟩ := he
    have hy' : y = D.edge (triDart D a b c (j, m)) := by rw [hp, D.edge_edge]
    have h4 : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
    rcases h4 m with rfl | rfl | rfl | rfl
    · exact absurd hp.symm (edge_mem_offSides h₁ h₂ h₃ hy _ (Or.inl rfl))
    · exact absurd hp.symm (edge_mem_offSides h₁ h₂ h₃ hy _ (Or.inr rfl))
    · exact Or.inr (Or.inl ⟨j, hy'⟩)
    · exact Or.inr (Or.inr ⟨j, hy'⟩)
  · exact Or.inl he

/-- From a dart off the sides of the triangle, the face permutation of the given code and the
carried-back face permutation of the flipped code come back to the darts off the sides at the
same dart, each after one or two steps. -/
theorem exists_common_return {t : D.Dart} (ht : t ∈ D.offSides a b c) :
    ∃ r ∈ D.offSides a b c,
      ((D.rotPerm * D.edgePerm) t = r ∨ ((D.rotPerm * D.edgePerm) t ∉ D.offSides a b c ∧
        (D.rotPerm * D.edgePerm) ((D.rotPerm * D.edgePerm) t) = r)) ∧
      (D.flipFace a b c t = r ∨ (D.flipFace a b c t ∉ D.offSides a b c ∧
        D.flipFace a b c (D.flipFace a b c t) = r)) := by
  change ∃ r ∈ D.offSides a b c,
      (D.rot (D.edge t) = r ∨ (D.rot (D.edge t) ∉ D.offSides a b c ∧
        D.rot (D.edge (D.rot (D.edge t))) = r)) ∧
      (D.flipFace a b c t = r ∨ (D.flipFace a b c t ∉ D.offSides a b c ∧
        D.flipFace a b c (D.flipFace a b c t) = r))
  rcases offSides_cases h₁ h₂ h₃ ht with he | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨D.rot (D.edge t), mem_offSides_of_notMem_range (rot_notMem_range he), Or.inl rfl,
      Or.inl (flipFace_of_edge_notMem he)⟩
  · refine ⟨triDart D a b c (j, 3), triDart_three_mem_offSides hτ j, Or.inl ?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [D.edge_edge, rot_triDart]
      rfl
    · rw [flipFace_edge_triDart_two hτ]
      exact triDart_notMem_offSides (Or.inr rfl)
    · rw [flipFace_edge_triDart_two hτ, flipFace_triDart_one hτ h₁ h₂ h₃, add_sub_cancel_right]
  · refine ⟨triDart D a b c (j - 1, 2), triDart_two_mem_offSides hτ _, Or.inr ⟨?_, ?_⟩,
      Or.inl ?_⟩
    · rw [D.edge_edge, rot_triDart]
      exact triDart_notMem_offSides (Or.inl rfl)
    · rw [D.edge_edge, rot_triDart]
      exact rot_edge_triDart_zero h₁ h₂ h₃ j
    · rw [flipFace_edge_triDart_three hτ]

/-- Two darts off the sides of the triangle lie on one face of the flipped code, seen through
the exchange of passages, exactly when they lie on one face of the given code. -/
theorem sameCycle_flipFace_iff {x y : D.Dart} (hx : x ∈ D.offSides a b c)
    (hy : y ∈ D.offSides a b c) :
    (D.flipFace a b c).SameCycle x y ↔ (D.rotPerm * D.edgePerm).SameCycle x y := by
  have key : ∀ (f : Equiv.Perm D.Dart) (t r : D.Dart), (f t = r ∨ (f t ∉ D.offSides a b c ∧
      f (f t) = r)) → f.SameCycle t r := by
    intro f t r h
    rcases h with h | ⟨-, h⟩
    · rw [← h]
      exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
    · rw [← h]
      exact Equiv.Perm.sameCycle_apply_right.2
        (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
  constructor
  · intro h
    refine Equiv.Perm.SameCycle.of_forall_return_le_two (fun t ht => ?_) hx hy h
    obtain ⟨r, hr, hφ, hψ⟩ := exists_common_return hτ h₁ h₂ h₃ ht
    exact ⟨r, hr, hψ, key _ t r hφ⟩
  · intro h
    refine Equiv.Perm.SameCycle.of_forall_return_le_two (fun t ht => ?_) hx hy h
    obtain ⟨r, hr, hφ, hψ⟩ := exists_common_return hτ h₁ h₂ h₃ ht
    exact ⟨r, hr, hφ, key _ t r hψ⟩

/-- Two darts lie on one face of the code with a strand moved across the triangle exactly when
their images under the exchange of passages lie on one cycle of the carried-back face
permutation. -/
theorem sameCycle_flipTriangle_iff (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (x y : D.Dart) :
    ((D.flipTriangle a b c).rotPerm * (D.flipTriangle a b c).edgePerm).SameCycle x y ↔
      (D.flipFace a b c).SameCycle (D.trianglePerm a b c x) (D.trianglePerm a b c y) := by
  have hconj : (D.flipTriangle a b c).rotPerm * (D.flipTriangle a b c).edgePerm =
      D.trianglePerm a b c * D.flipFace a b c * (D.trianglePerm a b c)⁻¹ := by
    ext d : 1
    rw [Equiv.Perm.mul_apply, edgePerm_apply, rotPerm_apply,
      flipTriangle_edge hab hbc hac h₁ h₂ h₃, flipTriangle_rot]
    simp only [Equiv.Perm.mul_apply, flipFace_apply, trianglePerm_trianglePerm hτ,
      Equiv.Perm.inv_def, trianglePerm_symm_apply hτ]
  rw [hconj, Equiv.Perm.sameCycle_conj, Equiv.Perm.inv_def, trianglePerm_symm_apply hτ,
    trianglePerm_symm_apply hτ]

omit hτ h₃ in
/-- The crossings of the triangle are joined by chains of arcs. -/
theorem reflTransGen_adj_triDart (p q : Fin 3 × ZMod 4) :
    Relation.ReflTransGen D.Adj (triDart D a b c p).1 (triDart D a b c q).1 := by
  refine rel_triDart (R := Setoid.comap Prod.fst D.pieceSetoid)
    (fun v => Relation.ReflTransGen.refl) ⟨1, 0, ?_⟩ ⟨1, 0, ?_⟩ p q
  · have h := D.adj_fst_edge (D.rot a)
    rw [h₁] at h
    rw [triDart_one]
    exact Relation.ReflTransGen.single h
  · have h := D.adj_fst_edge (D.rot b)
    rw [h₂] at h
    rw [triDart_two]
    exact Relation.ReflTransGen.single h

omit h₃ in
/-- The exchange of passages keeps every dart in its connected piece. -/
theorem reflTransGen_adj_trianglePerm (v : D.Dart) :
    Relation.ReflTransGen D.Adj v.1 (D.trianglePerm a b c v).1 := by
  by_cases hv : v ∈ Set.range (triDart D a b c)
  · obtain ⟨p, rfl⟩ := hv
    rw [trianglePerm_triDart hτ]
    exact reflTransGen_adj_triDart h₁ h₂ p _
  · rw [trianglePerm_of_notMem hv]

/-- The arcs of the flipped code at the darts before the corners of the triangle. -/
theorem flipTriangle_edge_triDart_three (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (j : Fin 3) :
    (D.flipTriangle a b c).edge (triDart D a b c (j, 3)) = triDart D a b c (j + 1, 2) := by
  have hin : ∀ j : Fin 3, (triSwap (j, 3)).2 = 0 ∨ (triSwap (j, 3)).2 = 1 := by decide
  rw [flipTriangle_edge hab hbc hac h₁ h₂ h₃, trianglePerm_symm_apply hτ, trianglePerm_triDart hτ,
    pair_triDart D.edge_edge h₁ h₂ h₃ _ (hin j), trianglePerm_triDart hτ,
    triSwap_triEdge_triSwap]

/-- In the flipped code too, the exchange of passages keeps every dart in its connected piece. -/
theorem reflTransGen_adj_flipTriangle_trianglePerm (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (v : D.Dart) :
    Relation.ReflTransGen (D.flipTriangle a b c).Adj v.1 (D.trianglePerm a b c v).1 := by
  have h := rel_trianglePerm (D := D) (a := a) (b := b) (c := c) hτ
    (R := Setoid.comap Prod.fst (D.flipTriangle a b c).pieceSetoid)
    (fun v => Relation.ReflTransGen.refl) ⟨3, 2, ?_⟩ ⟨3, 2, ?_⟩ v
  · exact h
  · have h := (D.flipTriangle a b c).adj_fst_edge (triDart D a b c (0, 3))
    rw [flipTriangle_edge_triDart_three hτ h₁ h₂ h₃ hab hbc hac 0] at h
    exact Relation.ReflTransGen.single h
  · have h := (D.flipTriangle a b c).adj_fst_edge (triDart D a b c (1, 3))
    rw [flipTriangle_edge_triDart_three hτ h₁ h₂ h₃ hab hbc hac 1] at h
    exact Relation.ReflTransGen.single h

/-- Moving a strand across a triangle does not change which crossings are joined by chains of
arcs. -/
theorem reflTransGen_adj_flipTriangle_iff (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (x y : D.Crossing) :
    Relation.ReflTransGen (D.flipTriangle a b c).Adj x y ↔ Relation.ReflTransGen D.Adj x y := by
  constructor
  · intro h
    refine Relation.reflTransGen_closed (p := D.Adj) (fun x y hxy => ?_) _ _ h
    obtain ⟨i, rfl⟩ := hxy
    have e1 := reflTransGen_adj_trianglePerm hτ h₁ h₂ (x, i)
    have e2 := D.adj_fst_edge (D.trianglePerm a b c (x, i))
    have e3 := reflTransGen_adj_trianglePerm hτ h₁ h₂ (D.edge (D.trianglePerm a b c (x, i)))
    rw [flipTriangle_edge hab hbc hac h₁ h₂ h₃, trianglePerm_symm_apply hτ]
    exact (e1.tail e2).trans e3
  · intro h
    refine Relation.reflTransGen_closed (p := (D.flipTriangle a b c).Adj)
      (fun x y hxy => ?_) _ _ h
    obtain ⟨i, rfl⟩ := hxy
    have e1 := reflTransGen_adj_flipTriangle_trianglePerm hτ h₁ h₂ h₃ hab hbc hac (x, i)
    have e2 := (D.flipTriangle a b c).adj_fst_edge (D.trianglePerm a b c (x, i))
    have e3 := reflTransGen_adj_flipTriangle_trianglePerm hτ h₁ h₂ h₃ hab hbc hac (D.edge (x, i))
    rw [flipTriangle_edge hab hbc hac h₁ h₂ h₃, Equiv.symm_apply_apply] at e2
    exact (e1.tail e2).trans ((D.flipTriangle a b c).reflTransGen_adj_symm e3)

end Table

/-- Moving a strand across a triangle of a planar code gives a planar code. -/
theorem IsPlanar.flipTriangle {D : PD} (hD : D.IsPlanar) {a b c : D.Dart} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) : (D.flipTriangle a b c).IsPlanar :=
  (isPlanar_flipTriangle_iff hab hbc hac h₁ h₂ h₃).2 hD

/-- The depth function after a triangle flip, on the darts of the given code.  Under the
hypotheses of `Diagram.PD.exists_depth_flipTriangle` there is a function `μ` that is constant on
the cycles of the carried-back face permutation of the flipped code, changes by one across every
arc, has a descending arc on every such cycle where it is positive, vanishes on at most one such
cycle in each connected piece, and has a smaller sum than `l`.  It agrees with `l` off the sides
of the triangle, takes at the three corners the value of `l` at the first corner, and at the dart
after a corner the value of `l` at the dart that follows it on its new face. -/
theorem exists_depth_flipFace {D : PD} {a b c : D.Dart} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) {l : D.Dart → ℕ}
    (hface : ∀ d, l (D.rot (D.edge d)) = l d)
    (hstep : ∀ d, l (D.edge d) = l d + 1 ∨ l d = l (D.edge d) + 1)
    (hdesc : ∀ d, l d ≠ 0 →
      ∃ x, (D.rotPerm * D.edgePerm).SameCycle d x ∧ l x = l (D.edge x) + 1)
    (hbase : ∀ d d', l d = 0 → l d' = 0 → Relation.ReflTransGen D.Adj d.1 d'.1 →
      (D.rotPerm * D.edgePerm).SameCycle d d')
    (hT : l (D.rot a) = l a + 1 ∧ l (D.rot a) = l (D.rot (D.rot a)) + 1 ∧
      l (D.rot a) = l (D.rot (D.rot (D.rot a))) + 2) :
    ∃ μ : D.Dart → ℕ,
      (∀ y, μ (D.flipFace a b c y) = μ y) ∧
      (∀ y, μ (D.edge y) = μ y + 1 ∨ μ y = μ (D.edge y) + 1) ∧
      (∀ y, μ y ≠ 0 → ∃ z, (D.flipFace a b c).SameCycle y z ∧ μ z = μ (D.edge z) + 1) ∧
      (∀ y y', μ y = 0 → μ y' = 0 → Relation.ReflTransGen D.Adj y.1 y'.1 →
        (D.flipFace a b c).SameCycle y y') ∧
      ∑ d, μ d < ∑ d, l d := by
  classical
  have hτ := triDart_injective hab hbc hac
  -- the values of `l` at the twelve darts of the triangle
  have E1 : ∀ j : Fin 3, l (triDart D a b c (j + 1, 1)) = l (triDart D a b c (j, 1)) := by
    intro j
    rw [← rot_edge_triDart_one h₁ h₂ h₃ j]
    exact hface _
  have E2 : ∀ j : Fin 3, l (triDart D a b c (j - 1, 2)) = l (triDart D a b c (j, 0)) := by
    intro j
    rw [← rot_edge_triDart_zero h₁ h₂ h₃ j]
    exact hface _
  have E3 : ∀ p : Fin 3 × ZMod 4,
      l (D.edge (triDart D a b c p)) = l (triDart D a b c (p.1, p.2 + 1)) := by
    intro p
    have h := hface (D.edge (triDart D a b c p))
    rw [D.edge_edge, rot_triDart] at h
    exact h.symm
  have S : ∀ p : Fin 3 × ZMod 4,
      l (triDart D a b c (p.1, p.2 + 1)) = l (triDart D a b c p) + 1 ∨
        l (triDart D a b c p) = l (triDart D a b c (p.1, p.2 + 1)) + 1 := by
    intro p
    rw [← E3]
    exact hstep _
  have t1 : l (triDart D a b c (0, 1)) = l (triDart D a b c (0, 0)) + 1 := by
    rw [triDart_zero]
    exact hT.1
  have t2 : l (triDart D a b c (0, 1)) = l (triDart D a b c (0, 2)) + 1 := by
    have h := hT.2.1
    rw [D.rot_rot] at h
    exact h
  have t3 : l (triDart D a b c (0, 1)) = l (triDart D a b c (0, 3)) + 2 := by
    have h := hT.2.2
    rw [D.rot_rot] at h
    have e : triDart D a b c (0, 3) = D.opp (D.rot a) := (opp_triDart D a b c (0, 1)).symm
    rw [e]
    exact h
  have e11 : l (triDart D a b c (1, 1)) = l (triDart D a b c (0, 1)) := E1 0
  have e21 : l (triDart D a b c (2, 1)) = l (triDart D a b c (1, 1)) := E1 1
  have e22 : l (triDart D a b c (2, 2)) = l (triDart D a b c (0, 0)) := E2 0
  have e02 : l (triDart D a b c (0, 2)) = l (triDart D a b c (1, 0)) := E2 1
  have e12 : l (triDart D a b c (1, 2)) = l (triDart D a b c (2, 0)) := E2 2
  have s12 : l (triDart D a b c (1, 3)) = l (triDart D a b c (1, 2)) + 1 ∨
      l (triDart D a b c (1, 2)) = l (triDart D a b c (1, 3)) + 1 := S (1, 2)
  have s13 : l (triDart D a b c (1, 0)) = l (triDart D a b c (1, 3)) + 1 ∨
      l (triDart D a b c (1, 3)) = l (triDart D a b c (1, 0)) + 1 := S (1, 3)
  have s20 : l (triDart D a b c (2, 1)) = l (triDart D a b c (2, 0)) + 1 ∨
      l (triDart D a b c (2, 0)) = l (triDart D a b c (2, 1)) + 1 := S (2, 0)
  have s22 : l (triDart D a b c (2, 3)) = l (triDart D a b c (2, 2)) + 1 ∨
      l (triDart D a b c (2, 2)) = l (triDart D a b c (2, 3)) + 1 := S (2, 2)
  have s23 : l (triDart D a b c (2, 0)) = l (triDart D a b c (2, 3)) + 1 ∨
      l (triDart D a b c (2, 3)) = l (triDart D a b c (2, 0)) + 1 := S (2, 3)
  have Z : ∀ j : Fin 3, l (triDart D a b c (j, 3)) = l (triDart D a b c (0, 0)) + 1 ∨
      l (triDart D a b c (0, 0)) = l (triDart D a b c (j, 3)) + 1 := by
    have z0 : l (triDart D a b c (0, 3)) = l (triDart D a b c (0, 0)) + 1 ∨
        l (triDart D a b c (0, 0)) = l (triDart D a b c (0, 3)) + 1 := by omega
    have z1 : l (triDart D a b c (1, 3)) = l (triDart D a b c (0, 0)) + 1 ∨
        l (triDart D a b c (0, 0)) = l (triDart D a b c (1, 3)) + 1 := by omega
    have z2 : l (triDart D a b c (2, 3)) = l (triDart D a b c (0, 0)) + 1 ∨
        l (triDart D a b c (0, 0)) = l (triDart D a b c (2, 3)) + 1 := by omega
    intro j
    fin_cases j
    · exact z0
    · exact z1
    · exact z2
  -- the new depth function, seen through the exchange of passages
  obtain ⟨μ, μ0, μ1, μW⟩ : ∃ μ : D.Dart → ℕ,
      (∀ j : Fin 3, μ (triDart D a b c (j, 0)) = l (triDart D a b c (0, 0))) ∧
      (∀ j : Fin 3, μ (triDart D a b c (j, 1)) = l (triDart D a b c (j - 1, 3))) ∧
      ∀ d ∈ D.offSides a b c, μ d = l d := by
    refine ⟨Function.extend (triDart D a b c) (fun p => if p.2 = 0 then l (triDart D a b c (0, 0))
      else if p.2 = 1 then l (triDart D a b c (p.1 - 1, 3)) else l (triDart D a b c p)) l,
      fun j => ?_, fun j => ?_, fun d hd => ?_⟩
    · rw [hτ.extend_apply]
      exact if_pos rfl
    · rw [hτ.extend_apply]
      exact (if_neg (by decide : (1 : ZMod 4) ≠ 0)).trans (if_pos rfl)
    · by_cases hr : d ∈ Set.range (triDart D a b c)
      · obtain ⟨p, rfl⟩ := hr
        rw [hτ.extend_apply]
        exact (if_neg fun h => hd p (Or.inl h) rfl).trans (if_neg fun h => hd p (Or.inr h) rfl)
      · exact Function.extend_apply' _ _ _ (by rintro ⟨p, hp⟩; exact hr ⟨p, hp⟩)
  -- it is constant around the faces of the flipped code
  have inv : ∀ y, μ (D.flipFace a b c y) = μ y := by
    intro y
    by_cases hy : y ∈ D.offSides a b c
    · rcases offSides_cases h₁ h₂ h₃ hy with he | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [flipFace_of_edge_notMem he,
          μW _ (mem_offSides_of_notMem_range (rot_notMem_range he)), μW _ hy, hface]
      · rw [flipFace_edge_triDart_two hτ, μ1, add_sub_cancel_right, μW _ hy, E3]
        rfl
      · rw [flipFace_edge_triDart_three hτ, μW _ (triDart_two_mem_offSides hτ _), μW _ hy, E3, E2]
        rfl
    · rcases exists_of_notMem_offSides hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [flipFace_triDart_zero hτ h₁ h₂ h₃, μ0, μ0]
      · rw [flipFace_triDart_one hτ h₁ h₂ h₃, μW _ (triDart_three_mem_offSides hτ _), μ1]
  -- it changes by one across every arc
  have step : ∀ y, μ (D.edge y) = μ y + 1 ∨ μ y = μ (D.edge y) + 1 := by
    intro y
    by_cases hy : y ∈ D.offSides a b c
    · rw [μW _ hy, μW _ (edge_mem_offSides h₁ h₂ h₃ hy)]
      exact hstep y
    · rcases exists_of_notMem_offSides hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [pair_triDart D.edge_edge h₁ h₂ h₃ _ (Or.inl rfl)]
        change μ (triDart D a b c (j - 1, 1)) = _ ∨ _ = μ (triDart D a b c (j - 1, 1)) + 1
        rw [μ1, μ0]
        exact Z _
      · rw [pair_triDart D.edge_edge h₁ h₂ h₃ _ (Or.inr rfl)]
        change μ (triDart D a b c (j + 1, 0)) = _ ∨ _ = μ (triDart D a b c (j + 1, 0)) + 1
        rw [μ1, μ0]
        exact (Z _).symm
  -- the corners of the triangle form a cycle of the carried-back face permutation
  have corners : ∀ i j : Fin 3, (D.flipFace a b c).SameCycle (triDart D a b c (i, 0))
      (triDart D a b c (j, 0)) := by
    have next : ∀ j : Fin 3, (D.flipFace a b c).SameCycle (triDart D a b c (j, 0))
        (triDart D a b c (j + 1, 0)) := by
      intro j
      rw [← flipFace_triDart_zero hτ h₁ h₂ h₃ j]
      exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
    have from0 : ∀ j : Fin 3, (D.flipFace a b c).SameCycle (triDart D a b c (0, 0))
        (triDart D a b c (j, 0)) := by
      intro j
      fin_cases j
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact next 0
      · exact (next 0).trans (next 1)
    exact fun i j => (from0 i).symm.trans (from0 j)
  -- the sides of the triangle form a face of the given code
  have triangle : ∀ (y : D.Dart) (j : Fin 3),
      (D.rotPerm * D.edgePerm).SameCycle y (triDart D a b c (j, 1)) →
        ∃ i : Fin 3, y = triDart D a b c (i, 1) := by
    intro y j hyj
    have hinv : ∀ d : D.Dart, (∃ i : Fin 3, d = triDart D a b c (i, 1)) ↔
        ∃ i : Fin 3, (D.rotPerm * D.edgePerm) d = triDart D a b c (i, 1) := by
      intro d
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i + 1, rot_edge_triDart_one h₁ h₂ h₃ i⟩
      · rintro ⟨i, hi⟩
        refine ⟨i - 1, (D.rotPerm * D.edgePerm).injective ?_⟩
        rw [hi]
        have h := rot_edge_triDart_one h₁ h₂ h₃ (i - 1)
        rw [sub_add_cancel] at h
        exact h.symm
    exact (Equiv.Perm.SameCycle.rel_of_forall_rel_apply
      (r := fun u v : D.Dart => (∃ i : Fin 3, u = triDart D a b c (i, 1)) ↔
        ∃ i : Fin 3, v = triDart D a b c (i, 1))
      ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ hinv hyj).2 ⟨j, rfl⟩
  -- every face of positive depth has a descending arc: first off the sides of the triangle
  have descW : ∀ y ∈ D.offSides a b c, μ y ≠ 0 →
      ∃ z, (D.flipFace a b c).SameCycle y z ∧ μ z = μ (D.edge z) + 1 := by
    intro y hy hy0
    rw [μW _ hy] at hy0
    obtain ⟨x, hyx, hx⟩ := hdesc y hy0
    by_cases hxW : x ∈ D.offSides a b c
    · refine ⟨x, (sameCycle_flipFace_iff hτ h₁ h₂ h₃ hy hxW).2 hyx, ?_⟩
      rw [μW _ hxW, μW _ (edge_mem_offSides h₁ h₂ h₃ hxW)]
      exact hx
    · rcases exists_of_notMem_offSides hxW with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [pair_triDart D.edge_edge h₁ h₂ h₃ _ (Or.inl rfl)] at hx
        have hz : (D.rotPerm * D.edgePerm) (triDart D a b c (j, 0)) =
            triDart D a b c (j - 1, 2) := rot_edge_triDart_zero h₁ h₂ h₃ j
        have hyz : (D.rotPerm * D.edgePerm).SameCycle y (triDart D a b c (j - 1, 2)) := by
          rw [← hz]
          exact Equiv.Perm.sameCycle_apply_right.2 hyx
        refine ⟨triDart D a b c (j - 1, 2),
          (sameCycle_flipFace_iff hτ h₁ h₂ h₃ hy (triDart_two_mem_offSides hτ _)).2 hyz, ?_⟩
        rw [μW _ (triDart_two_mem_offSides hτ _),
          μW _ (edge_mem_offSides h₁ h₂ h₃ (triDart_two_mem_offSides hτ _)), E3]
        fin_cases j
        · have hx' : l (triDart D a b c (0, 0)) = l (triDart D a b c (2, 1)) + 1 := hx
          omega
        · have hx' : l (triDart D a b c (1, 0)) = l (triDart D a b c (0, 1)) + 1 := hx
          omega
        · have hx' : l (triDart D a b c (2, 0)) = l (triDart D a b c (1, 1)) + 1 := hx
          change l (triDart D a b c (1, 2)) = l (triDart D a b c (1, 3)) + 1
          omega
      · obtain ⟨i, rfl⟩ := triangle y j hyx
        exact absurd hy (triDart_notMem_offSides (Or.inr rfl))
  have desc : ∀ y, μ y ≠ 0 →
      ∃ z, (D.flipFace a b c).SameCycle y z ∧ μ z = μ (D.edge z) + 1 := by
    intro y hy0
    by_cases hy : y ∈ D.offSides a b c
    · exact descW y hy hy0
    · rcases exists_of_notMem_offSides hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨triDart D a b c (2, 0), corners j 2, ?_⟩
        rw [μ0, pair_triDart D.edge_edge h₁ h₂ h₃ _ (Or.inl rfl)]
        change _ = μ (triDart D a b c (1, 1)) + 1
        rw [μ1]
        change _ = l (triDart D a b c (0, 3)) + 1
        omega
      · obtain ⟨z, hz, hz'⟩ := descW _ (triDart_three_mem_offSides hτ (j - 1)) (by
          rw [← flipFace_triDart_one hτ h₁ h₂ h₃ j, inv]
          exact hy0)
        rw [← flipFace_triDart_one hτ h₁ h₂ h₃ j] at hz
        exact ⟨z, Equiv.Perm.sameCycle_apply_left.1 hz, hz'⟩
  -- at most one face of depth zero in each connected piece
  have base : ∀ y y', μ y = 0 → μ y' = 0 → Relation.ReflTransGen D.Adj y.1 y'.1 →
      (D.flipFace a b c).SameCycle y y' := by
    have rep : ∀ y, μ y = 0 → ∃ w ∈ D.offSides a b c, (D.flipFace a b c).SameCycle y w ∧
        l w = 0 ∧ Relation.ReflTransGen D.Adj y.1 w.1 := by
      intro y hy0
      by_cases hy : y ∈ D.offSides a b c
      · exact ⟨y, hy, Equiv.Perm.SameCycle.refl _ _, by rw [← μW _ hy]; exact hy0,
          Relation.ReflTransGen.refl⟩
      · rcases exists_of_notMem_offSides hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [μ0] at hy0
          omega
        · refine ⟨triDart D a b c (j - 1, 3), triDart_three_mem_offSides hτ _, ?_, ?_,
            reflTransGen_adj_triDart h₁ h₂ _ _⟩
          · rw [← flipFace_triDart_one hτ h₁ h₂ h₃ j]
            exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
          · rw [← μW _ (triDart_three_mem_offSides hτ _), ← flipFace_triDart_one hτ h₁ h₂ h₃ j,
              inv]
            exact hy0
    intro y y' hy hy' hconn
    obtain ⟨w, hw, hyw, hw0, hc⟩ := rep y hy
    obtain ⟨w', hw', hyw', hw0', hc'⟩ := rep y' hy'
    have h := hbase w w' hw0 hw0' ((D.reflTransGen_adj_symm hc).trans (hconn.trans hc'))
    exact hyw.trans (((sameCycle_flipFace_iff hτ h₁ h₂ h₃ hw hw').2 h).trans hyw'.symm)
  -- the sum of the depths drops
  have hsum : ∑ d, μ d < ∑ d, l d := by
    let P : Finset (Fin 3 × ZMod 4) := {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)}
    have hP : ∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 → p ∈ P := by decide
    have hS : ∀ d, d ∈ (P.image (triDart D a b c))ᶜ → μ d = l d := by
      intro d hd
      refine μW d fun p hp h => ?_
      exact Finset.mem_compl.1 hd (Finset.mem_image.2 ⟨p, hP p hp, h.symm⟩)
    have e2 : ∀ f : D.Dart → ℕ, ∑ d ∈ P.image (triDart D a b c), f d =
        f (triDart D a b c (0, 0)) + (f (triDart D a b c (1, 0)) + (f (triDart D a b c (2, 0)) +
          (f (triDart D a b c (0, 1)) + (f (triDart D a b c (1, 1)) +
            f (triDart D a b c (2, 1)))))) := by
      intro f
      rw [Finset.sum_image fun x _ y _ h => hτ h]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    have eμ : ∑ d, μ d = l (triDart D a b c (0, 0)) + (l (triDart D a b c (0, 0)) +
        (l (triDart D a b c (0, 0)) + (l (triDart D a b c (2, 3)) + (l (triDart D a b c (0, 3)) +
          l (triDart D a b c (1, 3)))))) + ∑ d ∈ (P.image (triDart D a b c))ᶜ, l d := by
      rw [← Finset.sum_add_sum_compl (P.image (triDart D a b c)) μ, Finset.sum_congr rfl hS, e2,
        μ0, μ0, μ0, μ1, μ1, μ1]
      rfl
    have el : ∑ d, l d = l (triDart D a b c (0, 0)) + (l (triDart D a b c (1, 0)) +
        (l (triDart D a b c (2, 0)) + (l (triDart D a b c (0, 1)) + (l (triDart D a b c (1, 1)) +
          l (triDart D a b c (2, 1)))))) + ∑ d ∈ (P.image (triDart D a b c))ᶜ, l d := by
      rw [← Finset.sum_add_sum_compl (P.image (triDart D a b c)) l, e2]
    rw [eμ, el]
    omega
  exact ⟨μ, inv, step, desc, base, hsum⟩

/-- **The depth function after a triangle flip.**  Let `l` be a depth function on the faces of a
code: constant around every face, changing by one across every arc, with a descending arc on
every face of positive depth and at most one face of depth zero in each connected piece.  If a
triangle has a top corner, its face being one deeper than the two neighbouring faces at that
corner and two deeper than the face across the crossing, then the code with a strand moved across
the triangle carries a depth function with a smaller sum. -/
theorem exists_depth_flipTriangle {D : PD} (_hD : D.IsPlanar) {a b c : D.Dart} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) {l : D.Dart → ℕ}
    (hface : ∀ d, l (D.rot (D.edge d)) = l d)
    (hstep : ∀ d, l (D.edge d) = l d + 1 ∨ l d = l (D.edge d) + 1)
    (hdesc : ∀ d, l d ≠ 0 →
      ∃ x, (D.rotPerm * D.edgePerm).SameCycle d x ∧ l x = l (D.edge x) + 1)
    (hbase : ∀ d d', l d = 0 → l d' = 0 → Relation.ReflTransGen D.Adj d.1 d'.1 →
      (D.rotPerm * D.edgePerm).SameCycle d d')
    (hT : l (D.rot a) = l a + 1 ∧ l (D.rot a) = l (D.rot (D.rot a)) + 1 ∧
      l (D.rot a) = l (D.rot (D.rot (D.rot a))) + 2) :
    ∃ l' : (D.flipTriangle a b c).Dart → ℕ,
      (∀ d, l' ((D.flipTriangle a b c).rot ((D.flipTriangle a b c).edge d)) = l' d) ∧
      (∀ d, l' ((D.flipTriangle a b c).edge d) = l' d + 1 ∨
        l' d = l' ((D.flipTriangle a b c).edge d) + 1) ∧
      (∀ d, l' d ≠ 0 → ∃ x, ((D.flipTriangle a b c).rotPerm *
        (D.flipTriangle a b c).edgePerm).SameCycle d x ∧
          l' x = l' ((D.flipTriangle a b c).edge x) + 1) ∧
      (∀ d d', l' d = 0 → l' d' = 0 →
        Relation.ReflTransGen (D.flipTriangle a b c).Adj d.1 d'.1 →
        ((D.flipTriangle a b c).rotPerm * (D.flipTriangle a b c).edgePerm).SameCycle d d') ∧
      ∑ d, l' d < ∑ d, l d := by
  have hτ := triDart_injective hab hbc hac
  obtain ⟨μ, inv, step, desc, base, hsum⟩ :=
    exists_depth_flipFace hab hbc hac h₁ h₂ h₃ hface hstep hdesc hbase hT
  refine ⟨fun d => μ (D.trianglePerm a b c d), fun d => ?_, fun d => ?_, fun d hd => ?_,
    fun d d' hd hd' hconn => ?_, ?_⟩
  · rw [flipTriangle_edge hab hbc hac h₁ h₂ h₃]
    simp only [flipTriangle_rot, trianglePerm_symm_apply hτ]
    rw [← flipFace_apply]
    exact inv _
  · rw [flipTriangle_edge hab hbc hac h₁ h₂ h₃]
    simp only [trianglePerm_symm_apply hτ, trianglePerm_trianglePerm hτ]
    exact step _
  · obtain ⟨z, hz, hz'⟩ := desc (D.trianglePerm a b c d) hd
    refine ⟨D.trianglePerm a b c z, ?_, ?_⟩
    · rw [sameCycle_flipTriangle_iff hτ h₁ h₂ h₃ hab hbc hac, trianglePerm_trianglePerm hτ]
      exact hz
    · rw [flipTriangle_edge hab hbc hac h₁ h₂ h₃]
      simp only [trianglePerm_symm_apply hτ, trianglePerm_trianglePerm hτ]
      exact hz'
  · rw [sameCycle_flipTriangle_iff hτ h₁ h₂ h₃ hab hbc hac]
    refine base _ _ hd hd' ?_
    have h := (reflTransGen_adj_flipTriangle_iff hτ h₁ h₂ h₃ hab hbc hac d.1 d'.1).1 hconn
    exact (D.reflTransGen_adj_symm (reflTransGen_adj_trianglePerm hτ h₁ h₂ d)).trans
      (h.trans (reflTransGen_adj_trianglePerm hτ h₁ h₂ d'))
  · exact lt_of_eq_of_lt (Equiv.sum_comp (D.trianglePerm a b c) μ) hsum

end PD

end Diagram
