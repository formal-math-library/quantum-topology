/-
The product of group elements around the last crossing of a planar diagram.
-/
import Canon.Lemmas.Graph.TruncationPlanar
import Canon.Lemmas.StatementNotions.WFoam.FoamMap.SphereRelation

/-!
# The relation of the last crossing

One of the relations of the Wirtinger presentation of a diagram follows from the others, because the
diagram is drawn on a sphere: a loop around one crossing is a product of loops around the others.

## Main result

* `Diagram.PD.prod_eq_one_of_away`.
-/

namespace Diagram.PD

variable {G : Type*} [Group G]

/-- A product of four elements in cyclic order that is trivial from one place on is trivial from
every place on. -/
theorem prod_rotate {u : ZMod 4 → G} {i : ZMod 4} (h : u i * u (i + 1) * u (i + 2) * u (i + 3) = 1)
    (j : ZMod 4) : u j * u (j + 1) * u (j + 2) * u (j + 3) = 1 := by
  have h1 {i} (h : u i * u (i + 1) * u (i + 2) * u (i + 3) = 1) :
      u (i + 1) * u (i + 1 + 1) * u (i + 1 + 2) * u (i + 1 + 3) = 1 := by
    have e : ∀ i : ZMod 4, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i + 3 ∧ i + 1 + 3 = i := by decide
    rw [(e i).1, (e i).2.1, (e i).2.2, ← mul_eq_one_comm]
    simpa only [mul_assoc] using h
  have h2 : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by decide
  rcases h2 i j with rfl | rfl | rfl | rfl
  exacts [h, h1 h, h1 (h1 h), h1 (h1 (h1 h))]

/-- Such a product is trivial any number of times around. -/
theorem prod_range_eq_one {u : ZMod 4 → G} {i : ZMod 4}
    (h : u i * u (i + 1) * u (i + 2) * u (i + 3) = 1) {n : ℕ} (hn : 4 ∣ n) :
    ((List.range n).map fun k : ℕ => u (i + k)).prod = 1 := by
  obtain ⟨m, rfl⟩ := hn
  induction m with
  | zero => rfl
  | succ m ih =>
    have h4 : ((4 * m : ℕ) : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ⟨m, rfl⟩
    rw [Nat.mul_succ, List.range_add, List.map_append, List.prod_append, ih, one_mul]
    simpa [List.range_succ, h4, mul_assoc] using h

theorem rotPerm_pow (P : PD) (n : ℕ) (d : P.Dart) : (P.rotPerm ^ n) d = (d.1, d.2 + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    exact Prod.ext rfl (by rw [Nat.cast_succ, ← add_assoc]; rfl)

/-- **The relation of the last crossing** of a planar diagram follows from the others: if elements
of a group, one for each end of a strand at a crossing, are inverse to each other at the two ends of
every arc, and their product around every crossing but one is trivial, then it is trivial around
this one too. -/
theorem prod_eq_one_of_away (P : PD) {c : P.Dart → G} (hc : ∀ d, c (P.edge d) = (c d)⁻¹)
    (x : P.Crossing) (h : ∀ y ≠ x, c (y, 0) * c (y, 1) * c (y, 2) * c (y, 3) = 1) :
    c (x, 0) * c (x, 1) * c (x, 2) * c (x, 3) = 1 := by
  have h1 := P.isGenusZero.prod_eq_one_of_away P.edge_edge P.edge_ne hc (x, 0) (fun d hd n hn => by
    have hx : d.1 ≠ x := fun hx => hd ⟨(d.2.val : ℤ), by
      rw [zpow_natCast, rotPerm_pow]
      exact Prod.ext hx.symm (by simp)⟩
    rw [rotPerm_pow] at hn
    simp only [rotPerm_pow]
    exact prod_range_eq_one (u := fun i => c (d.1, i))
      (prod_rotate (u := fun i => c (d.1, i)) (i := 0) (h _ hx) d.2)
      ((ZMod.natCast_eq_zero_iff n 4).1 (by simpa using congrArg Prod.snd hn)))
    4 (by rw [rotPerm_pow]; exact Prod.ext rfl (by simp; rfl))
  simp only [rotPerm_pow] at h1
  simpa [List.range_succ, mul_assoc] using h1

end Diagram.PD
