/-
Depth functions on the faces of a planar code.
-/
import Canon.Lemmas.Diagram.Checkerboard

/-!
# Depth functions on the faces of a planar code

The faces of a code are the cycles of the permutation `d ↦ rot (edge d)` of its darts.  The
depth of a dart is the least number of arcs that have to be crossed to reach it from a chosen
base face of its piece.  On a planar code the checkerboard colouring shows that the depths of
the two ends of an arc differ by exactly one.

## Main results

* `Diagram.PD.depthReach`: the darts reached from a set of base darts by walking around faces
  and crossing a given number of arcs.
* `Diagram.PD.IsPlanar.exists_depth`: a planar code has a depth function.
-/

namespace Diagram

namespace PD

open CombinatorialMapB

variable (D : PD)

/-- The darts that are reached from a dart of `B` by walking around faces and crossing exactly
`k` arcs. -/
def depthReach (B : Set D.Dart) : ℕ → Set D.Dart
  | 0 => {x | ∃ b ∈ B, (D.rotPerm * D.edgePerm).SameCycle b x}
  | k + 1 => {y | ∃ x ∈ depthReach B k, (D.rotPerm * D.edgePerm).SameCycle (D.edge x) y}

/-- The face permutation follows an arc and turns counterclockwise. -/
theorem rotPerm_mul_edgePerm_apply (d : D.Dart) :
    (D.rotPerm * D.edgePerm) d = D.rot (D.edge d) := rfl

variable {D}

/-- The set of darts reached with `k` crossings of arcs is a union of faces. -/
theorem depthReach_of_sameCycle {B : Set D.Dart} {k : ℕ} {x y : D.Dart}
    (hx : x ∈ D.depthReach B k) (hxy : (D.rotPerm * D.edgePerm).SameCycle x y) :
    y ∈ D.depthReach B k := by
  cases k with
  | zero =>
    obtain ⟨b, hb, hbx⟩ := hx
    exact ⟨b, hb, hbx.trans hxy⟩
  | succ k =>
    obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨z, hz, hzx.trans hxy⟩

/-- Crossing an arc from a dart reached with `k` crossings reaches its other end with `k + 1`
crossings. -/
theorem edge_mem_depthReach {B : Set D.Dart} {k : ℕ} {x : D.Dart}
    (hx : x ∈ D.depthReach B k) : D.edge x ∈ D.depthReach B (k + 1) :=
  ⟨x, hx, Equiv.Perm.SameCycle.refl _ _⟩

/-- Turning counterclockwise at a crossing from a dart reached with `k` crossings of arcs reaches
the next dart with `k + 1` crossings. -/
theorem rot_mem_depthReach {B : Set D.Dart} {k : ℕ} {x : D.Dart}
    (hx : x ∈ D.depthReach B k) : D.rot x ∈ D.depthReach B (k + 1) := by
  refine depthReach_of_sameCycle (edge_mem_depthReach hx) ?_
  have h : (D.rotPerm * D.edgePerm) (D.edge x) = D.rot x := by
    rw [rotPerm_mul_edgePerm_apply, D.edge_edge]
  rw [← h]
  exact (Equiv.Perm.sameCycle_apply_right).2 (Equiv.Perm.SameCycle.refl _ _)

/-- A checkerboard colouring that is `false` on the base darts tells the parity of the number of
arcs crossed. -/
theorem checkerboard_of_mem_depthReach {B : Set D.Dart} {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    (hB : ∀ b ∈ B, χ b = false) {k : ℕ} {x : D.Dart} (hx : x ∈ D.depthReach B k) :
    χ x = decide (k % 2 = 1) := by
  have hface : ∀ {u v : D.Dart}, (D.rotPerm * D.edgePerm).SameCycle u v → χ u = χ v :=
    fun {u v} huv => eq_of_sameCycle (θ := D.rotPerm * D.edgePerm) (o := χ) h1 huv
  induction k generalizing x with
  | zero =>
    obtain ⟨b, hb, hbx⟩ := hx
    rw [← hface hbx, hB b hb]
    rfl
  | succ k ih =>
    obtain ⟨z, hz, hzx⟩ := hx
    rw [← hface hzx, h2, ih hz]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [h, h']

/-- The piece of the crossing of a dart does not change around a face. -/
theorem mk_fst_eq_of_sameCycle {x y : D.Dart}
    (h : (D.rotPerm * D.edgePerm).SameCycle x y) :
    (Quotient.mk D.pieceSetoid x.1 : Quotient D.pieceSetoid) = Quotient.mk D.pieceSetoid y.1 := by
  refine eq_of_sameCycle (θ := D.rotPerm * D.edgePerm)
    (o := fun d : D.Dart => (Quotient.mk D.pieceSetoid d.1 : Quotient D.pieceSetoid)) ?_ h
  intro d
  apply Quotient.sound
  change Relation.ReflTransGen D.Adj (D.rot (D.edge d)).1 d.1
  exact D.reflTransGen_adj_symm (Relation.ReflTransGen.single ⟨d.2, rfl⟩)

/-- If one dart of a crossing is reached, so is every dart of that crossing. -/
theorem exists_mem_depthReach_of_fst_eq {B : Set D.Dart} {k : ℕ} {x : D.Dart}
    (hx : x ∈ D.depthReach B k) (y : D.Dart) (hy : y.1 = x.1) : ∃ m, y ∈ D.depthReach B m := by
  have key : ∀ n : ℕ, (x.1, x.2 + (n : ZMod 4)) ∈ D.depthReach B (k + n) := by
    intro n
    induction n with
    | zero =>
      have h : (x.1, x.2 + ((0 : ℕ) : ZMod 4)) = x := by
        rw [Nat.cast_zero, add_zero]
      rw [h]
      exact hx
    | succ n ih =>
      have h : (x.1, x.2 + ((n + 1 : ℕ) : ZMod 4)) = D.rot (x.1, x.2 + (n : ZMod 4)) := by
        change _ = (x.1, x.2 + (n : ZMod 4) + 1)
        rw [Nat.cast_succ, add_assoc]
      rw [h]
      exact rot_mem_depthReach ih
  refine ⟨k + (y.2 - x.2).val, ?_⟩
  have h := key (y.2 - x.2).val
  have h' : (x.1, x.2 + (((y.2 - x.2).val : ℕ) : ZMod 4)) = y := by
    rw [ZMod.natCast_zmod_val, add_sub_cancel, ← hy]
  rw [h'] at h
  exact h

/-- Every dart whose crossing is joined to the crossing of a reached dart by a chain of arcs is
reached. -/
theorem exists_mem_depthReach_of_reflTransGen {B : Set D.Dart} {k : ℕ} {x : D.Dart}
    (hx : x ∈ D.depthReach B k) {c : D.Crossing} (hc : Relation.ReflTransGen D.Adj x.1 c)
    (y : D.Dart) (hy : y.1 = c) : ∃ m, y ∈ D.depthReach B m := by
  induction hc generalizing y with
  | refl => exact exists_mem_depthReach_of_fst_eq hx y hy
  | @tail c' c'' _ hadj ih =>
    obtain ⟨i, hi⟩ := hadj
    obtain ⟨m, hm⟩ := ih (c', i) rfl
    exact exists_mem_depthReach_of_fst_eq (edge_mem_depthReach hm) y (hy.trans hi.symm)

/-- **Depth function of a planar code.** A planar code has a function `l` on its darts that is
constant around every face, whose values at the two ends of every arc differ by exactly one,
such that every face of positive depth has an arc leading to a face of smaller depth, and such
that the darts of depth zero of one piece lie on one face. -/
theorem IsPlanar.exists_depth {D : PD} (hD : D.IsPlanar) :
    ∃ l : D.Dart → ℕ, (∀ d, l (D.rot (D.edge d)) = l d) ∧
      (∀ d, l (D.edge d) = l d + 1 ∨ l d = l (D.edge d) + 1) ∧
      (∀ d, l d ≠ 0 → ∃ x, (D.rotPerm * D.edgePerm).SameCycle d x ∧ l x = l (D.edge x) + 1) ∧
      ∀ d d', l d = 0 → l d' = 0 → Relation.ReflTransGen D.Adj d.1 d'.1 →
        (D.rotPerm * D.edgePerm).SameCycle d d' := by
  classical
  obtain ⟨χ, h1, h2⟩ := hD.exists_checkerboard
  -- one base dart in each piece, of colour `false`
  let base : Quotient D.pieceSetoid → D.Dart := fun q =>
    if χ (q.out, 0) = false then (q.out, 0) else (q.out, 1)
  have hbase_fst : ∀ q, (base q).1 = q.out := by
    intro q
    change (if χ (q.out, 0) = false then ((q.out, 0) : D.Dart) else (q.out, 1)).1 = q.out
    split_ifs <;> rfl
  have hbase_col : ∀ q, χ (base q) = false := by
    intro q
    change χ (if χ (q.out, 0) = false then ((q.out, 0) : D.Dart) else (q.out, 1)) = false
    split_ifs with h
    · exact h
    · have h3 : χ (D.rot (q.out, 0)) = !χ (q.out, 0) := D.checkerboard_rot h1 h2 _
      have h4 : D.rot (q.out, 0) = (q.out, 1) := by
        change (q.out, (0 : ZMod 4) + 1) = (q.out, 1)
        rw [zero_add]
      rw [h4] at h3
      rw [h3]
      simpa using h
  set B : Set D.Dart := Set.range base with hBdef
  have hB : ∀ b ∈ B, χ b = false := by
    rintro b ⟨q, rfl⟩
    exact hbase_col q
  -- every dart is reached
  have hreach : ∀ x : D.Dart, ∃ k, x ∈ D.depthReach B k := by
    intro x
    have h0 : base (Quotient.mk D.pieceSetoid x.1) ∈ D.depthReach B 0 :=
      ⟨_, ⟨_, rfl⟩, Equiv.Perm.SameCycle.refl _ _⟩
    refine exists_mem_depthReach_of_reflTransGen h0 ?_ x rfl
    rw [hbase_fst]
    exact Quotient.exact (Quotient.out_eq (Quotient.mk D.pieceSetoid x.1))
  let l : D.Dart → ℕ := fun x => Nat.find (hreach x)
  have hl_mem : ∀ x, x ∈ D.depthReach B (l x) := fun x => Nat.find_spec (hreach x)
  have hl_le : ∀ {x k}, x ∈ D.depthReach B k → l x ≤ k := fun {x k} h => Nat.find_min' (hreach x) h
  have hl_cycle : ∀ {x y}, (D.rotPerm * D.edgePerm).SameCycle x y → l x = l y := by
    intro x y hxy
    exact le_antisymm (hl_le (depthReach_of_sameCycle (hl_mem y) hxy.symm))
      (hl_le (depthReach_of_sameCycle (hl_mem x) hxy))
  have hl_edge : ∀ x, l (D.edge x) ≤ l x + 1 := fun x => hl_le (edge_mem_depthReach (hl_mem x))
  have hl_edge' : ∀ x, l x ≤ l (D.edge x) + 1 := by
    intro x
    have h := hl_edge (D.edge x)
    rwa [D.edge_edge] at h
  have hl_ne : ∀ x, l (D.edge x) ≠ l x := by
    intro x h
    have hx := checkerboard_of_mem_depthReach h1 h2 hB (hl_mem x)
    have hex := checkerboard_of_mem_depthReach h1 h2 hB (hl_mem (D.edge x))
    rw [h2, hx, h] at hex
    cases hd : decide (l x % 2 = 1) <;> simp [hd] at hex
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · intro d
    refine (hl_cycle ?_).symm
    rw [← rotPerm_mul_edgePerm_apply]
    exact (Equiv.Perm.sameCycle_apply_right).2 (Equiv.Perm.SameCycle.refl _ _)
  · intro d
    have := hl_edge d
    have := hl_edge' d
    have := hl_ne d
    omega
  · intro d hd
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd
    have hmem := hl_mem d
    rw [hk] at hmem
    obtain ⟨z, hz, hzd⟩ := hmem
    refine ⟨D.edge z, hzd.symm, ?_⟩
    have e1 : l (D.edge z) = k + 1 := by rw [hl_cycle hzd, hk]
    have e2 : l z ≤ k := hl_le hz
    have e3 := hl_edge z
    rw [D.edge_edge]
    omega
  · intro d d' hd hd' hdd'
    have hmem := hl_mem d
    have hmem' := hl_mem d'
    rw [hd] at hmem
    rw [hd'] at hmem'
    obtain ⟨b, ⟨q, rfl⟩, hbd⟩ := hmem
    obtain ⟨b', ⟨q', rfl⟩, hbd'⟩ := hmem'
    have hq : q = Quotient.mk D.pieceSetoid d.1 := by
      rw [← mk_fst_eq_of_sameCycle hbd, hbase_fst, Quotient.out_eq]
    have hq' : q' = Quotient.mk D.pieceSetoid d'.1 := by
      rw [← mk_fst_eq_of_sameCycle hbd', hbase_fst, Quotient.out_eq]
    have hqq : q = q' := by
      rw [hq, hq']
      exact Quotient.sound hdd'
    subst hqq
    exact hbd.symm.trans hbd'

end PD

end Diagram
