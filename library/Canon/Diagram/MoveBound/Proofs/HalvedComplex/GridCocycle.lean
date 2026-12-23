/-
Cocycles mod two on the exterior of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Join
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cocycles mod two on the exterior of a grid diagram

The faces of the join off the arcs are those round the squares of the grid torus: one tetrahedron
for each square, a triangle for each side, and an edge for each undecorated point, each circle of
columns and each circle of rows.  A cocycle on them changes round a decorated point as it does round
the other decoration of the same row or column, so, if the diagram is a knot, round all decorated
points alike; and if it does not change round them it is a coboundary.

## Main definitions

* `LowDimensionalTopology.GridJoin.IsOffArcs`: the faces off the arcs.
* `LowDimensionalTopology.GridJoin.dualSum`: the sum round a point of the grid.

## Main results

* `LowDimensionalTopology.GridJoin.exists_potential_of_dualSum`.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n]

/-- A face of the join which is no face of the arcs. -/
def IsOffArcs (G : Grid.Diagram n) (σ : Finset (Vertex n)) : Prop :=
  σ ∈ joinFaces n ∧ σ ∉ arcFaces G

/-- A function of the gaps with the same value at neighbours through a column of a set in a gap
has one value at all gaps containing the set. -/
theorem eq_of_subset_gaps {α : Type*} (hn : 3 ≤ n) (f : Fin n → α) {S : Finset (Fin n)}
    {s s' : Fin n}
    (hs : S ⊆ {s, s + 1}) (hs' : S ⊆ {s', s' + 1}) (hstep : ∀ c, S ⊆ {c} → f (c - 1) = f c) :
    f s = f s' := by
  by_cases hSe : S = ∅
  · subst hSe
    have h : ∀ m : ℕ, f (Fin.ofNat n m) = f (Fin.ofNat n 0) := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← ih, ← hstep (Fin.ofNat n (m + 1)) (empty_subset _)]
        congr 1
        rw [sub_eq_iff_eq_add]
        exact Fin.ext (by simp [Fin.val_add, Nat.add_mod])
    rw [← Fin.ofNat_val_eq_self s, ← Fin.ofNat_val_eq_self s', h, h s'.val]
  obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty hSe
  have hne : ∀ a : Fin n, a + 1 + 1 ≠ a := fun a h => by
    rw [add_assoc, add_eq_left] at h
    have h' := congrArg Fin.val h
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < n by omega)] at h'
  have key : ∀ a b, S ⊆ {a, a + 1} → S ⊆ {b, b + 1} → b = a + 1 → f a = f b := by
    rintro a _ ha hb rfl
    have hc : S ⊆ {a + 1} := fun y hy => by
      have h₁ := ha hy
      have h₂ := hb hy
      simp only [mem_insert, mem_singleton] at h₁ h₂ ⊢
      rcases h₁ with rfl | h
      · rcases h₂ with h | h
        · exact h
        · exact absurd h.symm (hne _)
      · exact h
    simpa using hstep (a + 1) hc
  have h₁ := hs hx
  have h₂ := hs' hx
  simp only [mem_insert, mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with h | h
  · rw [h]
  · exact (key s' x hs' hs h).symm
  · exact key s s' hs hs' h.symm
  · rw [add_right_cancel h]

/-- The tetrahedron of a square. -/
def squareFace (s k : Fin n) : Finset (Vertex n) :=
  gapFace s ∪ slabFace k

/-- The columns of the tetrahedron of a square. -/
theorem toLeft_squareFace (s k : Fin n) : (squareFace s k).toLeft = {s, s + 1} := by
  ext c
  simp [squareFace, gapFace, slabFace, eq_comm]

/-- The rows of the tetrahedron of a square. -/
theorem toRight_squareFace (s k : Fin n) : (squareFace s k).toRight = {k, k + 1} := by
  ext c
  simp [squareFace, gapFace, slabFace, eq_comm]

omit [NeZero n] in
/-- A face with two columns or two rows is not on the arcs. -/
theorem notMem_arcFaces {G : Grid.Diagram n} {σ : Finset (Vertex n)}
    (h : (∃ a ∈ σ.toLeft, ∃ b ∈ σ.toLeft, a ≠ b) ∨ ∃ a ∈ σ.toRight, ∃ b ∈ σ.toRight, a ≠ b) :
    σ ∉ arcFaces G := fun hσ => by
  obtain ⟨-, s, r, -, hsub⟩ := mem_arcFaces.1 hσ
  rcases h with ⟨a, ha, b, hb, hne⟩ | ⟨a, ha, b, hb, hne⟩
  all_goals
    simp only [mem_toLeft, mem_toRight] at ha hb
    exact hne ((by simpa using hsub ha : a = _).trans (by simpa using hsub hb : b = _).symm)

/-- A row is different from the next. -/
theorem add_one_ne (hn : 3 ≤ n) (a : Fin n) : a + 1 ≠ a := fun h => by
  rw [add_eq_left] at h
  have h' := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at h'

/-- Subsets of the tetrahedra with two columns or two rows are off the arcs. -/
theorem isOffArcs_of_subset {G : Grid.Diagram n} {σ : Finset (Vertex n)} {s k : Fin n}
    (hσ : σ ⊆ squareFace s k)
    (h : (∃ a ∈ σ.toLeft, ∃ b ∈ σ.toLeft, a ≠ b) ∨ ∃ a ∈ σ.toRight, ∃ b ∈ σ.toRight, a ≠ b) :
    IsOffArcs G σ := by
  refine ⟨mem_joinFaces.2 ⟨?_, s, k, hσ⟩, notMem_arcFaces h⟩
  rcases h with ⟨a, ha, -⟩ | ⟨a, ha, -⟩
  · exact ⟨_, mem_toLeft.1 ha⟩
  · exact ⟨_, mem_toRight.1 ha⟩

/-- The change of a cochain between the two ways from the circle of columns and the circle of rows
to a square. -/
def dualDiff (g : Finset (Vertex n) → Finset (Vertex n) → ZMod 2) (s k : Fin n) : ZMod 2 :=
  g (gapFace s) (squareFace s k) + g (slabFace k) (squareFace s k)

/-- The sum of a cochain round the point of a column and a row. -/
def dualSum (g : Finset (Vertex n) → Finset (Vertex n) → ZMod 2) (c k : Fin n) : ZMod 2 :=
  dualDiff g (c - 1) (k - 1) + dualDiff g c (k - 1) + dualDiff g c k + dualDiff g (c - 1) k

variable {G : Grid.Diagram n} {g : Finset (Vertex n) → Finset (Vertex n) → ZMod 2}

/-- The edge functions of a square shift by a term of the gap and a term of the slab. -/
theorem dualDiff_eq (h0 : ∀ c k, dualSum g c k = 0) (s k : Fin n) :
    dualDiff g s k = dualDiff g s 0 + dualDiff g 0 k + dualDiff g 0 0 := by
  let E (c k : Fin n) : ZMod 2 := dualDiff g c k + dualDiff g c (k - 1)
  have hE : ∀ c k, E (c - 1) k = E c k := fun c k => by
    have h := h0 c k
    simp only [dualSum] at h
    revert h
    simp only [E]
    generalize dualDiff g (c - 1) (k - 1) = a
    generalize dualDiff g c (k - 1) = b
    generalize dualDiff g c k = d
    generalize dualDiff g (c - 1) k = e
    revert a b d e
    decide
  have hE0 : ∀ c k, E c k = E 0 k := fun c k => by
    have h : ∀ m : ℕ, E (Fin.ofNat n m) k = E 0 k := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← ih, ← hE (Fin.ofNat n (m + 1)) k]
        congr 1
        rw [sub_eq_iff_eq_add]
        exact Fin.ext (by simp [Fin.val_add, Nat.add_mod])
    rw [← Fin.ofNat_val_eq_self c, h]
  have h : ∀ m : ℕ, dualDiff g s (Fin.ofNat n m) + dualDiff g 0 (Fin.ofNat n m) =
      dualDiff g s 0 + dualDiff g 0 0 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hs := hE0 s (Fin.ofNat n (m + 1))
      have hm : (Fin.ofNat n (m + 1) : Fin n) - 1 = Fin.ofNat n m := by
        rw [sub_eq_iff_eq_add]
        exact Fin.ext (by simp [Fin.val_add, Nat.add_mod])
      simp only [E, hm] at hs
      revert hs ih
      generalize dualDiff g s (Fin.ofNat n (m + 1)) = a
      generalize dualDiff g s (Fin.ofNat n m) = b
      generalize dualDiff g 0 (Fin.ofNat n (m + 1)) = c
      generalize dualDiff g 0 (Fin.ofNat n m) = d
      generalize dualDiff g s 0 = p
      generalize dualDiff g 0 0 = q
      revert a b c d p q
      decide
  have := h k.val
  rw [Fin.ofNat_val_eq_self] at this
  revert this
  generalize dualDiff g s k = a
  generalize dualDiff g 0 k = b
  generalize dualDiff g s 0 = p
  generalize dualDiff g 0 0 = q
  revert a b p q
  decide

/-- Round an undecorated point a cocycle does not change. -/
theorem dualSum_eq_zero (hn : 3 ≤ n)
    (hg : ∀ u v w, IsOffArcs G u → IsOffArcs G v → IsOffArcs G w → u ⊆ v → v ⊆ w →
      g u w = g u v + g v w) {c k : Fin n} (h₁ : k ≠ G.O c) (h₂ : k ≠ G.X c) :
    dualSum g c k = 0 := by
  set e : Finset (Vertex n) := {.inl c, .inr k}
  have he : IsOffArcs G e := by
    refine ⟨mem_joinFaces.2 ⟨by simp [e], c, k, by simp [e, insert_subset_iff, gapFace, slabFace]⟩,
      fun h => ?_⟩
    obtain ⟨-, s, r, hr, hsub⟩ := mem_arcFaces.1 h
    have hc : c = s := by simpa using hsub (by simp [e] : Sum.inl c ∈ e)
    have hk : k = r := by simpa using hsub (by simp [e] : Sum.inr k ∈ e)
    subst hc hk
    exact hr.elim h₁ h₂
  -- through a gap or a slab: the triangle on it and the row or column of the point
  have hA : ∀ s j, c ∈ ({s, s + 1} : Finset (Fin n)) → k ∈ ({j, j + 1} : Finset (Fin n)) →
      dualDiff g s j = g (gapFace s) (insert (.inr k) (gapFace s)) +
        g e (insert (.inr k) (gapFace s)) + (g (slabFace j) (insert (.inl c) (slabFace j)) +
        g e (insert (.inl c) (slabFace j))) := by
    intro s j hc hk
    have hA' : insert (.inr k) (gapFace s) ⊆ squareFace s j := insert_subset
      (mem_union_right _ (mem_image_of_mem _ hk)) subset_union_left
    have hB' : insert (.inl c) (slabFace j) ⊆ squareFace s j := insert_subset
      (mem_union_left _ (mem_image_of_mem _ hc)) subset_union_right
    have two : ∀ a : Fin n, ∃ x ∈ ({a, a + 1} : Finset (Fin n)),
        ∃ y ∈ ({a, a + 1} : Finset (Fin n)), x ≠ y :=
      fun a => ⟨a, by simp, a + 1, by simp, (add_one_ne hn a).symm⟩
    have hgap : IsOffArcs G (gapFace s) := isOffArcs_of_subset (s := s) (k := j) subset_union_left
      (.inl (by simpa [gapFace] using two s))
    have hslab : IsOffArcs G (slabFace j) := isOffArcs_of_subset (s := s) (k := j)
      subset_union_right
      (.inr (by simpa [slabFace] using two j))
    have hA : IsOffArcs G (insert (.inr k) (gapFace s)) := isOffArcs_of_subset hA'
      (.inl (by simpa [gapFace] using two s))
    have hB : IsOffArcs G (insert (.inl c) (slabFace j)) := isOffArcs_of_subset hB'
      (.inr (by simpa [slabFace] using two j))
    have hT : IsOffArcs G (squareFace s j) := isOffArcs_of_subset subset_rfl
      (.inl (by simpa [toLeft_squareFace] using two s))
    have e₁ := hg _ _ _ hgap hA hT (subset_insert _ _) hA'
    have e₂ := hg _ _ _ hslab hB hT (subset_insert _ _) hB'
    have e₃ := hg _ _ _ he hA hT
      (insert_subset (mem_insert_of_mem (mem_image_of_mem _ hc)) (by simp)) hA'
    have e₄ := hg _ _ _ he hB hT
      (insert_subset (mem_insert_self _ _) (singleton_subset_iff.2
        (mem_insert_of_mem (mem_image_of_mem _ hk)))) hB'
    rw [dualDiff]
    revert e₁ e₂ e₃ e₄
    generalize g (gapFace s) (squareFace s j) = x₁
    generalize g (slabFace j) (squareFace s j) = x₂
    generalize g (gapFace s) (insert (.inr k) (gapFace s)) = x₃
    generalize g e (insert (.inr k) (gapFace s)) = x₄
    generalize g (slabFace j) (insert (.inl c) (slabFace j)) = x₅
    generalize g e (insert (.inl c) (slabFace j)) = x₆
    generalize g (insert (.inr k) (gapFace s)) (squareFace s j) = x₇
    generalize g (insert (.inl c) (slabFace j)) (squareFace s j) = x₈
    generalize g e (squareFace s j) = x₉
    revert x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉
    decide
  rw [dualSum, hA _ _ (by simp) (by simp), hA _ _ (by simp) (by simp),
    hA _ _ (by simp) (by simp), hA _ _ (by simp) (by simp)]
  generalize g (gapFace (c - 1)) (insert (.inr k) (gapFace (c - 1))) +
    g e (insert (.inr k) (gapFace (c - 1))) = a
  generalize g (slabFace (k - 1)) (insert (.inl c) (slabFace (k - 1))) +
    g e (insert (.inl c) (slabFace (k - 1))) = b
  generalize g (gapFace c) (insert (.inr k) (gapFace c)) +
    g e (insert (.inr k) (gapFace c)) = d
  generalize g (slabFace k) (insert (.inl c) (slabFace k)) +
    g e (insert (.inl c) (slabFace k)) = f
  revert a b d f
  decide

/-- On a knot a cocycle changes alike round all decorated points. -/
theorem dualSum_eq_of_knot (hn : 3 ≤ n) (hknot : ∀ a b, G.next.SameCycle a b)
    (hg : ∀ u v w, IsOffArcs G u → IsOffArcs G v → IsOffArcs G w → u ⊆ v → v ⊆ w →
      g u w = g u v + g v w) (c c' : Fin n) :
    dualSum g c (G.O c) = dualSum g c (G.X c) ∧ dualSum g c (G.O c) = dualSum g c' (G.O c') := by
  have split : ∀ (f : Fin n → ZMod 2) (a b : Fin n), a ≠ b → (∀ x, x ≠ a → x ≠ b → f x = 0) →
      ∑ x, f x = 0 → f a = f b := fun f a b hab h0 hs => by
    rw [← Finset.sum_subset (subset_univ {a, b}) (fun x _ hx => by
      simp only [mem_insert, mem_singleton, not_or] at hx
      exact h0 x hx.1 hx.2), sum_pair hab] at hs
    exact CharTwo.add_eq_zero.1 hs
  have shift : ∀ f : Fin n → ZMod 2, ∑ x, f (x - 1) = ∑ x, f x :=
    fun f => (Equiv.subRight (1 : Fin n)).sum_comp f
  have hcol : ∀ c, dualSum g c (G.O c) = dualSum g c (G.X c) := fun c =>
    split (dualSum g c) _ _ (G.O_ne_X c) (fun k => dualSum_eq_zero hn hg) (by
      simp only [dualSum, sum_add_distrib]
      rw [shift (dualDiff g (c - 1)), shift (dualDiff g c)]
      generalize ∑ x, dualDiff g (c - 1) x = a
      generalize ∑ x, dualDiff g c x = b
      revert a b
      decide)
  have hrow : ∀ k, dualSum g (G.O.symm k) k = dualSum g (G.X.symm k) k := fun k =>
    split (fun x => dualSum g x k) _ _ (fun e => G.O_ne_X (G.O.symm k) (by
      conv_rhs => rw [e]
      simp)) (fun x h₁ h₂ => dualSum_eq_zero hn hg (fun e => h₁ (by simp [e]))
        fun e => h₂ (by simp [e])) (by
      simp only [dualSum, sum_add_distrib]
      rw [shift fun x => dualDiff g x (k - 1), shift fun x => dualDiff g x k]
      generalize ∑ x, dualDiff g x (k - 1) = a
      generalize ∑ x, dualDiff g x k = b
      revert a b
      decide)
  refine ⟨hcol c, ?_⟩
  obtain ⟨i, rfl⟩ := (hknot c c').exists_nat_pow_eq
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih, pow_succ', Equiv.Perm.mul_apply]
    generalize (G.next ^ i) c = a
    rw [hcol (G.next a)]
    have h := hrow (G.O a)
    rw [Equiv.symm_apply_apply] at h
    simp only [Grid.Diagram.next, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact h

/-- A cocycle off the arcs of a knot which does not change round one decorated point is a
coboundary. -/
theorem exists_potential_of_dualSum (hn : 3 ≤ n) (hknot : ∀ a b, G.next.SameCycle a b)
    (hg : ∀ u v w, IsOffArcs G u → IsOffArcs G v → IsOffArcs G w → u ⊆ v → v ⊆ w →
      g u w = g u v + g v w) {c₀ : Fin n} (h₀ : dualSum g c₀ (G.O c₀) = 0) :
    ∃ f : Finset (Vertex n) → ZMod 2, ∀ u v, IsOffArcs G u → IsOffArcs G v → u ⊆ v →
      g u v = f u + f v := by
  classical
  have hflat : ∀ c k, dualSum g c k = 0 := fun c k => by
    obtain ⟨e₁, e₂⟩ := dualSum_eq_of_knot hn hknot hg c c₀
    by_cases h₁ : k = G.O c
    · rw [h₁, e₂, h₀]
    by_cases h₂ : k = G.X c
    · rw [h₂, ← e₁, e₂, h₀]
    exact dualSum_eq_zero hn hg h₁ h₂
  let F (s k : Fin n) : ZMod 2 :=
    g (gapFace s) (squareFace s k) + (dualDiff g s 0 + dualDiff g 0 0)
  let h (u : Finset (Vertex n)) (p : Fin n × Fin n) : ZMod 2 :=
    g u (squareFace p.1 p.2) + F p.1 p.2
  have hF : ∀ s k, F s k = g (slabFace k) (squareFace s k) + dualDiff g 0 k := fun s k => by
    have := dualDiff_eq hflat s k
    simp only [dualDiff, F] at this ⊢
    revert this
    generalize g (gapFace s) (squareFace s k) = a
    generalize g (slabFace k) (squareFace s k) = b
    generalize g (gapFace s) (squareFace s 0) + g (slabFace 0) (squareFace s 0) = p
    generalize g (gapFace 0) (squareFace 0 k) + g (slabFace k) (squareFace 0 k) = q
    generalize g (gapFace 0) (squareFace 0 0) + g (slabFace 0) (squareFace 0 0) = r
    revert a b p q r
    decide
  have two : ∀ a : Fin n, ∃ x ∈ ({a, a + 1} : Finset (Fin n)),
      ∃ y ∈ ({a, a + 1} : Finset (Fin n)), x ≠ y :=
    fun a => ⟨a, by simp, a + 1, by simp, (add_one_ne hn a).symm⟩
  -- a face has one value in all squares around it
  have stepRow : ∀ u, IsOffArcs G u → ∀ s j, u ⊆ squareFace s (j - 1) → u.toRight ⊆ {j} →
      h u (s, j - 1) = h u (s, j) := by
    intro u hu s j huT hj
    set A := insert (.inr j) (gapFace s)
    have huA : u ⊆ A := fun x hx => by
      rcases x with x | x
      · exact mem_insert_of_mem (by simpa [squareFace, slabFace, gapFace] using huT hx)
      · simp [A, mem_singleton.1 (hj (mem_toRight.2 hx))]
    have hT : ∀ t, j ∈ ({t, t + 1} : Finset (Fin n)) → A ⊆ squareFace s t := fun t ht =>
      insert_subset (mem_union_right _ (mem_image_of_mem _ ht)) subset_union_left
    have hgap : IsOffArcs G (gapFace s) := isOffArcs_of_subset (s := s) (k := j) subset_union_left
      (.inl (by simpa [gapFace] using two s))
    have hA : IsOffArcs G A := isOffArcs_of_subset (hT j (by simp))
      (.inl (by simpa [A, gapFace] using two s))
    have hTo : ∀ t, IsOffArcs G (squareFace s t) := fun t => isOffArcs_of_subset subset_rfl
      (.inl (by simpa [toLeft_squareFace] using two s))
    simp only [h, F]
    rw [hg u A _ hu hA (hTo _) huA (hT (j - 1) (by simp)),
      hg u A _ hu hA (hTo j) huA (hT j (by simp)),
      hg _ A _ hgap hA (hTo _) (subset_insert _ _) (hT (j - 1) (by simp)),
      hg _ A _ hgap hA (hTo j) (subset_insert _ _) (hT j (by simp))]
    generalize g u A = a
    generalize g (gapFace s) A = b
    generalize g A (squareFace s (j - 1)) = c
    generalize g A (squareFace s j) = d
    generalize dualDiff g s 0 + dualDiff g 0 0 = e
    revert a b c d e
    decide
  have stepCol : ∀ u, IsOffArcs G u → ∀ c k, u ⊆ squareFace (c - 1) k → u.toLeft ⊆ {c} →
      h u (c - 1, k) = h u (c, k) := by
    intro u hu c k huT hc
    set B := insert (.inl c) (slabFace k)
    have huB : u ⊆ B := fun x hx => by
      rcases x with x | x
      · simp [B, mem_singleton.1 (hc (mem_toLeft.2 hx))]
      · exact mem_insert_of_mem (by simpa [squareFace, slabFace, gapFace] using huT hx)
    have hT : ∀ t, c ∈ ({t, t + 1} : Finset (Fin n)) → B ⊆ squareFace t k := fun t ht =>
      insert_subset (mem_union_left _ (mem_image_of_mem _ ht)) subset_union_right
    have hslab : IsOffArcs G (slabFace k) := isOffArcs_of_subset (s := c) (k := k)
      subset_union_right
      (.inr (by simpa [slabFace] using two k))
    have hB : IsOffArcs G B := isOffArcs_of_subset (hT c (by simp))
      (.inr (by simpa [B, slabFace] using two k))
    have hTo : ∀ t, IsOffArcs G (squareFace t k) := fun t => isOffArcs_of_subset subset_rfl
      (.inl (by simpa [toLeft_squareFace] using two t))
    simp only [h, hF]
    rw [hg u B _ hu hB (hTo _) huB (hT (c - 1) (by simp)),
      hg u B _ hu hB (hTo c) huB (hT c (by simp)),
      hg _ B _ hslab hB (hTo _) (subset_insert _ _) (hT (c - 1) (by simp)),
      hg _ B _ hslab hB (hTo c) (subset_insert _ _) (hT c (by simp))]
    generalize g u B = a
    generalize g (slabFace k) B = b
    generalize g B (squareFace (c - 1) k) = p
    generalize g B (squareFace c k) = d
    generalize dualDiff g 0 k = e
    revert a b p d e
    decide
  have hsub : ∀ (u : Finset (Vertex n)) s k, u ⊆ squareFace s k ↔
      u.toLeft ⊆ {s, s + 1} ∧ u.toRight ⊆ {k, k + 1} := fun u s k => by
    rw [← toLeft_squareFace s k, ← toRight_squareFace s k]
    refine ⟨fun h => ⟨toLeft_subset_toLeft h, toRight_subset_toRight h⟩, fun h x hx => ?_⟩
    rcases x with x | x
    · exact mem_toLeft.1 (h.1 (mem_toLeft.2 hx))
    · exact mem_toRight.1 (h.2 (mem_toRight.2 hx))
  have hwd : ∀ u, IsOffArcs G u → ∀ p q : Fin n × Fin n, u ⊆ squareFace p.1 p.2 →
      u ⊆ squareFace q.1 q.2 → h u p = h u q := by
    intro u hu p q hp hq
    rw [hsub] at hp hq
    calc h u p = h u (q.1, p.2) :=
          eq_of_subset_gaps hn (fun s => h u (s, p.2)) hp.1 hq.1 fun c hc =>
            stepCol u hu c p.2 ((hsub _ _ _).2 ⟨hc.trans (by simp), hp.2⟩) hc
      _ = h u q :=
          eq_of_subset_gaps hn (fun j => h u (q.1, j)) hp.2 hq.2 fun j hj =>
            stepRow u hu q.1 j ((hsub _ _ _).2 ⟨hq.1, hj.trans (by simp)⟩) hj
  refine ⟨fun u => if hu : ∃ p : Fin n × Fin n, u ⊆ squareFace p.1 p.2 then h u hu.choose else 0,
    fun u v hu hv huv => ?_⟩
  obtain ⟨-, s, k, hvT⟩ := mem_joinFaces.1 hv.1
  have hv' : ∃ p : Fin n × Fin n, v ⊆ squareFace p.1 p.2 := ⟨(s, k), hvT⟩
  have hu' : ∃ p : Fin n × Fin n, u ⊆ squareFace p.1 p.2 := ⟨(s, k), huv.trans hvT⟩
  dsimp only
  rw [dif_pos hu', dif_pos hv', hwd u hu _ (s, k) hu'.choose_spec (huv.trans hvT),
    hwd v hv _ (s, k) hv'.choose_spec hvT]
  have hT : IsOffArcs G (squareFace s k) := isOffArcs_of_subset subset_rfl
    (.inl (by simpa [toLeft_squareFace] using two s))
  simp only [h, hg u v _ hu hv hT huv hvT]
  generalize g u v = a
  generalize g v (squareFace s k) = b
  generalize F s k = c
  revert a b c
  decide

end LowDimensionalTopology.GridJoin
