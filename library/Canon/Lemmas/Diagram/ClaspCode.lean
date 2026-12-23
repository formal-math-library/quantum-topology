/-
The code of a closed curve clasped with `k` strands, and its Kauffman state sum.
-/
import Canon.Diagram.Component
import Canon.LinkPoly.KauffmanBracket
import Canon.Lemmas.LinkPoly.KauffmanDescent
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.LinkPoly.Iso

/-!
# The clasp codes

A closed curve, the *clasp*, is crossed by `k` other closed curves, each of which enters the
clasp once and leaves it once, passing under the clasp at one of the two crossings and over it at
the other; `m` further closed curves meet nothing.  This is the diagram of a circle with `k`
meridians and `m` distant circles.  For `k = 1` it is the Hopf link and for `k = 2` the chain of
three circles.

The `2 k` crossings are numbered along the clasp.  At each of them the darts `0` and `2` lie on
the clasp, the dart `0` in the direction in which the clasp is numbered, and the darts `1` and `3`
on the strand.  The clasp passes over at the first `k` crossings and under at the last `k`; the
strand through the crossing `c` is the strand through the crossing `2 k - 1 - c`.

## Main definitions and results

* `Diagram.PD.isPlanarPairing_claspEdge`: the arcs are planar, by the count of the faces.
* `Diagram.PD.clasp k m`: the code.
* `Diagram.PD.claspOrientation`: its orientations with the clasp directed along its numbering.
* `Diagram.PD.selfWrithe_clasp`: no component of the code crosses itself.
* `Diagram.PD.bracketAt_clasp_zero`, `Diagram.PD.bracketAt_clasp_one`,
  `Diagram.PD.bracketAt_clasp_two`: the Kauffman state sums
  `δ ^ m`, `δ ^ (m + 1) λ` and `δ ^ (m + 1) λ ^ 2`, with `δ = -A ^ 2 - A ^ (-2)` and
  `λ = -A ^ 4 - A ^ (-4)`.
-/

namespace Diagram

namespace PD

/-- The arcs of the clasp code with `2 k` crossings: along the clasp the dart `0` of a crossing
is joined to the dart `2` of the next crossing, cyclically, and the darts `1` and the darts `3`
of the crossings `c` and `2 k - 1 - c` are joined along their common strand. -/
def claspEdge (k : ℕ) (d : Fin (2 * k) × ZMod 4) : Fin (2 * k) × ZMod 4 :=
  match d with
  | (c, 0) => (finRotate _ c, 2)
  | (c, 1) => (Fin.rev c, 1)
  | (c, 2) => ((finRotate _).symm c, 0)
  | (c, 3) => (Fin.rev c, 3)

/-- The dart `0` of a crossing is joined to the dart `2` of the next crossing. -/
theorem claspEdge_zero (k : ℕ) (c : Fin (2 * k)) : claspEdge k (c, 0) = (finRotate _ c, 2) := rfl

/-- The dart `1` of the crossing `c` is joined to the dart `1` of the crossing `2 k - 1 - c`. -/
theorem claspEdge_one (k : ℕ) (c : Fin (2 * k)) : claspEdge k (c, 1) = (Fin.rev c, 1) := rfl

/-- The dart `2` of a crossing is joined to the dart `0` of the previous crossing. -/
theorem claspEdge_two (k : ℕ) (c : Fin (2 * k)) :
    claspEdge k (c, 2) = ((finRotate _).symm c, 0) := rfl

/-- The dart `3` of the crossing `c` is joined to the dart `3` of the crossing `2 k - 1 - c`. -/
theorem claspEdge_three (k : ℕ) (c : Fin (2 * k)) : claspEdge k (c, 3) = (Fin.rev c, 3) := rfl

/-- `claspEdge` exchanges the two ends of every arc. -/
theorem claspEdge_edge (k : ℕ) : ∀ d, claspEdge k (claspEdge k d) = d := by
  rintro ⟨c, i⟩
  fin_cases i
  · show claspEdge k (claspEdge k (c, 0)) = (c, 0)
    rw [claspEdge_zero, claspEdge_two, Equiv.symm_apply_apply]
  · show claspEdge k (claspEdge k (c, 1)) = (c, 1)
    rw [claspEdge_one, claspEdge_one, Fin.rev_rev]
  · show claspEdge k (claspEdge k (c, 2)) = (c, 2)
    rw [claspEdge_two, claspEdge_zero, Equiv.apply_symm_apply]
  · show claspEdge k (claspEdge k (c, 3)) = (c, 3)
    rw [claspEdge_three, claspEdge_three, Fin.rev_rev]

/-- No crossing of the clasp code is its own mirror in the numbering. -/
theorem rev_ne_self_of_even {k : ℕ} (c : Fin (2 * k)) : Fin.rev c ≠ c := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_rev] at this
  omega

/-- The two ends of an arc of `claspEdge` are different darts. -/
theorem claspEdge_ne (k : ℕ) : ∀ d, claspEdge k d ≠ d := by
  rintro ⟨c, i⟩
  fin_cases i
  · show claspEdge k (c, 0) ≠ (c, 0)
    rw [claspEdge_zero]
    exact fun h => absurd (show (2 : ZMod 4) = 0 from congrArg Prod.snd h) (by decide)
  · show claspEdge k (c, 1) ≠ (c, 1)
    rw [claspEdge_one]
    exact fun h => rev_ne_self_of_even c (congrArg Prod.fst h)
  · show claspEdge k (c, 2) ≠ (c, 2)
    rw [claspEdge_two]
    exact fun h => absurd (show (0 : ZMod 4) = 2 from congrArg Prod.snd h) (by decide)
  · show claspEdge k (c, 3) ≠ (c, 3)
    rw [claspEdge_three]
    exact fun h => rev_ne_self_of_even c (congrArg Prod.fst h)

/-! ### The clasp arcs are planar -/

/-- The value of the rotation of `Fin n`. -/
theorem val_finRotate {n : ℕ} (c : Fin n) :
    (finRotate n c).val = if c.val + 1 = n then 0 else c.val + 1 := by
  cases n with
  | zero => exact c.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : c = Fin.last n
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (Fin.ext (by simpa using h'))

/-- The value of the inverse rotation of `Fin n`. -/
theorem val_finRotate_symm {n : ℕ} (c : Fin n) :
    ((finRotate n).symm c).val = if c.val = 0 then n - 1 else c.val - 1 := by
  have h := val_finRotate ((finRotate n).symm c)
  rw [Equiv.apply_symm_apply] at h
  have hlt := ((finRotate n).symm c).isLt
  split_ifs at h ⊢ <;> omega

/-- A permutation of a finite type has as many cycles as a function onto a finite type has
values, when the function is constant along the permutation and two points with the same value
lie on one cycle. -/
theorem numCycles_eq_card_of_surjective {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (σ : Equiv.Perm α) (f : α → β) (hf : ∀ x, f (σ x) = f x) (hsurj : Function.Surjective f)
    (hsep : ∀ x y, f x = f y → σ.SameCycle x y) : numCycles σ = Fintype.card β := by
  rw [numCycles_eq_natCard, ← Nat.card_eq_fintype_card]
  have hinv : ∀ x, f (σ⁻¹ x) = f x := fun x => by
    rw [← hf (σ⁻¹ x)]
    simp
  have hpow : ∀ (i : ℤ) (x : α), f ((σ ^ i) x) = f x := by
    intro i
    induction i using Int.induction_on with
    | zero => intro x; simp
    | succ i ih => intro x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hf]
    | pred i ih => intro x; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv]
  have hconst : ∀ x y, σ.SameCycle x y → f x = f y := by
    rintro x y ⟨i, rfl⟩
    exact (hpow i x).symm
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (s := Equiv.Perm.SameCycle.setoid σ) f fun x y h => hconst x y h) ⟨?_, ?_⟩)
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound (hsep x y h)
  · intro b
    obtain ⟨x, rfl⟩ := hsurj b
    exact ⟨Quotient.mk _ x, rfl⟩

/-- The face permutation of the clasp arcs: along an arc, then a quarter turn. -/
def claspFace (k : ℕ) : Equiv.Perm (Fin (2 * k) × ZMod 4) :=
  quarterTurn (2 * k) * Function.Involutive.toPerm (claspEdge k) (claspEdge_edge k)

/-- The face permutation sends the dart `0` of a crossing to the dart `3` of the next one. -/
theorem claspFace_zero (k : ℕ) (c : Fin (2 * k)) : claspFace k (c, 0) = (finRotate _ c, 3) := rfl

/-- The face permutation sends the dart `1` of the crossing `c` to the dart `2` of the crossing
`2 k - 1 - c`. -/
theorem claspFace_one (k : ℕ) (c : Fin (2 * k)) : claspFace k (c, 1) = (Fin.rev c, 2) := rfl

/-- The face permutation sends the dart `2` of a crossing to the dart `1` of the previous one. -/
theorem claspFace_two (k : ℕ) (c : Fin (2 * k)) :
    claspFace k (c, 2) = ((finRotate _).symm c, 1) := rfl

/-- The face permutation sends the dart `3` of the crossing `c` to the dart `0` of the crossing
`2 k - 1 - c`. -/
theorem claspFace_three (k : ℕ) (c : Fin (2 * k)) : claspFace k (c, 3) = (Fin.rev c, 0) :=
  Prod.ext rfl (by decide : ((3 : ZMod 4) + 1 = 0))

/-- The label of the face of the clasp arcs to the left of a dart: whether the dart is one of the
darts `0`, `3`, and the distance of the face from the two ends of the numbering. -/
def claspFaceLabel (k : ℕ) (d : Fin (2 * k) × ZMod 4) : Bool × Fin (k + 1) :=
  (decide (d.2 = 0 ∨ d.2 = 3),
    ⟨if d.2 = 0 ∨ d.2 = 1 then min (d.1.val + 1) (2 * k - 1 - d.1.val)
      else min d.1.val (2 * k - d.1.val), by
      have := d.1.isLt
      split_ifs <;> omega⟩)

/-- The first entry of the label of a dart says whether it is one of the darts `0`, `3`. -/
theorem claspFaceLabel_fst (k : ℕ) (c : Fin (2 * k)) (i : ZMod 4) :
    (claspFaceLabel k (c, i)).1 = decide (i = 0 ∨ i = 3) := rfl

/-- The second entry of the label of the dart `0` of the crossing `c`. -/
theorem claspFaceLabel_zero (k : ℕ) (c : Fin (2 * k)) :
    ((claspFaceLabel k (c, 0)).2 : ℕ) = min (c.val + 1) (2 * k - 1 - c.val) :=
  (if_pos (by decide) : (if (0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 1
    then min (c.val + 1) (2 * k - 1 - c.val) else min c.val (2 * k - c.val)) = _)

/-- The second entry of the label of the dart `1` of the crossing `c`. -/
theorem claspFaceLabel_one (k : ℕ) (c : Fin (2 * k)) :
    ((claspFaceLabel k (c, 1)).2 : ℕ) = min (c.val + 1) (2 * k - 1 - c.val) :=
  (if_pos (by decide) : (if (1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 1
    then min (c.val + 1) (2 * k - 1 - c.val) else min c.val (2 * k - c.val)) = _)

/-- The second entry of the label of the dart `2` of the crossing `c`. -/
theorem claspFaceLabel_two (k : ℕ) (c : Fin (2 * k)) :
    ((claspFaceLabel k (c, 2)).2 : ℕ) = min c.val (2 * k - c.val) :=
  (if_neg (by decide) : (if (2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1
    then min (c.val + 1) (2 * k - 1 - c.val) else min c.val (2 * k - c.val)) = _)

/-- The second entry of the label of the dart `3` of the crossing `c`. -/
theorem claspFaceLabel_three (k : ℕ) (c : Fin (2 * k)) :
    ((claspFaceLabel k (c, 3)).2 : ℕ) = min c.val (2 * k - c.val) :=
  (if_neg (by decide) : (if (3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1
    then min (c.val + 1) (2 * k - 1 - c.val) else min c.val (2 * k - c.val)) = _)

/-- The label is constant along the face permutation. -/
theorem claspFaceLabel_claspFace (k : ℕ) (d : Fin (2 * k) × ZMod 4) :
    claspFaceLabel k (claspFace k d) = claspFaceLabel k d := by
  have cases4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨c, i⟩ := d
  have hc := c.isLt
  rcases cases4 i with rfl | rfl | rfl | rfl
  · rw [claspFace_zero]
    refine Prod.ext rfl (Fin.ext ?_)
    rw [claspFaceLabel_three, claspFaceLabel_zero, val_finRotate]
    split_ifs <;> omega
  · rw [claspFace_one]
    refine Prod.ext rfl (Fin.ext ?_)
    rw [claspFaceLabel_two, claspFaceLabel_one, Fin.val_rev]
    omega
  · rw [claspFace_two]
    refine Prod.ext rfl (Fin.ext ?_)
    rw [claspFaceLabel_one, claspFaceLabel_two, val_finRotate_symm]
    split_ifs <;> omega
  · rw [claspFace_three]
    refine Prod.ext rfl (Fin.ext ?_)
    rw [claspFaceLabel_zero, claspFaceLabel_three, Fin.val_rev]
    omega

/-- Every label is the label of a dart of the clasp arcs with at least one strand. -/
theorem claspFaceLabel_surjective {k : ℕ} (hk : 0 < k) :
    Function.Surjective (claspFaceLabel k) := by
  rintro ⟨b, j⟩
  have hj := j.isLt
  cases b
  · refine ⟨(⟨j, by omega⟩, 2), Prod.ext rfl (Fin.ext ?_)⟩
    rw [claspFaceLabel_two]
    show min (j : ℕ) (2 * k - j) = j
    omega
  · refine ⟨(⟨j, by omega⟩, 3), Prod.ext rfl (Fin.ext ?_)⟩
    rw [claspFaceLabel_three]
    show min (j : ℕ) (2 * k - j) = j
    omega

/-- A dart and its image under the face permutation lie on one cycle. -/
theorem sameCycle_claspFace (k : ℕ) (d : Fin (2 * k) × ZMod 4) :
    (claspFace k).SameCycle d (claspFace k d) :=
  Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)

/-- Two darts of the clasp arcs with the same label lie on one cycle of the face permutation. -/
theorem sameCycle_claspFace_of_label_eq (k : ℕ) (d d' : Fin (2 * k) × ZMod 4)
    (h : claspFaceLabel k d = claspFaceLabel k d') : (claspFace k).SameCycle d d' := by
  have cases4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  -- the links of the cycles
  have l0 : ∀ c, (claspFace k).SameCycle (c, 0) (finRotate _ c, 3) := fun c => by
    simpa only [claspFace_zero] using sameCycle_claspFace k (c, 0)
  have l1 : ∀ c, (claspFace k).SameCycle (c, 1) (Fin.rev c, 2) := fun c => by
    simpa only [claspFace_one] using sameCycle_claspFace k (c, 1)
  have l2 : ∀ c, (claspFace k).SameCycle (c, 2) ((finRotate _).symm c, 1) := fun c => by
    simpa only [claspFace_two] using sameCycle_claspFace k (c, 2)
  have l3 : ∀ c, (claspFace k).SameCycle (c, 3) (Fin.rev c, 0) := fun c => by
    simpa only [claspFace_three] using sameCycle_claspFace k (c, 3)
  -- the cases in which the two darts have the same place at their crossings
  have h00 : ∀ c c' : Fin (2 * k), claspFaceLabel k (c, 0) = claspFaceLabel k (c', 0) →
      (claspFace k).SameCycle (c, 0) (c', 0) := by
    intro c c' h
    have h2 := congrArg (fun p => (p.2 : ℕ)) h
    simp only [claspFaceLabel_zero] at h2
    have hc := c.isLt
    have hc' := c'.isLt
    by_cases hcc : c' = c
    · subst hcc
      exact Equiv.Perm.SameCycle.refl _ _
    · have hne : c'.val ≠ c.val := fun h => hcc (Fin.ext h)
      refine ((l0 c).trans (l3 _)).trans ?_
      have : Fin.rev (finRotate _ c) = c' := by
        apply Fin.ext
        rw [Fin.val_rev, val_finRotate]
        split_ifs <;> omega
      rw [this]
  have h33 : ∀ c c' : Fin (2 * k), claspFaceLabel k (c, 3) = claspFaceLabel k (c', 3) →
      (claspFace k).SameCycle (c, 3) (c', 3) := by
    intro c c' h
    have h2 := congrArg (fun p => (p.2 : ℕ)) h
    simp only [claspFaceLabel_three] at h2
    have hc := c.isLt
    have hc' := c'.isLt
    by_cases hcc : c' = c
    · subst hcc
      exact Equiv.Perm.SameCycle.refl _ _
    · have hne : c'.val ≠ c.val := fun h => hcc (Fin.ext h)
      refine ((l3 c).trans (l0 _)).trans ?_
      have : finRotate _ (Fin.rev c) = c' := by
        apply Fin.ext
        rw [val_finRotate, Fin.val_rev]
        split_ifs <;> omega
      rw [this]
  have h11 : ∀ c c' : Fin (2 * k), claspFaceLabel k (c, 1) = claspFaceLabel k (c', 1) →
      (claspFace k).SameCycle (c, 1) (c', 1) := by
    intro c c' h
    have h2 := congrArg (fun p => (p.2 : ℕ)) h
    simp only [claspFaceLabel_one] at h2
    have hc := c.isLt
    have hc' := c'.isLt
    by_cases hcc : c' = c
    · subst hcc
      exact Equiv.Perm.SameCycle.refl _ _
    · have hne : c'.val ≠ c.val := fun h => hcc (Fin.ext h)
      refine ((l1 c).trans (l2 _)).trans ?_
      have : (finRotate _).symm (Fin.rev c) = c' := by
        apply Fin.ext
        rw [val_finRotate_symm, Fin.val_rev]
        split_ifs <;> omega
      rw [this]
  have h22 : ∀ c c' : Fin (2 * k), claspFaceLabel k (c, 2) = claspFaceLabel k (c', 2) →
      (claspFace k).SameCycle (c, 2) (c', 2) := by
    intro c c' h
    have h2 := congrArg (fun p => (p.2 : ℕ)) h
    simp only [claspFaceLabel_two] at h2
    have hc := c.isLt
    have hc' := c'.isLt
    by_cases hcc : c' = c
    · subst hcc
      exact Equiv.Perm.SameCycle.refl _ _
    · have hne : c'.val ≠ c.val := fun h => hcc (Fin.ext h)
      refine ((l2 c).trans (l1 _)).trans ?_
      have : Fin.rev ((finRotate _).symm c) = c' := by
        apply Fin.ext
        rw [Fin.val_rev, val_finRotate_symm]
        split_ifs <;> omega
      rw [this]
  -- the cases in which the places differ
  have h03 : ∀ c c' : Fin (2 * k), claspFaceLabel k (c, 0) = claspFaceLabel k (c', 3) →
      (claspFace k).SameCycle (c, 0) (c', 3) := by
    intro c c' h
    have h2 := congrArg (fun p => (p.2 : ℕ)) h
    simp only [claspFaceLabel_zero, claspFaceLabel_three] at h2
    have hc := c.isLt
    have hc' := c'.isLt
    by_cases hcc : finRotate _ c = c'
    · rw [← hcc]
      exact l0 c
    · have hne : (finRotate _ c).val ≠ c'.val := fun h => hcc (Fin.ext h)
      rw [val_finRotate] at hne
      have : Fin.rev c' = c := by
        apply Fin.ext
        rw [Fin.val_rev]
        split_ifs at hne <;> omega
      have h3 := l3 c'
      rw [this] at h3
      exact h3.symm
  have h12 : ∀ c c' : Fin (2 * k), claspFaceLabel k (c, 1) = claspFaceLabel k (c', 2) →
      (claspFace k).SameCycle (c, 1) (c', 2) := by
    intro c c' h
    have h2 := congrArg (fun p => (p.2 : ℕ)) h
    simp only [claspFaceLabel_one, claspFaceLabel_two] at h2
    have hc := c.isLt
    have hc' := c'.isLt
    by_cases hcc : Fin.rev c = c'
    · rw [← hcc]
      exact l1 c
    · have hne : (Fin.rev c).val ≠ c'.val := fun h => hcc (Fin.ext h)
      rw [Fin.val_rev] at hne
      have : (finRotate _).symm c' = c := by
        apply Fin.ext
        rw [val_finRotate_symm]
        split_ifs <;> omega
      have h3 := l2 c'
      rw [this] at h3
      exact h3.symm
  obtain ⟨c, i⟩ := d
  obtain ⟨c', i'⟩ := d'
  have h1 := congrArg Prod.fst h
  rw [claspFaceLabel_fst, claspFaceLabel_fst] at h1
  rcases cases4 i with rfl | rfl | rfl | rfl <;> rcases cases4 i' with rfl | rfl | rfl | rfl
  · exact h00 c c' h
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact h03 c c' h
  · exact absurd h1 (by decide)
  · exact h11 c c' h
  · exact h12 c c' h
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact (h12 c' c h.symm).symm
  · exact h22 c c' h
  · exact absurd h1 (by decide)
  · exact (h03 c' c h.symm).symm
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact h33 c c' h

/-- Every crossing of the clasp arcs is reached from every other one along the clasp. -/
theorem mem_reach_claspEdge (k : ℕ) (c : Fin (2 * k)) :
    ∀ (j : ℕ) (c' : Fin (2 * k)), c'.val ≤ c.val + j → c.val ≤ c'.val + j →
      c' ∈ reach (claspEdge k) c j := by
  intro j
  induction j with
  | zero =>
    intro c' h1 h2
    exact Finset.mem_singleton.2 (Fin.ext (by omega))
  | succ j ih =>
    intro c' h1 h2
    have hc' := c'.isLt
    have hc := c.isLt
    show c' ∈ reach (claspEdge k) c j ∪
      (reach (claspEdge k) c j).biUnion fun c'' =>
        Finset.univ.image fun i => (claspEdge k (c'', i)).1
    rw [Finset.mem_union]
    by_cases hnear : c'.val ≤ c.val + j ∧ c.val ≤ c'.val + j
    · exact Or.inl (ih c' hnear.1 hnear.2)
    · right
      rw [Finset.mem_biUnion]
      by_cases hup : c.val ≤ c'.val
      · refine ⟨⟨c'.val - 1, by omega⟩, ih _ (by simp only []; omega) (by simp only []; omega),
          Finset.mem_image.2 ⟨0, Finset.mem_univ _, ?_⟩⟩
        rw [claspEdge_zero]
        apply Fin.ext
        rw [val_finRotate]
        simp only []
        split_ifs <;> omega
      · refine ⟨⟨c'.val + 1, by omega⟩, ih _ (by simp only []; omega) (by simp only []; omega),
          Finset.mem_image.2 ⟨2, Finset.mem_univ _, ?_⟩⟩
        rw [claspEdge_two]
        apply Fin.ext
        rw [val_finRotate_symm]
        simp only []
        rw [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]

/-- The clasp arcs with at least one strand join all the crossings. -/
theorem pieceCount_claspEdge {k : ℕ} (hk : 0 < k) : pieceCount (claspEdge k) = 1 := by
  have huniv : ∀ c : Fin (2 * k), reach (claspEdge k) c (2 * k) = Finset.univ := fun c =>
    Finset.eq_univ_iff_forall.2 fun c' =>
      mem_reach_claspEdge k c (2 * k) c' (by have := c'.isLt; omega) (by have := c.isLt; omega)
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  show (Finset.univ.image fun c => reach (claspEdge k) c (2 * k)).card = 1
  rw [Finset.image_congr (g := fun _ => Finset.univ) fun c _ => huniv c,
    Finset.image_const Finset.univ_nonempty, Finset.card_singleton]

/-- The clasp arcs are planar: the faces are the `2 (k + 1)` classes of the labels and, if there
is a strand, all the crossings are joined. -/
instance isPlanarPairing_claspEdge (k : ℕ) : Fact (IsPlanarPairing (claspEdge k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isPlanarPairing_zero _
  · refine ⟨⟨claspEdge_edge k, ?_⟩⟩
    show numCycles (claspFace k) = 2 * k + 2 * pieceCount (claspEdge k)
    rw [pieceCount_claspEdge hk, numCycles_eq_card_of_surjective (claspFace k) (claspFaceLabel k)
      (claspFaceLabel_claspFace k) (claspFaceLabel_surjective hk)
      (sameCycle_claspFace_of_label_eq k), Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega

/-- The clasp code: a closed curve crossed by `k` strands, each passing once under it and once
over it, and `m` closed curves without crossings.  The clasp passes over at the first `k`
crossings met along it and under at the last `k`. -/
def clasp (k m : ℕ) : PD :=
  ⟨2 * k, claspEdge k, claspEdge_edge k, claspEdge_ne k,
    overOfOdd fun c => decide (k ≤ c.val), overOfOdd_rot _, m⟩

/-- The clasp code with `k` strands has `2 k` crossings. -/
@[simp] theorem clasp_numCrossings (k m : ℕ) : (clasp k m).numCrossings = 2 * k := rfl

/-- At the crossing `c` of the clasp code the strand is the overcrossing exactly when `k ≤ c`. -/
theorem clasp_oddOver (k m : ℕ) (c : Fin (2 * k)) :
    (clasp k m).oddOver c = decide (k ≤ c.val) := by
  show overOfOdd (fun c : Fin (2 * k) => decide (k ≤ c.val)) (c, 1) = _
  simp [overOfOdd]

/-- The clasp code with `m` components without crossings is the clasp code without such
components with `m` of them added. -/
theorem clasp_eq_loops_add (k m : ℕ) :
    clasp k m = { clasp k 0 with loops := (clasp k 0).loops + m } := by
  simp [clasp]

/-- The direction of the darts of the clasp code in which the clasp is run along its numbering
and the strand through the crossing `c` leaves it at the dart `1` exactly when `τ c` is true. -/
def claspOut (k : ℕ) (τ : Fin (2 * k) → Bool) (d : Fin (2 * k) × ZMod 4) : Bool :=
  match d with
  | (_, 0) => true
  | (c, 1) => τ c
  | (_, 2) => false
  | (c, 3) => !τ c

/-- The orientation of the clasp code in which the clasp is run along its numbering and the
strand through the crossing `c` leaves it at the dart `1` exactly when `τ c` is true; the strand
leaves one of its two crossings to the left of the clasp and the other one to the right. -/
def claspOrientation (k m : ℕ) (τ : Fin (2 * k) → Bool) (hτ : ∀ c, τ (Fin.rev c) = !τ c) :
    (clasp k m).Orientation where
  out := claspOut k τ
  out_edge := by
    rintro ⟨c, i⟩
    fin_cases i
    · rfl
    · show claspOut k τ (Fin.rev c, 1) = !claspOut k τ (c, 1)
      exact hτ c
    · rfl
    · show claspOut k τ (Fin.rev c, 3) = !claspOut k τ (c, 3)
      show (!τ (Fin.rev c)) = !!τ c
      rw [hτ c]
  out_opp := by
    rintro ⟨c, i⟩
    fin_cases i
    · rfl
    · rfl
    · rfl
    · show claspOut k τ (c, 1) = !claspOut k τ (c, 3)
      show τ c = !!τ c
      rw [Bool.not_not]
  loopDir := fun _ => true

/-- In the clasp code the darts on the clasp and the darts on the strands lie on different
components. -/
theorem clasp_componentOf_ne (k m : ℕ) (c : Fin (2 * k)) :
    (clasp k m).componentOf (c, 0) ≠ (clasp k m).componentOf (c, 1) := by
  intro h
  have hrel : (clasp k m).componentSetoid.r (c, 0) (c, 1) := Quotient.exact (Sum.inl_injective h)
  set f : Fin (2 * k) × ZMod 4 → Bool := fun d => decide (d.2 = 1 ∨ d.2 = 3) with hf
  have hedge : ∀ d, f (claspEdge k d) = f d := by
    rintro ⟨c, i⟩
    fin_cases i <;> rfl
  have hopp : ∀ d : Fin (2 * k) × ZMod 4, f (d.1, d.2 + 2) = f d := by
    rintro ⟨c, i⟩
    fin_cases i <;> rfl
  have key : ∀ d d', (clasp k m).componentSetoid.r d d' → f d = f d' := by
    intro d d' hdd
    induction hdd with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact (hedge x).symm
      · exact (hopp x).symm
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h01 : decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) ≠
      decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) := by decide
  exact h01 (key _ _ hrel)

open LinkPoly LinkPoly.KauffmanDescent

/-- No component of the clasp code crosses itself. -/
theorem selfWrithe_clasp (k m : ℕ) : selfWrithe (clasp k m) = 0 := by
  rw [selfWrithe]
  exact Finset.sum_eq_zero fun c _ => if_neg (clasp_componentOf_ne k m c)

variable {R : Type*} [CommRing R]

/-- The Kauffman state sum of the clasp code is `δ ^ m` times that of the code without free
components. -/
theorem bracketAt_clasp (A : Rˣ) (k m : ℕ) :
    bracketAt A (clasp k m) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ m * bracketAt A (clasp k 0) := by
  rw [clasp_eq_loops_add, bracketAt_loops_add]

/-- Without strands the clasp code consists of `m` circles, and its Kauffman state sum is
`δ ^ m`. -/
theorem bracketAt_clasp_zero (A : Rˣ) (m : ℕ) :
    bracketAt A (clasp 0 m) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ m :=
  bracketAt_of_numCrossings_eq_zero A _ rfl

set_option maxRecDepth 1000000 in
/-- The states of the clasp code with one strand. -/
theorem stateProfile_clasp_one :
    stateProfile (clasp 1 0) = Multiset.replicate 1 (0, 2) + Multiset.replicate 2 (1, 1) +
      Multiset.replicate 1 (2, 2) := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- The states of the clasp code with two strands. -/
theorem stateProfile_clasp_two :
    stateProfile (clasp 2 0) =
      Multiset.replicate 1 (0, 3) + Multiset.replicate 4 (1, 2) + Multiset.replicate 4 (2, 1) +
        Multiset.replicate 2 (2, 3) + Multiset.replicate 4 (3, 2) +
        Multiset.replicate 1 (4, 3) := by
  decide +kernel

/-- The Kauffman state sum of the clasp code with one strand, the Hopf link with `m` distant
circles: `δ ^ (m + 1) λ`. -/
theorem bracketAt_clasp_one (A : Rˣ) (m : ℕ) :
    bracketAt A (clasp 1 m) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (m + 1) *
      (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) := by
  have hxy : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h0 : bracketAt A (clasp 1 0) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
      (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) := by
    rw [bracketAt_eq_sum_stateProfile, stateProfile_clasp_one, clasp_numCrossings]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      nsmul_eq_mul]
    linear_combination ((2) * (A : R) ^ 1 * ((A⁻¹ : Rˣ) : R) ^ 3 +
      (2) * (A : R) ^ 3 * ((A⁻¹ : Rˣ) : R) ^ 1) * hxy
  rw [bracketAt_clasp, h0]
  ring

/-- The Kauffman state sum of the clasp code with two strands, the chain of three circles with
`m` distant circles: `δ ^ (m + 1) λ ^ 2`. -/
theorem bracketAt_clasp_two (A : Rˣ) (m : ℕ) :
    bracketAt A (clasp 2 m) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (m + 1) *
      (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) ^ 2 := by
  have hxy : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h0 : bracketAt A (clasp 2 0) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
      (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) ^ 2 := by
    rw [bracketAt_eq_sum_stateProfile, stateProfile_clasp_two, clasp_numCrossings]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      nsmul_eq_mul]
    linear_combination ((-4) * (A : R) ^ 1 * ((A⁻¹ : Rˣ) : R) ^ 7 +
      (4) * (A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 4 + (-8) * (A : R) ^ 3 * ((A⁻¹ : Rˣ) : R) ^ 5 +
      (4) * (A : R) ^ 4 * ((A⁻¹ : Rˣ) : R) ^ 2 + (-8) * (A : R) ^ 5 * ((A⁻¹ : Rˣ) : R) ^ 3 +
      (-4) * (A : R) ^ 7 * ((A⁻¹ : Rˣ) : R) ^ 1) * hxy
  rw [bracketAt_clasp, h0]
  ring

end PD

end Diagram
