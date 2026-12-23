import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Pass
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Leaves of an integral `X`-point and their transport

General facts about the leaves of the lamination of a tropical point of the `X`-space: the leaves
are followed backwards, every diagonal piece lies on a closed leaf or on a leaf that joins two
holes, and the transport along a leaf in frames adapted to the hole on the left is a product of
matrices of turns.
-/

namespace ConjectureProofs.FGDuality.IXFlip

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint

section General

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- A piece of a leaf run in the opposite direction twice is the piece itself. -/
theorem rev_rev (s : (E × Bool) × ℤ) : l.rev (l.rev s) = s := by
  obtain ⟨d, j⟩ := s
  have h : (otherEnd d).1 = d.1 := rfl
  simp only [XTropicalPoint.rev, otherEnd_otherEnd_eq, h, Prod.mk.injEq, true_and]
  ring

/-- A piece of a leaf is diagonal exactly when the same piece run in the opposite direction is
diagonal. -/
theorem isSwitch_rev (s : (E × Bool) × ℤ) : l.IsSwitch (l.rev s) ↔ l.IsSwitch s := by
  obtain ⟨d, j⟩ := s
  have h : (otherEnd d).1 = d.1 := rfl
  simp only [XTropicalPoint.IsSwitch, XTropicalPoint.rev, h]
  omega

/-- The leaves can be followed backwards: the piece after a piece, run in the opposite
direction, is followed by the first piece run in the opposite direction. So every piece lies on
exactly one leaf, and the leaves do not merge. -/
theorem rev_next_rev_next (s : (E × Bool) × ℤ) : l.rev (l.next (l.rev (l.next s))) = s := by
  obtain ⟨d, j⟩ := s
  have h : ∀ d : E × Bool, (otherEnd d).1 = d.1 := fun _ => rfl
  have hr : Γ.right (otherEnd (Γ.left d)) = otherEnd d := by
    rw [right_apply, otherEnd_otherEnd_eq, rot_left]
  have hl : Γ.left (otherEnd (Γ.right d)) = otherEnd d := by
    rw [← left_otherEnd_right (Γ := Γ) d]
  by_cases hj : j < 0
  · have h2 : ¬ (l.coord (Γ.left d).1 - 1 - (j + l.coord (Γ.left d).1) < 0) := by omega
    simp only [XTropicalPoint.next, XTropicalPoint.rev, if_pos hj, h, if_neg h2, hr,
      otherEnd_otherEnd_eq,
      Prod.mk.injEq, true_and]
    ring
  · have h2 : l.coord (Γ.right d).1 - 1 - (j + l.coord (Γ.right d).1) < 0 := by omega
    simp only [XTropicalPoint.next, XTropicalPoint.rev, if_neg hj, h, if_pos h2, hl,
      otherEnd_otherEnd_eq,
      Prod.mk.injEq, true_and]
    ring

/-- The piece after a piece, run in the opposite direction, is followed by the first piece run
in the opposite direction. -/
theorem next_rev_next (s : (E × Bool) × ℤ) : l.next (l.rev (l.next s)) = l.rev s := by
  have h := congrArg l.rev (rev_next_rev_next l s)
  rwa [rev_rev] at h

/-- Different pieces are followed by different pieces. -/
theorem next_injective : Function.Injective l.next := by
  intro s t h
  rw [← rev_next_rev_next l s, h, rev_next_rev_next]

/-- Following a leaf for `n` steps, turning round and following it for `n` steps leads back to
the first piece, run in the opposite direction. -/
theorem next_iterate_rev (n : ℕ) (s : (E × Bool) × ℤ) :
    l.next^[n] (l.rev (l.next^[n] s)) = l.rev s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (l.next s)]
    exact next_rev_next l s

/-- A leaf that returns to a piece after `m` steps also returns to it after `m` steps when it is
run in the opposite direction. -/
theorem next_iterate_rev_of_eq {m : ℕ} {s : (E × Bool) × ℤ} (h : l.next^[m] s = s) :
    l.next^[m] (l.rev s) = l.rev s := by
  have h1 := next_iterate_rev l m s
  rwa [h] at h1

/-- A leaf whose diagonal pieces stop at the step `T` has its last diagonal piece there. -/
theorem lastTime_eq {s : (E × Bool) × ℤ} {T : ℕ} (hT : l.IsSwitch (l.next^[T] s))
    (h : ∀ n, ¬ l.IsSwitch (l.next^[n + 1] (l.next^[T] s))) :
    l.lastTime s = T ∧ l.lastSwitch s = l.next^[T] s := by
  have h1 : l.lastTime s = T := by
    refine IsGreatest.csSup_eq ⟨hT, fun n hn => ?_⟩
    by_contra hlt
    refine h (n - T - 1) ?_
    rw [← Function.iterate_add_apply, show n - T - 1 + 1 + T = n by omega]
    exact hn
  exact ⟨h1, congrArg (fun n => l.next^[n] s) h1⟩

variable [Fintype E]

/-- The finite set of the diagonal pieces consists exactly of the diagonal pieces. -/
theorem mem_switches (s : (E × Bool) × ℤ) : s ∈ l.switches ↔ l.IsSwitch s := by
  obtain ⟨d, j⟩ := s
  simp only [XTropicalPoint.switches, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq, XTropicalPoint.IsSwitch]
  constructor
  · rintro ⟨d', j', ⟨h1, h2⟩, rfl, rfl⟩
    omega
  · intro h
    exact ⟨d, j, by omega, rfl, rfl⟩

/-- A diagonal piece is a first one of a leaf that joins two holes exactly when its leaf has no
diagonal piece before it. -/
theorem mem_initial_iff (s : (E × Bool) × ℤ) :
    s ∈ l.initial ↔ l.IsSwitch s ∧ ∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] (l.rev s)) := by
  classical
  simp only [XTropicalPoint.initial, Finset.mem_filter, mem_switches]

/-- The diagonal pieces of the closed leaves are those to which their leaf returns. -/
theorem mem_closed_iff (s : (E × Bool) × ℤ) :
    s ∈ l.closed ↔ l.IsSwitch s ∧ s ∈ Function.periodicPts l.next := by
  classical
  simp only [XTropicalPoint.closed, Finset.mem_filter, mem_switches]

/-- A leaf that joins two holes never returns to a piece: the pieces that follow one of its
first diagonal pieces are all different. -/
theorem iterate_ne_of_mem_initial {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) {T₁ T₂ : ℕ}
    (hT : T₁ < T₂) : l.next^[T₁] s ≠ l.next^[T₂] s := by
  intro heq
  obtain ⟨hsw, hnone⟩ := (mem_initial_iff l s).1 hs
  rw [show T₂ = T₁ + (T₂ - T₁ - 1 + 1) by omega, Function.iterate_add_apply] at heq
  have h2 := (next_injective l).iterate _ heq
  have h4 := hnone (T₂ - T₁ - 1)
  rw [next_iterate_rev_of_eq l h2.symm] at h4
  exact h4 ((isSwitch_rev l s).2 hsw)

/-- **A leaf that joins two holes has a last diagonal piece.** From one of its first diagonal
pieces it meets a diagonal piece at the step `lastTime`, and none afterwards. -/
theorem lastTime_spec {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) :
    l.IsSwitch (l.lastSwitch s) ∧ ∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] (l.lastSwitch s)) := by
  have hfin : {n : ℕ | l.IsSwitch (l.next^[n] s)}.Finite := by
    refine Set.Finite.of_injOn (f := fun n => l.next^[n] s) (fun n hn => ?_) (fun m _ n _ he => ?_)
      l.switches.finite_toSet
    · exact Finset.mem_coe.2 ((mem_switches l _).2 hn)
    · rcases lt_trichotomy m n with h | h | h
      · exact absurd he (iterate_ne_of_mem_initial l hs h)
      · exact h
      · exact absurd he.symm (iterate_ne_of_mem_initial l hs h)
  have h0 : {n : ℕ | l.IsSwitch (l.next^[n] s)}.Nonempty := ⟨0, ((mem_initial_iff l s).1 hs).1⟩
  refine ⟨Nat.sSup_mem h0 hfin.bddAbove, fun n hn => ?_⟩
  unfold XTropicalPoint.lastSwitch at hn
  rw [← Function.iterate_add_apply] at hn
  have h1 : n + 1 + l.lastTime s ≤ l.lastTime s := le_csSup hfin.bddAbove hn
  omega

/-- The last diagonal piece of a leaf that joins two holes, run backwards, is the first one of
the leaf run in the opposite direction, which ends after as many steps at the first piece. -/
theorem rev_lastSwitch_mem_initial {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) :
    l.rev (l.lastSwitch s) ∈ l.initial ∧ l.lastTime (l.rev (l.lastSwitch s)) = l.lastTime s ∧
      l.rev (l.lastSwitch (l.rev (l.lastSwitch s))) = s := by
  obtain ⟨h1, h2⟩ := lastTime_spec l hs
  obtain ⟨hsw, hnone⟩ := (mem_initial_iff l s).1 hs
  have h3 : l.next^[l.lastTime s] (l.rev (l.lastSwitch s)) = l.rev s := next_iterate_rev l _ s
  obtain ⟨e1, e2⟩ := lastTime_eq l (s := l.rev (l.lastSwitch s)) (T := l.lastTime s)
    (by rw [h3]; exact (isSwitch_rev l s).2 hsw) (fun n => by rw [h3]; exact hnone n)
  exact ⟨(mem_initial_iff l _).2 ⟨(isSwitch_rev l _).2 h1, by rw [rev_rev]; exact h2⟩, e1,
    by rw [e2, h3, rev_rev]⟩

omit [Fintype E] in
/-- A leaf that joins two holes is not the same leaf run backwards: the two names of its ends are
different pieces. -/
theorem rev_lastSwitch_ne {s : (E × Bool) × ℤ} : l.rev (l.lastSwitch s) ≠ s := by
  intro h
  have hfix : ∀ (n : ℕ) (u : (E × Bool) × ℤ), l.next^[n] u ≠ l.rev u := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => exact fun u hu => otherEnd_ne u.1 (congrArg Prod.fst hu).symm
    | one =>
      intro u hu
      have h1 : (l.next u).1 = otherEnd u.1 := congrArg Prod.fst hu
      unfold XTropicalPoint.next at h1
      split_ifs at h1
      · exact Γ.rot_ne _ ((congrArg Γ.rot h1).symm.trans (rot_left Γ u.1))
      · exact Γ.rot_ne _ ((right_apply Γ u.1).symm.trans h1)
    | more n ih _ =>
      intro u hu
      refine ih (l.next u) ?_
      have h1 : l.next (l.next^[n] (l.next u)) = l.rev u := by
        rw [← Function.iterate_succ_apply' l.next, ← Function.iterate_succ_apply]
        exact hu
      exact next_injective l (h1.trans (next_rev_next l u).symm)
  exact hfix _ s (by
    have h1 := congrArg l.rev h
    rw [rev_rev] at h1
    exact h1)

/-- **No leaf is lost.** Every diagonal piece lies on a closed leaf or on a leaf that joins two
holes and is followed from one of its first diagonal pieces. -/
theorem mem_closed_or_exists_initial {s : (E × Bool) × ℤ} (hs : l.IsSwitch s) :
    s ∈ l.closed ∨ ∃ t ∈ l.initial, ∃ T, l.next^[T] t = s := by
  by_cases hp : s ∈ Function.periodicPts l.next
  · exact Or.inl ((mem_closed_iff l s).2 ⟨hs, hp⟩)
  · right
    have hfin : {n : ℕ | l.IsSwitch (l.next^[n] (l.rev s))}.Finite := by
      refine Set.Finite.of_injOn (f := fun n => l.next^[n] (l.rev s)) (fun n hn => ?_)
        (fun m _ n _ he => ?_) l.switches.finite_toSet
      · exact Finset.mem_coe.2 ((mem_switches l _).2 hn)
      · have key : ∀ m n : ℕ, m < n → l.next^[m] (l.rev s) ≠ l.next^[n] (l.rev s) := by
          intro m n hmn he
          rw [show n = m + (n - m) by omega, Function.iterate_add_apply] at he
          have h2 := next_iterate_rev_of_eq l ((next_injective l).iterate _ he).symm
          rw [rev_rev] at h2
          exact hp (Function.mk_mem_periodicPts (show 0 < n - m by omega) h2)
        rcases lt_trichotomy m n with h | h | h
        · exact absurd he (key m n h)
        · exact h
        · exact absurd he.symm (key n m h)
    obtain ⟨T, hT, hmax⟩ := hfin.toFinset.exists_max_image id
      ⟨0, by simpa using (isSwitch_rev l s).2 hs⟩
    rw [Set.Finite.mem_toFinset] at hT
    refine ⟨l.rev (l.next^[T] (l.rev s)), (mem_initial_iff l _).2 ⟨(isSwitch_rev l _).2 hT, ?_⟩,
      T, by rw [next_iterate_rev, rev_rev]⟩
    intro n hn
    rw [rev_rev, ← Function.iterate_add_apply] at hn
    have := hmax (n + 1 + T) (by rw [Set.Finite.mem_toFinset]; exact hn)
    simp only [id_eq] at this
    omega

end General

section Reversal

variable {E K : Type*} [DecidableEq E] [Field K] (Γ : TrivalentRibbonGraph E) (a : E → K)

/-- The transport along the oriented edge `d` followed by a left turn, in frames adapted to the
hole on the left: the matrix of the corner passed. -/
def aLeftStep (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; a (Γ.right d).1 / (a d.1 * a (Γ.left d).1), 1]

/-- The transport along the oriented edge `d` followed by a right turn, in frames adapted to the
hole on the left: the product of a crossing, a corner and a crossing. -/
def aRightStep (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![a d.1 / a (Γ.right d).1, a (Γ.left d).1; 0, a (Γ.right d).1 / a d.1]

/-- The transpose of a matrix with the two vectors of the frame exchanged. It reverses the order
of products and fixes the matrices of the diagonal passages and of the corners, so that it turns
the transport along a path into the transport along the path run backwards. -/
def flipMatrix (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![M 1 1, M 0 1; M 1 0, M 0 0]

/-- The flip of matrices reverses the order of products. -/
theorem flipMatrix_mul (M N : Matrix (Fin 2) (Fin 2) K) :
    flipMatrix (M * N) = flipMatrix N * flipMatrix M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The flip of the unit matrix is the unit matrix. -/
theorem flipMatrix_one : flipMatrix (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipMatrix]

/-- The flip of matrices commutes with powers. -/
theorem flipMatrix_pow (M : Matrix (Fin 2) (Fin 2) K) (n : ℕ) :
    flipMatrix (M ^ n) = flipMatrix M ^ n := by
  induction n with
  | zero => simp [flipMatrix_one]
  | succ n ih => rw [pow_succ, flipMatrix_mul, ih, pow_succ']

/-- The flip of a matrix has the same trace. -/
theorem trace_flipMatrix (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix.trace (flipMatrix M) = Matrix.trace M := by
  simp [flipMatrix, Matrix.trace_fin_two, add_comm]

omit [Field K] in
/-- The flip of a matrix has the same upper right entry. -/
theorem flipMatrix_apply_zero_one (M : Matrix (Fin 2) (Fin 2) K) : flipMatrix M 0 1 = M 0 1 := by
  simp [flipMatrix]

omit [DecidableEq E] in
/-- The matrix of a diagonal passage is fixed by the flip. -/
theorem flipMatrix_aCross (e : E) : flipMatrix (aCross a e) = aCross a e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipMatrix, aCross]

/-- The matrix of a passage through corners is fixed by the flip. -/
theorem flipMatrix_aCorner (c : K) : flipMatrix (aCorner c) = aCorner c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipMatrix, aCorner]

omit [DecidableEq E] in
/-- The matrix of a diagonal passage is its own inverse, when the coordinate is not zero. -/
theorem aCross_mul_self {e : E} (h : a e ≠ 0) : aCross a e * aCross a e = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aCross, h]

/-- A step of a path and the same step run backwards: the transport along the step run backwards
is the flipped transport along the step, between the diagonal passages of its two edges. -/
theorem aStep_rev (ha : ∀ e, a e ≠ 0) {d d' : E × Bool} (h : IsTurn Γ d d') :
    (if otherEnd d = Γ.left (otherEnd d') then aLeftStep Γ a (otherEnd d')
      else aRightStep Γ a (otherEnd d')) =
      aCross a d'.1 *
        flipMatrix (if d' = Γ.left d then aLeftStep Γ a d else aRightStep Γ a d) *
          aCross a d.1 := by
  have hb : ∀ b : E × Bool, (otherEnd b).1 = b.1 := fun _ => rfl
  have h1 := ha d.1
  rcases h with rfl | rfl
  · have h2 := ha (Γ.left d).1
    have h3 : Γ.left (otherEnd (Γ.left d)) = Γ.right d := by
      rw [← right_otherEnd_right (Γ := Γ) d, left_otherEnd_right, otherEnd_otherEnd_eq]
    rw [if_neg (otherEnd_ne_left_otherEnd_left Γ d), if_pos rfl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [aLeftStep, aRightStep, aCross, flipMatrix, hb, right_otherEnd_left, h3,
        Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · have h2 := ha (Γ.right d).1
    rw [if_pos (left_otherEnd_right d).symm, if_neg (left_ne_right Γ d).symm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [aLeftStep, aRightStep, aCross, flipMatrix, hb, left_otherEnd_right,
        right_otherEnd_right, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- The transport along a path run backwards: the flipped transport along the path, between the
diagonal passages of its last and of its first edge. -/
theorem aPathMatrix_reverse (ha : ∀ e, a e ≠ 0) (d : E × Bool) (p : List (E × Bool))
    (hp : List.IsChain (IsTurn Γ) (d :: p)) :
    pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) ((d :: p).reverse.map otherEnd) =
      aCross a ((d :: p).getLast (List.cons_ne_nil d p)).1 *
        flipMatrix (pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (d :: p)) * aCross a d.1 := by
  induction p generalizing d with
  | nil => simp [pathMatrix, flipMatrix_one, aCross_mul_self a (ha d.1)]
  | cons b p ih =>
    obtain ⟨hab, hp'⟩ := List.isChain_cons_cons.1 hp
    have h3 : (d :: b :: p).reverse.map otherEnd =
        (p.reverse.map otherEnd) ++ otherEnd b :: [otherEnd d] := by simp
    have h4 : (b :: p).reverse.map otherEnd = p.reverse.map otherEnd ++ [otherEnd b] := by simp
    have h5 : pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) [otherEnd b, otherEnd d] =
        aCross a b.1 *
          flipMatrix (if b = Γ.left d then aLeftStep Γ a d else aRightStep Γ a d) *
            aCross a d.1 := by
      simp only [pathMatrix, mul_one]
      exact aStep_rev Γ a ha hab
    have h6 : pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (d :: b :: p) =
        (if b = Γ.left d then aLeftStep Γ a d else aRightStep Γ a d) *
          pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (b :: p) := rfl
    have hb := aCross_mul_self a (ha b.1)
    have key : ∀ A F G X : Matrix (Fin 2) (Fin 2) K,
        A * F * aCross a b.1 * (aCross a b.1 * G * X) = A * (F * G) * X := by
      intro A F G X
      calc A * F * aCross a b.1 * (aCross a b.1 * G * X)
          = A * F * (aCross a b.1 * aCross a b.1) * G * X := by simp only [mul_assoc]
        _ = A * (F * G) * X := by
          rw [hb]
          simp only [mul_one, mul_assoc]
    rw [h3, pathMatrix_append, ← h4, h5, h6, List.getLast_cons (List.cons_ne_nil b p), ih b hp',
      flipMatrix_mul]
    exact key _ _ _ _

/-- **The monodromy along a closed leaf has the same traces of powers in both directions.** For
coordinates that are not zero, the traces of the powers of the transport along a closed path on
the graph do not change when the path is run backwards. -/
theorem trace_aLoopMatrix_reverse (ha : ∀ e, a e ≠ 0) (r : List (E × Bool))
    (hr : List.IsChain (IsTurn Γ) (r ++ r.take 1)) (n : ℕ) :
    Matrix.trace (loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (r.reverse.map otherEnd) ^ n) =
      Matrix.trace (loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) r ^ n) := by
  cases r with
  | nil => rfl
  | cons d r =>
    have h1 : (d :: r).reverse.map otherEnd = (otherEnd d :: r.reverse.map otherEnd).rotate 1 := by
      simp [List.rotate_cons_succ]
    have h2 : loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (otherEnd d :: r.reverse.map otherEnd) =
        pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) ((d :: (r ++ [d])).reverse.map otherEnd) := by
      unfold loopMatrix
      congr 1
      simp
    have h3 := aPathMatrix_reverse Γ a ha d (r ++ [d]) (by simpa using hr)
    have hlast : (d :: (r ++ [d])).getLast (List.cons_ne_nil _ _) = d := by simp
    rw [hlast] at h3
    have h4 : loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (d :: r) =
        pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (d :: (r ++ [d])) := by
      unfold loopMatrix
      simp
    have hd := aCross_mul_self a (ha d.1)
    let u : (Matrix (Fin 2) (Fin 2) K)ˣ := ⟨aCross a d.1, aCross a d.1, hd, hd⟩
    have h5 : pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a)
        ((d :: (r ++ [d])).reverse.map otherEnd) =
        (u : Matrix (Fin 2) (Fin 2) K) *
          flipMatrix (pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (d :: (r ++ [d]))) *
            ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := h3
    rw [h1, trace_loopMatrix_rotate_one, h2, h4, h5, Units.conj_pow, Matrix.trace_units_conj,
      ← flipMatrix_pow, trace_flipMatrix]

end Reversal

section Frames

variable {E K : Type*} [DecidableEq E] [Field K] {Γ : TrivalentRibbonGraph E}
  (l : XTropicalPoint Γ) (a : E → K)

/-- The crossing of the edge of the piece `v` when the piece is diagonal, else nothing. -/
def crossIf (v : (E × Bool) × ℤ) : Matrix (Fin 2) (Fin 2) K :=
  if l.IsSwitch v then aCross a v.1.1 else 1

omit [Field K] in
/-- A piece and the piece before it turn to the same side exactly when the piece is not
diagonal. -/
theorem isSwitch_next_iff (v : (E × Bool) × ℤ) :
    l.IsSwitch (l.next v) ↔ (v.2 < 0 ↔ ¬ (l.next v).2 < 0) := by
  unfold XTropicalPoint.IsSwitch XTropicalPoint.next
  by_cases h : v.2 < 0
  · simp only [if_pos h]
    omega
  · simp only [if_neg h]
    omega

/-- The transport along no piece is the unit matrix. -/
theorem transport_zero (s : (E × Bool) × ℤ) : l.transport a s 0 = 1 := rfl

/-- The transport along one more piece at the end. -/
theorem transport_succ (s : (E × Bool) × ℤ) (n : ℕ) :
    l.transport a s (n + 1) = l.transport a s n * l.stepMatrix a (l.next^[n] s) := by
  unfold XTropicalPoint.transport
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

/-- The transport along one more piece at the beginning. -/
theorem transport_succ' (s : (E × Bool) × ℤ) (n : ℕ) :
    l.transport a s (n + 1) = l.stepMatrix a s * l.transport a (l.next s) n := by
  unfold XTropicalPoint.transport
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  rfl

/-- The corner that a leaf passes when it leaves a piece is the corner that it passes, run
backwards, when it leaves the next piece. -/
theorem cornerTerm_rev_next (v : (E × Bool) × ℤ) :
    cornerTerm Γ a (l.rev (l.next v)) = cornerTerm Γ a v := by
  obtain ⟨d, j⟩ := v
  have hb : ∀ b : E × Bool, (otherEnd b).1 = b.1 := fun _ => rfl
  have h3 : Γ.left (otherEnd (Γ.left d)) = Γ.right d := by
    rw [← right_otherEnd_right (Γ := Γ) d, left_otherEnd_right, otherEnd_otherEnd_eq]
  by_cases hj : j < 0
  · have h2 : ¬ (l.coord (Γ.left d).1 - 1 - (j + l.coord (Γ.left d).1) < 0) := by omega
    simp only [XTropicalPoint.next, XTropicalPoint.rev, cornerTerm, if_pos hj, if_neg h2, hb, h3,
      right_otherEnd_left]
    rw [mul_comm]
  · have h2 : l.coord (Γ.right d).1 - 1 - (j + l.coord (Γ.right d).1) < 0 := by omega
    simp only [XTropicalPoint.next, XTropicalPoint.rev, cornerTerm, if_neg hj, if_pos h2, hb,
      left_otherEnd_right, right_otherEnd_right]
    rw [mul_comm]

/-- The transport along a leaf, closed by the crossing of its last piece, is turned round by the
flip when the leaf is run backwards. -/
theorem transport_rev (n : ℕ) (s : (E × Bool) × ℤ) :
    l.transport a (l.rev (l.next^[n] s)) n * crossIf l a (l.rev s) =
      flipMatrix (l.transport a s n * crossIf l a (l.next^[n] s)) := by
  have hX : ∀ u, crossIf l a (l.rev u) = crossIf l a u := fun u =>
    if_congr (isSwitch_rev l u) rfl rfl
  have hflip : ∀ u, flipMatrix (crossIf l a u) = crossIf l a u := fun u => by
    unfold crossIf
    split_ifs
    · exact flipMatrix_aCross a _
    · exact flipMatrix_one
  induction n generalizing s with
  | zero => simp only [transport_zero, one_mul, Function.iterate_zero, id_eq, hX, hflip]
  | succ n ih =>
    have h1 : l.stepMatrix a (l.rev (l.next s)) =
        crossIf l a (l.rev (l.next s)) * aCorner (cornerTerm Γ a s) := by
      rw [← cornerTerm_rev_next l a s]
      rfl
    have h2 : l.stepMatrix a s = crossIf l a s * aCorner (cornerTerm Γ a s) := rfl
    rw [Function.iterate_succ_apply, transport_succ, transport_succ', next_iterate_rev, h1, h2,
      hX s, ← mul_assoc (l.transport a _ n), ih (l.next s)]
    simp only [flipMatrix_mul, flipMatrix_aCorner, hflip, mul_assoc]

/-- The change of frames at a piece between the frame of the hole before it and the frame of the
hole on its left. -/
def turnFrame (v : (E × Bool) × ℤ) : Matrix (Fin 2) (Fin 2) K :=
  if v.2 < 0 ↔ l.IsSwitch v then aCross a v.1.1 else 1

/-- The change of frames is its own inverse. -/
theorem turnFrame_mul_self {v : (E × Bool) × ℤ} (ha : a v.1.1 ≠ 0) :
    turnFrame l a v * turnFrame l a v = 1 := by
  unfold turnFrame
  split_ifs
  · exact aCross_mul_self a ha
  · exact mul_one _

/-- **The transport of a piece in frames adapted to the hole on the left** is the matrix of a left
turn or of a right turn. -/
theorem turnFrame_mul_stepMatrix (v : (E × Bool) × ℤ) (ha : a v.1.1 ≠ 0)
    (ha' : a (l.next v).1.1 ≠ 0) :
    turnFrame l a v * l.stepMatrix a v * turnFrame l a (l.next v) =
      if (l.next v).1 = Γ.left v.1 then aLeftStep Γ a v.1 else aRightStep Γ a v.1 := by
  have hn := isSwitch_next_iff l v
  have hX := aCross_mul_self a ha
  by_cases hj : v.2 < 0
  · have hH : turnFrame l a v * (if l.IsSwitch v then aCross a v.1.1 else 1) = 1 := by
      unfold turnFrame
      by_cases hs : l.IsSwitch v <;> simp [hj, hs, hX]
    have hH' : turnFrame l a (l.next v) = 1 := by
      unfold turnFrame
      rw [if_neg (by tauto)]
    have hdir : (l.next v).1 = Γ.left v.1 := by
      unfold XTropicalPoint.next
      rw [if_pos hj]
    rw [hH', mul_one, if_pos hdir, stepMatrix, ← mul_assoc, hH, one_mul, cornerTerm, if_pos hj]
    rfl
  · have hH : turnFrame l a v * (if l.IsSwitch v then aCross a v.1.1 else 1) =
        aCross a v.1.1 := by
      unfold turnFrame
      by_cases hs : l.IsSwitch v <;> simp [hj, hs]
    have hdir : (l.next v).1 = Γ.right v.1 := by
      unfold XTropicalPoint.next
      rw [if_neg hj]
    have hH' : turnFrame l a (l.next v) = aCross a (Γ.right v.1).1 := by
      unfold turnFrame
      rw [if_pos (by simp [hn, hj]), hdir]
    rw [hH', if_neg (by rw [hdir]; exact (left_ne_right Γ v.1).symm), stepMatrix, ← mul_assoc, hH,
      cornerTerm, if_neg hj]
    have h1 := ha
    have h2 : a (Γ.right v.1).1 ≠ 0 := hdir ▸ ha'
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [aRightStep, aCross, aCorner, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- The transport along a leaf in frames adapted to the hole on the left is the product of the
matrices of its turns. -/
theorem pathMatrix_leaf (n : ℕ) (s : (E × Bool) × ℤ)
    (ha : ∀ i ≤ n, a (l.next^[i] s).1.1 ≠ 0) :
    pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a)
        ((List.range (n + 1)).map fun i => (l.next^[i] s).1) =
      turnFrame l a s * l.transport a s n * turnFrame l a (l.next^[n] s) := by
  induction n generalizing s with
  | zero =>
    rw [transport_zero, mul_one, Function.iterate_zero, id_eq,
      turnFrame_mul_self l a (v := s) (ha 0 le_rfl)]
    rfl
  | succ n ih =>
    have h1 : (List.range (n + 1 + 1)).map (fun i => (l.next^[i] s).1) =
        s.1 :: (List.range (n + 1)).map fun i => (l.next^[i] (l.next s)).1 := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have h2 : (List.range (n + 1)).map (fun i => (l.next^[i] (l.next s)).1) =
        (l.next s).1 :: (List.range n).map fun i => (l.next^[i + 1] (l.next s)).1 := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [h1, h2, pathMatrix, ← h2, ih (l.next s) (fun i hi => ha (i + 1) (by omega)),
      ← turnFrame_mul_stepMatrix l a s (ha 0 (by omega)) (ha 1 (by omega)),
      transport_succ', Function.iterate_succ_apply]
    simp only [mul_assoc]
    rw [← mul_assoc (turnFrame l a (l.next s)) (turnFrame l a (l.next s)),
      turnFrame_mul_self l a (v := l.next s) (ha 1 (by omega)), one_mul]

end Frames

end ConjectureProofs.FGDuality.IXFlip
