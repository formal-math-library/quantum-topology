import Canon.Lemmas.Complexity.CircuitAcceptance.Gadgets

/-!
# Symbolic runs of the flags of the universal circuit

Each flag of a program is worked off by one pattern of the universal circuit: the flag leaves
the program, passes the counter and the benches, does its work on the rings and stays behind
them. This file computes the symbolic run of the three patterns, on a window that begins with
the flag (the pointer starts just right of the flag and ends at the left end of the window):

* `srun_rotPattern`: a flag "rotate left" that is set carries the first group of the rings to
  their end;
* `srun_unrotPattern`: a flag "rotate right" that is set carries the last group of the rings to
  their beginning;
* `srun_gatePattern`: the flag of a gate records its gate on the first three qubits of every
  ring when it is set, and on the bench of every copy otherwise.

A flag that is not set only passes.
-/

namespace Complexity.CircuitAcceptance

variable {N : ℕ} {X : Type}

/-! ### Repetitions of repetitions -/

/-- Repetitions of a word add up. -/
theorem rep_add {α : Type} (a b : ℕ) (w : List α) : rep (a + b) w = rep a w ++ rep b w := by
  simp only [rep, List.replicate_add, List.flatten_append]

/-- A repetition of a repetition is a repetition. -/
theorem rep_rep {α : Type} (n k : ℕ) (w : List α) : rep n (rep k w) = rep (k * n) w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, Nat.mul_succ, Nat.add_comm, rep_add]

/-- A repetition of a constant word is a constant word. -/
theorem rep_replicate {α : Type} (n k : ℕ) (a : α) :
    rep n (List.replicate k a) = List.replicate (k * n) a := by
  rw [← rep_singleton, rep_rep, rep_singleton]

/-- Sliding a slot `k` places to the right, `n` times, is sliding it `k * n` places. -/
theorem rep_slide (n k : ℕ) : rep n (slide k : List (Instr N)) = slide (k * n) :=
  rep_rep n k _

/-! ### Groups of five slots -/

/-- Groups of five slots, put one after the other, take five places each. -/
theorem length_flatten_of_forall {gs : List (List (Slot X))} (hgs : ∀ g ∈ gs, g.length = 5) :
    gs.flatten.length = 5 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatten_cons, List.length_append, hgs g (by simp),
      ih fun g' hg' => hgs g' (by simp [hg']), List.length_cons]
    omega

/-- A slot passes the groups `gs`, one group at a time. -/
theorem srun_rep_slide (a : Slot X) (gs : List (List (Slot X))) (hgs : ∀ g ∈ gs, g.length = 5)
    (rest : List (Slot X)) :
    srun (rep gs.length (slide 5) : List (Instr N)) ⟨0, a :: (gs.flatten ++ rest), []⟩ =
      some ⟨5 * gs.length, gs.flatten ++ a :: rest, []⟩ := by
  have h := srun_slide (N := N) a gs.flatten rest
  rw [length_flatten_of_forall hgs] at h
  rw [rep_slide]
  exact h

/-! ### Rotation to the left -/

/-- One step of a rotation to the left: the flag `b` passes the group `u` when it is not set,
and carries it over the group `v` when it is set. -/
theorem srun_rotStep (b : Bool) (u v rest : List (Slot X)) (hu : u.length = 5)
    (hv : v.length = 5) :
    srun (rotStep : List (Instr N)) ⟨0, .bit b :: (u ++ v ++ rest), []⟩ =
      some ⟨5, (if b then v else u) ++ .bit b :: ((if b then u else v) ++ rest), []⟩ := by
  have h₁ := srun_cswap (N := N) b u v rest (hu.trans hv.symm)
  rw [hu] at h₁
  have h₂ := srun_slide (N := N) (.bit b) (if b then v else u) ((if b then u else v) ++ rest)
  have hl : (if b then v else u).length = 5 := by cases b <;> simp [hu, hv]
  rw [hl] at h₂
  rw [rotStep]
  refine srun_append_of h₁ ?_
  cases b <;> simpa using h₂

/-- A flag that is set carries the group `c` over the groups `gs`. -/
theorem srun_rep_rotStep_true (c : List (Slot X)) (hc : c.length = 5)
    (gs : List (List (Slot X))) (hgs : ∀ g ∈ gs, g.length = 5) (rest : List (Slot X)) :
    srun (rep gs.length rotStep : List (Instr N))
        ⟨0, .bit true :: (c ++ (gs.flatten ++ rest)), []⟩ =
      some ⟨5 * gs.length, gs.flatten ++ .bit true :: (c ++ rest), []⟩ := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg : g.length = 5 := hgs g (by simp)
    have h₁ := srun_rotStep (N := N) true c g (gs.flatten ++ rest) hc hg
    have h₂ := srun_window (ih fun g' hg' => hgs g' (by simp [hg'])) g [] []
    rw [List.length_cons, rep_succ, show 5 * (gs.length + 1) = 5 + 5 * gs.length by omega]
    refine srun_append_of (s₁ := ⟨5, g ++ .bit true :: (c ++ (gs.flatten ++ rest)), []⟩) ?_ ?_
    · simpa using h₁
    · simpa [hg] using h₂

/-- A flag that is not set passes the groups `gs`, a further group `gl` lying behind them. -/
theorem srun_rep_rotStep_false (gs : List (List (Slot X))) (hgs : ∀ g ∈ gs, g.length = 5)
    (gl : List (Slot X)) (hgl : gl.length = 5) (rest : List (Slot X)) :
    srun (rep gs.length rotStep : List (Instr N))
        ⟨0, .bit false :: (gs.flatten ++ (gl ++ rest)), []⟩ =
      some ⟨5 * gs.length, gs.flatten ++ .bit false :: (gl ++ rest), []⟩ := by
  induction gs using List.reverseRecOn generalizing gl rest with
  | nil => rfl
  | append_singleton gs g ih =>
    have hg : g.length = 5 := hgs g (by simp)
    have hgs' : ∀ g' ∈ gs, g'.length = 5 := fun g' hg' => hgs g' (by simp [hg'])
    have h₁ := ih hgs' g hg (gl ++ rest)
    have h₂ := srun_window (srun_rotStep (N := N) false g gl rest hg hgl) gs.flatten [] []
    rw [List.length_append, List.length_singleton, rep_succ',
      show 5 * (gs.length + 1) = 5 * gs.length + 5 by omega]
    refine srun_append_of
      (s₁ := ⟨5 * gs.length, gs.flatten ++ .bit false :: (g ++ (gl ++ rest)), []⟩) ?_ ?_
    · simpa using h₁
    · simpa [length_flatten_of_forall hgs'] using h₂

/-- The rotation steps of a flag "rotate left" and its last move, on the rings: a flag that is
set carries the first group `g₀` to the end, a flag that is not set passes all the groups. -/
theorem srun_rotSteps (b : Bool) (g₀ : List (Slot X)) (gs : List (List (Slot X)))
    (h₀ : g₀.length = 5) (hgs : ∀ g ∈ gs, g.length = 5) (rest : List (Slot X)) :
    srun (rep gs.length rotStep ++ slide 5 : List (Instr N))
        ⟨0, .bit b :: ((g₀ :: gs).flatten ++ rest), []⟩ =
      some ⟨5 * gs.length + 5,
        (if b then gs ++ [g₀] else g₀ :: gs).flatten ++ .bit b :: rest, []⟩ := by
  cases b with
  | true =>
    have h₁ := srun_rep_rotStep_true (N := N) g₀ h₀ gs hgs rest
    have h₂ := srun_window (srun_slide (N := N) (.bit true) g₀ rest) gs.flatten [] []
    rw [h₀, length_flatten_of_forall hgs] at h₂
    refine srun_append_of (s₁ := ⟨5 * gs.length, gs.flatten ++ .bit true :: (g₀ ++ rest), []⟩)
      ?_ ?_
    · simpa using h₁
    · simpa using h₂
  | false =>
    obtain ⟨G, gl, hG⟩ : ∃ G gl, g₀ :: gs = G ++ [gl] :=
      ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil g₀ gs)).symm⟩
    have hall : ∀ g ∈ G ++ [gl], g.length = 5 := by
      rw [← hG]
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact h₀
      · exact hgs g hg
    have hG5 : ∀ g ∈ G, g.length = 5 := fun g hg => hall g (by simp [hg])
    have hgl : gl.length = 5 := hall gl (by simp)
    have hlen : G.length = gs.length := by
      have := congrArg List.length hG
      simpa using this.symm
    have h₁ := srun_rep_rotStep_false (N := N) G hG5 gl hgl rest
    have h₂ := srun_window (srun_slide (N := N) (.bit false) gl rest) G.flatten [] []
    rw [hgl, length_flatten_of_forall hG5] at h₂
    rw [hlen] at h₁ h₂
    refine srun_append_of
      (s₁ := ⟨5 * gs.length, G.flatten ++ .bit false :: (gl ++ rest), []⟩) ?_ ?_
    · simpa [hG] using h₁
    · simpa [hG] using h₂

/-- The word of a flag "rotate left" for rings of `n + 1` groups. -/
theorem evalP_rotPattern (n : ℕ) :
    evalP (rotPattern : Pattern N) n =
      [.dec] ++ (slide 21 ++ ((rep n rotStep ++ slide 5) ++
        (List.replicate 26 .dec ++ List.replicate (5 * n) .dec))) := by
  simp only [evalP, rotPattern, List.flatMap_cons, List.flatMap_nil, rep_replicate,
    List.append_assoc, List.append_nil, List.cons_append, List.nil_append]

/-- The work of a flag "rotate left" with the bit `b`, on the window that begins with the flag:
the flag passes the `21` slots `KB` of the counter and the benches; when it is set, it carries
the first group `g₀` of the rings to their end; it stays behind the rings, and the pointer
returns to the left end of the window. -/
theorem srun_rotPattern (b : Bool) (KB : List (Slot X)) (hKB : KB.length = 21)
    (g₀ : List (Slot X)) (gs : List (List (Slot X))) (h₀ : g₀.length = 5)
    (hgs : ∀ g ∈ gs, g.length = 5) (rest : List (Slot X)) :
    srun (evalP (rotPattern : Pattern N) gs.length)
        ⟨1, .bit b :: (KB ++ ((g₀ :: gs).flatten ++ rest)), []⟩ =
      some ⟨0, KB ++ ((if b then gs ++ [g₀] else g₀ :: gs).flatten ++ .bit b :: rest), []⟩ := by
  have h₁ : srun ([.dec] : List (Instr N))
      ⟨1, .bit b :: (KB ++ ((g₀ :: gs).flatten ++ rest)), []⟩ =
      some ⟨0, .bit b :: (KB ++ ((g₀ :: gs).flatten ++ rest)), []⟩ := rfl
  have h₂ := srun_slide (N := N) (.bit b) KB ((g₀ :: gs).flatten ++ rest)
  have h₃ := srun_window (srun_rotSteps (N := N) b g₀ gs h₀ hgs rest) KB [] []
  have h₄ := srun_dec (N := N) 26 (5 * gs.length)
    (KB ++ ((if b then gs ++ [g₀] else g₀ :: gs).flatten ++ .bit b :: rest)) []
  have h₅ := srun_dec (N := N) (5 * gs.length) 0
    (KB ++ ((if b then gs ++ [g₀] else g₀ :: gs).flatten ++ .bit b :: rest)) []
  rw [hKB] at h₂ h₃
  rw [evalP_rotPattern]
  refine srun_append_of h₁ (srun_append_of h₂ (srun_append_of
    (s₁ := ⟨5 * gs.length + 26,
      KB ++ ((if b then gs ++ [g₀] else g₀ :: gs).flatten ++ .bit b :: rest), []⟩) ?_
    (srun_append_of h₄ ?_)))
  · rw [show 5 * gs.length + 26 = 21 + (5 * gs.length + 5) by omega]
    simpa using h₃
  · simpa using h₅

/-! ### Rotation to the right -/

/-- One step of a rotation to the right: the flag `b`, behind the groups `u` and `v`, goes back
over `v` when it is not set, and carries `v` back over `u` when it is set. -/
theorem srun_unrotStep (b : Bool) (u v rest : List (Slot X)) (hu : u.length = 5)
    (hv : v.length = 5) :
    srun (unrotStep : List (Instr N)) ⟨10, u ++ (v ++ .bit b :: rest), []⟩ =
      some ⟨5, (if b then v else u) ++ .bit b :: ((if b then u else v) ++ rest), []⟩ := by
  have h₁ := srun_slideL (N := N) (.bit b) (u ++ v) rest
  rw [List.length_append, hu, hv] at h₁
  have hw : (unrotStep : List (Instr N)) = slideL 10 ++ rotStep := by
    simp only [unrotStep, rotStep, List.append_assoc]
  rw [hw]
  refine srun_append_of (s₁ := ⟨0, .bit b :: (u ++ v ++ rest), []⟩) ?_
    (srun_rotStep b u v rest hu hv)
  simpa using h₁

/-- A flag that is set, behind the groups `gs` and the group `c`, carries `c` back over the
groups `gs`. -/
theorem srun_rep_unrotStep_true (c : List (Slot X)) (hc : c.length = 5)
    (gs : List (List (Slot X))) (hgs : ∀ g ∈ gs, g.length = 5) (rest : List (Slot X)) :
    srun (rep gs.length unrotStep : List (Instr N))
        ⟨5 * gs.length + 5, gs.flatten ++ (c ++ .bit true :: rest), []⟩ =
      some ⟨5, c ++ .bit true :: (gs.flatten ++ rest), []⟩ := by
  induction gs using List.reverseRecOn generalizing rest with
  | nil => rfl
  | append_singleton gs g ih =>
    have hg : g.length = 5 := hgs g (by simp)
    have hgs' : ∀ g' ∈ gs, g'.length = 5 := fun g' hg' => hgs g' (by simp [hg'])
    have h₁ := srun_window (srun_unrotStep (N := N) true g c rest hg hc) gs.flatten [] []
    rw [length_flatten_of_forall hgs'] at h₁
    have h₂ := ih hgs' (g ++ rest)
    rw [List.length_append, List.length_singleton, rep_succ,
      show 5 * (gs.length + 1) + 5 = 5 * gs.length + 10 by omega]
    refine srun_append_of
      (s₁ := ⟨5 * gs.length + 5, gs.flatten ++ (c ++ .bit true :: (g ++ rest)), []⟩) ?_ ?_
    · simpa using h₁
    · simpa using h₂

/-- A flag that is not set, behind the group `c` and the groups `gs`, goes back over the groups
`gs`. -/
theorem srun_rep_unrotStep_false (c : List (Slot X)) (hc : c.length = 5)
    (gs : List (List (Slot X))) (hgs : ∀ g ∈ gs, g.length = 5) (rest : List (Slot X)) :
    srun (rep gs.length unrotStep : List (Instr N))
        ⟨5 * gs.length + 5, c ++ (gs.flatten ++ .bit false :: rest), []⟩ =
      some ⟨5, c ++ .bit false :: (gs.flatten ++ rest), []⟩ := by
  induction gs generalizing c with
  | nil => rfl
  | cons g gs ih =>
    have hg : g.length = 5 := hgs g (by simp)
    have hgs' : ∀ g' ∈ gs, g'.length = 5 := fun g' hg' => hgs g' (by simp [hg'])
    have h₁ := srun_window (ih g hg hgs') c [] []
    rw [hc] at h₁
    have h₂ := srun_unrotStep (N := N) false c g (gs.flatten ++ rest) hc hg
    rw [List.length_cons, rep_succ',
      show 5 * (gs.length + 1) + 5 = 5 + (5 * gs.length + 5) by omega]
    refine srun_append_of
      (s₁ := ⟨10, c ++ (g ++ .bit false :: (gs.flatten ++ rest)), []⟩) ?_ ?_
    · simpa using h₁
    · simpa using h₂

/-- The rotation steps of a flag "rotate right" and its return, on the rings: a flag that is
set carries the last group `g₁` to the beginning, a flag that is not set goes back over all
the groups but one; then it passes the groups again. -/
theorem srun_unrotSteps (b : Bool) (gs : List (List (Slot X))) (g₁ : List (Slot X))
    (h₁ : g₁.length = 5) (hgs : ∀ g ∈ gs, g.length = 5) (rest : List (Slot X)) :
    srun (rep gs.length unrotStep ++ rep gs.length (slide 5) : List (Instr N))
        ⟨5 * gs.length + 5, (gs ++ [g₁]).flatten ++ .bit b :: rest, []⟩ =
      some ⟨5 * gs.length + 5,
        (if b then g₁ :: gs else gs ++ [g₁]).flatten ++ .bit b :: rest, []⟩ := by
  cases b with
  | true =>
    have e₁ := srun_rep_unrotStep_true (N := N) g₁ h₁ gs hgs rest
    have e₂ := srun_window (srun_rep_slide (N := N) (.bit true) gs hgs rest) g₁ [] []
    rw [h₁] at e₂
    refine srun_append_of (s₁ := ⟨5, g₁ ++ .bit true :: (gs.flatten ++ rest), []⟩) ?_ ?_
    · simpa using e₁
    · rw [show 5 * gs.length + 5 = 5 + 5 * gs.length by omega]
      simpa using e₂
  | false =>
    obtain ⟨c, G, hG⟩ : ∃ c G, gs ++ [g₁] = c :: G :=
      List.exists_cons_of_ne_nil (by simp)
    have hall : ∀ g ∈ c :: G, g.length = 5 := by
      rw [← hG]
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hgs g hg
      · rw [List.mem_singleton.mp hg]
        exact h₁
    have hc : c.length = 5 := hall c (by simp)
    have hG5 : ∀ g ∈ G, g.length = 5 := fun g hg => hall g (by simp [hg])
    have hlen : G.length = gs.length := by
      have := congrArg List.length hG
      simpa using this.symm
    have e₁ := srun_rep_unrotStep_false (N := N) c hc G hG5 rest
    have e₂ := srun_window (srun_rep_slide (N := N) (.bit false) G hG5 rest) c [] []
    rw [hc] at e₂
    rw [hlen] at e₁ e₂
    refine srun_append_of (s₁ := ⟨5, c ++ .bit false :: (G.flatten ++ rest), []⟩) ?_ ?_
    · simpa [hG] using e₁
    · rw [show 5 * gs.length + 5 = 5 + 5 * gs.length by omega]
      simpa [hG] using e₂

/-- The word of a flag "rotate right" for rings of `n + 1` groups. -/
theorem evalP_unrotPattern (n : ℕ) :
    evalP (unrotPattern : Pattern N) n =
      [.dec] ++ (slide 21 ++ (rep (n + 1) (slide 5) ++ ((rep n unrotStep ++ rep n (slide 5)) ++
        (List.replicate 26 .dec ++ List.replicate (5 * n) .dec)))) := by
  simp only [evalP, unrotPattern, List.flatMap_cons, List.flatMap_nil, rep_replicate, rep_succ,
    List.append_assoc, List.append_nil, List.cons_append, List.nil_append]

/-- The work of a flag "rotate right" with the bit `b`, on the window that begins with the
flag: the flag passes the `21` slots `KB` of the counter and the benches and the rings; when it
is set, it carries the last group `g₁` of the rings to their beginning; it stays behind the
rings, and the pointer returns to the left end of the window. -/
theorem srun_unrotPattern (b : Bool) (KB : List (Slot X)) (hKB : KB.length = 21)
    (gs : List (List (Slot X))) (g₁ : List (Slot X)) (h₁ : g₁.length = 5)
    (hgs : ∀ g ∈ gs, g.length = 5) (rest : List (Slot X)) :
    srun (evalP (unrotPattern : Pattern N) gs.length)
        ⟨1, .bit b :: (KB ++ ((gs ++ [g₁]).flatten ++ rest)), []⟩ =
      some ⟨0, KB ++ ((if b then g₁ :: gs else gs ++ [g₁]).flatten ++ .bit b :: rest), []⟩ := by
  have hall : ∀ g ∈ gs ++ [g₁], g.length = 5 := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hgs g hg
    · rw [List.mem_singleton.mp hg]
      exact h₁
  have e₁ : srun ([.dec] : List (Instr N))
      ⟨1, .bit b :: (KB ++ ((gs ++ [g₁]).flatten ++ rest)), []⟩ =
      some ⟨0, .bit b :: (KB ++ ((gs ++ [g₁]).flatten ++ rest)), []⟩ := rfl
  have e₂ := srun_slide (N := N) (.bit b) KB ((gs ++ [g₁]).flatten ++ rest)
  have e₃ := srun_window (srun_rep_slide (N := N) (.bit b) (gs ++ [g₁]) hall rest) KB [] []
  have e₄ := srun_window (srun_unrotSteps (N := N) b gs g₁ h₁ hgs rest) KB [] []
  have e₅ := srun_dec (N := N) 26 (5 * gs.length)
    (KB ++ ((if b then g₁ :: gs else gs ++ [g₁]).flatten ++ .bit b :: rest)) []
  have e₆ := srun_dec (N := N) (5 * gs.length) 0
    (KB ++ ((if b then g₁ :: gs else gs ++ [g₁]).flatten ++ .bit b :: rest)) []
  rw [hKB] at e₂ e₃ e₄
  rw [List.length_append, List.length_singleton] at e₃
  rw [evalP_unrotPattern]
  refine srun_append_of e₁ (srun_append_of e₂ (srun_append_of
    (s₁ := ⟨21 + (5 * gs.length + 5), KB ++ ((gs ++ [g₁]).flatten ++ .bit b :: rest), []⟩) ?_
    (srun_append_of
      (s₁ := ⟨5 * gs.length + 26,
        KB ++ ((if b then g₁ :: gs else gs ++ [g₁]).flatten ++ .bit b :: rest), []⟩) ?_
      (srun_append_of e₅ ?_))))
  · rw [show 21 + (5 * gs.length + 5) = 21 + 5 * (gs.length + 1) by omega]
    simpa using e₃
  · rw [show 5 * gs.length + 26 = 21 + (5 * gs.length + 5) by omega]
    simpa using e₄
  · simpa using e₆

/-! ### Gates -/

/-- The word of the flag of the gate `i` for rings of `n + 1` groups. -/
theorem evalP_gatePattern (i : Fin N) (n : ℕ) :
    evalP (gatePattern i) n =
      [.dec] ++ (gateGadget i ++ (rep (n + 1) (slide 5) ++
        (List.replicate 26 .dec ++ List.replicate (5 * n) .dec))) := by
  simp only [evalP, gatePattern, List.flatMap_cons, List.flatMap_nil, rep_replicate, rep_succ,
    List.append_assoc, List.append_nil, List.cons_append, List.nil_append]

/-- The first fifteen and the next fifteen of thirty consecutive values. -/
theorem map_range_fifteen_append {α : Type} (f : ℕ → α) :
    (List.range 15).map f ++ (List.range' 15 15).map f = (List.range 30).map f := rfl

/-- The work of the flag of the gate `i` with the bit `b`, on the window that begins with the
flag: behind the flag lie the six slots `K` of the counter, the bench `x 0, …, x 14` (three
qubits for each copy), the first three groups `x 15, …, x 29` of the rings and their further
groups `gs`. The gate is recorded on the bench of each copy when the flag is not set, and on
the qubits of each copy in the first three groups when it is set; the flag stays behind the
rings, and the pointer returns to the left end of the window. -/
theorem srun_gatePattern (i : Fin N) (b : Bool) (K : List (Slot X)) (hK : K.length = 6)
    (x : ℕ → X) (gs : List (List (Slot X))) (hgs : ∀ g ∈ gs, g.length = 5)
    (rest : List (Slot X)) :
    srun (evalP (gatePattern i) (gs.length + 2))
        ⟨1, .bit b :: (K ++ (((List.range 30).map fun k => Slot.coord (x k)) ++
          (gs.flatten ++ rest))), []⟩ =
      some ⟨0, K ++ (((List.range 30).map fun k => Slot.coord (x k)) ++
          (gs.flatten ++ .bit b :: rest)),
        if b then [(i, x 15, x 20, x 25), (i, x 16, x 21, x 26), (i, x 17, x 22, x 27),
          (i, x 18, x 23, x 28), (i, x 19, x 24, x 29)]
        else [(i, x 0, x 1, x 2), (i, x 3, x 4, x 5), (i, x 6, x 7, x 8), (i, x 9, x 10, x 11),
          (i, x 12, x 13, x 14)]⟩ := by
  generalize ht : (if b then [(i, x 15, x 20, x 25), (i, x 16, x 21, x 26), (i, x 17, x 22, x 27),
      (i, x 18, x 23, x 28), (i, x 19, x 24, x 29)]
    else [(i, x 0, x 1, x 2), (i, x 3, x 4, x 5), (i, x 6, x 7, x 8), (i, x 9, x 10, x 11),
      (i, x 12, x 13, x 14)]) = t
  have e₁ : srun ([.dec] : List (Instr N))
      ⟨1, .bit b :: (K ++ (((List.range 30).map fun k => Slot.coord (x k)) ++
        (gs.flatten ++ rest))), []⟩ =
      some ⟨0, .bit b :: (K ++ (((List.range 30).map fun k => Slot.coord (x k)) ++
        (gs.flatten ++ rest))), []⟩ := rfl
  have e₂ := srun_gateGadget i b K hK x (gs.flatten ++ rest)
  rw [ht] at e₂
  have e₃ := srun_window (srun_slide (N := N) (.bit b)
    (((List.range' 15 15).map fun k => Slot.coord (x k)) ++ gs.flatten) rest)
    (K ++ (List.range 15).map fun k => Slot.coord (x k)) [] t
  have hl₁ : (K ++ (List.range 15).map fun k => Slot.coord (x k)).length = 21 := by
    simp [hK]
  have hl₂ : (((List.range' 15 15).map fun k => Slot.coord (x k)) ++ gs.flatten).length =
      5 * (gs.length + 2 + 1) := by
    rw [List.length_append, length_flatten_of_forall hgs]
    simp
    omega
  rw [hl₁, hl₂] at e₃
  have e₄ := srun_dec (N := N) 26 (5 * (gs.length + 2))
    (K ++ (((List.range 30).map fun k => Slot.coord (x k)) ++ (gs.flatten ++ .bit b :: rest))) t
  have e₅ := srun_dec (N := N) (5 * (gs.length + 2)) 0
    (K ++ (((List.range 30).map fun k => Slot.coord (x k)) ++ (gs.flatten ++ .bit b :: rest))) t
  rw [evalP_gatePattern, rep_slide]
  refine srun_append_of e₁ (srun_append_of e₂ (srun_append_of
    (s₁ := ⟨5 * (gs.length + 2) + 26,
      K ++ (((List.range 30).map fun k => Slot.coord (x k)) ++ (gs.flatten ++ .bit b :: rest)),
      t⟩) ?_ (srun_append_of e₄ ?_)))
  · rw [show 5 * (gs.length + 2) + 26 = 21 + 5 * (gs.length + 2 + 1) by omega,
      ← map_range_fifteen_append]
    simpa using e₃
  · simpa using e₅

end Complexity.CircuitAcceptance
