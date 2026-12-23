import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareStrip

/-!
# Squares told by the ends of their edges

At a site eight crossings are named: the four corners of a square, two more corners of the square
across one of its alpha sides, and the next crossings beyond the corners along the alpha circles.
The crossings at which the edges from the corners end, the regions of the two squares and three
marked darts determine the map near the square: the marked faces beyond the rungs, the distance of
the faces next to the square, the faces that fingers go around and the parallel strands.

## Main definitions

* `Canon.Floer.Heegaard.SquareMap.HasSites`: the named crossings and their darts.

## Main results

* `Canon.Floer.Heegaard.SquareMap.HasSites.sheltered`,
  `Canon.Floer.Heegaard.SquareMap.HasSites.canFingerAround`,
  `Canon.Floer.Heegaard.SquareMap.HasSites.walk_eq`.
-/

open Function Set

namespace Canon.Floer.Heegaard.SquareMap

variable {M : SquareMap} {P Q X : Type*}

/-- The edges of one kind from the darts at a point end at two named points, those from darts on
one ray at one of them. -/
def HasEnds (pt : M.Dart → P) (step flip : M.Dart → M.Dart) (p q q' : P) : Prop :=
  ∀ d, pt d = p → pt (step d) = q ∧ pt (step (flip d)) = q' ∨
    pt (step d) = q' ∧ pt (step (flip d)) = q

/-- Squares at sites: the crossings `p c 0`, …, `p c 3` are the corners of the square of `x c`,
`p c 2`, …, `p c 5` those of the square across, and `p c 6`, `p c 7` lie beyond. -/
structure HasSites (M : SquareMap) (pt : M.Dart → P) (reg : M.Dart → Q) (p : X → Fin 8 → P)
    (x : X → M.Dart) : Prop where
  pt_fA : ∀ d, pt (M.fA d) = pt d
  pt_fB : ∀ d, pt (M.fB d) = pt d
  pt_cases : ∀ d d', pt d' = pt d → d' = d ∨ d' = M.fA d ∨ d' = M.fB d ∨ d' = M.fA (M.fB d)
  reg_sA : ∀ d, reg (M.sA d) = reg d
  reg_sB : ∀ d, reg (M.sB d) = reg d
  inj : Injective fun a : X × Fin 8 => p a.1 a.2
  pt_corner : ∀ c, pt (x c) = p c 0
  alpha₀ : ∀ c, HasEnds pt M.sA M.fB (p c 0) (p c 1) (p c 6)
  alpha₁ : ∀ c, HasEnds pt M.sA M.fB (p c 1) (p c 0) (p c 7)
  alpha₂ : ∀ c, HasEnds pt M.sA M.fB (p c 2) (p c 3) (p c 7)
  alpha₃ : ∀ c, HasEnds pt M.sA M.fB (p c 3) (p c 2) (p c 6)
  beta₀ : ∀ c, HasEnds pt M.sB M.fA (p c 0) (p c 2) (p c 4)
  beta₁ : ∀ c, HasEnds pt M.sB M.fA (p c 1) (p c 3) (p c 7)
  beta₂ : ∀ c, HasEnds pt M.sB M.fA (p c 2) (p c 0) (p c 4)
  square : ∀ c d, reg d = reg (x c) → ∃ i, i < 4 ∧ pt d = p c i
  square_unique : ∀ c d d', reg d = reg (x c) → reg d' = reg (x c) → pt d = pt d' → d = d'
  across : ∀ c d, reg d = reg (M.fA (M.sB (x c))) → ∃ i, 2 ≤ i ∧ i < 6 ∧ pt d = p c i
  across_unique : ∀ c d d', reg d = reg (M.fA (M.sB (x c))) → reg d' = reg (M.fA (M.sB (x c))) →
    pt d = pt d' → d = d'
  not_marked : ∀ c, ¬ M.marked (x c)
  marked_first : ∀ c, M.marked (M.fB (x c))
  marked_last : ∀ c, M.marked (M.fB (M.sA (x c)))
  marked_side : ∀ c, M.marked (M.fA (x c))

namespace HasSites

variable {pt : M.Dart → P} {reg : M.Dart → Q} {p : X → Fin 8 → P} {x : X → M.Dart}
  (h : M.HasSites pt reg p x) (c : X)
include h

theorem p_ne {i j : Fin 8} (hij : i ≠ j) : p c i ≠ p c j := fun e =>
  hij (congrArg Prod.snd (h.inj (a₁ := (c, i)) (a₂ := (c, j)) e))

theorem eq_of_parity {d d' : M.Dart} (hpt : pt d' = pt d) (hpar : M.parity d' = M.parity d)
    (hne : d' ≠ d) : d' = M.fA (M.fB d) := by
  rcases h.pt_cases d d' hpt with e | e | e | e
  · exact absurd e hne
  · rw [e] at hpar; simp at hpar
  · rw [e] at hpar; simp at hpar
  · exact e

/-! ### The two squares -/

theorem pt_sA : pt (M.sA (x c)) = p c 1 := by
  rcases h.alpha₀ c _ (h.pt_corner c) with ⟨e, -⟩ | ⟨e, -⟩
  · exact e
  · obtain ⟨i, hi, hi'⟩ := h.square c _ (h.reg_sA (x c))
    exact absurd (e.symm.trans hi') (h.p_ne c (by omega))

theorem pt_sB : pt (M.sB (x c)) = p c 2 := by
  rcases h.beta₀ c _ (h.pt_corner c) with ⟨e, -⟩ | ⟨e, -⟩
  · exact e
  · obtain ⟨i, hi, hi'⟩ := h.square c _ (h.reg_sB (x c))
    exact absurd (e.symm.trans hi') (h.p_ne c (by omega))

theorem pt_sA_sB : pt (M.sA (M.sB (x c))) = p c 3 := by
  rcases h.alpha₂ c _ (h.pt_sB c) with ⟨e, -⟩ | ⟨e, -⟩
  · exact e
  · obtain ⟨i, hi, hi'⟩ := h.square c _ ((h.reg_sA _).trans (h.reg_sB (x c)))
    exact absurd (e.symm.trans hi') (h.p_ne c (by omega))

theorem pt_sB_sA : pt (M.sB (M.sA (x c))) = p c 3 := by
  rcases h.beta₁ c _ (h.pt_sA c) with ⟨e, -⟩ | ⟨e, -⟩
  · exact e
  · obtain ⟨i, hi, hi'⟩ := h.square c _ ((h.reg_sB _).trans (h.reg_sA (x c)))
    exact absurd (e.symm.trans hi') (h.p_ne c (by omega))

theorem sB_sA : M.sB (M.sA (x c)) = M.sA (M.sB (x c)) :=
  h.square_unique c _ _ ((h.reg_sB _).trans (h.reg_sA _)) ((h.reg_sA _).trans (h.reg_sB _))
    ((h.pt_sB_sA c).trans (h.pt_sA_sB c).symm)

theorem square_cases {d : M.Dart} (hd : reg d = reg (x c)) :
    d = x c ∨ d = M.sA (x c) ∨ d = M.sB (x c) ∨ d = M.sA (M.sB (x c)) := by
  obtain ⟨i, hi, hpt⟩ := h.square c d hd
  have key : ∀ d', reg d' = reg (x c) → pt d' = p c i → d = d' := fun d' hd' e =>
    h.square_unique c d d' hd hd' (hpt.trans e.symm)
  fin_cases i <;> simp at hi
  · exact Or.inl (key _ rfl (h.pt_corner c))
  · exact Or.inr (Or.inl (key _ (h.reg_sA _) (h.pt_sA c)))
  · exact Or.inr (Or.inr (Or.inl (key _ (h.reg_sB _) (h.pt_sB c))))
  · exact Or.inr (Or.inr (Or.inr (key _ ((h.reg_sA _).trans (h.reg_sB _)) (h.pt_sA_sB c))))

theorem pt_side : pt (M.fA (M.sB (x c))) = p c 2 := (h.pt_fA _).trans (h.pt_sB c)

theorem pt_sA_side : pt (M.sA (M.fA (M.sB (x c)))) = p c 3 := by
  rw [M.sA_fA, h.pt_fA, h.pt_sA_sB]

theorem pt_sB_side : pt (M.sB (M.fA (M.sB (x c)))) = p c 4 := by
  rcases h.beta₂ c _ (h.pt_sB c) with ⟨-, e⟩ | ⟨e, -⟩
  · exact e
  · rw [M.sB_sB, h.pt_corner] at e
    exact absurd e (h.p_ne c (by decide))

theorem pt_sA_sB_side : pt (M.sA (M.sB (M.fA (M.sB (x c))))) = p c 5 := by
  set y := M.fA (M.sB (x c)) with hy
  have hreg : reg (M.sA (M.sB y)) = reg y := (h.reg_sA _).trans (h.reg_sB _)
  obtain ⟨i, hi, hi', hpt⟩ := h.across c _ hreg
  have key : ∀ d', reg d' = reg y → pt d' = p c i → M.sA (M.sB y) = d' := fun d' hd' e =>
    h.across_unique c _ d' hreg hd' (hpt.trans e.symm)
  fin_cases i <;> simp at hi hi'
  · have e := congrArg M.sA (key y rfl (h.pt_side c))
    rw [M.sA_sA] at e
    exact absurd ((h.pt_sB_side c).symm.trans ((congrArg pt e).trans (h.pt_sA_side c)))
      (h.p_ne c (by decide))
  · exact absurd (M.sA_injective (key _ (h.reg_sA y) (h.pt_sA_side c))) (M.sB_ne_self y)
  · exact absurd (key _ (h.reg_sB y) (h.pt_sB_side c)) (M.sA_ne_self _)
  · exact hpt

theorem sB_sA_side : M.sB (M.sA (M.fA (M.sB (x c)))) = M.sA (M.sB (M.fA (M.sB (x c)))) := by
  set y := M.fA (M.sB (x c)) with hy
  have hreg : reg (M.sB (M.sA y)) = reg y := (h.reg_sB _).trans (h.reg_sA _)
  obtain ⟨i, hi, hi', hpt⟩ := h.across c _ hreg
  have key : ∀ d', reg d' = reg y → pt d' = p c i → M.sB (M.sA y) = d' := fun d' hd' e =>
    h.across_unique c _ d' hreg hd' (hpt.trans e.symm)
  fin_cases i <;> simp at hi hi'
  · have e := congrArg M.sB (key y rfl (h.pt_side c))
    rw [M.sB_sB] at e
    exact absurd ((h.pt_sA_side c).symm.trans ((congrArg pt e).trans (h.pt_sB_side c)))
      (h.p_ne c (by decide))
  · exact absurd (key _ (h.reg_sA y) (h.pt_sA_side c)) (M.sB_ne_self _)
  · exact absurd (M.sB_injective (key _ (h.reg_sB y) (h.pt_sB_side c))) (M.sA_ne_self y)
  · exact key _ ((h.reg_sA _).trans (h.reg_sB _)) (h.pt_sA_sB_side c)

theorem across_cases {d : M.Dart} (hd : reg d = reg (M.fA (M.sB (x c)))) :
    d = M.fA (M.sB (x c)) ∨ d = M.sA (M.fA (M.sB (x c))) ∨ d = M.sB (M.fA (M.sB (x c))) ∨
      d = M.sA (M.sB (M.fA (M.sB (x c)))) := by
  obtain ⟨i, hi, hi', hpt⟩ := h.across c d hd
  have key : ∀ d', reg d' = reg (M.fA (M.sB (x c))) → pt d' = p c i → d = d' := fun d' hd' e =>
    h.across_unique c d d' hd hd' (hpt.trans e.symm)
  fin_cases i <;> simp at hi hi'
  · exact Or.inl (key _ rfl (h.pt_side c))
  · exact Or.inr (Or.inl (key _ (h.reg_sA _) (h.pt_sA_side c)))
  · exact Or.inr (Or.inr (Or.inl (key _ (h.reg_sB _) (h.pt_sB_side c))))
  · exact Or.inr (Or.inr (Or.inr (key _ ((h.reg_sA _).trans (h.reg_sB _)) (h.pt_sA_sB_side c))))

/-! ### Beyond the squares -/

theorem pt_beyond_first : pt (M.sA (M.fB (x c))) = p c 6 := by
  rcases h.alpha₀ c _ (h.pt_corner c) with ⟨-, e⟩ | ⟨e, -⟩
  · exact e
  · exact absurd ((h.pt_sA c).symm.trans e) (h.p_ne c (by decide))

theorem pt_beyond_rung : pt (M.sA (M.fB (M.sA (M.sB (x c))))) = p c 6 := by
  rcases h.alpha₃ c _ (h.pt_sA_sB c) with ⟨-, e⟩ | ⟨e, -⟩
  · exact e
  · rw [M.sA_sA, h.pt_sB] at e
    exact absurd e (h.p_ne c (by decide))

theorem pt_beyond_last : pt (M.sA (M.fB (M.sA (x c)))) = p c 7 := by
  rcases h.alpha₁ c _ (h.pt_sA c) with ⟨-, e⟩ | ⟨e, -⟩
  · exact e
  · rw [M.sA_sA, h.pt_corner] at e
    exact absurd e (h.p_ne c (by decide))

theorem pt_beyond_other : pt (M.sA (M.fB (M.sB (x c)))) = p c 7 := by
  rcases h.alpha₂ c _ (h.pt_sB c) with ⟨-, e⟩ | ⟨e, -⟩
  · exact e
  · exact absurd ((h.pt_sA_sB c).symm.trans e) (h.p_ne c (by decide))

theorem pt_sB_across : pt (M.sB (M.fA (x c))) = p c 4 := by
  rcases h.beta₀ c _ (h.pt_corner c) with ⟨-, e⟩ | ⟨e, -⟩
  · exact e
  · exact absurd ((h.pt_sB c).symm.trans e) (h.p_ne c (by decide))

theorem pt_sB_across_last : pt (M.sB (M.fA (M.sA (x c)))) = p c 7 := by
  rcases h.beta₁ c _ (h.pt_sA c) with ⟨-, e⟩ | ⟨e, -⟩
  · exact e
  · exact absurd ((h.pt_sB_sA c).symm.trans e) (h.p_ne c (by decide))

theorem side_end_eq : M.fA (M.sB (M.fA (M.sB (x c)))) = M.sB (M.fA (x c)) := by
  rcases h.pt_cases (M.sB (M.fA (M.sB (x c)))) (M.sB (M.fA (x c)))
    ((h.pt_sB_across c).trans (h.pt_sB_side c).symm) with e | e | e | e
  · exact absurd (congrArg M.parity e) (by simp)
  · exact e.symm
  · rw [← M.sB_fB] at e
    have := congrArg pt (M.sB_injective e)
    rw [h.pt_fA, h.pt_fB, h.pt_corner, h.pt_side] at this
    exact absurd this (h.p_ne c (by decide))
  · exact absurd (congrArg M.parity e) (by simp)

theorem marked_side_end : M.marked (M.fA (M.sB (M.fA (M.sB (x c))))) := by
  rw [h.side_end_eq c, marked_sB]
  exact h.marked_side c

theorem beyond_first_eq :
    M.sA (M.fB (x c)) = M.fA (M.fB (M.sA (M.fB (M.sA (M.sB (x c)))))) := by
  refine h.eq_of_parity ((h.pt_beyond_first c).trans (h.pt_beyond_rung c).symm) (by simp)
    fun e => ?_
  have := congrArg pt (M.sA_injective e)
  rw [h.pt_fB, h.pt_fB, h.pt_corner, h.pt_sA_sB] at this
  exact h.p_ne c (by decide) this

theorem beyond_last_eq :
    M.sA (M.fB (M.sA (x c))) = M.fA (M.fB (M.sA (M.fB (M.sB (x c))))) := by
  refine h.eq_of_parity ((h.pt_beyond_last c).trans (h.pt_beyond_other c).symm) (by simp)
    fun e => ?_
  have := congrArg pt (M.sA_injective e)
  rw [h.pt_fB, h.pt_fB, h.pt_sA, h.pt_sB] at this
  exact h.p_ne c (by decide) this

theorem reach_fB_side : M.Reach 1 (M.fB (M.fA (M.sB (x c)))) := by
  have hm : M.marked (M.sA (M.fB (M.sA (x c)))) := (marked_sA M _).2 (h.marked_last c)
  rw [h.beyond_last_eq c] at hm
  have hr := (Reach.marked hm).cross
  rw [← M.fA_fB, M.fB_fB] at hr
  refine hr.face (Or.inl ?_)
  rw [← M.fA_fB, M.sA_fA, M.sA_sA]

theorem reach_fB_sA_side : M.Reach 1 (M.fB (M.sA (M.fA (M.sB (x c))))) := by
  have hm : M.marked (M.sA (M.fB (x c))) := (marked_sA M _).2 (h.marked_first c)
  rw [h.beyond_first_eq c] at hm
  have hr := (Reach.marked hm).cross
  rw [← M.fA_fB, M.fB_fB] at hr
  refine hr.face (Or.inl ?_)
  rw [M.sA_fA, ← M.fA_fB, M.sA_fA, M.sA_sA]

/-- **The walk from the second corner reaches the parallel one.** -/
theorem walk_eq : M.walk^[3] (M.sB (x c)) = M.fA (x c) := by
  have e := congrArg (fun d => M.fA d) (h.beyond_first_eq c)
  simp only [M.fA_fA] at e
  simp only [iterate_succ_apply', iterate_zero_apply, walk]
  rw [← e, M.sA_fA, M.sA_sA, M.fA_fB, M.fB_fB]

/-! ### The facts used -/

theorem half_eq : M.half (x c) = 2 := by
  have h1 : M.rot (x c) ≠ x c := fun e =>
    h.p_ne c (by decide : (3 : Fin 8) ≠ 0) (((h.pt_sB_sA c).symm.trans (congrArg pt e)).trans
      (h.pt_corner c))
  have h2 : M.rot (M.rot (x c)) = x c := by
    show M.sB (M.sA (M.sB (M.sA (x c)))) = x c
    rw [h.sB_sA c, M.sA_sA, M.sB_sB]
  exact minimalPeriod_eq_prime_iff.2 ⟨h2, h1⟩

theorem half_side (i : Bool) :
    M.half (bif i then M.sA (M.fA (M.sB (x c))) else M.fA (M.sB (x c))) = 2 := by
  set y := M.fA (M.sB (x c)) with hy
  cases i
  · refine minimalPeriod_eq_prime_iff.2 ⟨?_, fun e => ?_⟩
    · show M.sB (M.sA (M.sB (M.sA y))) = y
      rw [h.sB_sA_side c, M.sA_sA, M.sB_sB]
    · have e' : pt (M.sB (M.sA y)) = pt y := congrArg pt e
      rw [h.sB_sA_side c, h.pt_sA_sB_side, h.pt_side] at e'
      exact h.p_ne c (by decide) e'
  · refine minimalPeriod_eq_prime_iff.2 ⟨?_, fun e => ?_⟩
    · show M.sB (M.sA (M.sB (M.sA (M.sA y)))) = M.sA y
      rw [M.sA_sA, ← h.sB_sA_side c, M.sB_sB]
    · have e' : pt (M.sB (M.sA (M.sA y))) = pt (M.sA y) := congrArg pt e
      rw [M.sA_sA, h.pt_sB_side, h.pt_sA_side] at e'
      exact h.p_ne c (by decide) e'

omit h in
theorem reg_sameFace {reg : M.Dart → Q} (hA : ∀ d, reg (M.sA d) = reg d)
    (hB : ∀ d, reg (M.sB d) = reg d) {d w : M.Dart} (hw : M.SameFace d w) : reg w = reg d := by
  induction hw with
  | refl => rfl
  | tail _ hs ih => rcases hs with rfl | rfl <;> simp [hA, hB, ih]

theorem sheltered {w : M.Dart} (hw : M.SameFace (x c) w) :
    (∃ j ≤ 1, M.Reach j (M.fA w)) ∨
      reg (M.fA w) = reg (M.fA (M.sB (x c))) ∧ M.half (M.fA w) ≤ 2 ∧
        ∀ v, M.SameFace (M.fA w) v →
          (∃ j ≤ 1, M.Reach j (M.fA v)) ∧ ∃ j ≤ 2, M.Reach j (M.fB v) := by
  have hx : M.Reach 1 (x c) := by
    have := (Reach.marked (h.marked_first c)).cross
    rwa [M.fB_fB] at this
  have hside : ∀ v, reg v = reg (M.fA (M.sB (x c))) →
      (∃ j ≤ 1, M.Reach j (M.fA v)) ∧ ∃ j ≤ 2, M.Reach j (M.fB v) := by
    intro v hv
    rcases h.across_cases c hv with rfl | rfl | rfl | rfl
    · exact ⟨⟨1, le_rfl, by rw [M.fA_fA]; exact hx.face (Or.inr rfl)⟩,
        1, one_le_two, h.reach_fB_side c⟩
    · refine ⟨⟨1, le_rfl, ?_⟩, 1, one_le_two, h.reach_fB_sA_side c⟩
      rw [M.sA_fA, M.fA_fA]
      exact (hx.face (Or.inr rfl)).face (Or.inl rfl)
    · refine ⟨⟨0, zero_le_one, .marked (h.marked_side_end c)⟩, 1, one_le_two, ?_⟩
      rw [← M.sB_fB]
      exact (h.reach_fB_side c).face (Or.inr rfl)
    · refine ⟨⟨0, zero_le_one, .marked ?_⟩, 1, one_le_two, ?_⟩
      · rw [← M.sA_fA, marked_sA]
        exact h.marked_side_end c
      · rw [← h.sB_sA_side c, ← M.sB_fB]
        exact (h.reach_fB_sA_side c).face (Or.inr rfl)
  rcases h.square_cases c (reg_sameFace h.reg_sA h.reg_sB hw) with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨0, zero_le_one, .marked (h.marked_side c)⟩
  · refine Or.inl ⟨0, zero_le_one, .marked ?_⟩
    rw [← M.sA_fA, marked_sA]
    exact h.marked_side c
  · exact Or.inr ⟨rfl, (h.half_side c false).le,
      fun v hv => hside v (reg_sameFace h.reg_sA h.reg_sB hv)⟩
  · refine Or.inr ?_
    rw [← M.sA_fA]
    exact ⟨h.reg_sA _, (h.half_side c true).le,
      fun v hv => hside v ((reg_sameFace h.reg_sA h.reg_sB hv).trans (h.reg_sA _))⟩

omit c in
/-- **The squares and those across can be gone around by fingers.** -/
theorem canFingerAround {d d' : M.Dart} (hreg : reg d = reg d') (hface : ¬ M.SameFace d d') :
    (¬ ∃ c, reg d = reg (x c) ∨ reg d = reg (M.fA (M.sB (x c)))) ∧
      (∃ e, M.SameFace d e ∧ ¬ ∃ c, reg (M.fA e) = reg (x c) ∨
        reg (M.fA e) = reg (M.fA (M.sB (x c)))) ∧
      ∃ e, M.SameFace d e ∧ ¬ ∃ c, reg (M.fB e) = reg (x c) ∨
        reg (M.fB e) = reg (M.fA (M.sB (x c))) := by
  have sA : ∀ {e}, M.SameFace d e → M.SameFace d (M.sA e) := fun he => he.tail (Or.inl rfl)
  have sB : ∀ {e}, M.SameFace d e → M.SameFace d (M.sB e) := fun he => he.tail (Or.inr rfl)
  have hK : ∀ e, (∃ c, reg e = reg (x c) ∨ reg e = reg (M.fA (M.sB (x c)))) →
      ∀ c (i : Fin 8), 6 ≤ i → pt e ≠ p c i := by
    rintro e ⟨c', hc'⟩ c i hi hpt
    obtain ⟨j, hj, hj'⟩ : ∃ j : Fin 8, j < 6 ∧ pt e = p c' j := by
      rcases hc' with hc' | hc'
      · obtain ⟨j, hj, hj'⟩ := h.square c' e hc'
        exact ⟨j, lt_trans hj (by decide), hj'⟩
      · obtain ⟨j, -, hj, hj'⟩ := h.across c' e hc'
        exact ⟨j, hj, hj'⟩
    have := congrArg Prod.snd (h.inj (a₁ := (c, i)) (a₂ := (c', j)) (hpt.symm.trans hj'))
    simp only at this
    subst this
    exact absurd (lt_of_le_of_lt hi hj) (lt_irrefl _)
  have step : ∀ z, M.SameFace z (M.sA (M.sB z)) := fun z =>
    Relation.ReflTransGen.tail (b := M.sB z) (Relation.ReflTransGen.single (Or.inr rfl))
      (Or.inl rfl)
  have hd : ¬ ∃ c, reg d = reg (x c) ∨ reg d = reg (M.fA (M.sB (x c))) := by
    rintro ⟨c, hc | hc⟩
    · refine hface (SameFace.trans ((?_ : M.SameFace (x c) d).symm) ?_)
      · rcases h.square_cases c hc with rfl | rfl | rfl | rfl
        exacts [SameFace.refl _, .single (Or.inl rfl), .single (Or.inr rfl),
          step _]
      · rcases h.square_cases c (hreg.symm.trans hc) with rfl | rfl | rfl | rfl
        exacts [SameFace.refl _, .single (Or.inl rfl), .single (Or.inr rfl),
          step _]
    · refine hface (SameFace.trans ((?_ : M.SameFace (M.fA (M.sB (x c))) d).symm) ?_)
      · rcases h.across_cases c hc with rfl | rfl | rfl | rfl
        exacts [SameFace.refl _, .single (Or.inl rfl), .single (Or.inr rfl),
          step _]
      · rcases h.across_cases c (hreg.symm.trans hc) with rfl | rfl | rfl | rfl
        exacts [SameFace.refl _, .single (Or.inl rfl), .single (Or.inr rfl),
          step _]
  refine ⟨hd, ?_, ?_⟩
  · by_cases hk : ∃ c, reg (M.fA d) = reg (x c) ∨ reg (M.fA d) = reg (M.fA (M.sB (x c)))
    swap
    · exact ⟨d, SameFace.refl _, hk⟩
    obtain ⟨c, hc⟩ := hk
    -- the face of `d` is the marked one across the square
    have hm : M.SameFace d (M.fA (x c)) := by
      rcases hc with hc | hc
      · rcases h.square_cases c hc with e | e | e | e <;> have e' := congrArg M.fA e <;>
          rw [M.fA_fA] at e' <;> subst e'
        · exact SameFace.refl _
        · have := sA (SameFace.refl _)
          rwa [M.sA_fA, M.sA_sA] at this
        · exact absurd ⟨c, Or.inr rfl⟩ hd
        · refine absurd ⟨c, Or.inr ?_⟩ hd
          rw [← M.sA_fA, h.reg_sA]
      · have hend := h.side_end_eq c
        rcases h.across_cases c hc with e | e | e | e <;> have e' := congrArg M.fA e <;>
          rw [M.fA_fA] at e' <;> subst e'
        · exact absurd ⟨c, Or.inl (by rw [M.fA_fA, h.reg_sB])⟩ hd
        · refine absurd ⟨c, Or.inl ?_⟩ hd
          rw [M.sA_fA, M.fA_fA, h.reg_sA, h.reg_sB]
        · rw [hend] at *
          have := sB (SameFace.refl _)
          rwa [M.sB_sB] at this
        · have e : M.fA (M.sA (M.sB (M.fA (M.sB (x c))))) = M.sA (M.sB (M.fA (x c))) := by
            rw [← M.sA_fA, hend]
          have := sB (sA (SameFace.refl _))
          rw [e, M.sA_sA, M.sB_sB] at this
          rwa [e]
    refine ⟨M.sB (M.sA (M.fA (x c))), sB (sA hm), fun hK' => hK _ hK' c 7 (by decide) ?_⟩
    rw [M.sA_fA, h.pt_fA, h.pt_sB_across_last]
  · by_cases hk : ∃ c, reg (M.fB d) = reg (x c) ∨ reg (M.fB d) = reg (M.fA (M.sB (x c)))
    swap
    · exact ⟨d, SameFace.refl _, hk⟩
    obtain ⟨c, hc⟩ := hk
    suffices ∃ e i, 6 ≤ i ∧ M.SameFace d e ∧ pt e = p c i by
      obtain ⟨e, i, hi, he, hpt⟩ := this
      exact ⟨e, he, fun hK' => hK _ hK' c i hi ((h.pt_fB e).trans hpt)⟩
    have hsB : ∀ {z}, d = M.fB (M.sB z) → M.SameFace d (M.fB z) := fun {z} e => by
      have := sB (SameFace.refl d)
      nth_rewrite 2 [e] at this
      rwa [← M.sB_fB, M.sB_sB] at this
    have h6 : pt (M.sA (M.fB (M.sA (M.fA (M.sB (x c)))))) = p c 6 := by
      rw [M.sA_fA, ← M.fA_fB, M.sA_fA, h.pt_fA, h.pt_beyond_rung]
    have h7 : pt (M.sA (M.fB (M.fA (M.sB (x c))))) = p c 7 := by
      rw [← M.fA_fB, M.sA_fA, h.pt_fA, h.pt_beyond_other]
    rcases hc with hc | hc
    · rcases h.square_cases c hc with e | e | e | e <;> have e' := congrArg M.fB e <;>
        rw [M.fB_fB] at e'
      · exact ⟨_, 6, le_rfl, sA (SameFace.refl d), by rw [e']; exact h.pt_beyond_first c⟩
      · exact ⟨_, 7, by decide, sA (SameFace.refl d), by rw [e']; exact h.pt_beyond_last c⟩
      · exact ⟨_, 6, le_rfl, sA (hsB e'), h.pt_beyond_first c⟩
      · exact ⟨_, 6, le_rfl, sA (SameFace.refl d), by rw [e']; exact h.pt_beyond_rung c⟩
    · rcases h.across_cases c hc with e | e | e | e <;> have e' := congrArg M.fB e <;>
        rw [M.fB_fB] at e'
      · exact ⟨_, 7, by decide, sA (SameFace.refl d), by rw [e']; exact h7⟩
      · exact ⟨_, 6, le_rfl, sA (SameFace.refl d), by rw [e']; exact h6⟩
      · exact ⟨_, 7, by decide, sA (hsB e'), h7⟩
      · rw [← h.sB_sA_side c] at e'
        exact ⟨_, 6, le_rfl, sA (hsB e'), h6⟩

end HasSites

end Canon.Floer.Heegaard.SquareMap
