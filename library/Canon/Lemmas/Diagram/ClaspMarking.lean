/-
Plane diagrams in which one closed curve is clasped with `k` strands present the clasp code.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.ClaspCode
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Plane diagrams of clasps

A plane diagram is a *clasp* (`Diagram.PlaneDiagram.IsClasp`) when all its crossings lie on one
curve, the curve `cl`, which meets them at the parameters `a 0 < a 1 < ... < a (2 k - 1)` of one
period; the other branch through the crossing at `a c` is the curve `st c` at the parameter
`b c`; the curves through the crossings `c` and `2 k - 1 - c` are the same, a strand, and each
strand has only these two crossings; the strands pass under the clasp at the first `k` crossings
and over it at the last `k`; and a strand crosses the clasp in opposite directions at its two
crossings.  Such a diagram presents the clasp code (`Diagram.PlaneDiagram.IsClasp.presents`).
-/

open Set

namespace Diagram

/-- A positive number less than `2π` is not an integer multiple of `2π`. -/
theorem ne_int_mul_two_pi_of_pos_of_lt {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * Real.pi) (m : ℤ) :
    x ≠ m * (2 * Real.pi) := by
  intro h
  have hpi := Real.two_pi_pos
  rw [h] at h0 h1
  have hm0 : (0 : ℝ) < m := by
    by_contra hm
    push Not at hm
    nlinarith
  have hm1 : (m : ℝ) < 1 := by
    by_contra hm
    push Not at hm
    nlinarith
  have h0' : (0 : ℤ) < m := by exact_mod_cast hm0
  have h1' : m < 1 := by exact_mod_cast hm1
  omega

/-- The value of the cyclic successor of an element of `Fin N` that is not the last one. -/
theorem val_finRotate_of_lt {N : ℕ} (c : Fin N) (h : c.val + 1 < N) :
    (finRotate N c).val = c.val + 1 := by
  cases N with
  | zero => exact c.elim0
  | succ N =>
    rw [coe_finRotate, if_neg]
    intro hc
    rw [hc, Fin.val_last] at h
    omega

/-- The cyclic successor of the last element of `Fin N` has the value `0`. -/
theorem val_finRotate_of_eq {N : ℕ} (c : Fin N) (h : c.val + 1 = N) : (finRotate N c).val = 0 := by
  cases N with
  | zero => exact c.elim0
  | succ N =>
    rw [coe_finRotate, if_pos]
    ext
    rw [Fin.val_last]
    omega

/-- Increasing parameters within one period that are the same point of a circle are equal. -/
theorem eq_of_sameParam_of_strictMono {n N : ℕ} {a : Fin N → ℝ} (hmono : StrictMono a)
    (hlt : ∀ c c', a c < a c' + 2 * Real.pi) {i j : Fin n} {c c' : Fin N}
    (hs : SameParam i j (a c) (a c')) : c = c' := by
  obtain ⟨-, m, hm⟩ := hs
  have h1 := hlt c c'
  have h2 := hlt c' c
  rcases lt_trichotomy (a c) (a c') with hlt' | heq | hgt
  · exact absurd (show a c' - a c = (-m : ℤ) * (2 * Real.pi) by push_cast; linarith)
      (ne_int_mul_two_pi_of_pos_of_lt (by linarith) (by linarith) (-m))
  · exact hmono.injective heq
  · exact absurd hm (ne_int_mul_two_pi_of_pos_of_lt (by linarith) (by linarith) m)

namespace PlaneDiagram

variable {n : ℕ}

/-- The plane diagram `D` is a clasp with `k` strands: the curve `cl` meets all the crossings, at
the increasing parameters `a c` of one period; the other branch through the crossing at `a c` is
the curve `st c ≠ cl` at the parameter `b c`; the crossings `c` and `2 k - 1 - c` lie on the same
strand, which meets no other crossing; the strand is the overcrossing exactly at the last `k`
crossings; and at its two crossings a strand crosses the clasp in opposite directions. -/
structure IsClasp (D : PlaneDiagram n) (k : ℕ) (cl : Fin n) (st : Fin (2 * k) → Fin n)
    (a b : Fin (2 * k) → ℝ) : Prop where
  /-- The strands are not the clasp. -/
  st_ne : ∀ c, st c ≠ cl
  /-- The crossings `c` and `2 k - 1 - c` lie on the same strand. -/
  st_rev : ∀ c, st (Fin.rev c) = st c
  /-- A strand carries only two crossings. -/
  st_eq : ∀ c c', st c = st c' → c' = c ∨ c' = Fin.rev c
  /-- The parameters of the crossings on the clasp increase. -/
  strictMono : StrictMono a
  /-- The parameters of the crossings on the clasp lie in one period. -/
  lt_add : ∀ c c', a c < a c' + 2 * Real.pi
  /-- The clasp and the strand meet at the crossing. -/
  apply_eq : ∀ c, D cl (a c) = D (st c) (b c)
  /-- There are no other crossings. -/
  complete : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
    ∃ c, (SameParam i cl s (a c) ∧ SameParam j (st c) t (b c)) ∨
      (SameParam j cl t (a c) ∧ SameParam i (st c) s (b c))
  /-- The strand passes over the clasp at the last `k` crossings. -/
  isOver_iff : ∀ c, D.IsOver (st c) (b c) ↔ k ≤ c.val
  /-- A strand crosses the clasp in opposite directions at its two crossings. -/
  det_rev : ∀ c,
    0 < planeDet (deriv (D cl) (a (Fin.rev c))) (deriv (D (st (Fin.rev c))) (b (Fin.rev c))) ↔
      ¬ 0 < planeDet (deriv (D cl) (a c)) (deriv (D (st c)) (b c))

/-- The curve on which a dart of the clasp code sits: the clasp for the darts `0` and `2`, the
strand for the darts `1` and `3`. -/
def claspComp {k : ℕ} (cl : Fin n) (st : Fin (2 * k) → Fin n) (d : Fin (2 * k) × ZMod 4) :
    Fin n :=
  match d with
  | (_, 0) => cl
  | (c, 1) => st c
  | (_, 2) => cl
  | (c, 3) => st c

/-- The parameter at which a dart of the clasp code sits. -/
def claspPar {k : ℕ} (a b : Fin (2 * k) → ℝ) (d : Fin (2 * k) × ZMod 4) : ℝ :=
  match d with
  | (c, 0) => a c
  | (c, 1) => b c
  | (c, 2) => a c
  | (c, 3) => b c

namespace IsClasp

variable {D : PlaneDiagram n} {k : ℕ} {cl : Fin n} {st : Fin (2 * k) → Fin n}
  {a b : Fin (2 * k) → ℝ}

/-- A parameter point of a crossing of a clasp is one of the listed ones. -/
theorem sameParam_of_mem_crossings (h : D.IsClasp k cl st a b) {i : Fin n} {s : ℝ}
    (hs : D i s ∈ D.crossings) :
    (∃ c, SameParam i cl s (a c)) ∨ ∃ c, SameParam i (st c) s (b c) := by
  obtain ⟨i', j', s', t', h1, h2, hne⟩ := hs
  have heq : D i' s' = D j' t' := h1.trans h2.symm
  obtain ⟨c, ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩⟩ := h.complete i' j' s' t' heq hne
  · rcases D.sameParam_or_sameParam heq h1.symm hne with h3 | h3
    · exact Or.inl ⟨c, h3.trans hc1⟩
    · exact Or.inr ⟨c, h3.trans hc2⟩
  · rcases D.sameParam_or_sameParam heq h1.symm hne with h3 | h3
    · exact Or.inr ⟨c, h3.trans hc2⟩
    · exact Or.inl ⟨c, h3.trans hc1⟩

/-- A crossing on the clasp is met at one of the parameters `a c`. -/
theorem sameParam_clasp_of_mem_crossings (h : D.IsClasp k cl st a b) {s : ℝ}
    (hs : D cl s ∈ D.crossings) : ∃ c, SameParam cl cl s (a c) := by
  rcases h.sameParam_of_mem_crossings hs with h1 | ⟨c, hc⟩
  · exact h1
  · exact absurd hc.1.symm (h.st_ne c)

/-- A crossing on a strand is met at one of the parameters `b c`. -/
theorem sameParam_strand_of_mem_crossings (h : D.IsClasp k cl st a b) {c : Fin (2 * k)} {s : ℝ}
    (hs : D (st c) s ∈ D.crossings) : ∃ c', SameParam (st c) (st c') s (b c') := by
  rcases h.sameParam_of_mem_crossings hs with ⟨c', hc⟩ | h1
  · exact absurd hc.1 (h.st_ne c)
  · exact h1

/-- Two of the parameters `a c` that are the same point of the clasp are equal. -/
theorem eq_of_sameParam (h : D.IsClasp k cl st a b) {c c' : Fin (2 * k)}
    (hs : SameParam cl cl (a c) (a c')) : c = c' :=
  eq_of_sameParam_of_strictMono h.strictMono h.lt_add hs

/-- The clasp passes through its crossings only once. -/
theorem eq_of_apply_eq (h : D.IsClasp k cl st a b) {c c' : Fin (2 * k)}
    (hs : D cl (a c) = D cl (a c')) : c = c' := by
  by_cases hsp : SameParam cl cl (a c) (a c')
  · exact h.eq_of_sameParam hsp
  · obtain ⟨c'', ⟨-, hc⟩ | ⟨-, hc⟩⟩ := h.complete cl cl (a c) (a c') hs hsp
    · exact absurd hc.1.symm (h.st_ne c'')
    · exact absurd hc.1.symm (h.st_ne c'')

/-- The two crossings of a strand are met at different points of the strand. -/
theorem not_sameParam_rev (h : D.IsClasp k cl st a b) (c : Fin (2 * k)) :
    ¬ SameParam (st (Fin.rev c)) (st c) (b (Fin.rev c)) (b c) := by
  intro hs
  have h1 := D.apply_eq_of_sameParam hs
  rw [← h.apply_eq, ← h.apply_eq] at h1
  exact PD.rev_ne_self_of_even c (h.eq_of_apply_eq h1)

/-- The curves of a clasp without crossings are the curves other than the clasp and the
strands. -/
theorem forall_notMem_crossings_iff (h : D.IsClasp k cl st a b) (hk : 0 < k) (i : Fin n) :
    (∀ t, D i t ∉ D.crossings) ↔ i ≠ cl ∧ ∀ c, st c ≠ i := by
  constructor
  · intro hi
    refine ⟨?_, fun c hc => ?_⟩
    · rintro rfl
      exact hi (a ⟨0, by omega⟩) (D.mem_crossings (h.apply_eq _)
        (fun hs => h.st_ne _ hs.1.symm))
    · subst hc
      exact hi (b c) (D.mem_crossings (h.apply_eq c).symm (fun hs => h.st_ne _ hs.1))
  · rintro ⟨hcl, hst⟩ t ht
    rcases h.sameParam_of_mem_crossings ht with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact hcl hc.1
    · exact hst c hc.1.symm

/-- A clasp presents the clasp code: the darts `0` and `2` of the crossing `c` sit on the clasp
at the parameter `a c`, the darts `1` and `3` on the strand at the parameter `b c`. -/
theorem isMarking (h : D.IsClasp k cl st a b) {m : ℕ}
    (hm : m = Nat.card {i : Fin n // ∀ t, D i t ∉ D.crossings}) :
    (PD.clasp k m).IsMarking
      (PD.claspOrientation k m
        (fun c => decide (0 < planeDet (deriv (D cl) (a c)) (deriv (D (st c)) (b c))))
        (fun c => by
          by_cases hc : 0 < planeDet (deriv (D cl) (a c)) (deriv (D (st c)) (b c))
          · simp [hc, (h.det_rev c).not.2 (not_not.2 hc)]
          · simp [hc, (h.det_rev c).2 hc]))
      D (claspComp cl st) (claspPar a b) := by
  have hpi := Real.two_pi_pos
  refine ⟨?_, fun c => ⟨h.apply_eq c, fun hs => h.st_ne c hs.1.symm⟩,
    fun (c : Fin (2 * k)) => ?_, fun (c : Fin (2 * k)) => ?_,
    ⟨fun c _ => D.mem_crossings (h.apply_eq c) (fun hs => h.st_ne c hs.1.symm),
      fun c _ c' _ hcc => h.eq_of_apply_eq hcc, ?_⟩, ?_, hm⟩
  · rintro ⟨(c : Fin (2 * k)), i⟩
    fin_cases i <;> exact ⟨rfl, rfl⟩
  · rw [PD.clasp_oddOver]
    show decide (k ≤ c.val) = true ↔ D.IsOver (st c) (b c)
    rw [decide_eq_true_iff, h.isOver_iff]
  · show (true = decide (0 < planeDet (deriv (D cl) (a c)) (deriv (D (st c)) (b c)))) ↔
      0 < planeDet (deriv (D cl) (a c)) (deriv (D (st c)) (b c))
    rw [eq_comm, decide_eq_true_iff]
  · rintro p ⟨i, j, s, t, h1, h2, hne⟩
    obtain ⟨c, ⟨hc, -⟩ | ⟨hc, -⟩⟩ := h.complete i j s t (h1.trans h2.symm) hne
    · exact ⟨c, mem_univ _, (D.apply_eq_of_sameParam hc).symm.trans h1⟩
    · exact ⟨c, mem_univ _, (D.apply_eq_of_sameParam hc).symm.trans h2⟩
  · -- the arcs
    have strand : ∀ c : Fin (2 * k), ∃ δ > 0,
        SameParam (st (Fin.rev c)) (st c) (b (Fin.rev c)) (b c + δ) ∧
          ∀ θ ∈ Ioo 0 δ, D (st c) (b c + θ) ∉ D.crossings := by
      intro c
      set z : ℤ := toIcoDiv hpi 0 (b (Fin.rev c) - b c) with hz
      set δ : ℝ := toIcoMod hpi 0 (b (Fin.rev c) - b c) with hδ
      have hδz : δ = b (Fin.rev c) - b c - z * (2 * Real.pi) := by
        rw [hδ, hz, toIcoMod, zsmul_eq_mul]
      have hmem := toIcoMod_mem_Ico' hpi (b (Fin.rev c) - b c)
      rw [← hδ] at hmem
      have hδ0 : δ ≠ 0 := by
        intro h0
        exact h.not_sameParam_rev c ⟨h.st_rev c, z, by rw [h0] at hδz; linarith⟩
      have hδpos : 0 < δ := lt_of_le_of_ne hmem.1 (Ne.symm hδ0)
      refine ⟨δ, hδpos, ⟨h.st_rev c, z, by rw [hδz]; ring⟩, fun θ hθ hcr => ?_⟩
      obtain ⟨c', hst, m', hm'⟩ := h.sameParam_strand_of_mem_crossings hcr
      rcases h.st_eq c c' hst with rfl | rfl
      · exact ne_int_mul_two_pi_of_pos_of_lt hθ.1 (hθ.2.trans hmem.2) m' (by linarith)
      · refine ne_int_mul_two_pi_of_pos_of_lt (x := δ - θ) (by linarith [hθ.2])
          (by linarith [hθ.1, hmem.2]) (-(m' + z)) ?_
        push_cast
        rw [hδz]
        linarith
    rintro ⟨(c : Fin (2 * k)), i⟩ hout
    fin_cases i
    · -- along the clasp
      show ∃ δ > 0, SameParam cl cl (a (finRotate _ c)) (a c + δ) ∧
        ∀ θ ∈ Ioo 0 δ, D cl (a c + θ) ∉ D.crossings
      by_cases hc : c.val + 1 < 2 * k
      · have hlt : c < finRotate _ c := by
          rw [Fin.lt_def, val_finRotate_of_lt c hc]
          omega
        refine ⟨a (finRotate _ c) - a c, sub_pos.2 (h.strictMono hlt), ⟨rfl, 0, by simp⟩,
          fun θ hθ hcr => ?_⟩
        obtain ⟨c', -, m', hm'⟩ := h.sameParam_clasp_of_mem_crossings hcr
        have h1 := h.lt_add (finRotate _ c) c'
        have h2 := h.lt_add c' c
        rcases lt_trichotomy m' 0 with hneg | rfl | hpos
        · have : (m' : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
          nlinarith [hθ.1, hθ.2]
        · have e : a c' = a c + θ := by
            rw [Int.cast_zero, zero_mul] at hm'
            linarith
          have l1 : c < c' := h.strictMono.lt_iff_lt.1 (by rw [e]; linarith [hθ.1])
          have l2 : c' < finRotate _ c := h.strictMono.lt_iff_lt.1 (by rw [e]; linarith [hθ.2])
          rw [Fin.lt_def] at l1 l2
          rw [val_finRotate_of_lt c hc] at l2
          omega
        · have : (1 : ℝ) ≤ m' := by exact_mod_cast Int.add_one_le_of_lt hpos
          nlinarith [hθ.1, hθ.2]
      · have hc' : c.val + 1 = 2 * k := by
          have := c.2
          omega
        have hmin : ∀ c', a (finRotate _ c) ≤ a c' := fun c' =>
          h.strictMono.monotone (by rw [Fin.le_def, val_finRotate_of_eq c hc']; omega)
        have hmax : ∀ c', a c' ≤ a c := fun c' =>
          h.strictMono.monotone (by rw [Fin.le_def]; have := c'.2; omega)
        have h0 := h.lt_add c (finRotate _ c)
        refine ⟨a (finRotate _ c) + 2 * Real.pi - a c, by linarith,
          ⟨rfl, -1, by push_cast; ring⟩, fun θ hθ hcr => ?_⟩
        obtain ⟨c', -, m', hm'⟩ := h.sameParam_clasp_of_mem_crossings hcr
        have h2 := h.lt_add c' c
        have h3 := hmin c'
        have h4 := hmax c'
        rcases lt_trichotomy m' 0 with hneg | rfl | hpos
        · have : (m' : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
          nlinarith [hθ.1, hθ.2]
        · have e : a c' = a c + θ := by
            rw [Int.cast_zero, zero_mul] at hm'
            linarith
          linarith [hθ.1]
        · have : (1 : ℝ) ≤ m' := by exact_mod_cast Int.add_one_le_of_lt hpos
          nlinarith [hθ.1, hθ.2]
    · exact strand c
    · exact absurd (show false = true from hout) Bool.false_ne_true
    · exact strand c

/-- **A clasp presents the clasp code.**  A plane diagram in which one curve is clasped with
`k ≥ 1` strands presents the clasp code with `k` strands and as many free components as the
diagram has curves other than the clasp and the strands. -/
theorem presents (h : D.IsClasp k cl st a b) (hk : 0 < k) :
    ∃ o : (PD.clasp k (Nat.card {i : Fin n // i ≠ cl ∧ ∀ c, st c ≠ i})).Orientation,
      (PD.clasp k (Nat.card {i : Fin n // i ≠ cl ∧ ∀ c, st c ≠ i})).Presents o D := by
  refine ⟨_, claspComp cl st, claspPar a b, h.isMarking ?_⟩
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i => (h.forall_notMem_crossings_iff hk i).symm)

end IsClasp

end PlaneDiagram

end Diagram
