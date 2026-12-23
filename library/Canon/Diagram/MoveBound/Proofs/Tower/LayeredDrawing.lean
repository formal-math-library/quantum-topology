/-
A small layered drawing of a code with a chosen corner at the top.
-/
import Canon.Lemmas.Diagram.Realization.Moves
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# Layered drawings with a chosen top

The sweep of a code with face potentials gives a layered drawing
(`Diagram.Realization.IsStateDrawing`).  Each step of the sweep adds a bounded number of points to
every path, so the drawing has quadratically many points.  If the sweep starts at a crossing,
turned by any number of quarters, only two points of the drawing lie on the top level, the ends
of two neighbouring darts of that crossing.

## Main results

* `LowDimensionalTopology.Tower.exists_drawing_top`: the drawing.
-/

open Diagram.Realization

namespace LowDimensionalTopology.Tower

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}

/-- A step of the sweep with new parts of at most three points adds at most `24 n` points. -/
private theorem sum_length_extendPath_le (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
    (path : Fin n × ZMod 4 → List (ℤ × ℤ)) {L : List (Fin n × ZMod 4)} {σ : ℕ → List (ℤ × ℤ)}
    {p : Fin n × ZMod 4} {π : List (ℤ × ℤ)} (hσ : ∀ j, (σ j).length ≤ 3) (hπ : π.length ≤ 3) :
    ∑ d, (extendPath edge path (preOf L σ p π) d).length ≤
      (∑ d, (path d).length) + 24 * n := by
  have hpre : ∀ d, (preOf L σ p π d).length ≤ 3 := fun d => by
    unfold preOf
    split_ifs
    exacts [hσ _, hπ, Nat.zero_le _]
  have h : ∀ d ∈ Finset.univ, (extendPath edge path (preOf L σ p π) d).length ≤
      (path d).length + 6 := fun d _ => by
    have h₁ := hpre d
    have h₂ := hpre (edge d)
    simp only [extendPath, List.length_append, List.length_reverse]
    omega
  refine (Finset.sum_le_sum h).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, ZMod.card, smul_eq_mul]
  omega

/-- A sweepable state has a layered drawing with at most `24 n (5 a + l)` points, `a` crossings
below the line and `l` darts on it. -/
private theorem exists_isStateDrawing_le (hee : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d)
    {A : Finset (Fin n)} {L : List (Fin n × ZMod 4)} (h : Sweepable edge A L) :
    IsState edge A L → ∃ (H : ℤ) (path : Fin n × ZMod 4 → List (ℤ × ℤ))
      (corner : Fin n → ℤ × ℤ) (turn : Fin n → ZMod 4),
        IsStateDrawing edge A L H path corner turn ∧
          ∑ d, (path d).length ≤ 24 * n * (5 * A.card + L.length) := by
  induction h with
  | nil => exact fun _ => ⟨0, _, _, _, isStateDrawing_nil edge, by simp⟩
  | @root A c hc _ ih =>
    intro hs
    obtain ⟨H, path, corner, turn, hd, hle⟩ := ih (hs.root hc)
    refine ⟨_, _, _, _, hd.root hs hee hne hc, (sum_length_extendPath_le edge path
      (fun j => ?_) (Nat.zero_le _)).trans ?_⟩
    · unfold rootPre; split_ifs <;> simp
    · have hcard := Finset.card_erase_of_mem hc
      have hpos := Finset.card_pos.2 ⟨c, hc⟩
      simp only [List.length_cons, List.length_nil, hcard] at hle ⊢
      obtain ⟨q, hq⟩ : ∃ q, A.card = q + 1 := ⟨A.card - 1, by omega⟩
      rw [hq] at hle ⊢
      simp only [Nat.add_sub_cancel] at hle
      nlinarith
  | @cross A L₁ L₂ p c i hc hp _ ih =>
    intro hs
    obtain ⟨H, path, corner, turn, hd, hle⟩ := ih (hs.cross hee hc hp)
    refine ⟨_, _, _, _, hd.cross hs hee hne hc hp, (sum_length_extendPath_le edge path
      (fun j => ?_) (by simp [crossArc])).trans ?_⟩
    · unfold crossPre; split_ifs <;> simp
    · have hcard := Finset.card_erase_of_mem hc
      have hpos := Finset.card_pos.2 ⟨c, hc⟩
      simp only [List.length_append, List.length_cons, hcard] at hle ⊢
      obtain ⟨q, hq⟩ : ∃ q, A.card = q + 1 := ⟨A.card - 1, by omega⟩
      rw [hq] at hle ⊢
      simp only [Nat.add_sub_cancel] at hle
      nlinarith
  | cup L₁ L₂ p q hpq _ ih =>
    intro hs
    obtain ⟨H, path, corner, turn, hd, hle⟩ := ih (hs.cup hee hpq)
    refine ⟨_, _, _, _, hd.cup hs hee hne hpq, (sum_length_extendPath_le edge path
      (fun j => ?_) (by simp [cupArc])).trans ?_⟩
    · unfold cupPre; split_ifs <;> simp
    · simp only [List.length_append, List.length_cons] at hle ⊢
      nlinarith

/-- A dart turned by `r` quarters around its crossing. -/
private def turned (r : Fin n → ZMod 4) : Equiv.Perm (Fin n × ZMod 4) where
  toFun d := (d.1, d.2 + r d.1)
  invFun d := (d.1, d.2 - r d.1)
  left_inv d := by simp
  right_inv d := by simp

/-- A drawing of a turned code is one of the code. -/
private theorem isStateDrawing_of_turned (r : Fin n → ZMod 4) {H : ℤ}
    {path : Fin n × ZMod 4 → List (ℤ × ℤ)} {corner : Fin n → ℤ × ℤ} {turn : Fin n → ZMod 4}
    (h : IsStateDrawing ((turned r).symm ∘ edge ∘ turned r) Finset.univ [] H path corner turn) :
    IsStateDrawing edge Finset.univ [] H (path ∘ (turned r).symm) corner
      (fun c => turn c + r c) where
  path_eq_nil d hd := absurd (Or.inl (Finset.mem_univ _)) hd
  two_le_length d _ := h.two_le_length _ (Or.inl (Finset.mem_univ _))
  path_edge d := by simpa using h.path_edge ((turned r).symm d)
  head_line j hj := absurd hj (Nat.not_lt_zero j)
  level_le d := h.level_le _
  even_of_level d := h.even_of_level _
  step d := h.step _
  nodup d := h.nodup _
  mem_inj d d' P hP hP' := by
    refine (h.mem_inj _ _ P hP hP').imp (fun e => (turned r).symm.injective e) fun e => ?_
    simpa using e
  corner_eq c hc := by
    simpa [turned, add_sub_right_comm] using h.corner_eq c hc
  corner_inj := h.corner_inj
  noncross d d' := h.noncross _ _
  beside c hc d := h.beside c hc _

/-- **A small drawing with a chosen top.**  Turned by `i` quarters, the crossing `c` is the
highest: the darts `(c, i)` and `(c, i + 3)` end on the top level, their paths first go down
westwards and eastwards, and no other point is as high. -/
theorem exists_drawing_top (hee : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d)
    (hpot : ∀ z : Fin n × ZMod 4 → ℤ, (∀ d, z (edge d) = -z d) →
      (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
        ∃ g : Fin n × ZMod 4 → ℚ, (∀ d, g ((edge d).1, (edge d).2 + 1) = g d) ∧
          ∀ d, (z d : ℚ) = g d - g (edge d))
    (c : Fin n) (i : ZMod 4) :
    ∃ (H : ℤ) (path : Fin n × ZMod 4 → List (ℤ × ℤ)) (corner : Fin n → ℤ × ℤ)
      (turn : Fin n → ZMod 4), IsStateDrawing edge Finset.univ [] H path corner turn ∧
      ∑ d, (path d).length ≤ 120 * n ^ 2 ∧
      (path (c, i)).take 2 = [(2, H), (0, H - 1)] ∧
      (path (c, i + 3)).take 2 = [(4, H), (6, H - 1)] ∧
      (path (c, i + 1)).head? = some (2, H - 1) ∧ (path (c, i + 2)).head? = some (4, H - 1) ∧
      ∀ d, ∀ P ∈ path d, P.2 = H → P = (2, H) ∨ P = (4, H) := by
  set r : Fin n → ZMod 4 := fun c' => if c' = c then i else 0 with hr
  set e' := (turned r).symm ∘ edge ∘ turned r with he'
  have hee' : ∀ d, e' (e' d) = d := fun d => by simp [e', hee]
  have hne' : ∀ d, e' d ≠ d := fun d hd => hne (turned r d) (by
    simpa [e', Equiv.symm_apply_eq] using hd)
  have hp : HasPotentials e' Finset.univ [] := by
    intro z hz hk
    obtain ⟨g, hg1, hg2⟩ := hpot (z ∘ (turned r).symm)
      (fun d => by simpa [e'] using hz ((turned r).symm d) (Or.inl (Finset.mem_univ _)))
      (fun c' => (Equiv.sum_comp (Equiv.subRight (r c')) fun j => z (c', j)).trans
        (hk c' (Finset.mem_univ _)))
    refine ⟨g ∘ turned r, fun d _ => ?_, Cycle.Chain.nil _, fun d _ => ?_⟩
    · have h := hg1 (edge (turned r d))
      rw [hee] at h
      simpa [turned, e', add_right_comm] using h
    · simpa [e'] using hg2 (turned r d)
  have hs := isState_univ e'
  have hc := Finset.mem_univ c
  have hs' := hs.root hc
  obtain ⟨H, path, corner, turn, hd, hle⟩ := exists_isStateDrawing_le hee' hne'
    (sweepable_of_hasPotentials hee' hne' _ _ _ le_rfl hs' (hp.root hs hee' hc)) hs'
  set pre := preOf [(c, 0), (c, 1), (c, 2), (c, 3)] (rootPre H) (c, 0) []
  set path' := extendPath e' path pre
  have hroot := hd.root hs hee' hne' hc
  have hsum : ∑ d, (path' ((turned r).symm d)).length ≤ 120 * n ^ 2 := by
    rw [Equiv.sum_comp (turned r).symm fun d => (path' d).length]
    refine (sum_length_extendPath_le e' path (fun j => ?_) (Nat.zero_le _)).trans ?_
    · unfold rootPre; split_ifs <;> simp
    · simp only [Finset.card_erase_of_mem hc, Finset.card_univ, Fintype.card_fin,
        List.length_cons, List.length_nil] at hle
      obtain ⟨q, hq⟩ : ∃ q, n = q + 1 := ⟨n - 1, (Nat.sub_add_cancel c.pos).symm⟩
      generalize ∑ d, (path d).length = S at hle ⊢
      subst hq
      simp only [Nat.add_sub_cancel] at hle
      nlinarith
  have hpre : ∀ (j : ℕ) (hj : j < 4),
      pre ([(c, (0 : ZMod 4)), (c, 1), (c, 2), (c, 3)][j]) = rootPre H j :=
    fun j hj => preOf_getElem hs'.nodup _ _ _ j hj
  have hlong : ∀ (j : ℕ) (hj : j < 4), ∃ l,
      path ([(c, (0 : ZMod 4)), (c, 1), (c, 2), (c, 3)][j]) = (2 * (j : ℤ), H) :: l := by
    intro j hj
    have h := hd.head_line j hj
    generalize path _ = l at h ⊢
    rcases l with - | ⟨a, l⟩
    · simp at h
    · exact ⟨l, by simpa using h⟩
  have hsymm : ∀ j : ZMod 4, (turned r).symm (c, i + j) = (c, j) := fun j => by
    simp [turned, r]
  refine ⟨H + 1, path' ∘ (turned r).symm, _, _, isStateDrawing_of_turned r hroot, hsum,
    ?_, ?_, ?_, ?_, fun d P hP hPH => ?_⟩
  · obtain ⟨l, hl⟩ := hlong 0 (by norm_num)
    have h0 := hsymm 0
    simp only [add_zero] at h0
    have e₀ := hpre 0 (by norm_num)
    simp only [List.getElem_cons_zero, rootPre] at hl e₀
    simp [Function.comp_apply, h0, path', extendPath, hl, e₀]
  · obtain ⟨l, hl⟩ := hlong 3 (by norm_num)
    have e₀ := hpre 3 (by norm_num)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, rootPre] at hl e₀
    simp [Function.comp_apply, hsymm, path', extendPath, hl, e₀]
  · obtain ⟨l, hl⟩ := hlong 1 (by norm_num)
    have e₀ := hpre 1 (by norm_num)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, rootPre] at hl e₀
    simp [Function.comp_apply, hsymm, path', extendPath, hl, e₀]
  · obtain ⟨l, hl⟩ := hlong 2 (by norm_num)
    have e₀ := hpre 2 (by norm_num)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, rootPre] at hl e₀
    simp [Function.comp_apply, hsymm, path', extendPath, hl, e₀]
  · have hmem : ∀ d, P ∈ pre d → P = (2, H + 1) ∨ P = (4, H + 1) := fun d hPd => by
      simp only [pre, preOf] at hPd
      split_ifs at hPd
      · unfold rootPre at hPd
        split_ifs at hPd <;> simp at hPd <;> simp [hPd]
      all_goals simp at hPd
    simp only [Function.comp_apply, path', extendPath, List.mem_append, List.mem_reverse] at hP
    rcases hP with (hP | hP) | hP
    · exact hmem _ hP
    · exact absurd (hd.level_le _ P hP) (by omega)
    · exact hmem _ hP

end LowDimensionalTopology.Tower
