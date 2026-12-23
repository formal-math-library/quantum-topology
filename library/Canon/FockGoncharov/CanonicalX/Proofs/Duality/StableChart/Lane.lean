import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Pass
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical
import Mathlib.Data.Fintype.BigOperators

/-!
# Legs of a lamination of least width

Let the coordinates `u` of a point of the `A`-space be at most `M`, with `0 < M`, and let no word
of flips at edges where `u` is not zero make their sum smaller. An end `q` where `u` is less than
`M` at a vertex whose next end carries `M` is a leg. The lane after a leg turns left as long as it
stays on the edges of weight `M`. We show that it comes back to the same leg: of two legs on one
lane one could be pushed towards the other until a flip makes the sum smaller.

## Main results

* `Least.left_iterate_eq_rot`: the lane after a leg ends at the same leg.
* `Least.tropAFlip_leg`: a flip at a leg does not change the coordinates.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- No word of flips at edges where `u` is not zero makes the sum of the coordinates smaller. -/
def Least (Γ : TrivalentRibbonGraph E) (u : E → ℤ) : Prop :=
  ∀ w : List E, (∀ k ∈ w, u k ≠ 0) → ∑ e, u e ≤ ∑ e, tropAChart Γ u w e

/-- The cost of a left turn in a lane: two at a vertex on three edges of weight `M`, else one. -/
def laneCost (Γ : TrivalentRibbonGraph E) (u : E → ℤ) (M : ℤ) (d : E × Bool) : ℕ :=
  if u (Γ.right d).1 = M then 2 else 1

/-- `Lane Γ u M d q m`: the left turns from `d` stay on edges of weight `M` and then reach the
end `q` of weight less than `M`; `m` is their total cost. -/
inductive Lane (Γ : TrivalentRibbonGraph E) (u : E → ℤ) (M : ℤ) :
    E × Bool → E × Bool → ℕ → Prop
  | stop {d : E × Bool} : u d.1 = M → u (Γ.left d).1 < M → Lane Γ u M d (Γ.left d) 0
  | step {d q : E × Bool} {m : ℕ} : u d.1 = M → Lane Γ u M (Γ.left d) q m →
      Lane Γ u M d q (m + laneCost Γ u M d)

variable {Γ : TrivalentRibbonGraph E} {u : E → ℤ} {M : ℤ}

omit [Fintype E] [DecidableEq E] in
/-- A lane starts at weight `M`. -/
theorem Lane.eq_weight {d q : E × Bool} {m : ℕ} (h : Lane Γ u M d q m) : u d.1 = M := by
  cases h <;> assumption

omit [Fintype E] [DecidableEq E] in
/-- A lane ends at weight less than `M`. -/
theorem Lane.last_lt {d q : E × Bool} {m : ℕ} (h : Lane Γ u M d q m) : u q.1 < M := by
  induction h with
  | stop _ h => exact h
  | step _ _ ih => exact ih

omit [Fintype E] [DecidableEq E] in
/-- A lane is determined by its start. -/
theorem Lane.eq_of_start {d q q' : E × Bool} {m m' : ℕ} (h : Lane Γ u M d q m)
    (h' : Lane Γ u M d q' m') : q = q' ∧ m = m' := by
  induction h generalizing q' m' with
  | stop h1 h0 =>
    cases h' with
    | stop _ _ => exact ⟨rfl, rfl⟩
    | step _ h' =>
      have := h'.eq_weight
      omega
  | step h1 h ih =>
    cases h' with
    | stop _ h0 =>
      have := h.eq_weight
      omega
    | step _ h' =>
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

omit [Fintype E] [DecidableEq E] in
/-- The edge before the end of a lane has weight `M`, and so has the one before it unless the
lane starts there. -/
theorem Lane.last {d q : E × Bool} {m : ℕ} (h : Lane Γ u M d q m) :
    u (Γ.rot q).1 = M ∧
      (d = otherEnd (Γ.rot q) ∨ ∃ z, u z.1 = M ∧ Γ.left z = otherEnd (Γ.rot q)) := by
  induction h with
  | @stop d h1 _ =>
    rw [rot_left, otherEnd_otherEnd_eq]
    exact ⟨h1, Or.inl rfl⟩
  | @step d q m h1 _ ih => exact ⟨ih.1, Or.inr (ih.2.elim (fun e => ⟨d, h1, e⟩) id)⟩

omit [Fintype E] [DecidableEq E] in
/-- Left turns on edges of weight `M` followed by a smaller weight form a lane. -/
theorem exists_lane (n : ℕ) : ∀ d : E × Bool,
    (∀ i ≤ n, u ((⇑Γ.left)^[i] d).1 = M) → u ((⇑Γ.left)^[n + 1] d).1 < M →
      ∃ m, Lane Γ u M d ((⇑Γ.left)^[n + 1] d) m := by
  induction n with
  | zero => exact fun d h h0 => ⟨0, .stop (h 0 le_rfl) h0⟩
  | succ n ih =>
    intro d h h0
    obtain ⟨m, hm⟩ := ih (Γ.left d) (fun i hi => h (i + 1) (by omega)) h0
    exact ⟨m + laneCost Γ u M d, .step (h 0 (by omega)) hm⟩

omit [DecidableEq E] [Fintype E] in
/-- An end that is none of the two ends of an edge and not after them is away from that edge. -/
theorem rot_ne_six {K x : E × Bool} (h : ∀ y ∈ [K, otherEnd K, Γ.rot K, Γ.rot (Γ.rot K),
      Γ.rot (otherEnd K), Γ.rot (Γ.rot (otherEnd K))], x ≠ y) :
    ∀ y ∈ [K, otherEnd K, Γ.rot K, Γ.rot (Γ.rot K),
      Γ.rot (otherEnd K), Γ.rot (Γ.rot (otherEnd K))], Γ.rot x ≠ y := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun e => h4 ?_, fun e => h6 ?_, fun e => h1 (Γ.rot.injective e),
    fun e => h3 (Γ.rot.injective e), fun e => h2 (Γ.rot.injective e),
    fun e => h5 (Γ.rot.injective e)⟩ <;>
  · apply Γ.rot.injective
    rw [e, Γ.rot_rot_rot]

/-- The data of a leg `q` that is pushed: the edge of the end `K` after `q`, with `u` less than
`M` at `q` and equal to `M` at the other ends, apart from one end at the far vertex. -/
structure Push (Γ : TrivalentRibbonGraph E) (u : E → ℤ) (M : ℤ) (q K : E × Bool) : Prop where
  /-- The edge is not a loop. -/
  not_isLoop : ¬ Γ.IsLoop K.1
  /-- The edge is after the leg. -/
  rot_eq : Γ.rot q = K
  /-- The leg has weight less than `M`. -/
  leg_lt : u q.1 < M
  /-- The pushed edge has weight `M`. -/
  edge_eq : u K.1 = M
  /-- The third end at the vertex of the leg has weight `M`. -/
  side_eq : u (Γ.rot K).1 = M
  /-- The end after the other end has weight `M`. -/
  far_eq : u (Γ.rot (otherEnd K)).1 = M
  /-- The flip does not change the coordinates. -/
  flip_eq : tropAFlip Γ K.1 u = u

/-- **A flip at a leg does not change the coordinates.** -/
theorem Least.tropAFlip_leg (hu : ∀ e, u e ≤ M) (hM0 : 0 < M) (h : Least Γ u) {q K : E × Bool}
    (hrot : Γ.rot q = K) (hq : u q.1 < M) (hK : u K.1 = M) (hk : ¬ Γ.IsLoop K.1) :
    Push Γ u M q K := by
  have h2 : Γ.rot (Γ.rot K) = q := by rw [← hrot, Γ.rot_rot_rot]
  have hsum := h [K.1] (by simp [hK, hM0.ne'])
  have hne : ∀ e, e ≠ K.1 → tropAFlip Γ K.1 u e = u e := fun e he =>
    tropAFlip_of_ne Γ K.1 u e he
  have hchart : tropAChart Γ u [K.1] = tropAFlip Γ K.1 u := rfl
  rw [hchart, ← Finset.add_sum_erase _ _ (Finset.mem_univ K.1),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ K.1),
    Finset.sum_congr rfl fun e he => hne e (Finset.ne_of_mem_erase he)] at hsum
  replace hsum : u K.1 ≤ tropAFlip Γ K.1 u K.1 := le_of_add_le_add_right hsum
  have hs := tropAFlip_self_of_end (Γ := Γ) hk u
  rw [h2, hK] at hs
  have v1 := hu (Γ.rot K).1
  have v2 := hu (Γ.rot (otherEnd K)).1
  have v3 := hu (Γ.rot (Γ.rot (otherEnd K))).1
  refine ⟨hk, hrot, hq, hK, by omega, by omega, funext fun e => ?_⟩
  by_cases he : e = K.1
  · subst he
    omega
  · exact hne e he

/-- After a flip that does not change the coordinates the sum is still the least. -/
theorem Least.flip (h : Least Γ u) {k : E} (hk : tropAFlip Γ k u = u) (hk0 : u k ≠ 0) :
    Least (Γ.flip k) u := fun w hw => by
  have h' := h (k :: w) (List.forall_mem_cons.2 ⟨hk0, hw⟩)
  have e1 : tropAChart Γ u (k :: w) = tropAChart (Γ.flip k) (tropAFlip Γ k u) w := rfl
  rwa [e1, hk] at h'

namespace Push

variable {q K : E × Bool}

omit [Fintype E] in
/-- The leg is two ends after the edge. -/
theorem rot_rot_eq (P : Push Γ u M q K) : Γ.rot (Γ.rot K) = q := by
  rw [← P.rot_eq, Γ.rot_rot_rot]

omit [Fintype E] in
/-- Outside the six ends at the two vertices the left turn and its cost are unchanged. -/
theorem left_eq_of_away {y : E × Bool} (h : ∀ z ∈ [K, otherEnd K, Γ.rot K, Γ.rot (Γ.rot K),
      Γ.rot (otherEnd K), Γ.rot (Γ.rot (otherEnd K))], Γ.left y ≠ z) :
    (Γ.flip K.1).left y = Γ.left y ∧ (Γ.flip K.1).right y = Γ.right y := by
  have h1 := flip_rot_of_end_ne h
  have h2 := flip_rot_of_end_ne (rot_ne_six h)
  rw [rot_left] at h1 h2
  refine ⟨(Γ.flip K.1).rot.injective ?_, ?_⟩
  · rw [rot_left, h1]
  · rw [right_apply, right_apply, h2]

omit [Fintype E] in
/-- **The lane towards a pushed leg gets cheaper.** The second bound holds where the lane does
not pass by the far vertex later on. -/
theorem exists_lane_flip (P : Push Γ u M q K) (m : ℕ) : ∀ y : E × Bool,
    Lane Γ u M y q m → y ≠ K → y ≠ otherEnd K →
      ∃ m', Lane (Γ.flip K.1) u M y q m' ∧ m' + 1 ≤ m ∧
        ((∀ mx, Lane Γ u M (Γ.rot (otherEnd K)) q mx → m ≤ mx) →
          m' + (if u (Γ.rot (Γ.rot (otherEnd K))).1 = M then 2 else 1) ≤ m) := by
  obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, e1, e2, e3, e4⟩ :=
    IXFlip.ends_ne Γ K.1 (u := K) rfl P.not_isLoop
  obtain ⟨⟨f1, f2, f3⟩, f4, f5, f6⟩ :=
    flip_vertices Γ K.1 (u := K) rfl P.not_isLoop
  rw [P.rot_rot_eq] at f1 f2
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hy hyK hyO
    cases hy with
    | stop _ _ =>
      have h := (rot_left Γ y).symm.trans P.rot_eq
      exact absurd (by rw [← h, otherEnd_otherEnd_eq]) hyO
    | step hy1 hz =>
      rename_i m₀
      have hrot := rot_left Γ y
      have hoy : (otherEnd y).1 = y.1 := rfl
      by_cases c1 : Γ.left y = otherEnd K
      · -- the lane reaches the pushed edge
        rw [c1] at hz hrot
        have hl : Γ.left (otherEnd K) = q := Γ.rot.injective <| by
          rw [rot_left, otherEnd_otherEnd_eq, P.rot_eq]
        have hm : m₀ = 0 :=
          (Lane.eq_of_start hz (hl ▸ Lane.stop (d := otherEnd K) P.edge_eq
            (by rw [hl]; exact P.leg_lt))).2
        have hl' : (Γ.flip K.1).left y = q := (Γ.flip K.1).rot.injective <| by
          rw [rot_left, f2, hrot]
        refine ⟨0, hl' ▸ Lane.stop hy1 (by rw [hl']; exact P.leg_lt), ?_, fun _ => ?_⟩
        · unfold laneCost
          split_ifs <;> omega
        · unfold laneCost
          rw [right_apply, ← hrot]
          omega
      by_cases c2 : Γ.left y = K
      · -- the lane passes the leg along the pushed edge
        rw [c2] at hz hrot
        cases hz with
        | stop _ h0 =>
          exact absurd ((rot_left Γ K).symm.trans P.rot_eq) (otherEnd_ne K)
        | step g hz' =>
          rename_i m₁
          have hl : Γ.left K = Γ.rot (Γ.rot (otherEnd K)) := Γ.rot.injective <| by
            rw [rot_left, Γ.rot_rot_rot]
          rw [hl] at hz'
          have c : laneCost Γ u M y = 1 := by
            have h0 : u (Γ.right y).1 < M := by
              rw [right_apply, ← hrot, P.rot_rot_eq]
              exact P.leg_lt
            rw [laneCost, if_neg (by omega)]
          have c' : laneCost Γ u M K = 2 := by
            rw [laneCost, right_apply, if_pos P.far_eq]
          obtain ⟨m', hm', h1, h2⟩ := ih m₁ (by omega) _ hz'
            (fun h => e4 (by rw [h])) (fun h => e4 (by rw [h]; rfl))
          have hl' : (Γ.flip K.1).left y = Γ.rot (Γ.rot (otherEnd K)) :=
            (Γ.flip K.1).rot.injective <| by rw [rot_left, f5, hrot]
          have c'' : laneCost (Γ.flip K.1) u M y = 2 := by
            rw [laneCost, right_apply, ← hrot, f6,
              if_pos (show u (otherEnd K).1 = M from P.edge_eq)]
          refine ⟨m' + 2, c'' ▸ Lane.step hy1 (hl' ▸ hm'), by omega, fun h => ?_⟩
          have h3 := h2 fun mx hmx => by
            have := h mx hmx
            omega
          omega
      by_cases c3 : Γ.left y = Γ.rot (otherEnd K)
      · -- the lane passes the far vertex
        rw [c3] at hz hrot
        have ht : u (Γ.rot (Γ.rot (otherEnd K))).1 = M := by rw [hrot, hoy]; exact hy1
        have c : laneCost Γ u M y = 2 := by
          rw [laneCost, right_apply, ← hrot, Γ.rot_rot_rot,
            if_pos (show u (otherEnd K).1 = M from P.edge_eq)]
        obtain ⟨m', hm', h1, h2⟩ := ih m₀ (by omega) _ hz
          (fun h => e3 (by rw [h])) (fun h => e3 (by rw [h]; rfl))
        have h3 := h2 fun mx hmx => (Lane.eq_of_start hz hmx).2.le
        rw [if_pos ht] at h3
        have hl' : (Γ.flip K.1).left y = otherEnd K :=
          (Γ.flip K.1).rot.injective <| by rw [rot_left, f4, hrot]
        have hl'' : (Γ.flip K.1).left (otherEnd K) = Γ.rot (otherEnd K) :=
          (Γ.flip K.1).rot.injective <| by
            rw [rot_left, otherEnd_otherEnd_eq, f3]
        have d1 : laneCost (Γ.flip K.1) u M (otherEnd K) = 1 := by
          have hq := P.leg_lt
          rw [laneCost, right_apply, otherEnd_otherEnd_eq, f1, if_neg (by omega)]
        have d2 : laneCost (Γ.flip K.1) u M y = 2 := by
          rw [laneCost, right_apply, ← hrot, f5, if_pos P.side_eq]
        refine ⟨m' + 1 + 2, d2 ▸ Lane.step hy1
          (hl'.symm ▸ d1 ▸ Lane.step P.edge_eq (hl''.symm ▸ hm')),
          by omega, fun h => ?_⟩
        have := h m₀ hz
        omega
      · -- away from the two vertices
        have hq : Γ.left y ≠ q := fun h => by
          have h1 := hz.eq_weight
          have h2 := P.leg_lt
          rw [h] at h1
          omega
        have hp : Γ.left y ≠ Γ.rot K := fun h => by
          rw [h, P.rot_rot_eq] at hrot
          have h1 := P.leg_lt
          rw [hrot, hoy, hy1] at h1
          omega
        have ht : Γ.left y ≠ Γ.rot (Γ.rot (otherEnd K)) := fun h => by
          rw [h, Γ.rot_rot_rot] at hrot
          exact hyK (by
            rw [← otherEnd_otherEnd_eq y, ← hrot, otherEnd_otherEnd_eq])
        obtain ⟨hl', hr'⟩ := left_eq_of_away (Γ := Γ) (K := K) (y := y) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            P.rot_rot_eq]
          exact ⟨c2, c1, hp, hq, c3, ht⟩)
        obtain ⟨m', hm', h1, h2⟩ := ih m₀ (by unfold laneCost; split_ifs <;> omega) _ hz c2 c1
        have d : laneCost (Γ.flip K.1) u M y = laneCost Γ u M y := by
          rw [laneCost, laneCost, hr']
        refine ⟨m' + laneCost Γ u M y, d ▸ Lane.step hy1 (hl'.symm ▸ hm'), by omega, fun h => ?_⟩
        have h3 := h2 fun mx hmx => by
          have := h mx hmx
          omega
        omega

end Push

/-- The far vertex of the push of the leg `q` carries the leg after which `d` comes. -/
def IsSwap (Γ : TrivalentRibbonGraph E) (d q : E × Bool) : Prop :=
  Γ.rot (Γ.rot (otherEnd (Γ.rot q))) = Γ.rot d

/-- **The lane after a leg ends at the same leg.** -/
theorem Least.lane_eq_rot (hu : ∀ e, u e ≤ M) (hM0 : 0 < M) (h : Least Γ u) {d q : E × Bool} {m : ℕ}
    (hl : Lane Γ u M d q m) (hd : u (Γ.rot d).1 < M) : q = Γ.rot d := by
  classical
  induction hn : 2 * m + (if IsSwap Γ d q then 1 else 0) using Nat.strong_induction_on
    generalizing Γ d q m with
  | _ n ih =>
  cases hl with
  | stop h1 h0 =>
    by_cases hk : Γ.IsLoop d.1
    · obtain ⟨e, b⟩ := d
      have key : Γ.rot (e, b) = (e, !b) ∨ Γ.rot (e, !b) = (e, b) := by
        rcases hk with hk | hk <;> cases b <;> simp [hk]
      rcases key with h3 | h3
      · rw [h3] at hd
        have : u e = M := h1
        simp only at hd
        omega
      · apply Γ.rot.injective
        rw [rot_left]
        show (e, !b) = _
        apply Γ.rot.injective
        rw [h3, Γ.rot_rot_rot]
    · have P := h.tropAFlip_leg hu hM0 (K := otherEnd d) (rot_left Γ d) h0
        (show u (otherEnd d).1 = M from h1) hk
      have h4 := P.far_eq
      rw [otherEnd_otherEnd_eq] at h4
      omega
  | step h1 hz =>
    rename_i m₀
    set K := Γ.rot q with hKdef
    have hlane : Lane Γ u M d q (m₀ + laneCost Γ u M d) := .step h1 hz
    obtain ⟨hK, hlast⟩ := hlane.last
    rw [← hKdef] at hK hlast
    have hq := hlane.last_lt
    have hdO : d ≠ otherEnd K := fun e => by
      have h2 : Γ.left d = q := Γ.rot.injective <| by
        rw [rot_left, e, otherEnd_otherEnd_eq]
      have := hz.eq_weight
      rw [h2] at this
      omega
    obtain ⟨z, hz1, hz2⟩ := hlast.resolve_left hdO
    have hk : ¬ Γ.IsLoop K.1 := fun hloop => by
      have key : Γ.rot K = otherEnd K ∨ Γ.rot (otherEnd K) = K := by
        clear_value K
        obtain ⟨e, b⟩ := K
        rcases hloop with hl | hl <;> cases b <;> simp [hl, otherEnd]
      rcases key with e | e
      · have h3 := rot_left Γ z
        rw [hz2, ← e, hKdef, Γ.rot_rot_rot] at h3
        rw [h3] at hq
        have : u z.1 < M := hq
        omega
      · rw [← Γ.rot.injective (e.trans hKdef)] at hq
        have : u K.1 < M := hq
        omega
    have P := h.tropAFlip_leg hu hM0 (K := K) rfl hq hK hk
    obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, e1, e2, e3, e4⟩ := IXFlip.ends_ne Γ K.1 (u := K) rfl hk
    obtain ⟨⟨f1, f2, f3⟩, f4, f5, f6⟩ := flip_vertices Γ K.1 (u := K) rfl hk
    rw [P.rot_rot_eq] at f1 f2
    have hdK : d ≠ K := fun e => by
      rw [e, P.side_eq] at hd
      omega
    obtain ⟨m', hm', hlt, -⟩ := P.exists_lane_flip _ d hlane hdK hdO
    by_cases hs : IsSwap Γ d q
    · -- a swap of two legs
      have hs' : Γ.rot (otherEnd K) = d := Γ.rot.injective hs
      by_contra hne
      have hl' : (Γ.flip K.1).left (otherEnd K) = d := (Γ.flip K.1).rot.injective <| by
        rw [rot_left, otherEnd_otherEnd_eq, ← hs', f3]
      have d1 : laneCost (Γ.flip K.1) u M (otherEnd K) = 1 := by
        rw [laneCost, right_apply, otherEnd_otherEnd_eq, f1, if_neg (by omega)]
      have hnew : Lane (Γ.flip K.1) u M (otherEnd K) q (m' + 1) :=
        d1 ▸ Lane.step hK (hl'.symm ▸ hm')
      have ht : (Γ.flip K.1).rot (otherEnd K) = Γ.rot d := by rw [f4, hs']
      have hnot : ¬ IsSwap (Γ.flip K.1) (otherEnd K) q := by
        intro hc
        unfold IsSwap at hc
        rw [f2] at hc
        have h5 := (Γ.flip K.1).rot.injective hc
        have h6 : otherEnd (Γ.rot (otherEnd K)) = Γ.rot K :=
          (Γ.flip K.1).rot.injective (h5.trans f6.symm)
        -- then the lane from `d` stops at the far leg
        have l1 : Γ.left d = K := Γ.rot.injective <| by rw [rot_left, ← hs', h6]
        have l2 : Γ.left K = Γ.rot d := Γ.rot.injective <| by
          rw [rot_left, ← hs', Γ.rot_rot_rot]
        have l3 : Lane Γ u M (Γ.left d) (Γ.left K) 0 :=
          l1.symm ▸ Lane.stop hK (by rw [l2]; exact hd)
        exact hne ((Lane.eq_of_start hz l3).1.trans l2)
      refine hne ((ih _ ?_ (h.flip P.flip_eq (by rw [P.edge_eq]; exact hM0.ne')) hnew
        (by rw [ht]; exact hd) rfl).trans ht)
      rw [← hn, if_pos hs, if_neg hnot]
      omega
    · have hx : d ≠ Γ.rot (otherEnd K) := fun e => hs (by
        unfold IsSwap
        rw [← hKdef, e])
      rcases eq_or_ne d (Γ.rot K) with hp | hp
      · rw [hp, P.rot_rot_eq]
      have ht : (Γ.flip K.1).rot d = Γ.rot d := flip_rot_of_end_ne (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          P.rot_rot_eq]
        refine ⟨hdK, hdO, hp, fun e => ?_, hx, fun e => ?_⟩
        · rw [e] at h1
          omega
        · rw [e, Γ.rot_rot_rot] at hd
          have : u K.1 < M := hd
          omega)
      rw [← ht]
      refine ih _ ?_ (h.flip P.flip_eq (by rw [P.edge_eq]; exact hM0.ne')) hm'
        (by rw [ht]; exact hd) rfl
      rw [← hn, if_neg hs]
      split_ifs <;> omega

/-- **Left turns after a leg lead back to the same leg.** -/
theorem Least.left_iterate_eq_rot (hu : ∀ e, u e ≤ M) (hM0 : 0 < M) (h : Least Γ u) {d : E × Bool}
    {n : ℕ}
    (hd : u (Γ.rot d).1 < M) (hM : ∀ i ≤ n, u ((⇑Γ.left)^[i] d).1 = M)
    (h0 : u ((⇑Γ.left)^[n + 1] d).1 < M) : (⇑Γ.left)^[n + 1] d = Γ.rot d := by
  obtain ⟨m, hm⟩ := exists_lane n d hM h0
  exact h.lane_eq_rot hu hM0 hm hd

end ConjectureProofs.FGDuality.StableChart
