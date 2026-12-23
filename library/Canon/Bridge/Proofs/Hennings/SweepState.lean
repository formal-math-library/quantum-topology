/-
The state of beads below the line of a sweep.
-/
import Canon.Bridge.Proofs.Hennings.SweepRuns

/-!
# The state of beads below a line of a sweep

For chosen legs at the crossings the bead of every event is known. Below a line of a sweep every
arc is a run of events along its curve, from an edge that points down to an edge that points up,
its word is the product of the beads of the run, and the finished circles are the curves all of
whose events have been swept.

## Main definitions

* `Canon.BeadCalculus.Sweep.LineInv`: this description of a state.

## Main results

* `Canon.BeadCalculus.Sweep.LineInv.bead`: an event on an edge that continues.
* `Canon.BeadCalculus.Sweep.LineInv.cup`, `Canon.BeadCalculus.Sweep.LineInv.join`: the extrema.
-/

noncomputable section

open Finset

namespace Canon.BeadCalculus.Sweep

variable {n : ℕ} {N : Fin n → ℕ} {C : Type} {P : Picture N C}
  {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The state `st`, the edges of the line `L` having the names `name`, holds below the line the
runs of the events `B` with the beads `g`, and the values of `μ` on the finished curves. -/
structure LineInv (P : Picture N C) (L : List (Ev N)) (B : Finset (Ev N)) (μ : H →ₗ[k] k)
    (g : Ev N → H) (name : Ev N → ℕ) (st : BeadState k H) : Prop where
  injOn : ∀ e ∈ L, ∀ e' ∈ L, name e = name e' → e = e'
  down : ∀ a ∈ L, P.up a = false → ∃ m, m < N a.1 ∧ succEv^[m] a ∈ L ∧
    P.up (succEv^[m] a) = true ∧ (∀ j, 1 ≤ j → j ≤ m → succEv^[j] a ∈ B) ∧
    st.partner (name a) = name (succEv^[m] a) ∧ st.partner (name (succEv^[m] a)) = name a ∧
    st.word (name a) = runProd g a m
  up : ∀ c ∈ L, P.up c = true → ∃ a ∈ L, P.up a = false ∧ st.partner (name a) = name c
  scalar : st.scalar =
    ∏ i ∈ univ.filter (fun i => ∀ e : Ev N, e.1 = i → e ∈ B), curveValue μ g i

/-- When one event is added and its curve keeps an event that is not swept, the finished curves
stay the same. -/
theorem filter_full_insert {B : Finset (Ev N)} {p : Ev N} (hp : p ∉ B) {q : Ev N}
    (hq1 : q.1 = p.1) (hq : q ∉ insert p B) :
    univ.filter (fun i => ∀ e : Ev N, e.1 = i → e ∈ insert p B) =
      univ.filter (fun i => ∀ e : Ev N, e.1 = i → e ∈ B) := by
  ext i
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun h e he => ?_, fun h e he => mem_insert_of_mem (h e he)⟩
  rcases mem_insert.1 (h e he) with rfl | h'
  · exact absurd (h q (hq1.trans he)) hq
  · exact h'

namespace LineInv

variable {L : List (Ev N)} {B : Finset (Ev N)} {μ : H →ₗ[k] k} {g : Ev N → H}
  {name : Ev N → ℕ} {st : BeadState k H}

/-- The run that ends at an upward edge of the line. -/
theorem exists_of_up (h : LineInv P L B μ g name st) {c : Ev N} (hc : c ∈ L)
    (hu : P.up c = true) :
    ∃ a ∈ L, P.up a = false ∧ ∃ m, m < N a.1 ∧ succEv^[m] a = c ∧
      (∀ j, 1 ≤ j → j ≤ m → succEv^[j] a ∈ B) ∧ st.partner (name c) = name a ∧
      st.partner (name a) = name c ∧ st.word (name a) = runProd g a m := by
  obtain ⟨a, ha, had, hac⟩ := h.up c hc hu
  obtain ⟨m, hm, hmL, -, hB, h1, h2, h3⟩ := h.down a ha had
  have e : succEv^[m] a = c := h.injOn _ hmL _ hc (h1.symm.trans hac)
  exact ⟨a, ha, had, m, hm, e, hB, e ▸ h2, hac, h3⟩

/-- An event on an edge that continues puts its bead on the arc through the edge. -/
theorem bead (h : LineInv P L B μ g name st) {a a' : Ev N} (ha : a ∈ L) (ha' : a' ∉ L)
    (hlow : P.lower a' = P.upper a) (hu : P.up a' = P.up a) (hp : P.upper a ∉ B)
    (hout : P.upper a' ∉ insert (P.upper a) B) {L' : List (Ev N)}
    (hL' : ∀ e, e ∈ L' ↔ e = a' ∨ (e ∈ L ∧ e ≠ a)) :
    LineInv P L' (insert (P.upper a) B) μ g (Function.update name a' (name a))
      (st.bead (name a, P.up a) (g (P.upper a))) := by
  set name' := Function.update name a' (name a) with hname
  have hn' : ∀ e ∈ L, name' e = name e := fun e he =>
    Function.update_of_ne (show e ≠ a' from fun e' => ha' (e' ▸ he)) _ _
  have hna' : name' a' = name a := Function.update_self _ _ _
  have hsame : a'.1 = a.1 := by
    rw [← P.lower_fst a', hlow, P.upper_fst]
  refine ⟨fun e he e' he' hee' => ?_, fun e he hed => ?_, fun c hc hcu => ?_, ?_⟩
  · rcases (hL' e).1 he with rfl | ⟨h1, h1'⟩ <;> rcases (hL' e').1 he' with rfl | ⟨h2, h2'⟩
    · rfl
    · rw [hna', hn' _ h2] at hee'
      exact absurd (h.injOn _ ha _ h2 hee').symm h2'
    · rw [hna', hn' _ h1] at hee'
      exact absurd (h.injOn _ h1 _ ha hee') h1'
    · rw [hn' _ h1, hn' _ h2] at hee'
      exact h.injOn _ h1 _ h2 hee'
  · rcases (hL' e).1 he with rfl | ⟨heL, hea⟩
    · have had : P.up a = false := hu ▸ hed
      obtain ⟨m, hm, hmL, hmu, hB, h1, h2, h3⟩ := h.down a ha had
      have hsucc : succEv e = a := by
        simpa [Picture.lower, Picture.upper, hed, had] using hlow
      have hit : ∀ j, succEv^[j + 1] e = succEv^[j] a := fun j => by
        rw [Function.iterate_succ_apply, hsucc]
      have hca : succEv^[m] a ≠ a := fun e' => by rw [e', had] at hmu; cases hmu
      refine ⟨m + 1, ?_, (hL' _).2 (.inr ⟨hit m ▸ hmL, hit m ▸ hca⟩), hit m ▸ hmu,
        fun j hj1 hj => ?_, ?_, ?_, ?_⟩
      · rcases Nat.lt_or_ge (m + 1) (N e.1) with hlt | hge
        · exact hlt
        · exfalso
          rw [← hsame] at hm
          have : m + 1 = N e.1 := by omega
          rw [← hit, this, iterate_succEv_turn] at hmu
          rw [hed] at hmu
          cases hmu
      · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [hit]
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact mem_insert.2 (.inl (by simp [Picture.upper, had]))
        · exact mem_insert_of_mem (hB j hj0 (by omega))
      · rw [hna', hit, hn' _ hmL]
        exact h1
      · rw [hna', hit, hn' _ hmL]
        exact h2
      · rw [hna', runProd_succ_start, hsucc, ← h3]
        simp [BeadState.bead, BeadState.setWord, BeadState.start, Picture.upper, had]
    · obtain ⟨m, hm, hmL, hmu, hB, h1, h2, h3⟩ := h.down e heL hed
      by_cases hca : succEv^[m] e = a
      · have hau : P.up a = true := hca ▸ hmu
        have hsucc : succEv a = a' := by
          have := hu.trans hau
          simpa [Picture.lower, Picture.upper, this, hau] using hlow.symm
        have hit : succEv^[m + 1] e = a' := by
          rw [Function.iterate_succ_apply', hca, hsucc]
        refine ⟨m + 1, ?_, (hL' _).2 (.inl hit), by rw [hit, hu, hau],
          fun j hj1 hj => ?_, ?_, ?_, ?_⟩
        · rcases Nat.lt_or_ge (m + 1) (N e.1) with hlt | hge
          · exact hlt
          · exfalso
            have : m + 1 = N e.1 := by omega
            rw [this, iterate_succEv_turn] at hit
            rw [hit] at heL
            exact ha' heL
        · rcases Nat.lt_or_ge m j with hlt | hge
          · obtain rfl : j = m + 1 := by omega
            rw [hit]
            exact mem_insert.2 (.inl (by simp [Picture.upper, hau, hsucc]))
          · exact mem_insert_of_mem (hB j hj1 hge)
        · rw [hit, hna', hn' _ heL, ← hca]
          exact h1
        · rw [hit, hna', hn' _ heL, ← hca]
          exact h2
        · rw [hn' _ heL, runProd, hit]
          have hp' : P.upper a = a' := by simp [Picture.upper, hau, hsucc]
          rw [hp', hau]
          rw [hca] at h2
          simp [BeadState.bead, BeadState.setWord, BeadState.start, h2, h3]
      · refine ⟨m, hm, (hL' _).2 (.inr ⟨hmL, hca⟩), hmu,
          fun j hj1 hj => mem_insert_of_mem (hB j hj1 hj), ?_, ?_, ?_⟩
        · rw [hn' _ heL, hn' _ hmL]
          exact h1
        · rw [hn' _ heL, hn' _ hmL]
          exact h2
        · rw [hn' _ heL, ← h3]
          have hne : st.start (name a, P.up a) ≠ name e := by
            cases hau : P.up a
            · exact fun e' => hea (h.injOn _ ha _ heL e').symm
            · intro e'
              obtain ⟨s, hs, -, -, -, -, -, hs2, hs1, -⟩ := h.exists_of_up ha hau
              simp only [BeadState.start, if_true, hs2] at e'
              obtain rfl := h.injOn _ hs _ heL e'
              exact hca (h.injOn _ hmL _ ha (h1.symm.trans hs1))
          simp [BeadState.bead, BeadState.setWord, Function.update_of_ne (Ne.symm hne)]
  · rcases (hL' c).1 hc with rfl | ⟨hcL, hca⟩
    · have hau : P.up a = true := hu ▸ hcu
      obtain ⟨s, hs, hsd, h1⟩ := h.up a ha hau
      refine ⟨s, (hL' s).2 (.inr ⟨hs, fun e => by rw [e, hau] at hsd; cases hsd⟩), hsd, ?_⟩
      rw [hn' _ hs, hna']
      exact h1
    · obtain ⟨s, hs, hsd, h1⟩ := h.up c hcL hcu
      by_cases hsa : s = a
      · subst hsa
        refine ⟨a', (hL' _).2 (.inl rfl), hu.trans hsd, ?_⟩
        rw [hna', hn' _ hcL]
        exact h1
      · refine ⟨s, (hL' s).2 (.inr ⟨hs, hsa⟩), hsd, ?_⟩
        rw [hn' _ hs, hn' _ hcL]
        exact h1
  · rw [filter_full_insert hp (q := P.upper a') (by rw [P.upper_fst, P.upper_fst, hsame]) hout]
    exact h.scalar

/-- A minimum starts an arc with its bead. -/
theorem cup (h : LineInv P L B μ g name st) {u d : Ev N} (hu : P.up u = true)
    (hd : P.up d = false) (hlow : P.lower d = P.lower u) (hp : P.lower u ∉ B)
    (hout : P.upper u ∉ insert (P.lower u) B) (huL : u ∉ L) (hdL : d ∉ L) {L' : List (Ev N)}
    (hL' : ∀ e, e ∈ L' ↔ e = u ∨ e = d ∨ e ∈ L) {x y : ℕ} (hx : ∀ e ∈ L, name e ≠ x)
    (hy : ∀ e ∈ L, name e ≠ y) (hxy : x ≠ y) :
    LineInv P L' (insert (P.lower u) B) μ g (Function.update (Function.update name u x) d y)
      (st.cup x y (g (P.lower u))) := by
  have hud : u ≠ d := fun e => by rw [e, hd] at hu; cases hu
  have hp' : P.lower u = u := by simp [Picture.lower, hu]
  have hsucc : succEv d = u := by simpa [Picture.lower, hd, hu] using hlow
  set name' := Function.update (Function.update name u x) d y with hname
  have hnu : name' u = x := by simp [hname, Function.update_of_ne hud]
  have hnd : name' d = y := by simp [hname]
  have hn' : ∀ e ∈ L, name' e = name e := fun e he => by
    simp [hname, Function.update_of_ne (show e ≠ u from fun e' => huL (e' ▸ he)),
      Function.update_of_ne (show e ≠ d from fun e' => hdL (e' ▸ he))]
  have hpart : ∀ e ∈ L, (st.cup x y (g (P.lower u))).partner (name e) = st.partner (name e) :=
    fun e he => by simp [BeadState.cup, Function.update_of_ne, hx e he, hy e he]
  refine ⟨fun e he e' he' hee' => ?_, fun e he hed => ?_, fun c hc hcu => ?_, ?_⟩
  · rcases (hL' e).1 he with h1 | h1 | h1 <;> rcases (hL' e').1 he' with h2 | h2 | h2
    all_goals first
      | exact h1.trans h2.symm
      | skip
    · rw [h1, h2, hnu, hnd] at hee'; exact absurd hee' hxy
    · rw [h1, hnu, hn' _ h2] at hee'; exact absurd hee'.symm (hx _ h2)
    · rw [h1, h2, hnu, hnd] at hee'; exact absurd hee'.symm hxy
    · rw [h1, hnd, hn' _ h2] at hee'; exact absurd hee'.symm (hy _ h2)
    · rw [h2, hnu, hn' _ h1] at hee'; exact absurd hee' (hx _ h1)
    · rw [h2, hnd, hn' _ h1] at hee'; exact absurd hee' (hy _ h1)
    · rw [hn' _ h1, hn' _ h2] at hee'; exact h.injOn _ h1 _ h2 hee'
  · rcases (hL' e).1 he with rfl | rfl | heL
    · rw [hu] at hed; cases hed
    · refine ⟨1, ?_, (hL' _).2 (.inl (by simp [hsucc])), by simp [hsucc, hu],
        fun j hj1 hj => ?_, ?_, ?_, ?_⟩
      · rcases Nat.lt_or_ge 1 (N e.1) with hlt | hge
        · exact hlt
        · exfalso
          have : N e.1 = 1 := by have := e.2.pos; omega
          have h' := iterate_succEv_turn e
          rw [this] at h'
          exact hud (by simpa [hsucc] using h')
      · obtain rfl : j = 1 := by omega
        exact mem_insert.2 (.inl (by simp [hsucc, hp']))
      · simp [hsucc, hnu, hnd, BeadState.cup]
      · simp [hsucc, hnu, hnd, BeadState.cup, Function.update_of_ne hxy]
      · simp [hnd, BeadState.cup, runProd_one, hsucc, hp']
    · obtain ⟨m, hm, hmL, hmu, hB, h1, h2, h3⟩ := h.down e heL hed
      refine ⟨m, hm, (hL' _).2 (.inr (.inr hmL)), hmu,
        fun j hj1 hj => mem_insert_of_mem (hB j hj1 hj), ?_, ?_, ?_⟩
      · rw [hn' _ heL, hn' _ hmL, hpart _ heL]
        exact h1
      · rw [hn' _ heL, hn' _ hmL, hpart _ hmL]
        exact h2
      · rw [hn' _ heL]
        simpa [BeadState.cup, Function.update_of_ne (hy e heL)] using h3
  · rcases (hL' c).1 hc with rfl | rfl | hcL
    · refine ⟨d, (hL' d).2 (.inr (.inl rfl)), hd, ?_⟩
      simp [hnu, hnd, BeadState.cup]
    · rw [hd] at hcu; cases hcu
    · obtain ⟨s, hs, hsd, h1⟩ := h.up c hcL hcu
      refine ⟨s, (hL' s).2 (.inr (.inr hs)), hsd, ?_⟩
      rw [hn' _ hs, hn' _ hcL, hpart _ hs]
      exact h1
  · rw [filter_full_insert hp (q := P.upper u) (by rw [P.upper_fst, P.lower_fst]) hout]
    exact h.scalar

/-- A maximum joins two arcs by its bead or closes an arc up to a finished curve. -/
theorem join (h : LineInv P L B μ g name st) (hμ : ∀ a b : H, μ (a * b) = μ (b * a))
    {u d : Ev N} (huL : u ∈ L) (hdL : d ∈ L) (hu : P.up u = true) (hd : P.up d = false)
    (hup : P.upper d = P.upper u) (hp : P.upper u ∉ B) (hout : ∀ e ∈ L, P.upper e ∉ B)
    {L' : List (Ev N)} (hL' : ∀ e, e ∈ L' ↔ e ∈ L ∧ e ≠ u ∧ e ≠ d) :
    LineInv P L' (insert (P.upper u) B) μ g name
      (st.join μ (name u) (name d) (g (P.upper u))) := by
  have hp' : P.upper u = d := by rw [← hup]; simp [Picture.upper, hd]
  have hsucc : succEv u = d := by simpa [Picture.upper, hu] using hp'
  obtain ⟨s, hsL, hsd, m₁, hm₁, hs, hB₁, hus, hsu, hw₁⟩ := h.exists_of_up huL hu
  obtain ⟨m₂, hm₂, hcL, hcu, hB₂, hdc, hcd, hw₂⟩ := h.down d hdL hd
  have hstep : succEv^[m₁ + 1] s = d := by rw [Function.iterate_succ_apply', hs, hsucc]
  have hcurve : s.1 = d.1 := by rw [← hstep, iterate_succEv_fst]
  have hinj : ∀ e ∈ L', ∀ e' ∈ L', name e = name e' → e = e' := fun e he e' he' =>
    h.injOn _ ((hL' e).1 he).1 _ ((hL' e').1 he').1
  by_cases hcl : s = d
  · have hud' : st.partner (name u) = name d := hcl ▸ hus
    rw [BeadState.join_closed μ hud']
    have hend : ∀ e ∈ L, P.up e = false → e ≠ d → st.partner (name e) ≠ name u := by
      intro e he hed hne e'
      obtain ⟨m, hm, hmL, -, -, h1, h2, -⟩ := h.down e he hed
      have := h.injOn _ hmL _ huL (h1.symm.trans e')
      rw [this, hud'] at h2
      exact hne (h.injOn _ hdL _ he h2).symm
    refine ⟨hinj, fun e he hed => ?_, fun c hc hcu' => ?_, ?_⟩
    · obtain ⟨heL, -, hne⟩ := (hL' e).1 he
      obtain ⟨m, hm, hmL, hmu, hB, h1, h2, h3⟩ := h.down e heL hed
      exact ⟨m, hm, (hL' _).2 ⟨hmL, fun e' => hend e heL hed hne (h1.trans (congrArg name e')),
        fun e' => by rw [e', hd] at hmu; cases hmu⟩, hmu,
        fun j hj1 hj => mem_insert_of_mem (hB j hj1 hj), h1, h2, h3⟩
    · obtain ⟨hcL', hcne, -⟩ := (hL' c).1 hc
      obtain ⟨a, haL, had, h1⟩ := h.up c hcL' hcu'
      refine ⟨a, (hL' a).2 ⟨haL, fun e' => (by rw [e', hu] at had; cases had), fun e' => ?_⟩,
        had, h1⟩
      subst e'
      rw [hcl] at hsu
      exact hcne (h.injOn _ hcL' _ huL (h1.symm.trans hsu))
    · rw [hp'] at hp ⊢
      subst hcl
      have hfull : m₁ + 1 = N s.1 := by
        obtain ⟨q, hq⟩ := (iterate_succEv_eq_self_iff _ _).1 hstep
        rcases q with _ | _ | q
        · simp at hq
        · simpa using hq
        · have := Nat.le_mul_of_pos_right (N s.1) (show 0 < q + 1 by omega)
          rw [show q + 1 + 1 = (q + 1) + 1 from rfl, Nat.mul_succ] at hq
          omega
      have hall : univ.filter (fun i => ∀ e : Ev N, e.1 = i → e ∈ insert s B) =
          insert s.1 (univ.filter (fun i => ∀ e : Ev N, e.1 = i → e ∈ B)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        refine ⟨fun hi => ?_, ?_⟩
        · by_cases hi' : i = s.1
          · exact .inl hi'
          · exact .inr fun e he => (hi e he).resolve_left fun e' => hi' (by rw [← he, e'])
        · rintro (rfl | hi) e he
          · obtain ⟨j, hj1, hj, rfl⟩ := exists_iterate_succEv s he
            rcases Nat.lt_or_ge m₁ j with hlt | hge
            · exact .inl (by rw [show j = m₁ + 1 by omega, hstep])
            · exact .inr (hB₁ j hj1 hge)
          · exact .inr (hi e he)
      rw [hall, prod_insert (by simpa using ⟨s.2, hp⟩), ← h.scalar, mul_comm, hw₁,
        ← map_runProd_full g μ hμ s,
        ← hfull, runProd, hstep, hμ]
  · have hud' : st.partner (name u) ≠ name d := fun e =>
      hcl (h.injOn _ hsL _ hdL (hus.symm.trans e))
    rw [BeadState.join_open μ hud', hus, hdc]
    have hcu' : succEv^[m₂] d ≠ u := fun e => by
      rw [e] at hcd
      exact hcl (h.injOn _ hsL _ hdL (hus.symm.trans hcd))
    have hsc : s ≠ succEv^[m₂] d := fun e => by rw [← e, hsd] at hcu; cases hcu
    have hsnu : s ≠ u := fun e => by rw [e, hu] at hsd; cases hsd
    have hcnd : succEv^[m₂] d ≠ d := fun e => by rw [e, hd] at hcu; cases hcu
    have hns : ∀ e ∈ L, e ≠ s → name e ≠ name s := fun e he hne e' =>
      hne (h.injOn _ he _ hsL e')
    have hnc : ∀ e ∈ L, e ≠ succEv^[m₂] d → name e ≠ name (succEv^[m₂] d) := fun e he hne e' =>
      hne (h.injOn _ he _ hcL e')
    refine ⟨hinj, fun e he hed => ?_, fun c hc hcup => ?_, ?_⟩
    · obtain ⟨heL, -, hne⟩ := (hL' e).1 he
      by_cases hes : e = s
      · subst hes
        have hit : succEv^[m₁ + 1 + m₂] e = succEv^[m₂] d := by
          rw [Nat.add_comm, Function.iterate_add_apply, hstep]
        refine ⟨m₁ + 1 + m₂, ?_, hit ▸ (hL' _).2 ⟨hcL, hcu', hcnd⟩, hit ▸ hcu,
          fun j hj1 hj => ?_, ?_, ?_, ?_⟩
        · by_contra hge
          obtain ⟨j, hj⟩ : ∃ j, N e.1 = m₁ + 1 + j := ⟨N e.1 - (m₁ + 1), by omega⟩
          have hj' := iterate_succEv_turn e
          rw [hj, Nat.add_comm, Function.iterate_add_apply, hstep] at hj'
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · exact hcl hj'.symm
          · have := hB₂ j hj0 (by omega)
            rw [hj'] at this
            exact hout e heL (by simpa [Picture.upper, hsd] using this)
        · rcases Nat.lt_or_ge m₁ j with hlt | hge
          · obtain ⟨i, rfl⟩ : ∃ i, j = m₁ + 1 + i := ⟨j - (m₁ + 1), by omega⟩
            rw [Nat.add_comm, Function.iterate_add_apply, hstep]
            rcases Nat.eq_zero_or_pos i with rfl | hi0
            · exact mem_insert.2 (.inl hp'.symm)
            · exact mem_insert_of_mem (hB₂ i hi0 (by omega))
          · exact mem_insert_of_mem (hB₁ j hj1 hge)
        · rw [hit]
          simp [Function.update_of_ne, hnc e heL hsc]
        · rw [hit]
          simp
        · simp only [Function.update_self]
          rw [runProd_add, runProd, hstep, hw₂, hw₁, hp', mul_assoc]
      · obtain ⟨m, hm, hmL, hmu, hB, h1, h2, h3⟩ := h.down e heL hed
        have hmne : succEv^[m] e ≠ u := fun e' => hes (h.injOn _ heL _ hsL (by
          rw [← h2, e']; exact hus))
        have hmc : succEv^[m] e ≠ succEv^[m₂] d := fun e' => hne (h.injOn _ heL _ hdL (by
          rw [← h2, e']; exact hcd))
        have hec : e ≠ succEv^[m₂] d := fun e' => by rw [← e', hed] at hcu; cases hcu
        have hms : succEv^[m] e ≠ s := fun e' => by rw [e', hsd] at hmu; cases hmu
        refine ⟨m, hm, (hL' _).2 ⟨hmL, hmne, fun e' => by rw [e', hd] at hmu; cases hmu⟩, hmu,
          fun j hj1 hj => mem_insert_of_mem (hB j hj1 hj), ?_, ?_, ?_⟩
        · simpa [Function.update_of_ne, hns e heL hes, hnc e heL hec] using h1
        · simpa [Function.update_of_ne, hns _ hmL hms, hnc _ hmL hmc] using h2
        · simpa [Function.update_of_ne, hns e heL hes] using h3
    · obtain ⟨hcL', hcne, -⟩ := (hL' c).1 hc
      by_cases hcc : c = succEv^[m₂] d
      · subst hcc
        refine ⟨s, (hL' s).2 ⟨hsL, hsnu, hcl⟩, hsd, ?_⟩
        simp [Function.update_of_ne, hnc s hsL hsc]
      · obtain ⟨a, haL, had, h1⟩ := h.up c hcL' hcup
        have has : a ≠ s := fun e => by
          subst e
          exact hcne (h.injOn _ hcL' _ huL (h1.symm.trans hsu))
        have hand : a ≠ d := fun e => by
          subst e
          exact hcc (h.injOn _ hcL' _ hcL (h1.symm.trans hdc))
        have hac : a ≠ succEv^[m₂] d := fun e => by rw [e, hcu] at had; cases had
        refine ⟨a, (hL' a).2 ⟨haL, fun e' => (by rw [e', hu] at had; cases had), hand⟩, had, ?_⟩
        simpa [Function.update_of_ne, hns a haL has, hnc a haL hac] using h1
    · rw [filter_full_insert hp (q := P.upper s)
        (by rw [P.upper_fst, P.upper_fst, hcurve, ← hsucc, succEv_fst])]
      · exact h.scalar
      · simp only [mem_insert, not_or]
        exact ⟨fun e => hcl (by rw [hp'] at e; simpa [Picture.upper, hsd] using e), hout s hsL⟩

end LineInv

end Canon.BeadCalculus.Sweep

end
