/-
Twins at every crossing.
-/
import Canon.Lemmas.Diagram.TwinExtension.Gadget

/-!
# A diagram with twins at every crossing

When every crossing of a diagram varies, three twins of each crossing give a larger diagram in
which the states given by a mode at every crossing have the circles of the states of the diagram
with the smoothings of the modes.

## Main definitions

* `Diagram.PD.Twins D E`: the four crossings of `E` at each crossing of `D`, and the
  correspondence of circles.
* `Diagram.PD.Twins.state`: the state of a mode at every crossing.

## Main results

* `Diagram.PD.Varies.exists_dependent`: a crossing that varies depends on another.
* `Diagram.PD.exists_twins`: twins at every crossing.
-/

namespace Diagram

namespace PD

/-- A diagram `E` with three twins at every crossing of `D`: at each crossing four crossings, in
the order in which the modes change them. -/
structure Twins (D E : PD) where
  /-- The four crossings at a crossing. -/
  knob : D.Crossing → Fin 4 → E.Crossing
  /-- They are all crossings, each once. -/
  knob_bijective : Function.Bijective (Function.uncurry knob)
  /-- The points of `D` in `E`. -/
  pt : D.Point → E.Point
  /-- A state given by modes has the circles of the smoothings that they show. -/
  sameCircles : ∀ (u : E.State) (m : D.Crossing → Fin 5),
    (∀ c k, u (knob c k) = decide (k.castSucc < m c)) →
      SameCircles (fun c => twinBit (m c)) u pt
  /-- In a mode below the last, a crossing that the mode changes neither way meets one circle;
  for the second twin in the first mode only when the crossing of `D` does. -/
  selfMeet : ∀ (u : E.State) (m : D.Crossing → Fin 5),
    (∀ c k, u (knob c k) = decide (k.castSucc < m c)) → ∀ (c : D.Crossing) (k : Fin 4),
      m c ≠ 4 → k.castSucc ≠ m c → k.succ ≠ m c →
        (m c = 0 → k = 2 → D.IsSelfMeet (fun c => twinBit (m c)) c) → E.IsSelfMeet u (knob c k)

/-- The state of a mode at every crossing. -/
noncomputable def Twins.state {D E : PD} (T : Twins D E) (m : D.Crossing → Fin 5) : E.State :=
  fun e => decide (((Equiv.ofBijective _ T.knob_bijective).symm e).2.castSucc <
    m ((Equiv.ofBijective _ T.knob_bijective).symm e).1)

/-- The state of modes at the crossings of the twins. -/
theorem Twins.state_knob {D E : PD} (T : Twins D E) (m : D.Crossing → Fin 5) (c : D.Crossing)
    (k : Fin 4) : T.state m (T.knob c k) = decide (k.castSucc < m c) := by
  have h : (Equiv.ofBijective _ T.knob_bijective).symm (T.knob c k) = (c, k) :=
    (Equiv.ofBijective _ T.knob_bijective).symm_apply_eq.2 rfl
  simp only [Twins.state, h]

/-- **A crossing that varies depends on another one.** -/
theorem Varies.exists_dependent {D : PD} {c : D.Crossing} (h : D.Varies c) :
    ∃ g, D.Dependent c g := by
  obtain ⟨s, t, hst, hs, ht⟩ := h
  by_contra hno
  push Not at hno
  suffices key : ∀ (n : ℕ) (a : D.State), a c = t c →
      (Finset.univ.filter fun k => a k ≠ t k).card = n → D.IsSelfMeet a c → D.IsSelfMeet t c from
    ht (key _ s hst rfl hs)
  intro n
  induction n with
  | zero =>
    intro a _ h0 ha
    have : a = t := funext fun k => by_contra fun hk =>
      Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 h0) k
        (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
    exact this ▸ ha
  | succ n ih =>
    intro a hac hn ha
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (by rw [hn]; exact Nat.succ_pos n)
    have hgt : a g ≠ t g := (Finset.mem_filter.1 hg).2
    have hgc : c ≠ g := fun e => hgt (e ▸ hac)
    refine ih (toggle a g) ((toggle_of_ne a hgc).trans hac) ?_
      (by_contra fun hn' => hno g ⟨hgc, a, fun hi => hn' (hi.2 ha)⟩)
    have hset : (Finset.univ.filter fun k => toggle a g k ≠ t k) =
        (Finset.univ.filter fun k => a k ≠ t k).erase g := by
      ext k
      rcases eq_or_ne k g with rfl | hk
      · simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
          iff_false, not_and, not_not]
        intro _
        rw [toggle_self]
        revert hgt
        cases a k <;> cases t k <;> simp
      · simp [toggle_of_ne a hk, hk]
    rw [hset, Finset.card_erase_of_mem hg, hn, Nat.add_sub_cancel]

/-- **Twins at every crossing of a diagram in which every crossing varies**; smoothing the twins
as in the second mode gives the diagram back. -/
theorem exists_twins (D : PD) (hv : ∀ c, D.Varies c) :
    ∃ (E : PD) (T : Twins D E), E.loops = D.loops ∧
      ((∀ a b, D.Joined a b) → ∀ a b, E.Joined a b) ∧
      (∀ a b, D.Dependent a b → E.Dependent (T.knob a 1) (T.knob b 1)) ∧
      (∀ c k, Relation.EqvGen E.Dependent (T.knob c 1) (T.knob c k)) ∧
      SmoothsTo E D (fun c => T.knob c 1) (T.state fun _ => 1) := by
  classical
  suffices key : ∀ S : Finset D.Crossing, ∃ (E : PD) (knob : D.Crossing → Fin 4 → E.Crossing)
      (pt : D.Point → E.Point),
      (∀ c k c' k', c ∈ S ∨ k = 1 → c' ∈ S ∨ k' = 1 → knob c k = knob c' k' → c = c' ∧ k = k') ∧
      (∀ e, ∃ c k, (c ∈ S ∨ k = 1) ∧ knob c k = e) ∧ E.loops = D.loops ∧
      ((∀ a b, D.Joined a b) → ∀ a b, E.Joined a b) ∧
      (∀ a b, D.Dependent a b → E.Dependent (knob a 1) (knob b 1)) ∧
      (∀ c ∈ S, ∀ k, Relation.EqvGen E.Dependent (knob c 1) (knob c k)) ∧
      (∀ base : E.State,
        (∀ c ∈ S, base (knob c 0) = true ∧ base (knob c 2) = false ∧ base (knob c 3) = false) →
          SmoothsTo E D (fun c => knob c 1) base) ∧
      ∀ (u : E.State) (m : D.Crossing → Fin 5),
        (∀ c ∈ S, ∀ k, u (knob c k) = decide (k.castSucc < m c)) →
        (∀ c, c ∉ S → u (knob c 1) = twinBit (m c)) →
          SameCircles (fun c => twinBit (m c)) u pt ∧
          ∀ c ∈ S, ∀ k : Fin 4, m c ≠ 4 → k.castSucc ≠ m c → k.succ ≠ m c →
            (m c = 0 → k = 2 → D.IsSelfMeet (fun c => twinBit (m c)) c) →
              E.IsSelfMeet u (knob c k) by
    obtain ⟨E, knob, pt, hinj, hcov, hl, hJ, hD, hk, hsm, hsame⟩ := key Finset.univ
    refine ⟨E, ⟨knob, ⟨fun a b h => ?_, fun e => ?_⟩, pt, fun u m hu =>
      (hsame u m (fun c _ => hu c) fun c h => absurd (Finset.mem_univ c) h).1, fun u m hu c =>
      (hsame u m (fun c _ => hu c) fun c h => absurd (Finset.mem_univ c) h).2 c
        (Finset.mem_univ c)⟩, hl, hJ, hD,
      fun c k => hk c (Finset.mem_univ c) k, hsm _ fun c _ => ?_⟩
    · obtain ⟨h1, h2⟩ := hinj _ _ _ _ (Or.inl (Finset.mem_univ _)) (Or.inl (Finset.mem_univ _)) h
      exact Prod.ext h1 h2
    · obtain ⟨c, k, -, rfl⟩ := hcov e
      exact ⟨(c, k), rfl⟩
    · exact ⟨(Twins.state_knob _ _ c 0).trans rfl, (Twins.state_knob _ _ c 2).trans rfl,
        (Twins.state_knob _ _ c 3).trans rfl⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨D, fun c _ => c, id, fun c k c' k' hk hk' h => ⟨h, ?_⟩,
      fun e => ⟨e, 1, Or.inr rfl, rfl⟩, rfl, id, fun _ _ => id, fun c hc => absurd hc (by simp),
      fun base _ => SmoothsTo.refl D base, fun u m _ hu => ?_⟩
    · rw [hk.resolve_left (by simp), hk'.resolve_left (by simp)]
    · rw [show (fun c => twinBit (m c)) = u from funext fun c => (hu c (by simp)).symm]
      exact ⟨⟨fun _ _ => Iff.rfl, fun C => D.circleAt_surjective u C⟩,
        fun c hc => absurd hc (by simp)⟩
  | @insert c₀ S hc₀ ih =>
    obtain ⟨E, knob, pt, hinj, hcov, hl, hJ, hD, hk, hsm, hsame⟩ := ih
    obtain ⟨g₀, hg₀⟩ := (hv c₀).exists_dependent
    obtain ⟨F, g, w, pt', hg, hw, hw1, hgw, hcov', hl', hJ', hD', hw', hsame',
        hsm', hmeet'⟩ :=
      E.exists_twins_at (hD c₀ g₀ hg₀).varies
    let knob' : D.Crossing → Fin 4 → F.Crossing := fun c k =>
      if c = c₀ then w k else g (knob c k)
    have h0 : ∀ k, knob' c₀ k = w k := fun k => if_pos rfl
    have hne : ∀ c k, c ≠ c₀ → knob' c k = g (knob c k) := fun c k h => if_neg h
    have hone : ∀ c, knob' c 1 = g (knob c 1) := fun c => by
      rcases eq_or_ne c c₀ with rfl | h
      exacts [(h0 1).trans hw1, hne c 1 h]
    have hmem : ∀ (c : D.Crossing) (k : Fin 4), c ∈ insert c₀ S ∨ k = 1 →
        c ≠ c₀ → c ∈ S ∨ k = 1 := fun c k h hc =>
      h.imp (fun h => (Finset.mem_insert.1 h).resolve_left hc) id
    refine ⟨F, knob', pt' ∘ pt, ?_, ?_, hl'.trans hl, fun h => hJ' (hJ h), fun a b h => ?_, ?_,
      fun base hb => ?_, ?_⟩
    · intro c k c' k' hk hk' h
      rcases eq_or_ne c c₀ with hc | hc <;> rcases eq_or_ne c' c₀ with hc' | hc'
      · rw [hc, hc', h0, h0] at h
        exact ⟨hc.trans hc'.symm, hw h⟩
      · rw [hc, h0, hne c' k' hc'] at h
        exact absurd (hinj c' k' c₀ 1 (hmem c' k' hk' hc') (Or.inr rfl) (hgw _ _ h.symm).1).1 hc'
      · rw [hc', h0, hne c k hc] at h
        exact absurd (hinj c k c₀ 1 (hmem c k hk hc) (Or.inr rfl) (hgw _ _ h).1).1 hc
      · rw [hne c k hc, hne c' k' hc'] at h
        exact hinj c k c' k' (hmem c k hk hc) (hmem c' k' hk' hc') (hg h)
    · intro e'
      rcases hcov' e' with ⟨e, rfl⟩ | ⟨k, rfl⟩
      · obtain ⟨c, k, hck, rfl⟩ := hcov e
        rcases eq_or_ne c c₀ with rfl | hc
        · obtain rfl := hck.resolve_left hc₀
          exact ⟨c, 1, Or.inr rfl, hone c⟩
        · exact ⟨c, k, hck.imp Finset.mem_insert_of_mem id, hne c k hc⟩
      · exact ⟨c₀, k, Or.inl (Finset.mem_insert_self c₀ S), h0 k⟩
    · rw [hone, hone]
      exact hD' _ _ (hD a b h)
    · intro c hc k
      rw [hone]
      rcases eq_or_ne c c₀ with rfl | hcc
      · rw [h0]
        exact hw' k
      · rw [hne c k hcc]
        have hmap : ∀ {a b}, Relation.EqvGen E.Dependent a b →
            Relation.EqvGen F.Dependent (g a) (g b) := by
          intro a b h
          induction h with
          | rel a b h => exact Relation.EqvGen.rel _ _ (hD' a b h)
          | refl a => exact Relation.EqvGen.refl _
          | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans a b d _ _ ih ih' => exact ih.trans _ _ _ ih'
        exact hmap (hk c ((Finset.mem_insert.1 hc).resolve_left hcc) k)
    · obtain ⟨b0, b2, b3⟩ := hb c₀ (Finset.mem_insert_self c₀ S)
      rw [h0] at b0 b2 b3
      rw [show (fun c => knob' c 1) = g ∘ fun c => knob c 1 from funext hone]
      refine (hsm' base b0 b2 b3).trans (hsm _ fun c hc => ?_) fun e _ => rfl
      have h := hb c (Finset.mem_insert_of_mem hc)
      have hcc : c ≠ c₀ := fun h => hc₀ (h ▸ hc)
      rwa [hne c 0 hcc, hne c 2 hcc, hne c 3 hcc] at h
    · intro u m hu hu'
      -- the state of the smaller diagram
      have hlow : ∀ (v : F.State) (m' : D.Crossing → Fin 5),
          (∀ c ∈ insert c₀ S, ∀ k, v (knob' c k) = decide (k.castSucc < m' c)) →
          (∀ c, c ∉ insert c₀ S → v (knob' c 1) = twinBit (m' c)) →
            let v' := Function.update (fun e => v (g e)) (knob c₀ 1) (twinBit (m' c₀))
            (∀ c ∈ S, ∀ k, v' (knob c k) = decide (k.castSucc < m' c)) ∧
            (∀ c, c ∉ S → v' (knob c 1) = twinBit (m' c)) := by
        refine fun v m' hv hv' => ⟨fun c hc k => ?_, fun c hc => ?_⟩
        · have hcc : c ≠ c₀ := fun h => hc₀ (h ▸ hc)
          rw [Function.update_of_ne fun h => hcc (hinj c k c₀ 1 (Or.inl hc) (Or.inr rfl) h).1,
            ← hne c k hcc]
          exact hv c (Finset.mem_insert_of_mem hc) k
        · rcases eq_or_ne c c₀ with rfl | hcc
          · exact Function.update_self ..
          · rw [Function.update_of_ne fun h => hcc (hinj c 1 c₀ 1 (Or.inr rfl) (Or.inr rfl) h).1,
              ← hone c]
            exact hv' c fun h => hc ((Finset.mem_insert.1 h).resolve_left hcc)
      obtain ⟨hlo, hlo'⟩ := hlow u m hu hu'
      obtain ⟨hsc, hmeet⟩ := hsame _ m hlo hlo'
      have hbits : ∀ k, u (w k) = decide (k.castSucc < m c₀) := fun k => by
        rw [← h0 k]
        exact hu c₀ (Finset.mem_insert_self c₀ S) k
      refine ⟨hsc.trans (hsame' u (m c₀) hbits), fun c hc k h4 hk1 hk2 hD0 => ?_⟩
      rcases eq_or_ne c c₀ with hcc | hcc
      · subst hcc
        rw [h0]
        refine hmeet' u (m c) hbits k h4 hk1 hk2 fun hi hk2' => ?_
        -- the crossing before its twins behaves as in `D`
        let j : Fin 5 := if twinBit (m c) = true then 1 else 0
        have hj : twinBit j = !twinBit (m c) := by
          show twinBit (if _ then _ else _) = _
          rcases hb : twinBit (m c) with _ | _ <;> rfl
        have hd : (fun e => twinBit (Function.update m c j e)) =
            toggle (fun e => twinBit (m e)) c := funext fun e => by
          rcases eq_or_ne e c with rfl | he
          · rw [Function.update_self, toggle_self, hj]
          · rw [Function.update_of_ne he, toggle_of_ne _ he]
        have hup := (hsame (toggle (Function.update (fun e => u (g e)) (knob c 1) (twinBit (m c)))
          (knob c 1)) (Function.update m c j) (fun e he k => ?_) fun e he => ?_).1
        · rw [hd] at hup
          exact (hsc.isSelfMeet_iff hup).2 (hD0 hi hk2')
        · have hec : e ≠ c := fun h => hc₀ (h ▸ he)
          rw [Function.update_of_ne hec,
            toggle_of_ne _ fun h => hec (hinj e k c 1 (Or.inl he) (Or.inr rfl) h).1]
          exact hlo e he k
        · rcases eq_or_ne e c with rfl | hec
          · rw [toggle_self, Function.update_self, Function.update_self, hj]
          · rw [Function.update_of_ne hec,
              toggle_of_ne _ fun h => hec (hinj e 1 c 1 (Or.inr rfl) (Or.inr rfl) h).1]
            exact hlo' e he
      · have hcS : c ∈ S := (Finset.mem_insert.1 hc).resolve_left hcc
        have hck : knob c k ≠ knob c₀ 1 := fun h =>
          hcc (hinj c k c₀ 1 (Or.inl hcS) (Or.inr rfl) h).1
        rw [hne c k hcc]
        have hb' : ∀ l, toggle u (g (knob c k)) (w l) = decide (l.castSucc < m c₀) := fun l => by
          rw [toggle_of_ne u fun h => hck (hgw _ _ h.symm).1]
          exact hbits l
        have h2 := hsame' (toggle u (g (knob c k))) (m c₀) hb'
        have hv : Function.update (fun e => toggle u (g (knob c k)) (g e)) (knob c₀ 1)
            (twinBit (m c₀)) =
            toggle (Function.update (fun e => u (g e)) (knob c₀ 1) (twinBit (m c₀)))
              (knob c k) := by
          funext e
          rcases eq_or_ne e (knob c k) with rfl | he
          · rw [Function.update_of_ne hck, toggle_self, toggle_self, Function.update_of_ne hck]
          · rw [toggle_of_ne _ he]
            by_cases he' : e = knob c₀ 1
            · subst he'
              rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne he', Function.update_of_ne he',
                toggle_of_ne u (hg.ne he)]
        rw [hv] at h2
        exact ((hsame' u (m c₀) hbits).isSelfMeet_iff h2).2 (hmeet c hcS k h4 hk1 hk2 hD0)

end PD

end Diagram
