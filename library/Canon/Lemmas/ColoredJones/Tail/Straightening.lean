/-
The turning of a diagram code from which the removed components have been erased.
-/
import Canon.Lemmas.ColoredJones.Tail.StateTurning
import Canon.Lemmas.ColoredJones.Tail.TurningDefs
import Canon.Lemmas.Diagram.CablePlanarGeneral

/-!
# Turnings and removed components

Let `m` give numbers of copies to the components of a code.  At a crossing that is not kept in
the cable a removed strand is taken out of the crossing, by cutting its vertex twice; the other
strand then runs straight through.  A turning of the code stays one, and its values add up along
a strand from one kept crossing to the next (`Diagram.PD.pathTurn`).  So for the faces of what is
left, read on the kept crossings (`Diagram.PD.keptFacePerm`), the accumulated values minus one at
each kept crossing add up to `4` or `-4`.

## Main results

* `Diagram.PD.pathTurn_nextInCable`: the accumulated values are odd along a strand.
* `Diagram.PD.cycleSum_keptFacePerm`: the turning of the faces of the straightened code.
* `Diagram.PD.strandTurn_eq`: a component without crossings with itself turns once.
-/

open Equiv Finset CombinatorialMapB

namespace Diagram

namespace PD

variable (D : PD) (m : D.Component → ℕ)

/-- Where a permutation turns the four darts of a crossing among themselves, its cycle sums there
are those of that permutation of four points. -/
theorem cycleSum_at_crossing {σ : Perm D.Dart} {c : D.Crossing} {π : Perm (ZMod 4)}
    (h : ∀ i, σ (c, i) = (c, π i)) (g : D.Dart → ℤ) (i : ZMod 4) :
    cycleSum σ g (c, i) = cycleSum π (fun j => g (c, j)) i :=
  cycleSum_of_semiconj (fun _ _ hab => congrArg Prod.snd hab) h g i

/-- The axis of a strand that is taken out at a crossing which is not kept. -/
def detachAxis (c : D.Crossing) : ZMod 4 :=
  if D.strandMult m (c, 0) = 0 then 0 else 1

/-- The angle at a corner of the straightened code. -/
def straightAngle (d : D.Dart) : ℤ :=
  if D.InCable m d.1 then -1
  else if d.2 = D.detachAxis m d.1 ∨ d.2 = D.detachAxis m d.1 + 2 then 2 else 0

/-- A strand that is drawn is not the one taken out. -/
theorem not_detached {d : D.Dart} (h : ¬ D.InCable m d.1) (hd : 0 < D.strandMult m d) :
    ¬ (d.2 = D.detachAxis m d.1 ∨ d.2 = D.detachAxis m d.1 + 2) := by
  obtain ⟨c, i⟩ := d
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  dsimp only at h ⊢
  unfold detachAxis
  split_ifs with h0
  · rintro (rfl | rfl) <;> simp_all
  · have h1 : D.strandMult m (c, 1) = 0 := by
      by_contra hn
      exact h ⟨Nat.pos_of_ne_zero h0, Nat.pos_of_ne_zero hn⟩
    rintro (rfl | rfl)
    · omega
    · have h3 : ((1 : ZMod 4) + 2) = 3 := rfl
      rw [h3] at hd
      omega

/-- The code in which the removed strands are taken out at the crossings that are not kept. -/
theorem exists_isTurning_straightened {τ : D.Dart → ℤ}
    (h : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) :
    ∃ σ : Perm D.Dart, (∀ d, D.InCable m d.1 → σ d = D.rot d) ∧
      (∀ d, ¬ D.InCable m d.1 → 0 < D.strandMult m d → σ d = D.opp d) ∧
      IsTurning σ D.edgePerm (D.straightAngle m) τ := by
  suffices key : ∀ S : Finset D.Crossing, ∃ σ : Perm D.Dart,
      (∀ d, σ d = if d.1 ∈ S then
        (if d.2 = D.detachAxis m d.1 ∨ d.2 = D.detachAxis m d.1 + 2 then d else D.opp d)
        else D.rot d) ∧
      IsTurning σ D.edgePerm (fun d => if d.1 ∈ S then
        (if d.2 = D.detachAxis m d.1 ∨ d.2 = D.detachAxis m d.1 + 2 then 2 else 0) else -1) τ by
    obtain ⟨σ, hσ, hT⟩ := key (univ.filter fun c => ¬ D.InCable m c)
    refine ⟨σ, fun d hd => ?_, fun d hd hpos => ?_, ?_⟩
    · rw [hσ, if_neg (by simp [hd])]
    · rw [hσ, if_pos (by simp [hd]), if_neg (D.not_detached m hd hpos)]
    · convert hT using 1
      funext d
      by_cases hd : D.InCable m d.1 <;> simp [straightAngle, hd]
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨D.rotPerm, fun d => by simp [rotPerm], by simpa using h⟩
  | @insert c S hc ih =>
    obtain ⟨σ, hσ, hT⟩ := ih
    set r := D.detachAxis m c
    let π₁ : Perm (ZMod 4) := Equiv.addRight 1 * swap (r - 1) r
    let π₂ : Perm (ZMod 4) := π₁ * swap (r + 1) (r + 2)
    have hinj : ∀ c' : D.Crossing, Function.Injective (Prod.mk c' : ZMod 4 → D.Dart) :=
      fun _ _ _ h => congrArg Prod.snd h
    have hswap : ∀ a b i : ZMod 4, swap (c, a) (c, b) (c, i) = (c, swap a b i) := fun a b i =>
      ((hinj c).swap_apply a b i)
    have hswap' : ∀ a b i c', c' ≠ c → swap (c, a) (c, b) ((c', i) : D.Dart) = (c', i) :=
      fun a b i c' hne => swap_apply_of_ne_of_ne (by simp [hne]) (by simp [hne])
    set σ₁ := σ * swap (c, r - 1) (c, r)
    set σ₂ := σ₁ * swap (c, r + 1) (c, r + 2)
    have hc₁ : ∀ i, σ₁ (c, i) = (c, π₁ i) := fun i => by
      rw [Perm.mul_apply, hswap, hσ, if_neg hc]
      rfl
    have hc₂ : ∀ i, σ₂ (c, i) = (c, π₂ i) := fun i => by
      rw [Perm.mul_apply, hswap, hc₁]
      rfl
    let γ₁ : D.Dart → ℤ := fun d => if d.1 = c then
      (if d.2 = r then 2 else if d.2 = r - 1 then 0 else -1)
      else if d.1 ∈ S then
        (if d.2 = D.detachAxis m d.1 ∨ d.2 = D.detachAxis m d.1 + 2 then 2 else 0) else -1
    -- Away from `c` the vertices do not change.
    have hfar : ∀ (ρ : Perm D.Dart) (γ : D.Dart → ℤ) (c' : D.Crossing) (i : ZMod 4),
        (∀ j, ρ (c', j) = σ (c', j)) → (∀ j, γ (c', j) = if c' ∈ S then
          (if j = D.detachAxis m c' ∨ j = D.detachAxis m c' + 2 then 2 else 0) else -1) →
        cycleSum ρ (fun w => γ w + 2) (c', i) = 4 := by
      intro ρ γ c' i hρ hγ
      have hv := hT.vertex (c', i)
      by_cases hS : c' ∈ S
      · let π : Perm (ZMod 4) := Equiv.addRight 1 * swap (D.detachAxis m c' - 1) (D.detachAxis m c') *
          swap (D.detachAxis m c' + 1) (D.detachAxis m c' + 2)
        have key : ∀ a j : ZMod 4, (if j = a ∨ j = a + 2 then j else j + 2) =
            (Equiv.addRight (1 : ZMod 4) * swap (a - 1) a * swap (a + 1) (a + 2)) j := by decide
        have hπ : ∀ j, σ (c', j) = (c', π j) := fun j => by
          change σ (c', j) = (c', (Equiv.addRight (1 : ZMod 4) *
            swap (D.detachAxis m c' - 1) (D.detachAxis m c') *
            swap (D.detachAxis m c' + 1) (D.detachAxis m c' + 2)) j)
          rw [hσ, if_pos hS, ← key]
          split_ifs <;> rfl
        rw [D.cycleSum_at_crossing (fun j => (hρ j).trans (hπ j))]
        rw [D.cycleSum_at_crossing hπ] at hv
        simpa [hγ, hS] using hv
      · have hπ : ∀ j, σ (c', j) = (c', Equiv.addRight 1 j) := fun j => by
          rw [hσ, if_neg hS]
          rfl
        rw [D.cycleSum_at_crossing (fun j => (hρ j).trans (hπ j))]
        rw [D.cycleSum_at_crossing hπ] at hv
        simpa [hγ, hS] using hv
    have h1 : IsTurning σ₁ D.edgePerm γ₁ τ := by
      refine hT.split ?_ ⟨1, ?_⟩ (fun z hzx hzy => ?_) fun z => ?_
      · simp only [ne_eq, Prod.mk.injEq, true_and]
        exact (by decide : ∀ a : ZMod 4, ¬ a - 1 = a) r
      · rw [zpow_one, hσ, if_neg hc]
        exact Prod.ext rfl (sub_add_cancel r 1)
      · obtain ⟨c', i⟩ := z
        by_cases hc' : c' = c
        · subst hc'
          simp only [ne_eq, Prod.mk.injEq, true_and] at hzx hzy
          simp [γ₁, hc, hzx, hzy]
        · simp [γ₁, hc']
      · obtain ⟨c', i⟩ := z
        by_cases hc' : c' = c
        · subst hc'
          rw [D.cycleSum_at_crossing hc₁]
          simp only [γ₁, if_true]
          exact (by decide : ∀ a i : ZMod 4,
            cycleSum (Equiv.addRight (1 : ZMod 4) * swap (a - 1) a)
              (fun j => (if j = a then (2 : ℤ) else if j = a - 1 then 0 else -1) + 2) i = 4) r i
        · exact hfar σ₁ γ₁ c' i (fun j => by rw [Perm.mul_apply, hswap' _ _ _ _ hc'])
            fun j => by simp [γ₁, hc']
    refine ⟨σ₂, fun d => ?_, h1.split ?_ ⟨1, ?_⟩ (fun z hzx hzy => ?_) fun z => ?_⟩
    · obtain ⟨c', i⟩ := d
      by_cases hc' : c' = c
      · subst hc'
        have key : ∀ a j : ZMod 4, (Equiv.addRight (1 : ZMod 4) * swap (a - 1) a *
            swap (a + 1) (a + 2)) j = if j = a ∨ j = a + 2 then j else j + 2 := by decide
        rw [hc₂, if_pos (mem_insert_self c' S), key]
        split_ifs <;> rfl
      · rw [Perm.mul_apply, hswap' _ _ _ _ hc', Perm.mul_apply, hswap' _ _ _ _ hc', hσ]
        simp [hc']
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      exact (by decide : ∀ a : ZMod 4, ¬ a + 1 = a + 2) r
    · rw [zpow_one, hc₁]
      exact Prod.ext rfl ((by decide : ∀ a : ZMod 4,
        (Equiv.addRight (1 : ZMod 4) * swap (a - 1) a) (a + 1) = a + 2) r)
    · obtain ⟨c', i⟩ := z
      by_cases hc' : c' = c
      · subst hc'
        simp only [ne_eq, Prod.mk.injEq, true_and] at hzx hzy
        simp only [γ₁, mem_insert_self, if_true]
        exact (by decide : ∀ a j : ZMod 4, ¬ j = a + 1 → ¬ j = a + 2 →
          (if j = a ∨ j = a + 2 then (2 : ℤ) else 0) =
            if j = a then 2 else if j = a - 1 then 0 else -1) r i hzx hzy
      · simp [γ₁, hc']
    · obtain ⟨c', i⟩ := z
      by_cases hc' : c' = c
      · subst hc'
        rw [D.cycleSum_at_crossing hc₂]
        simp only [mem_insert_self, if_true]
        exact (by decide : ∀ a i : ZMod 4, cycleSum (Equiv.addRight (1 : ZMod 4) *
          swap (a - 1) a * swap (a + 1) (a + 2))
            (fun j => (if j = a ∨ j = a + 2 then (2 : ℤ) else 0) + 2) i = 4) r i
      · refine hfar σ₂ _ c' i (fun j => ?_) fun j => by simp [hc']
        rw [Perm.mul_apply, hswap' _ _ _ _ hc', Perm.mul_apply, hswap' _ _ _ _ hc']

/-- The accumulated value is the sum over the arcs passed. -/
theorem pathTurnAux_eq (τ : D.Dart → ℤ) (t : ℕ) :
    ∀ (f : ℕ) (d : D.Dart), t ≤ f →
      (∀ s < t, ¬ D.InCable m (D.edge (D.strandStep^[s] d)).1) →
      D.InCable m (D.edge (D.strandStep^[t] d)).1 →
      D.pathTurnAux m τ f d = ∑ k ∈ range (t + 1), τ (D.strandStep^[k] d) := by
  induction t with
  | zero =>
    intro f d _ _ h
    have h' : D.InCable m (D.edge d).1 := h
    rcases f with _ | f <;> simp [pathTurnAux, h']
  | succ t ih =>
    intro f d hf hs h
    rcases f with _ | f
    · omega
    · have h0 : ¬ D.InCable m (D.edge d).1 := hs 0 (Nat.succ_pos t)
      rw [pathTurnAux, if_neg h0, ih f (D.opp (D.edge d)) (by omega) (fun s hst => hs (s + 1) (by omega)) h,
        sum_range_succ' _ (t + 1)]
      exact add_comm _ _

/-- A strand out of a kept crossing, arc by arc. -/
theorem pathTurn_spec (τ : D.Dart → ℤ) (d : D.Dart) (hd : D.InCable m d.1) :
    ∃ t, (∀ s < t, ¬ D.InCable m (D.edge (D.strandStep^[s] d)).1) ∧
      D.InCable m (D.edge (D.strandStep^[t] d)).1 ∧
      D.nextInCable m d = D.edge (D.strandStep^[t] d) ∧
      D.pathTurn m τ d = ∑ k ∈ range (t + 1), τ (D.strandStep^[k] d) := by
  obtain ⟨t, ht, h1, h2, h3⟩ := D.nextInCable_spec m d hd
  exact ⟨t, h1, h2, h3, D.pathTurnAux_eq m τ t _ d ht.le h1 h2⟩

/-- The accumulated values are odd along a strand. -/
theorem pathTurn_nextInCable {τ : D.Dart → ℤ} (hτ : ∀ d, τ (D.edge d) = -τ d) (d : D.Dart)
    (hd : D.InCable m d.1) : D.pathTurn m τ (D.nextInCable m d) = -D.pathTurn m τ d := by
  obtain ⟨t, ht, h1, h2, h3⟩ := D.nextInCable_spec m d hd
  have e : ∀ k, k ≤ t → D.strandStep^[k] (D.nextInCable m d) =
      D.edge (D.strandStep^[t - k] d) := fun k hk => by
    rw [h3, ← D.edge_iterate_strandStep_edge d t k hk, D.edge_edge]
  rw [pathTurn, pathTurn, D.pathTurnAux_eq m τ t _ d ht.le h1 h2,
    D.pathTurnAux_eq m τ t _ _ ht.le]
  · rw [← sum_range_reflect (fun k => τ (D.strandStep^[k] d)), ← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [e k hk', hτ, show t + 1 - 1 - k = t - k by omega]
  · intro s hs
    rw [e s hs.le, D.edge_edge, show t - s = (t - s - 1).succ by omega,
      Function.iterate_succ_apply', strandStep, opp_fst]
    exact h1 _ (by omega)
  · rw [e t le_rfl, D.edge_edge, Nat.sub_self]
    exact hd

/-- The darts at the kept crossings. -/
abbrev KeptDart : Type := {d : D.Dart // D.InCable m d.1}

/-- The faces of the straightened code, on the kept crossings: to the next kept crossing along
the strand, then a quarter turn. -/
def keptFacePerm : Perm (D.KeptDart m) where
  toFun d := ⟨D.rot (D.nextInCable m d.1), D.inCable_nextInCable m d.1 d.2⟩
  invFun d := ⟨D.nextInCable m (d.1.1, d.1.2 - 1), D.inCable_nextInCable m _ d.2⟩
  left_inv d := Subtype.ext <| by
    have h : ((D.rot (D.nextInCable m d.1)).1, (D.rot (D.nextInCable m d.1)).2 - 1) =
        D.nextInCable m d.1 := Prod.ext rfl (add_sub_cancel_right _ _)
    exact (congrArg (D.nextInCable m) h).trans (D.nextInCable_nextInCable m d.1 d.2)
  right_inv d := Subtype.ext <| by
    change D.rot (D.nextInCable m (D.nextInCable m (d.1.1, d.1.2 - 1))) = d.1
    rw [D.nextInCable_nextInCable m (d.1.1, d.1.2 - 1) d.2]
    exact Prod.ext rfl (sub_add_cancel _ _)

/-- **The faces of the straightened code turn once.** -/
theorem cycleSum_keptFacePerm {τ : D.Dart → ℤ}
    (h : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) (d : D.KeptDart m) :
    cycleSum (D.keptFacePerm m) (fun z => D.pathTurn m τ z.1 - 1) d = 4 ∨
      cycleSum (D.keptFacePerm m) (fun z => D.pathTurn m τ z.1 - 1) d = -4 := by
  obtain ⟨σ, hrot, hopp, hT⟩ := D.exists_isTurning_straightened m h
  choose len hbefore hlast hnext hpath using fun z : D.KeptDart m => D.pathTurn_spec m τ z.1 z.2
  have hmult : ∀ (z : D.KeptDart m) k, 0 < D.strandMult m (D.edge (D.strandStep^[k] z.1)) := by
    intro z k
    rw [strandMult_edge]
    induction k with
    | zero => exact InCable.strandMult_pos z.2 z.1.2
    | succ k ih =>
      rw [Function.iterate_succ_apply', strandStep, strandMult_opp, strandMult_edge]
      exact ih
  have hiter : ∀ z k, k ≤ len z →
      ((σ * D.edgePerm) ^ k) (z.1) = D.strandStep^[k] z.1 := by
    intro z k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega), Function.iterate_succ_apply']
      exact hopp _ (hbefore z k (by omega)) (hmult z k)
  have hkey := cycleSum_of_firstReturn (f := σ * D.edgePerm) (g := D.keptFacePerm m)
    (ι := Subtype.val) Subtype.val_injective (len := fun z => len z + 1)
    (fun _ => Nat.succ_pos _) (fun z => by
      rw [pow_succ', Perm.mul_apply, hiter z _ le_rfl]
      change σ (D.edge (D.strandStep^[len z] z.1)) = D.rot (D.nextInCable m z.1)
      rw [hrot _ (hlast z), hnext z])
    (fun z k hk0 hk => by
      rw [Subtype.range_coe_subtype, hiter z k (Nat.lt_succ_iff.1 hk),
        show k = (k - 1).succ by omega, Function.iterate_succ_apply', strandStep]
      exact fun hin => hbefore z (k - 1) (by omega) hin)
    (stepTurn D.edgePerm (D.straightAngle m) τ) d
  have hval : ∀ z, ∑ k ∈ range (len z + 1), stepTurn D.edgePerm (D.straightAngle m) τ
      (((σ * D.edgePerm) ^ k) z.1) = D.pathTurn m τ z.1 - 1 := by
    intro z
    rw [hpath z, sum_congr rfl fun k hk => by rw [hiter z k (Nat.lt_succ_iff.1 (mem_range.1 hk))]]
    simp only [stepTurn, sum_add_distrib]
    have hstraight : ∀ k ∈ range (len z),
        D.straightAngle m (D.edgePerm (D.strandStep^[k] z.1)) = 0 := fun k hk => by
      have hn := hbefore z k (mem_range.1 hk)
      exact (if_neg hn).trans (if_neg (D.not_detached m hn (hmult z k)))
    rw [sum_range_succ (fun k => D.straightAngle m (D.edgePerm _)), sum_eq_zero hstraight,
      show D.straightAngle m (D.edgePerm (D.strandStep^[len z] z.1)) = -1 from if_pos (hlast z)]
    ring
  simp only [hval] at hkey
  rw [← hkey]
  exact hT.face d.1

/-- **A component that does not cross itself turns once.** -/
theorem strandTurn_eq {τ : D.Dart → ℤ}
    (h : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) (d : D.Dart)
    (hd : ∀ e, D.componentOf e = D.componentOf d → D.componentOf (D.rot e) ≠ D.componentOf d) :
    D.strandTurn τ d = 4 ∨ D.strandTurn τ d = -4 := by
  let m : D.Component → ℕ := fun i => if i = D.componentOf d then 1 else 0
  obtain ⟨σ, -, hopp, hT⟩ := D.exists_isTurning_straightened m h
  have hmult : ∀ e, 0 < D.strandMult m e ↔ D.componentOf e = D.componentOf d := fun e => by
    by_cases he : D.componentOf e = D.componentOf d <;> simp [strandMult, m, he]
  have hstable : ∀ e, D.componentOf ((D.oppPerm * D.edgePerm) e) = D.componentOf d ↔
      D.componentOf e = D.componentOf d := fun e => by
    rw [← hmult, ← hmult]
    change 0 < D.strandMult m (D.opp (D.edge e)) ↔ _
    rw [strandMult_opp, strandMult_edge]
  have hstep : ∀ e, (D.oppPerm * D.edgePerm).SameCycle d e →
      ¬ D.InCable m (D.edge e).1 ∧ 0 < D.strandMult m (D.edge e) := by
    intro e he
    have hp : 0 < D.strandMult m (D.edge e) := by
      rw [strandMult_edge, hmult]
      exact (iff_of_sameCycle (P := fun z => D.componentOf z = D.componentOf d) hstable he).1 rfl
    refine ⟨fun hin => hd _ ((hmult _).1 hp) ((hmult _).1 ?_), hp⟩
    exact InCable.strandMult_pos hin _
  have hagree : ∀ e, (D.oppPerm * D.edgePerm).SameCycle d e →
      (σ * D.edgePerm) e = (D.oppPerm * D.edgePerm) e := fun e he =>
    hopp _ (hstep e he).1 (hstep e he).2
  have hsum : cycleSum (σ * D.edgePerm) (stepTurn D.edgePerm (D.straightAngle m) τ) d =
      D.strandTurn τ d := by
    refine sum_congr (filter_congr fun e _ => sameCycle_iff_of_eqOn hagree) fun e he => ?_
    obtain ⟨hn, hp⟩ := hstep e (mem_filter.1 he).2
    have h0 : D.straightAngle m (D.edgePerm e) = 0 :=
      (if_neg hn).trans (if_neg (D.not_detached m hn hp))
    rw [stepTurn, h0, add_zero]
  rw [← hsum]
  exact hT.face d

end PD

end Diagram
