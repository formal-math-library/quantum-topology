/-
States of a strand between the crossings kept in a cable.
-/
import Canon.Lemmas.ColoredJones.Tail.CableTails
import Canon.Lemmas.ColoredJones.Tail.Straightening

/-!
# States along a strand

Give every arc of an oriented component a bit that only changes at the crossings kept in a cable,
where it is prescribed.  If there is such a crossing the state is determined, and the turning of
its arcs adds up to that of the paths between the kept crossings; otherwise there are two states,
and they give the value of a circle.

## Main results

* `Diagram.PD.exists_iterate_nextInCable`: the last kept crossing before an arc.
* `Diagram.PD.sum_strandStates`: the sum over the states of a strand.
-/

open Equiv Finset CombinatorialMapB

namespace Diagram

namespace PD

variable (D : PD) (o : D.Orientation) (m : D.Component → ℕ)

/-- The weight `2 b - 1` of a bit. -/
def bitSign (b : Fin 2) : ℤ := 2 * ((b : ℕ) : ℤ) - 1

/-- From every dart of a component with a kept crossing such a crossing is reached. -/
theorem exists_inCable_edge_of_componentOf {e : D.Dart} (he : D.InCable m e.1) (x : D.Dart)
    (h : D.componentOf e = D.componentOf x) :
    ∃ t, t < 4 * D.numCrossings ∧ D.InCable m (D.edge (D.strandStep^[t] x)).1 := by
  obtain ⟨N, hN0, hN, hper⟩ := D.exists_iterate_strandStep_eq x
  have hmod : ∀ k, D.strandStep^[k % N] x = D.strandStep^[k] x :=
    fun k => (Function.IsPeriodicPt.iterate_mod_apply (show Function.IsPeriodicPt D.strandStep N x
      from hper) k)
  have hiter : ∀ y, (D.oppPerm * D.edgePerm).SameCycle x y →
      ∃ k, D.strandStep^[k] x = y := fun y hy => by
    obtain ⟨k, hk⟩ := hy.exists_nat_pow_eq
    refine ⟨k, ?_⟩
    rw [← hk, Perm.coe_pow]
    rfl
  rcases (D.componentOf_eq_iff_sameCycle x e).1 h.symm with hc | hc
  · obtain ⟨k, hk⟩ := hiter _ hc
    refine ⟨(k + N - 1) % N, lt_of_lt_of_le (Nat.mod_lt _ hN0) hN, ?_⟩
    rw [hmod]
    have hstep : D.strandStep (D.strandStep^[k + N - 1] x) = e := by
      rw [← Function.iterate_succ_apply' D.strandStep, show (k + N - 1).succ = k + N by omega,
        Function.iterate_add_apply, hper, hk]
    rw [edge_eq_opp_strandStep, hstep]
    exact he
  · obtain ⟨k, hk⟩ := hiter _ hc
    refine ⟨k % N, lt_of_lt_of_le (Nat.mod_lt _ hN0) hN, ?_⟩
    rw [hmod, hk, D.edge_edge]
    exact he

/-- The arcs up to the next kept crossing are counted by `Diagram.PD.nextInCable`. -/
theorem nextInCable_spec_of_componentOf {e : D.Dart} (he : D.InCable m e.1) (x : D.Dart)
    (h : D.componentOf e = D.componentOf x) :
    ∃ t, (∀ s < t, ¬ D.InCable m (D.edge (D.strandStep^[s] x)).1) ∧
      D.InCable m (D.edge (D.strandStep^[t] x)).1 ∧
      D.nextInCable m x = D.edge (D.strandStep^[t] x) := by
  classical
  obtain ⟨t₀, ht₀, ht₀'⟩ := D.exists_inCable_edge_of_componentOf m he x h
  have hex : ∃ t, D.InCable m (D.edge (D.strandStep^[t] x)).1 := ⟨t₀, ht₀'⟩
  have hle : Nat.find hex ≤ t₀ := Nat.find_min' hex ht₀'
  exact ⟨Nat.find hex, fun s hs => Nat.find_min hex hs, Nat.find_spec hex,
    D.nextInCableAux_eq m _ _ x (by omega) (fun s hs => Nat.find_min hex hs) (Nat.find_spec hex)⟩

/-- **The last kept crossing before an arc**, followed forward. -/
theorem exists_iterate_nextInCable {e : D.Dart} (he : D.InCable m e.1) (d : D.Dart)
    (h : D.componentOf e = D.componentOf d) :
    ∃ t, D.InCable m (D.nextInCable m (D.edge d)).1 ∧
      (∀ u < t, ¬ D.InCable m (D.edge (D.strandStep^[u] (D.nextInCable m (D.edge d)))).1) ∧
      d = D.strandStep^[t] (D.nextInCable m (D.edge d)) := by
  obtain ⟨t, ht, hin, hnext⟩ :=
    D.nextInCable_spec_of_componentOf m he (D.edge d) (by rw [componentOf_edge, h])
  refine ⟨t, hnext ▸ hin, fun u hu => ?_, ?_⟩
  · rw [hnext, D.edge_iterate_strandStep_edge _ t u hu.le,
      show t - u = (t - u - 1).succ by omega, Function.iterate_succ_apply', strandStep, opp_fst]
    exact ht _ (by omega)
  · have h1 := D.edge_iterate_strandStep_edge (D.edge d) t t le_rfl
    rw [Nat.sub_self, Function.iterate_zero_apply, ← hnext] at h1
    exact (D.edgePerm.injective h1).symm

/-- Before the next kept crossing the last one does not change. -/
theorem nextInCable_edge_iterate {s : D.Dart} (hs : D.InCable m s.1) {t : ℕ}
    (ht : ∀ u < t, ¬ D.InCable m (D.edge (D.strandStep^[u] s)).1) {k : ℕ} (hk : k ≤ t) :
    D.nextInCable m (D.edge (D.strandStep^[k] s)) = s := by
  obtain ⟨t₀, ht₀, -, hlast, -⟩ := D.nextInCable_spec m s hs
  have hk₀ : k ≤ t₀ := by
    by_contra hlt
    exact ht t₀ (by omega) hlast
  have hzero : D.edge (D.strandStep^[k] (D.edge (D.strandStep^[k] s))) = s := by
    rw [D.edge_iterate_strandStep_edge s k k le_rfl, Nat.sub_self, Function.iterate_zero_apply]
  rw [nextInCable, D.nextInCableAux_eq m k _ _ (by omega) (fun u hu => ?_)
    (by rw [hzero]; exact hs),
    hzero]
  rw [D.edge_iterate_strandStep_edge s k u hu.le, show k - u = (k - u - 1).succ by omega,
    Function.iterate_succ_apply', strandStep, opp_fst]
  exact ht _ (by omega)

/-- The strand before an arc, as an arc of the component. -/
def prevArc {i : D.Component} (e : D.ComponentArc o i) : D.ComponentArc o i :=
  ⟨D.edge (D.opp e.1), by rw [o.out_edge, o.out_opp, e.2.1]; rfl,
    by rw [componentOf_edge, componentOf_opp, e.2.2]⟩

variable {R : Type*} [CommRing R] (η : Rˣ)

/-- A sum over the arcs of a component with a kept crossing, path by path. -/
theorem sum_arc_eq_sum_pathTurn (τ : D.Dart → ℤ) (β : D.Dart → ℤ) {i : D.Component}
    (e₀ : D.ComponentArc o i) (h₀ : D.InCable m e₀.1.1) :
    ∑ e : D.ComponentArc o i, τ e.1 * β (D.nextInCable m (D.edge e.1)) =
      ∑ e : D.ComponentArc o i, if D.InCable m e.1.1 then D.pathTurn m τ e.1 * β e.1 else 0 := by
  classical
  have hroot : ∀ e : D.ComponentArc o i, D.InCable m (D.nextInCable m (D.edge e.1)).1 ∧
      o.out (D.nextInCable m (D.edge e.1)) = true ∧
      D.componentOf (D.nextInCable m (D.edge e.1)) = i := fun e => by
    obtain ⟨t, h1, -, -⟩ := D.exists_iterate_nextInCable m h₀ e.1 (e₀.2.2.trans e.2.2.symm)
    refine ⟨h1, ?_, ?_⟩
    · rw [nextInCable, out_nextInCableAux, o.out_edge, Bool.not_not, e.2.1]
    · rw [nextInCable, componentOf_nextInCableAux, componentOf_edge, e.2.2]
  rw [← sum_fiberwise univ
      (fun e : D.ComponentArc o i => (⟨_, (hroot e).2⟩ : D.ComponentArc o i))]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : D.InCable m s.1.1
  swap
  · rw [if_neg hs]
    refine sum_eq_zero fun e he => absurd ?_ hs
    rw [← (mem_filter.1 he).2]
    exact (hroot e).1
  obtain ⟨t, h1, h2, -, h4⟩ := D.pathTurn_spec m τ s.1 hs
  rw [if_pos hs, h4, sum_mul]
  refine (sum_bij (fun k _ => (⟨D.strandStep^[k] s.1, by
      rw [out_iterate_strandStep o s.1 k, s.2.1], by
      rw [D.componentOf_iterate_strandStep s.1 k, s.2.2]⟩ : D.ComponentArc o i))
    (fun k hk => ?_) (fun a ha b hb hab => ?_) (fun e he => ?_) fun k hk => ?_).symm
  · exact mem_filter.2 ⟨mem_univ _, Subtype.ext
      (D.nextInCable_edge_iterate m hs h1 (Nat.lt_succ_iff.1 (mem_range.1 hk)))⟩
  · have key : ∀ a b, a < b → b ≤ t → D.strandStep^[a] s.1 ≠ D.strandStep^[b] s.1 := by
      intro a b hab hb h
      rw [show b = a + (b - a) by omega, Function.iterate_add_apply] at h
      have hper := (D.strandStep_injective.iterate a h).symm
      refine h1 (b - a - 1) (by omega) ?_
      rw [edge_eq_opp_strandStep, ← Function.iterate_succ_apply' D.strandStep,
        show (b - a - 1).succ = b - a by omega, hper]
      exact hs
    have hab' : D.strandStep^[a] s.1 = D.strandStep^[b] s.1 := congrArg Subtype.val hab
    have ha' := mem_range.1 ha
    have hb' := mem_range.1 hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab' (key a b h (by omega))
    · exact h
    · exact absurd hab'.symm (key b a h (by omega))
  · obtain ⟨k, -, hk, hke⟩ :=
      D.exists_iterate_nextInCable m h₀ e.1 (e₀.2.2.trans e.2.2.symm)
    have hse : D.nextInCable m (D.edge e.1) = s.1 := congrArg Subtype.val (mem_filter.1 he).2
    rw [hse] at hk hke
    have hkt : k ≤ t := by
      by_contra hh
      exact hk t (by omega) h2
    exact ⟨k, mem_range.2 (by omega), Subtype.ext hke.symm⟩
  · change τ (D.strandStep^[k] s.1) * β s.1 =
      τ (D.strandStep^[k] s.1) * β (D.nextInCable m (D.edge (D.strandStep^[k] s.1)))
    rw [D.nextInCable_edge_iterate m hs h1 (Nat.lt_succ_iff.1 (mem_range.1 hk))]

/-- A state of a strand that only changes at kept crossings is the prescribed one of the last
kept crossing before each arc. -/
theorem strandState_eq {i : D.Component} (a : D.Dart → Fin 2) (g : D.ComponentArc o i → Fin 2)
    (hg : ∀ e, (if D.InCable m e.1.1 then a e.1 else g (D.prevArc o e)) = g e)
    (e₀ : D.ComponentArc o i) (h₀ : D.InCable m e₀.1.1) (e : D.ComponentArc o i) :
    g e = a (D.nextInCable m (D.edge e.1)) := by
  obtain ⟨t, hin, ht, he⟩ := D.exists_iterate_nextInCable m h₀ e.1 (e₀.2.2.trans e.2.2.symm)
  suffices h : ∀ k ≤ t, ∀ e' : D.ComponentArc o i,
      e'.1 = D.strandStep^[k] (D.nextInCable m (D.edge e.1)) →
        g e' = a (D.nextInCable m (D.edge e.1)) from h t le_rfl e he
  intro k
  induction k with
  | zero =>
    intro _ e' he'
    rw [← hg e', if_pos (he' ▸ hin), he']
    rfl
  | succ k ih =>
    intro hk e' he'
    have hout : e'.1 = D.strandStep (D.strandStep^[k] (D.nextInCable m (D.edge e.1))) := by
      rw [he', Function.iterate_succ_apply']
    rw [← hg e', if_neg]
    · refine ih (by omega) _ ?_
      change D.edge (D.opp e'.1) = _
      rw [hout, edge_opp_strandStep]
    · rw [hout, strandStep, opp_fst]
      exact ht k (by omega)

/-- The arcs of a component are the darts of the cycle of one of them. -/
theorem sum_componentArc {i : D.Component} (e₀ : D.ComponentArc o i) (τ : D.Dart → ℤ) :
    ∑ e : D.ComponentArc o i, τ e.1 = D.strandTurn τ e₀.1 := by
  rw [strandTurn]
  refine (Finset.sum_subtype _ (fun x => ?_) τ).symm
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [Perm.coe_pow] at hk
    have h2 := And.intro (out_iterate_strandStep o e₀.1 k) (D.componentOf_iterate_strandStep e₀.1 k)
    rw [show D.strandStep^[k] e₀.1 = x from hk] at h2
    exact ⟨h2.1.trans e₀.2.1, h2.2.trans e₀.2.2⟩
  · rintro ⟨hx, hxc⟩
    rcases (D.componentOf_eq_iff_sameCycle e₀.1 x).1 (e₀.2.2.trans hxc.symm) with h | h
    · exact h
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [Perm.coe_pow] at hk
      have h2 := out_iterate_strandStep o e₀.1 k
      rw [show D.strandStep^[k] e₀.1 = D.edge x from hk, o.out_edge, hx, e₀.2.1] at h2
      simp at h2

/-- **The sum over the states of a strand.** -/
theorem sum_strandStates {τ : D.Dart → ℤ} (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ)
    {i : D.Component} (hi : 0 < m i) (a : D.Dart → Fin 2) :
    ∑ g : D.ComponentArc o i → Fin 2,
        (if ∀ e, (if D.InCable m e.1.1 then a e.1 else g (D.prevArc o e)) = g e then
          ((η ^ ∑ e : D.ComponentArc o i, τ e.1 * bitSign (g e) : Rˣ) : R) else 0) =
      ((η ^ ∑ e : D.ComponentArc o i,
          (if D.InCable m e.1.1 then D.pathTurn m τ e.1 * bitSign (a e.1) else 0) : Rˣ) : R) *
        if (univ : Finset (D.ComponentArc o i)).Nonempty ∧
            ∀ e : D.ComponentArc o i, ¬ D.InCable m e.1.1 then
          loopWeight η 1 else 1 := by
  classical
  by_cases hkept : ∃ e₀ : D.ComponentArc o i, D.InCable m e₀.1.1
  · obtain ⟨e₀, h₀⟩ := hkept
    rw [if_neg (fun h => h.2 e₀ h₀), mul_one,
      ← D.sum_arc_eq_sum_pathTurn o m τ (fun d => bitSign (a d)) e₀ h₀,
      Fintype.sum_eq_single fun e => a (D.nextInCable m (D.edge e.1))]
    · rw [if_pos fun e => ?_]
      dsimp only
      split_ifs with he
      · rw [D.nextInCable_eq_edge m _ (by rw [D.edge_edge]; exact he), D.edge_edge]
      · obtain ⟨t, h1, h2, h3⟩ :=
          D.exists_iterate_nextInCable m h₀ e.1 (e₀.2.2.trans e.2.2.symm)
        obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · exact absurd (h3.symm ▸ h1) he
          · omega⟩
        have hprev : (D.prevArc o e).1 = D.strandStep^[t] (D.nextInCable m (D.edge e.1)) := by
          have h3' := h3.trans (Function.iterate_succ_apply' _ _ _)
          exact (congrArg (fun z => D.edge (D.opp z)) h3').trans (D.edge_opp_strandStep _)
        rw [hprev, D.nextInCable_edge_iterate m h1 h2 (Nat.le_succ t)]
    · exact fun g hg => if_neg fun h => hg (funext (D.strandState_eq o m a g h e₀ h₀))
  · replace hkept : ∀ e : D.ComponentArc o i, ¬ D.InCable m e.1.1 := not_exists.1 hkept
    simp only [hkept, if_false, sum_const_zero, zpow_zero, Units.val_one, one_mul]
    rcases isEmpty_or_nonempty (D.ComponentArc o i) with hE | ⟨⟨e₀⟩⟩
    · simp
    have hne : (fun _ : D.ComponentArc o i => (0 : Fin 2)) ≠ fun _ => 1 := fun h =>
      absurd (congrFun h e₀) (by decide)
    rw [if_pos ⟨univ_nonempty_iff.2 ⟨e₀⟩, fun _ => not_false⟩, Fintype.sum_eq_add _ _ hne]
    · rw [if_pos fun _ => rfl, if_pos fun _ => rfl, ← sum_mul, ← sum_mul,
        D.sum_componentArc o e₀]
      have hd : ∀ e, D.componentOf e = D.componentOf e₀.1 →
          D.componentOf (D.rot e) ≠ D.componentOf e₀.1 := by
        intro e he her
        have hpos : ∀ x, D.componentOf x = D.componentOf e₀.1 → 0 < D.strandMult m x :=
          fun x hx => by rw [strandMult, hx, e₀.2.2]; exact hi
        have hin := (D.inCable_iff_of_pos m (hpos e he)).2 (hpos _ her)
        cases ho : o.out e
        · exact hkept ⟨D.opp e, by rw [o.out_opp, ho]; rfl,
            by rw [componentOf_opp, he, e₀.2.2]⟩ hin
        · exact hkept ⟨e, ho, he.trans e₀.2.2⟩ hin
      rcases D.strandTurn_eq hτ e₀.1 hd with h | h <;>
        simp [h, bitSign, loopWeight, sum_range_succ, add_comm]
    · intro g hg
      refine if_neg fun h => ?_
      have hconst : ∀ e : D.ComponentArc o i, g e = g e₀ := by
        intro e
        rcases (D.componentOf_eq_iff_sameCycle e₀.1 e.1).1 (e₀.2.2.trans e.2.2.symm) with hc | hc
        · obtain ⟨k, hk⟩ := hc.exists_nat_pow_eq
          rw [Perm.coe_pow] at hk
          suffices ∀ k, ∀ e' : D.ComponentArc o i, e'.1 = D.strandStep^[k] e₀.1 → g e' = g e₀ from
            this k e hk.symm
          intro k
          induction k with
          | zero => exact fun e' he' => congrArg g (Subtype.ext he')
          | succ k ih =>
            intro e' he'
            rw [← h e']
            refine ih _ ?_
            change D.edge (D.opp e'.1) = _
            rw [he', Function.iterate_succ_apply', edge_opp_strandStep]
        · obtain ⟨k, hk⟩ := hc.exists_nat_pow_eq
          rw [Perm.coe_pow] at hk
          have h2 := out_iterate_strandStep o e₀.1 k
          rw [show D.strandStep^[k] e₀.1 = D.edge e.1 from hk, o.out_edge, e.2.1, e₀.2.1] at h2
          simp at h2
      rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) (g e₀) with hb | hb
      · exact hg.1 (funext fun e => (hconst e).trans hb)
      · exact hg.2 (funext fun e => (hconst e).trans hb)

end PD

end Diagram
