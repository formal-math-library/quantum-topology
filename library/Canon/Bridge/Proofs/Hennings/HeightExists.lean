/-
The events of the height of a link in general position exist in every window of one period.
-/
import Canon.Bridge.Proofs.Hennings.HeightEvents
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort

/-!
# Windows of events

In a window `(r, r + 1]` of parameters a component has finitely many events of the height when
it has finitely many double points there: its non-degenerate critical points are isolated. It
has at least one by periodicity.

## Main results

* `Canon.Link.IsHeightGeneric.finite_critical`: the critical points of the height in a window.
* `Canon.Link.exists_heightEvents`: the events numbered in increasing order in given windows.
* `Canon.Link.HeightEvents.next_predEv_eq`: the end of the edge before an event in a window.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

open BeadCalculus.Sweep

namespace Link

variable {K : Link}

/-- Non-degenerate critical points of the height are finite in a compact interval. -/
theorem IsHeightGeneric.finite_critical (hK : K.IsHeightGeneric) (i : Fin K.numComponents)
    (a b : ℝ) : {u ∈ Icc a b | deriv (K.ordinate i) u = 0}.Finite := by
  have hiso : ∀ x ∈ Icc a b, ∃ U ∈ 𝓝 x,
      ({u ∈ Icc a b | deriv (K.ordinate i) u = 0} ∩ U).Subsingleton := by
    intro x _
    by_cases hx : deriv (K.ordinate i) x = 0
    · have hd : HasDerivAt (deriv (K.ordinate i)) (deriv (deriv (K.ordinate i)) x) x :=
        ((contDiff_infty_iff_deriv.mp (K.contDiff_coord i 1)).2.differentiable (by simp)
          x).hasDerivAt
      refine ⟨{u | u ≠ x → deriv (K.ordinate i) u ≠ 0},
        eventually_nhdsWithin_iff.1 (hd.eventually_ne (hK.second_ne_zero i x hx)),
        fun u hu v hv => ?_⟩
      have e : ∀ w ∈ {u ∈ Icc a b | deriv (K.ordinate i) u = 0} ∩
          {u | u ≠ x → deriv (K.ordinate i) u ≠ 0}, w = x := fun w hw =>
        by_contra fun h => hw.2 h hw.1.2
      rw [e u hu, e v hv]
    · exact ⟨{u | deriv (K.ordinate i) u ≠ 0},
        (isOpen_ne.preimage (K.continuous_deriv_ordinate i)).mem_nhds hx,
        fun u hu => absurd hu.1.2 hu.2⟩
  choose! U hU hsub using hiso
  obtain ⟨t, ht, hcover⟩ := isCompact_Icc.elim_nhds_subcover U hU
  refine ((t.finite_toSet).biUnion fun x hx => (hsub x (ht x hx)).finite).subset fun u hu => ?_
  obtain ⟨x, hx, hux⟩ := mem_iUnion₂.1 (hcover hu.1)
  exact mem_iUnion₂.2 ⟨x, hx, hu, hux⟩

/-- A component has a critical point of the height in every period. -/
theorem exists_critical (i : Fin K.numComponents) (r : ℝ) :
    ∃ u ∈ Ioc r (r + 1), deriv (K.ordinate i) u = 0 := by
  obtain ⟨u, hu, h⟩ := exists_deriv_eq_zero (by linarith : r < r + 1)
    (K.continuous_ordinate i).continuousOn (by simpa using (K.ordinate_add_int i r 1).symm)
  exact ⟨u, Ioo_subset_Ioc_self hu, h⟩

/-- The events in given windows of one period, numbered in increasing order, when there are
finitely many double points in each window. -/
theorem exists_heightEvents (hK : K.IsHeightGeneric) (r : Fin K.numComponents → ℝ)
    (hfin : ∀ i, {u ∈ Ioc (r i) (r i + 1) | K.IsDoublePoint (i, u)}.Finite) :
    ∃ (N : Fin K.numComponents → ℕ) (E : K.HeightEvents N), (∀ i, 0 < N i) ∧
      (∀ i, StrictMono fun q => E.time ⟨i, q⟩) ∧
      ∀ e : Ev N, E.time e ∈ Ioc (r e.1) (r e.1 + 1) := by
  classical
  have hfin' : ∀ i, {u ∈ Ioc (r i) (r i + 1) | K.IsHeightEvent (i, u)}.Finite := fun i =>
    ((hfin i).union (hK.finite_critical i (r i) (r i + 1))).subset fun u hu =>
      hu.2.imp (fun h => ⟨hu.1, h⟩) fun h => ⟨Ioc_subset_Icc_self hu.1, h⟩
  let s : Fin K.numComponents → Finset ℝ := fun i => (hfin' i).toFinset
  set N : Fin K.numComponents → ℕ := fun i => (s i).card
  set time : Ev N → ℝ := fun e => (s e.1).orderEmbOfFin rfl e.2
  have hmem : ∀ e, time e ∈ Ioc (r e.1) (r e.1 + 1) ∧ K.IsHeightEvent (e.1, time e) := fun e => by
    have h := (s e.1).orderEmbOfFin_mem rfl e.2
    exact (hfin' e.1).mem_toFinset.1 h
  have hex : ∀ i u, u ∈ Ioc (r i) (r i + 1) → K.IsHeightEvent (i, u) →
      ∃ q, time ⟨i, q⟩ = u := fun i u hu h => by
    have hu' : u ∈ Set.range ((s i).orderEmbOfFin (rfl : _ = N i)) := by
      rw [(s i).range_orderEmbOfFin, Finset.mem_coe]
      exact (hfin' i).mem_toFinset.2 ⟨hu, h⟩
    exact hu'
  have hmono : ∀ i, StrictMono fun q => time ⟨i, q⟩ := fun i =>
    ((s i).orderEmbOfFin rfl).strictMono
  have hN : ∀ i, 0 < N i := fun i => by
    obtain ⟨u, hu, h⟩ := exists_critical (K := K) i (r i)
    obtain ⟨q, -⟩ := hex i u hu (.inr h)
    exact q.pos
  set next : Ev N → ℝ := fun e =>
    if h : e.2.val + 1 < N e.1 then time ⟨e.1, ⟨e.2.val + 1, h⟩⟩
    else time ⟨e.1, ⟨0, hN e.1⟩⟩ + 1 with hnext
  refine ⟨N,
    { time := time
      next := next
      lt_next := fun e => ?_
      next_eq := fun e => ?_
      isEvent := fun e => (hmem e).2
      not_isEvent := fun e u hu h => ?_
      exists_time := fun i u h => ?_
      time_inj := fun e e' hee h => ?_ }, hN, hmono, fun e => (hmem e).1⟩
  · obtain ⟨i, q⟩ := e
    simp only [hnext]
    split
    · exact hmono i (Fin.lt_def.2 (Nat.lt_succ_self _))
    · exact (hmem ⟨i, q⟩).1.2.trans_lt (by linarith [(hmem ⟨i, ⟨0, hN i⟩⟩).1.1])
  · obtain ⟨i, q⟩ := e
    obtain ⟨M, hM⟩ : ∃ M, N i = M + 1 := ⟨N i - 1, by have := hN i; omega⟩
    have hval : (finRotate (N i) q).val = (q.val + 1) % N i := by
      have key : ∀ {K' : ℕ} (_ : K' = M + 1) (y : Fin K'),
          (finRotate K' y).val = (y.val + 1) % K' := by
        rintro K' rfl y
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      exact key hM q
    simp only [hnext]
    split
    next hq =>
      refine ⟨0, ?_⟩
      rw [Int.cast_zero, add_zero]
      exact congrArg time (congrArg (Sigma.mk i) (Fin.ext (by
        rw [hval, Nat.mod_eq_of_lt hq])))
    next hq =>
      refine ⟨1, ?_⟩
      rw [Int.cast_one]
      congr 1
      exact congrArg time (congrArg (Sigma.mk i) (Fin.ext (by
        rw [hval, show q.val + 1 = N i by omega, Nat.mod_self])))
  · obtain ⟨i, q⟩ := e
    simp only [hnext] at hu
    -- bring `u` into the window
    by_cases hwin : u ≤ r i + 1
    · obtain ⟨q', hq'⟩ := hex i u ⟨(hmem ⟨i, q⟩).1.1.trans hu.1, hwin⟩ h
      have h1 : q < q' := (hmono i).lt_iff_lt.1 (show time ⟨i, q⟩ < time ⟨i, q'⟩ by
        rw [hq']; exact hu.1)
      have h2 := hu.2
      rw [← hq'] at h2
      split at h2
      next hq =>
        have := (hmono i).lt_iff_lt.1 (show time ⟨i, q'⟩ < time ⟨i, ⟨q.val + 1, hq⟩⟩ from h2)
        simp only [Fin.lt_def] at this h1
        omega
      next hq =>
        have := q'.isLt
        simp only [Fin.lt_def] at h1
        omega
    · have hwin' : r i + 1 < u := not_le.1 hwin
      by_cases hq : q.val + 1 < N i
      · rw [dif_pos hq] at hu
        linarith [hu.2, (hmem ⟨i, ⟨q.val + 1, hq⟩⟩).1.2]
      · rw [dif_neg hq] at hu
        have hu' : u + ((-1 : ℤ) : ℝ) ∈ Ioc (r i) (r i + 1) :=
          ⟨by push_cast; linarith, by push_cast; linarith [hu.2, (hmem ⟨i, ⟨0, hN i⟩⟩).1.2]⟩
        obtain ⟨q', hq'⟩ := hex i _ hu' ((K.isHeightEvent_add_int i u (-1)).2 h)
        have h0 : (⟨0, hN i⟩ : Fin (N i)) ≤ q' := Fin.le_def.2 (Nat.zero_le _)
        have h3 : time ⟨i, ⟨0, hN i⟩⟩ ≤ time ⟨i, q'⟩ := (hmono i).monotone h0
        rw [hq'] at h3
        push_cast at h3
        linarith [hu.2]
  · set z : ℤ := ⌈u - r i⌉ - 1 with hz
    have h1 := Int.le_ceil (u - r i)
    have h2 := Int.ceil_lt_add_one (u - r i)
    have hu' : u + ((-z : ℤ) : ℝ) ∈ Ioc (r i) (r i + 1) := by
      rw [hz]
      push_cast
      constructor <;> linarith
    obtain ⟨q, hq⟩ := hex i _ hu' ((K.isHeightEvent_add_int i u (-z)).2 h)
    exact ⟨⟨i, q⟩, rfl, z, by rw [hq]; push_cast; ring⟩
  · obtain ⟨i, q⟩ := e
    obtain ⟨i', q'⟩ := e'
    obtain rfl : i = i' := hee
    obtain ⟨z, hz⟩ := h
    have h1 := (hmem ⟨i, q⟩).1
    have h2 := (hmem ⟨i, q'⟩).1
    have hz1 : (-1 : ℝ) < z ∧ (z : ℝ) < 1 :=
      ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have hz0 : z = 0 := by
      have ha : (-1 : ℤ) < z := by exact_mod_cast hz1.1
      have hb : z < (1 : ℤ) := by exact_mod_cast hz1.2
      omega
    rw [hz0, Int.cast_zero, add_zero] at hz
    rw [(hmono i).injective hz]

namespace HeightEvents

variable {N : Fin K.numComponents → ℕ} (E : K.HeightEvents N)

/-- In a window, the edge before an event other than the first ends exactly at it; the edge before
the first ends one period later. -/
theorem next_predEv_eq {r : Fin K.numComponents → ℝ}
    (hmono : ∀ i, StrictMono fun q => E.time ⟨i, q⟩)
    (hwin : ∀ e : Ev N, E.time e ∈ Ioc (r e.1) (r e.1 + 1)) (i : Fin K.numComponents)
    (q : Fin (N i)) :
    E.next ⟨i, (finRotate _).symm q⟩ = E.time ⟨i, q⟩ + if q.val = 0 then 1 else 0 := by
  set p : Ev N := ⟨i, (finRotate _).symm q⟩ with hp
  obtain ⟨z, hz⟩ := E.next_eq p
  have hsucc : succEv p = ⟨i, q⟩ := congrArg (Sigma.mk i) (Equiv.apply_symm_apply _ _)
  rw [hsucc] at hz
  obtain ⟨M, hM⟩ : ∃ M, N i = M + 1 := ⟨N i - 1, by have := q.pos; omega⟩
  have hval : ((finRotate _).symm q : Fin (N i)).val =
      if q.val = 0 then N i - 1 else q.val - 1 := by
    have key : ∀ {K' : ℕ} (_ : K' = M + 1) (y : Fin K'),
        ((finRotate K').symm y).val = if y.val = 0 then K' - 1 else y.val - 1 := by
      rintro K' rfl y
      have h : ∀ x : Fin (M + 1), finRotate (M + 1) x = y → x.val =
          if y.val = 0 then M + 1 - 1 else y.val - 1 := by
        rintro x rfl
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        by_cases hx : x.val + 1 = M + 1
        · simp [hx]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          simp
      exact h _ (Equiv.apply_symm_apply _ _)
    exact key hM q
  have h1 := hwin p
  have h2 := hwin ⟨i, q⟩
  have hlt : E.time p < E.time ⟨i, q⟩ + z := hz ▸ E.lt_next p
  split
  next h0 =>
    have hge : E.time ⟨i, q⟩ ≤ E.time p :=
      (hmono i).monotone (Fin.le_def.2 (by rw [h0]; exact Nat.zero_le _))
    have hz0 : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℝ) < z by linarith)
    by_cases hz1 : z = 1
    · rw [hz, hz1]
      norm_num
    · have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast (show (2 : ℤ) ≤ z by omega)
      refine absurd ((K.isHeightEvent_add_int i (E.time ⟨i, q⟩) 1).2 (E.isEvent ⟨i, q⟩))
        (E.not_isEvent p _ ⟨?_, ?_⟩)
      · push_cast
        linarith [h1.2, h2.1]
      · rw [hz]
        push_cast
        linarith
  next h0 =>
    have hlt' : E.time p < E.time ⟨i, q⟩ := hmono i (Fin.lt_def.2 (by
      show ((finRotate _).symm q : Fin (N i)).val < q.val
      rw [hval, if_neg h0]
      omega))
    rw [add_zero]
    have hle : E.next p ≤ E.time ⟨i, q⟩ := by
      by_contra h
      exact E.not_isEvent p _ ⟨hlt', not_le.1 h⟩ (E.isEvent ⟨i, q⟩)
    have hz0 : z ≤ 0 := by exact_mod_cast (show (z : ℝ) ≤ 0 by linarith)
    by_cases hz1 : z = 0
    · rw [hz, hz1]
      simp
    · have hz2 : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      linarith [h1.1, h2.2]

end HeightEvents

end Link

end Canon

end
