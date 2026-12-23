/-
The value of the word of a sweep as a sum over the legs of the crossings.
-/
import Canon.Bridge.Proofs.Hennings.SweepState
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Trace

/-!
# The value of a sweep

The evaluation of the sliced word of a sweep of a picture of closed curves is the sum, over all
choices of legs at the crossings, of the products over the curves of a cyclic form on the beads
of the events of each curve, later ones to the left.

## Main results

* `Canon.BeadCalculus.Sweep.Steps.value_eq_sum`: the value of a finished sweep.
* `Canon.BeadCalculus.Sweep.Steps.exists_sliced`: its diagram and its ad-invariant evaluation.
-/

noncomputable section

open Finset

namespace Canon.BeadCalculus.Sweep

open SlicedTangle

variable {n : ℕ} {N : Fin n → ℕ} {C : Type} [Fintype C] [DecidableEq C] {P : Picture N C}
  {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : TensorProduct k H H} {v : H}
  (hv : IsRibbonElement R v)

open Classical in
/-- The choices of legs at the crossings in `D`, the other crossings having the pair `(0, 0)`. -/
def choices (P : Picture N C) (D : Finset C) : Finset (C → H × H) :=
  Fintype.piFinset fun c => if c ∈ D then crossingLegs hv (P.leftOver c) else {(0, 0)}

theorem mem_choices {D : Finset C} {f : C → H × H} :
    f ∈ choices hv P D ↔
      ∀ c, (c ∈ D → f c ∈ crossingLegs hv (P.leftOver c)) ∧ (c ∉ D → f c = (0, 0)) := by
  classical
  simp only [choices, Fintype.mem_piFinset]
  refine forall_congr' fun c => ?_
  by_cases h : c ∈ D <;> simp [h]

/-- One more crossing is chosen by one more sum. -/
theorem sum_choices_insert {D : Finset C} {c : C} (hc : c ∉ D) {M : Type*} [AddCommMonoid M]
    (F : (C → H × H) → M) :
    ∑ f ∈ choices hv P (insert c D), F f =
      ∑ f ∈ choices hv P D, ∑ e ∈ crossingLegs hv (P.leftOver c), F (Function.update f c e) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun f => (Function.update f c (0, 0), f c))
    (fun p => Function.update p.1 c p.2) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_product, mem_choices, mem_insert] at hf ⊢
    refine ⟨fun c' => ⟨fun h => ?_, fun h => ?_⟩, (hf c).1 (.inl rfl)⟩
    · rw [Function.update_of_ne (fun e : c' = c => hc (e ▸ h))]
      exact (hf c').1 (.inr h)
    · by_cases e : c' = c
      · subst e; simp
      · rw [Function.update_of_ne e]
        exact (hf c').2 (by simp [e, h])
  · intro p hp
    simp only [mem_product, mem_choices, mem_insert] at hp ⊢
    intro c'
    by_cases e : c' = c
    · subst e; simp [hp.2]
    · simpa [Function.update_of_ne e, e] using hp.1 c'
  · intro f _
    simp
  · intro p hp
    simp only [mem_product, mem_choices] at hp
    refine Prod.ext ?_ (by simp)
    simp only [Function.update_idem]
    rw [← (hp.1 c).2 hc, Function.update_eq_self]
  · intro f _
    simp

variable {w : List (Slice (Fin n) (NoCoupon (Fin n)))} {L : List (Ev N)} {B : Finset (Ev N)}
  {D : Finset C}

omit [Fintype C] [DecidableEq C] [CommRing k] [HopfAlgebra k H] in
/-- A run sees only the beads of its events. -/
theorem runProd_congr {g g' : Ev N → H} {a : Ev N} : ∀ {m : ℕ},
    (∀ j, 1 ≤ j → j ≤ m → g (succEv^[j] a) = g' (succEv^[j] a)) →
      runProd g a m = runProd g' a m
  | 0, _ => rfl
  | m + 1, h => by
    rw [runProd, runProd, h _ (by omega) le_rfl,
      runProd_congr fun j hj1 hj => h j hj1 (by omega)]

omit [Fintype C] [DecidableEq C] in
/-- The runs of a state see only the beads of the swept events. -/
theorem LineInv.congr {μ : H →ₗ[k] k} {g g' : Ev N → H} {name : Ev N → ℕ} {st : BeadState k H}
    (h : LineInv P L B μ g name st) (hg : ∀ p ∈ B, g p = g' p) :
    LineInv P L B μ g' name st := by
  refine ⟨h.injOn, fun a ha had => ?_, h.up, ?_⟩
  · obtain ⟨m, hm, hmL, hmu, hB, h1, h2, h3⟩ := h.down a ha had
    exact ⟨m, hm, hmL, hmu, hB, h1, h2,
      h3.trans (runProd_congr fun j hj1 hj => hg _ (hB j hj1 hj))⟩
  · rw [h.scalar]
    refine prod_congr rfl fun i hi => ?_
    rw [mem_filter] at hi
    unfold curveValue
    split
    · exact congrArg μ (runProd_congr fun j _ _ => hg _ (hi.2 _ (iterate_succEv_fst _ _)))
    · rfl

omit [Fintype C] [DecidableEq C] in
/-- The direction of the edge after an event on an edge that continues is that of the edge. -/
theorem Picture.up_upper {P : Picture N C} {a a' : Ev N} (hlow : P.lower a' = P.upper a)
    (hu : P.up a' = P.up a) : P.up (P.upper a) = P.up a := by
  cases hau : P.up a
  · simp [Picture.upper, hau]
  · have := hu.trans hau
    simp only [Picture.lower, this, if_true] at hlow
    rw [← hlow, this]

/-- The line of names of a line of edges. -/
abbrev namedLine (P : Picture N C) (name : Ev N → ℕ) (L : List (Ev N)) : NamedLine :=
  L.map fun e => (name e, P.up e)

omit [Fintype C] in
/-- A crossing of a sweep keeps the description of the states. -/
theorem LineInv.cross {μ : H →ₗ[k] k} {A T : List (Ev N)} {a b a' b' : Ev N} {c : C}
    {f : C → H × H} {e : H × H} {name : Ev N → ℕ} {st : BeadState k H}
    (h : LineInv P (A ++ a :: b :: T) B μ (P.value hv f) name st)
    (hnd : (A ++ a :: b :: T).Nodup)
    (ha' : a' ∉ A ++ a :: b :: T) (hb' : b' ∉ A ++ a :: b :: T)
    (hpB : P.upper a ∉ B) (hqB : P.upper b ∉ B) (hpq : P.upper a ≠ P.upper b)
    (hf : ∀ p ∈ B, ∀ o, P.kind p ≠ some (c, o))
    (hka : P.kind (P.upper a) = some (c, P.leftOver c))
    (hkb : P.kind (P.upper b) = some (c, !P.leftOver c))
    (hla : P.lower a' = P.upper a) (hlb : P.lower b' = P.upper b)
    (hua : P.up a' = P.up a) (hub : P.up b' = P.up b)
    (hA : P.upper a' ∉ insert (P.upper a) (insert (P.upper b) B))
    (hB : P.upper b' ∉ insert (P.upper a) (insert (P.upper b) B)) :
    LineInv P (A ++ b' :: a' :: T) (insert (P.upper a) (insert (P.upper b) B)) μ
      (P.value hv (Function.update f c e))
      (Function.update (Function.update name a' (name a)) b' (name b))
      (crossState (P.leftOver c) (name a, P.up a) (name b, P.up b) e st) := by
  set f' := Function.update f c e
  have h1 : LineInv P (A ++ a :: b :: T) B μ (P.value hv f') name st := by
    refine h.congr fun p hp => ?_
    unfold Picture.value
    split
    · rename_i c' o hk
      have : c' ≠ c := fun e' => hf p hp o (e' ▸ hk)
      simp [f', Function.update_of_ne this]
    · rfl
  have hva : P.value hv f' (P.upper a) =
      BeadState.leg (k := k) (P.up a) (if P.leftOver c then e.2 else e.1) := by
    simp [Picture.value, hka, f', Picture.up_upper hla hua]
  have hvb : P.value hv f' (P.upper b) =
      BeadState.leg (k := k) (P.up b) (if P.leftOver c then e.1 else e.2) := by
    simp only [Picture.value, hkb, f', Picture.up_upper hlb hub, Function.update_self]
    cases P.leftOver c <;> rfl
  simp only [List.mem_append, List.mem_cons, not_or] at ha' hb'
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hnd
  have hab' : a' ≠ b' := fun e' => hpq (by rw [← hla, ← hlb, e'])
  simp only [mem_insert, not_or] at hA hB
  rcases Bool.eq_false_or_eq_true (P.leftOver c) with ho | ho
  · have h2 := h1.bead (a := a) (a' := a') (by simp) (by simp; tauto) hla hua hpB
      (by simp; tauto) (L' := A ++ a' :: b :: T) (fun x => by simp; grind)
    have h3 := h2.bead (a := b) (a' := b') (by simp) (by simp; tauto) hlb hub
      (by simp; tauto) (by simp; tauto) (L' := A ++ b' :: a' :: T) (fun x => by simp; grind)
    rw [Finset.insert_comm, hva, hvb] at h3
    rw [Function.update_of_ne (show b ≠ a' by tauto)] at h3
    simpa [crossState, ho] using h3
  · have h2 := h1.bead (a := b) (a' := b') (by simp) (by simp; tauto) hlb hub hqB
      (by simp; tauto) (L' := A ++ a :: b' :: T) (fun x => by simp; grind)
    have h3 := h2.bead (a := a) (a' := a') (by simp) (by simp; tauto) hla hua
      (by simp; tauto) (by simp; tauto) (L' := A ++ b' :: a' :: T) (fun x => by simp; grind)
    rw [hva, hvb, Function.update_of_ne (show a ≠ b' by tauto),
      Function.update_comm (Ne.symm hab')] at h3
    simpa [crossState, ho] using h3

/-- The value of the word so far, followed by any word, is the sum over the chosen legs of the
values of that word from the described states. -/
theorem Steps.exists_states (μ : H →ₗ[k] k) (hμ : ∀ a b : H, μ (a * b) = μ (b * a))
    (hN : ∀ i, 0 < N i) (h : Steps P w L B D) :
    ∃ name : Ev N → ℕ, ∃ st : (C → H × H) → BeadState k H,
      (∀ rest, BeadCalculus.value hv μ (w ++ rest) [] ⟨id, fun _ => 1, 1⟩ =
        ∑ f ∈ choices hv P D, BeadCalculus.value hv μ rest (namedLine P name L) (st f)) ∧
      ∀ f ∈ choices hv P D, LineInv P L B μ (P.value hv f) name (st f) := by
  induction h with
  | nil =>
    refine ⟨fun _ => 0, fun _ => ⟨id, fun _ => 1, 1⟩, fun rest => ?_, fun f _ => ?_⟩
    · have : choices hv P (∅ : Finset C) = {fun _ => (0, 0)} := by
        ext f
        simp [mem_choices, funext_iff]
      simp [this, namedLine]
    · refine ⟨by simp, by simp, by simp, ?_⟩
      have : (univ.filter fun i => ∀ e : Ev N, e.1 = i → e ∈ (∅ : Finset (Ev N))) = ∅ := by
        refine filter_eq_empty_iff.2 fun i _ hi => ?_
        exact absurd (hi ⟨i, ⟨0, hN i⟩⟩ rfl) (by simp)
      rw [this, prod_empty]
  | @cross w A T B D a b a' b' c h hpB hqB hpq hc hka hkb hla hlb hua hub hA hB ih =>
    obtain ⟨name, st, hval, hinv⟩ := ih
    obtain ⟨hnd, hiff⟩ := h.nodup_and_mem_line_iff
    have ha' : a' ∉ A ++ a :: b :: T := fun hm => hpB (hla ▸ ((hiff a').1 hm).1)
    have hb' : b' ∉ A ++ a :: b :: T := fun hm => hqB (hlb ▸ ((hiff b').1 hm).1)
    have hab' : a' ≠ b' := fun e' => hpq (by rw [← hla, ← hlb, e'])
    set name' := Function.update (Function.update name a' (name a)) b' (name b) with hname
    have hline : namedLine P name' (A ++ b' :: a' :: T) =
        namedLine P name A ++ (name b, P.up b) :: (name a, P.up a) :: namedLine P name T := by
      simp only [List.mem_append, List.mem_cons, not_or] at ha' hb'
      have hkeep : ∀ e ∈ A ++ T, (name' e, P.up e) = (name e, P.up e) := fun e he => by
        rw [List.mem_append] at he
        rw [hname, Function.update_of_ne, Function.update_of_ne] <;> rintro rfl <;> tauto
      simp only [namedLine, List.map_append, List.map_cons]
      congr 1
      · exact List.map_congr_left fun e he => hkeep e (by simp [he])
      congr 1
      · simp [hname, hub]
      congr 1
      · simp [hname, hua, Function.update_of_ne hab']
      · exact List.map_congr_left fun e he => hkeep e (by simp [he])
    refine ⟨name', fun f => crossState (P.leftOver c) (name a, P.up a) (name b, P.up b) (f c)
        (st (Function.update f c (0, 0))), fun rest => ?_, fun f hf => ?_⟩
    · rw [List.append_assoc, List.singleton_append, hval, sum_choices_insert hv hc]
      refine sum_congr rfl fun f hf => ?_
      rw [show namedLine P name (A ++ a :: b :: T) = namedLine P name A ++
        (name a, P.up a) :: (name b, P.up b) :: namedLine P name T by simp [namedLine],
        value_crossing hv μ _ _ _ _ (by simp)]
      refine sum_congr rfl fun e _ => ?_
      rw [hline]
      simp only [Function.update_self, Function.update_idem]
      rw [← ((mem_choices hv).1 hf c).2 hc, Function.update_eq_self]
    · have hf0 : Function.update f c (0, 0) ∈ choices hv P D := by
        rw [mem_choices] at hf ⊢
        intro c'
        by_cases e : c' = c
        · subst e; simp [hc]
        · simpa [Function.update_of_ne e, e] using hf c'
      have := (hinv _ hf0).cross hv hnd ha' hb' hpB hqB hpq
        (fun p hp o hk => hc (h.mem_of_kind hp hk)) hka hkb hla hlb hua hub hA hB (e := f c)
      simpa using this
  | @cup w A T B D a b h hpB hb hu hk htu hA hB ih =>
    obtain ⟨name, st, hval, hinv⟩ := ih
    obtain ⟨hnd, hiff⟩ := h.nodup_and_mem_line_iff
    have haL : a ∉ A ++ T := fun hm => hpB ((hiff a).1 hm).1
    have hbL : b ∉ A ++ T := fun hm => hpB (hb ▸ ((hiff b).1 hm).1)
    have hab : a ≠ b := fun e => by rw [e] at hu; cases hq : P.up b <;> simp [hq] at hu
    set F := freshName (namedLine P name (A ++ T)) with hF
    have hfresh : ∀ e ∈ A ++ T, name e ≠ F ∧ name e ≠ F + 1 := fun e he => by
      have := lt_freshName (L := namedLine P name (A ++ T)) (p := (name e, P.up e))
        (List.mem_map.2 ⟨e, he, rfl⟩)
      simp only at this
      omega
    set name' := Function.update (Function.update name a F) b (F + 1) with hname
    have hline : namedLine P name' (A ++ a :: b :: T) =
        namedLine P name A ++ (F, P.up a) :: (F + 1, !P.up a) :: namedLine P name T := by
      have hkeep : ∀ e ∈ A ++ T, (name' e, P.up e) = (name e, P.up e) := fun e he => by
        rw [hname, Function.update_of_ne, Function.update_of_ne] <;> rintro rfl
        exacts [haL he, hbL he]
      simp only [namedLine, List.map_append, List.map_cons]
      congr 1
      · exact List.map_congr_left fun e he => hkeep e (by simp [he])
      congr 1
      · simp [hname, Function.update_of_ne hab]
      congr 1
      · simp [hname, hu]
      · exact List.map_congr_left fun e he => hkeep e (by simp [he])
    refine ⟨name', fun f => cupState hv (P.up a) F (F + 1) (st f), fun rest => ?_, fun f hf => ?_⟩
    · rw [List.append_assoc, List.singleton_append, hval]
      refine sum_congr rfl fun f _ => ?_
      rw [hline]
      have hlen : (namedLine P name A).length = (A.map P.ty).length := by simp
      simp [BeadCalculus.value, namedLine, Picture.ty, hF]
    · have hg : P.value hv f (P.lower a) = cupValue hv (P.up a) := by
        simp [Picture.value, hk, htu, turnValue_cup]
      have hfst : P.lower b = P.lower a := hb
      cases hua : P.up a
      · rw [hua] at hu hg
        have := (hinv f hf).cup (u := b) (d := a) (by simpa using hu) hua hb.symm (hb ▸ hpB)
          (hb ▸ hB) hbL haL (L' := A ++ a :: b :: T) (fun x => by simp; grind)
          (x := F + 1) (y := F) (fun e he => (hfresh e he).2) (fun e he => (hfresh e he).1)
          (by omega)
        rw [Function.update_comm (Ne.symm hab), hb, hg] at this
        simpa [cupState] using this
      · rw [hua] at hu hg
        have := (hinv f hf).cup (u := a) (d := b) hua (by simpa using hu) hb hpB hA haL hbL
          (L' := A ++ a :: b :: T) (fun x => by simp; grind)
          (x := F) (y := F + 1) (fun e he => (hfresh e he).1) (fun e he => (hfresh e he).2)
          (by omega)
        rw [hg] at this
        simpa [cupState] using this
  | @cap w A T B D a b h hpB hb hu hk htu ih =>
    obtain ⟨name, st, hval, hinv⟩ := ih
    obtain ⟨hnd, hiff⟩ := h.nodup_and_mem_line_iff
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hnd
    refine ⟨name, fun f => capState hv μ (name a, P.up a) (name b, P.up b) (st f),
      fun rest => ?_, fun f hf => ?_⟩
    · rw [List.append_assoc, List.singleton_append, hval]
      refine sum_congr rfl fun f _ => ?_
      rw [show namedLine P name (A ++ a :: b :: T) = namedLine P name A ++
        (name a, P.up a) :: (name b, P.up b) :: namedLine P name T by simp [namedLine],
        value_cap hv μ _ _ (by simp) (by simp [hu])]
      simp [namedLine]
    · have hg : P.value hv f (P.upper a) = capValue hv (P.up a) := by
        simp [Picture.value, hk, htu, turnValue_cap]
      cases hua : P.up a
      · rw [hua] at hu hg
        have := (hinv f hf).join hμ (u := b) (d := a) (by simp) (by simp) (by simpa using hu) hua
          hb.symm (hb ▸ hpB) (fun e he => ((hiff e).1 he).2) (L' := A ++ T)
          (fun x => by simp; grind)
        rw [hb, hg] at this
        simpa [capState] using this
      · rw [hua] at hu hg
        have := (hinv f hf).join hμ (u := a) (d := b) (by simp) (by simp) hua (by simpa using hu)
          hb hpB (fun e he => ((hiff e).1 he).2) (L' := A ++ T) (fun x => by simp; grind)
        rw [hg] at this
        simpa [capState] using this

/-- The value of a sweep of all events is the sum over the legs at all crossings of the products
of the values of the curves. -/
theorem Steps.value_eq_sum (μ : H →ₗ[k] k) (hμ : ∀ a b : H, μ (a * b) = μ (b * a))
    (hN : ∀ i, 0 < N i) (h : Steps P w [] univ univ) :
    BeadCalculus.value hv μ w [] ⟨id, fun _ => 1, 1⟩ =
      ∑ f ∈ Fintype.piFinset (fun c => crossingLegs hv (P.leftOver c)),
        ∏ i, curveValue μ (P.value hv f) i := by
  obtain ⟨name, st, hval, hinv⟩ := h.exists_states hv μ hμ hN
  have := hval []
  simp only [List.append_nil] at this
  rw [this]
  have hc : choices hv P univ = Fintype.piFinset (fun c => crossingLegs hv (P.leftOver c)) := by
    ext f
    simp [mem_choices]
  rw [hc] at hinv ⊢
  refine sum_congr rfl fun f hf => ?_
  simp only [BeadCalculus.value]
  rw [(hinv f hf).scalar]
  simp

/-- A sweep of all events gives a closed sliced diagram whose ad-invariant evaluation is the sum
over the legs at all crossings of the products of the values of the curves. -/
theorem Steps.exists_sliced {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ) (hN : ∀ i, 0 < N i)
    (h : Steps P w [] univ univ) :
    ∃ d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] [], d.slices = w ∧
      adInvariantEvaluation hv χ hχ d =
        ∑ f ∈ Fintype.piFinset (fun c => crossingLegs hv (P.leftOver c)),
          ∏ i, curveValue
            (χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv)))
            (P.value hv f) i := by
  refine ⟨⟨w, h.isPath⟩, rfl, ?_⟩
  rw [← value_eq_adInvariantEvaluation hv hχ]
  exact h.value_eq_sum hv _ (circleFunctional_cyclic hv hχ) hN

end Canon.BeadCalculus.Sweep

end
