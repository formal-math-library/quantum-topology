import Canon.Lemmas.BMW.MarkovModel.HeckeCorner
import Canon.Lemmas.BMW.MarkovModel.GenStep

/-!
# The inductive step of the walk projections

A system of walk projections up to `m + 1` extends to one up to `m + 2`: the idempotent of a walk
prolonged by a neighbour reached at `m` is the range idempotent of the frame of the ideal of the
basic construction, and that of a walk prolonged by another neighbour the spectral idempotent of
the last Jucys–Murphy element in the Hecke part.

## Main results

* `BMW.MarkovModel.System.exists_succ`: the step.
-/

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  {M : MarkovModel r q B} {Γ : WalkGraph r q} {m : ℕ} {S : M.System Γ (m + 1)}
  (F : M.IdealFrame S)

namespace IdealFrame

/-- The range idempotents belong to the level of `m + 2` strands. -/
theorem range_mem (hx : loop r q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a) (ν : Γ.V) :
    F.range t ν ∈ M.level (m + 2) :=
  M.sandwich_le m (F.range_mem_sandwich hx t ν)

/-- The ideal and the Hecke part are separated. -/
theorem range_mul_mul_upper (hx : loop r q ≠ 0) {a a' : Γ.V} (t : Γ.Walk (m + 1) a)
    (t' : Γ.Walk (m + 1) a') (ν b : Γ.V) {c : B} (hc : c ∈ M.level (m + 2)) :
    F.range t ν * c * F.upper t' b = 0 := by
  rw [← F.hecke_mul_upper hx t' b, ← mul_assoc,
    ← (F.commute_hecke hx (mul_mem (F.range_mem hx t ν) hc)).eq, ← mul_assoc F.hecke,
    F.hecke_mul_of_mem (F.range_mem_sandwich hx t ν)]
  simp

/-- The same on the other side. -/
theorem upper_mul_mul_range (hx : loop r q ≠ 0) {a a' : Γ.V} (t : Γ.Walk (m + 1) a)
    (t' : Γ.Walk (m + 1) a') (b ν : Γ.V) {c : B} (hc : c ∈ M.level (m + 2)) :
    F.upper t b * c * F.range t' ν = 0 := by
  rw [← F.upper_mul_hecke hx t b, mul_assoc _ F.hecke c, (F.commute_hecke hx hc).eq, mul_assoc,
    mul_assoc c, F.hecke_mul_of_mem (F.range_mem_sandwich hx t' ν), mul_zero, mul_zero]

/-- The corners between range idempotents. -/
theorem range_corner_mem (hx : loop r q ≠ 0) {a a' ν ν' : Γ.V} (t : Γ.Walk (m + 1) a)
    (t' : Γ.Walk (m + 1) a') (hν : ν ∈ lowNbr Γ m a) (hν' : ν' ∈ lowNbr Γ m a') {c : B}
    (hc : c ∈ M.level (m + 2)) :
    F.range t ν * c * F.range t' ν' ∈
      Submodule.span ℂ {W | ν = ν' ∧ W = F.Y t ν * F.Y' t' ν'} := by
  have e : F.range t ν * c * F.range t' ν' =
      F.range t ν * (S.P t * (c * F.range t' ν') * S.P t') * F.range t' ν' := by
    simp only [← mul_assoc, F.range_mul_P]
    rw [mul_assoc _ (S.P t') _, F.P_mul_range, mul_assoc _ (F.range t' ν') (F.range t' ν'),
      F.range_mul_self t' hν']
  rw [e]
  have h := F.span _ (M.mul_mem_sandwich hx hc (F.range_mem_sandwich hx t' ν')) t t'
  generalize S.P t * (c * F.range t' ν') * S.P t' = Z at h ⊢
  induction h using Submodule.span_induction with
  | mem W hW =>
    obtain ⟨μ, -, -, -, rfl⟩ := hW
    rcases eq_or_ne ν μ with rfl | h1
    swap
    · rw [← mul_assoc (F.range t ν), F.range_mul_Y_ne t t (Or.inr h1)]
      simp
    rcases eq_or_ne ν' ν with rfl | h2
    swap
    · have e : F.Y' t' ν * F.range t' ν' = 0 := F.Y'_mul_range_ne t' t' (Or.inr h2.symm)
      simp only [mul_assoc]
      rw [e]
      simp
    have e : F.Y' t' ν' * F.range t' ν' = F.Y' t' ν' := F.Y'_mul_range t' hν'
    rw [← mul_assoc (F.range t ν'), F.range_mul_Y t hν, mul_assoc, e]
    exact Submodule.subset_span ⟨rfl, rfl⟩
  | zero => rw [mul_zero, zero_mul]; exact zero_mem _
  | add W W' _ _ hW hW' => rw [mul_add, add_mul]; exact add_mem hW hW'
  | smul l W _ hW => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ l hW

/-- A range idempotent is minimal. -/
theorem exists_eq_smul_range (hx : loop r q ≠ 0) {a ν : Γ.V} (t : Γ.Walk (m + 1) a)
    (hν : ν ∈ lowNbr Γ m a) {c : B} (hc : c ∈ M.level (m + 2)) :
    ∃ l : ℂ, F.range t ν * c * F.range t ν = l • F.range t ν := by
  have h := F.range_corner_mem hx t t hν hν hc
  refine (Submodule.mem_span_singleton.mp (Submodule.span_mono ?_ h)).imp fun _ e => e.symm
  rintro W ⟨-, rfl⟩
  rfl

/-- The range idempotents of one vertex are equivalent. -/
theorem range_corner_eq {a a' ν : Γ.V} (t : Γ.Walk (m + 1) a) (t' : Γ.Walk (m + 1) a')
    (hν : ν ∈ lowNbr Γ m a) (hν' : ν ∈ lowNbr Γ m a') :
    ∃ U ∈ M.level (m + 2), ∃ U' ∈ M.level (m + 2), U * U' = F.range t ν ∧
      U' * U = F.range t' ν ∧ F.range t ν * U = U ∧ U * F.range t' ν = U ∧
      F.range t' ν * U' = U' ∧ U' * F.range t ν = U' := by
  obtain ⟨h1, h2⟩ := mem_lowNbr.mp hν
  obtain ⟨h1', -⟩ := mem_lowNbr.mp hν'
  have hY : ∀ {b : Γ.V} (s : Γ.Walk (m + 1) b),
      F.Y s ν ∈ M.level (m + 2) ∧ F.Y' s ν ∈ M.level (m + 2) := fun s =>
    ⟨M.sandwich_le m (F.Y_mem s ν), M.sandwich_le m (F.Y'_mem s ν)⟩
  refine ⟨F.Y t ν * F.Y' t' ν, mul_mem (hY t).1 (hY t').2,
    F.Y t' ν * F.Y' t ν, mul_mem (hY t').1 (hY t).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc (F.Y' t' ν), F.Y'_mul_Y t' ν h1' h2, ← mul_assoc, F.Y_mul_proj]
    rfl
  · rw [mul_assoc, ← mul_assoc (F.Y' t ν), F.Y'_mul_Y t ν h1 h2, ← mul_assoc, F.Y_mul_proj]
    rfl
  · rw [← mul_assoc, F.range_mul_Y t hν]
  · rw [mul_assoc, F.Y'_mul_range t' hν']
  · rw [← mul_assoc, F.range_mul_Y t' hν']
  · rw [mul_assoc, F.Y'_mul_range t hν]

open Classical in
/-- The new idempotent of a walk and a neighbour of its end point. -/
noncomputable def next {a : Γ.V} (t : Γ.Walk (m + 1) a) (b : Γ.V) : B :=
  if Γ.Reach m b then F.range t b else F.upper t b

/-- A step to a neighbour reached at `m` takes the range idempotent. -/
theorem next_low {a b : Γ.V} (t : Γ.Walk (m + 1) a) (h : Γ.Reach m b) :
    F.next t b = F.range t b :=
  if_pos h

/-- A step to a neighbour not reached at `m` takes the upper idempotent. -/
theorem next_up {a b : Γ.V} (t : Γ.Walk (m + 1) a) (h : ¬Γ.Reach m b) :
    F.next t b = F.upper t b :=
  if_neg h

/-- The new idempotents of one walk add up to its idempotent. -/
theorem sum_next (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a) :
    ∑ b ∈ (Γ.nbr a).attach, F.next t b.1 = S.P t := by
  rw [Finset.sum_attach (Γ.nbr a) (F.next t), ← sum_lowNbr_add_sum_upNbr (m := m),
    Finset.sum_congr rfl fun b hb => F.next_low t (mem_lowNbr.mp hb).2,
    Finset.sum_congr rfl fun b hb => F.next_up t (mem_upNbr.mp hb).2, ← F.unit_mul_P,
    F.sum_upper hx hη, hecke, sub_mul, one_mul, add_sub_cancel]

/-- The idempotent of the walk lies above the new idempotents. -/
theorem P_mul_next (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a)
    (b : Γ.V) : S.P t * F.next t b = F.next t b := by
  unfold next
  split_ifs
  exacts [F.P_mul_range t b, F.P_mul_upper hx hη t b]

/-- The Jucys–Murphy element of the step acts on a new idempotent by its eigenvalue. -/
theorem L_mul_next (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a b : Γ.V} (t : Γ.Walk (m + 1) a)
    (hb : b ∈ Γ.nbr a) :
    (M.L (m + 1) : B) * F.next t b = Γ.val a b • F.next t b := by
  by_cases h : Γ.Reach m b
  · rw [F.next_low t h, range, ← mul_assoc, F.L_mul_Y t b hb h, smul_mul_assoc]
  · rw [F.next_up t h]
    exact F.L_mul_upper hx hη t (mem_upNbr.mpr ⟨hb, h⟩)

/-- The idempotents of all lengths after the step. -/
noncomputable def nextP : ∀ {k : ℕ} {a : Γ.V}, Γ.Walk k a → B
  | _, _, .cons (n := k) t b h =>
    if hk : k = m + 1 then F.next (hk ▸ t) b else S.P (.cons t b h)
  | _, _, .nil => S.P .nil

/-- The new system sends a prolonged walk to the idempotent of its last step. -/
theorem nextP_cons {a : Γ.V} (t : Γ.Walk (m + 1) a) (b : Γ.V) (h : b ∈ Γ.nbr a) :
    F.nextP (.cons t b h) = F.next t b := by
  simp [nextP]

/-- On walks of length at most `m + 1` the new system is the old one. -/
theorem nextP_of_le {k : ℕ} {a : Γ.V} (t : Γ.Walk k a) (hk : k ≤ m + 1) : F.nextP t = S.P t := by
  cases t with
  | nil => rfl
  | @cons k _ t b h => simp only [nextP, dif_neg (show ¬k = m + 1 by omega)]

include F in
/-- **The step.** -/
theorem exists_system_succ (hx : loop r q ≠ 0) (hη : eta q ≠ 0) :
    ∃ S' : M.System Γ (m + 2), ∀ (k : ℕ) (a : Γ.V) (t : Γ.Walk k a),
      S'.P t = F.nextP t := by
  have hle : ∀ {k}, k ≤ m + 2 → k ≤ m + 1 ∨ k = m + 1 + 1 := fun h => by omega
  have hlow : ∀ {a b : Γ.V}, b ∈ Γ.nbr a → Γ.Reach m b → b ∈ lowNbr Γ m a := fun h h' =>
    mem_lowNbr.mpr ⟨h, h'⟩
  have hup : ∀ {a b : Γ.V}, b ∈ Γ.nbr a → ¬Γ.Reach m b → b ∈ upNbr Γ m a := fun h h' =>
    mem_upNbr.mpr ⟨h, h'⟩
  refine ⟨{
    P := F.nextP
    mem := ?_
    mul_self := ?_
    orth := ?_
    sum_P := ?_
    sum_cons := ?_
    tr_P := ?_
    L_cons := ?_
    corner_ne := ?_
    exists_eq_smul_P := ?_
    corner_eq := ?_
    cond_gen := ?_ }, fun _ _ _ => rfl⟩
  · intro k b t hk
    rcases hle hk with hk' | rfl
    · rw [F.nextP_of_le t hk']
      exact S.mem t hk'
    cases t with
    | @cons _ a t _ h =>
    rw [F.nextP_cons]
    by_cases hb : Γ.Reach m b
    · exact F.next_low t hb ▸ F.range_mem hx t b
    · exact F.next_up t hb ▸ F.upper_mem hx t b
  · intro k b t hk
    rcases hle hk with hk' | rfl
    · rw [F.nextP_of_le t hk']
      exact S.mul_self t hk'
    cases t with
    | @cons _ a t _ h =>
    rw [F.nextP_cons]
    by_cases hb : Γ.Reach m b
    · rw [F.next_low t hb, F.range_mul_self t (hlow h hb)]
    · rw [F.next_up t hb, F.upper_mul_self hx hη t (hup h hb)]
  · intro k b b' t t' hk hne
    rcases hle hk with hk' | rfl
    · rw [F.nextP_of_le t hk', F.nextP_of_le t' hk']
      exact S.orth t t' hk' hne
    cases t with
    | @cons _ a t _ h =>
    cases t' with
    | @cons _ a' t' _ h' =>
    have hne' : (⟨a, t⟩ : Σ c, Γ.Walk (m + 1) c) ≠ ⟨a', t'⟩ ∨ b ≠ b' := by
      by_contra hh
      push Not at hh
      obtain ⟨h1, rfl⟩ := hh
      cases h1
      exact hne rfl
    rw [F.nextP_cons, F.nextP_cons]
    by_cases hb : Γ.Reach m b <;> by_cases hb' : Γ.Reach m b'
    · rw [F.next_low t hb, F.next_low t' hb', F.range_mul_range_ne t t' hne']
    · rw [F.next_low t hb, F.next_up t' hb', ← mul_one (F.range t b)]
      exact F.range_mul_mul_upper hx t t' b b' (one_mem _)
    · rw [F.next_up t hb, F.next_low t' hb', ← mul_one (F.upper t b)]
      exact F.upper_mul_mul_range hx t t' b b' (one_mem _)
    · rw [F.next_up t hb, F.next_up t' hb']
      by_cases htt : (⟨a, t⟩ : Σ c, Γ.Walk (m + 1) c) = ⟨a', t'⟩
      · exact F.upper_mul_upper_ne hx hη t t' (hup h' hb')
          (Or.inr ⟨htt, hne'.resolve_left fun e => e htt⟩)
      · exact F.spectral_mul_ne hx hη t t' htt _ _
  · intro k hk
    rcases hle hk with hk' | rfl
    · rw [← S.sum_P k hk']
      exact Finset.sum_congr rfl fun t _ => F.nextP_of_le t.2 hk'
    rw [Γ.sum_walks_succ]
    simp only [F.nextP_cons, F.sum_next hx hη]
    exact S.sum_P _ le_rfl
  · intro k a t hk
    rcases hle hk with hk' | hk'
    · rw [F.nextP_of_le t (Nat.le_of_succ_le hk'), ← S.sum_cons t hk']
      exact Finset.sum_congr rfl fun b _ => F.nextP_of_le _ hk'
    obtain rfl : k = m + 1 := by omega
    rw [F.nextP_of_le t le_rfl]
    simp only [F.nextP_cons, F.sum_next hx hη]
  · intro k b t hk
    rcases hle hk with hk' | rfl
    · rw [F.nextP_of_le t hk']
      exact S.tr_P t hk'
    cases t with
    | @cons _ a t _ h =>
    rw [F.nextP_cons]
    by_cases hb : Γ.Reach m b
    · rw [F.next_low t hb, F.tr_range t (hlow h hb)]
    · rw [F.next_up t hb, F.tr_upper hx t (hup h hb)]
  · intro k a t b h hk
    rcases hle hk with hk' | hk'
    · rw [F.nextP_of_le _ hk']
      exact S.L_cons t b h hk'
    obtain rfl : k = m + 1 := by omega
    rw [F.nextP_cons, F.L_mul_next hx hη t h]
  · intro k b b' t t' hk hne c hc
    rcases hle hk with hk' | rfl
    · rw [F.nextP_of_le t hk', F.nextP_of_le t' hk']
      exact S.corner_ne t t' hk' hne c hc
    cases t with
    | @cons _ a t _ h =>
    cases t' with
    | @cons _ a' t' _ h' =>
    rw [F.nextP_cons, F.nextP_cons]
    by_cases hb : Γ.Reach m b <;> by_cases hb' : Γ.Reach m b'
    · rw [F.next_low t hb, F.next_low t' hb']
      refine (Submodule.mem_bot ℂ).mp
        ((Submodule.span_le.mpr ?_) (F.range_corner_mem hx t t' (hlow h hb) (hlow h' hb') hc))
      rintro W ⟨e, -⟩
      exact absurd e hne
    · rw [F.next_low t hb, F.next_up t' hb', F.range_mul_mul_upper hx t t' b b' hc]
    · rw [F.next_up t hb, F.next_low t' hb', F.upper_mul_mul_range hx t t' b b' hc]
    · rw [F.next_up t hb, F.next_up t' hb',
        F.upper_corner_ne hx hη t t' (hup h hb) (hup h' hb') hne hc]
  · intro k b t hk c hc
    rcases hle hk with hk' | rfl
    · rw [F.nextP_of_le t hk']
      exact S.exists_eq_smul_P t hk' c hc
    cases t with
    | @cons _ a t _ h =>
    rw [F.nextP_cons]
    by_cases hb : Γ.Reach m b
    · rw [F.next_low t hb]
      exact F.exists_eq_smul_range hx t (hlow h hb) hc
    · rw [F.next_up t hb]
      exact F.exists_eq_smul_upper hx hη t (hup h hb) hc
  · intro k b t t' hk
    rcases hle hk with hk' | rfl
    · rw [F.nextP_of_le t hk', F.nextP_of_le t' hk']
      exact S.corner_eq t t' hk'
    cases t with
    | @cons _ a₁ t _ h =>
    cases t' with
    | @cons _ a₂ t' _ h' =>
    rw [F.nextP_cons, F.nextP_cons]
    by_cases hb : Γ.Reach m b
    · rw [F.next_low t hb, F.next_low t' hb]
      exact F.range_corner_eq t t' (hlow h hb) (hlow h' hb)
    · rw [F.next_up t hb, F.next_up t' hb]
      exact F.upper_corner_eq hx hη t t' (hup h hb) (hup h' hb)
  · intro k b t hk
    rcases hle hk with hk' | rfl
    · rw [F.nextP_of_le t hk']
      exact S.cond_gen t hk'
    cases t with
    | @cons _ a t _ h =>
    rw [F.nextP_cons]
    exact M.cond_gen_step hx hη h (F.P_mul_next hx hη t b) (F.L_mul_next hx hη t h)
      (S.cond_gen t le_rfl)

end IdealFrame

/-- A system up to `m + 1` extends to one up to `m + 2`: its idempotents are the new ones of a
frame of the ideal of the basic construction. -/
theorem System.exists_succ (hx : loop r q ≠ 0) (hη : eta q ≠ 0) (S : M.System Γ (m + 1)) :
    ∃ (F : M.IdealFrame S) (S' : M.System Γ (m + 2)), ∀ (k : ℕ) (a : Γ.V) (t : Γ.Walk k a),
      S'.P t = F.nextP t :=
  (S.exists_idealFrame hx hη).elim fun F => ⟨F, F.exists_system_succ hx hη⟩

end MarkovModel

end BMW
