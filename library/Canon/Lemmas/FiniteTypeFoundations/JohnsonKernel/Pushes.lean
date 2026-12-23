/-
The pushes of all the handles along the first and the elements that normalise their group.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Identities
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Window

/-!
# The group of the pushes

The two pushes of the handle one along the handle zero, carried by exchanges to every handle, and
`alpha 0` generate a group; the exchanges, twists and joins of the handles behind the first
normalise it.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.pushGroup`: the group.
* `FiniteTypeFoundations.JohnsonKernel.exchange_mem_normalizer`,
  `FiniteTypeFoundations.JohnsonKernel.alpha_one_mem_normalizer`,
  `FiniteTypeFoundations.JohnsonKernel.beta_one_mem_normalizer`,
  `FiniteTypeFoundations.JohnsonKernel.gamma_one_mem_normalizer`: its normaliser.
-/

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB)
open MoritaCore (Aut)

variable {g k l p q n : ℕ}

/-- Elements acting on two blocks without a common handle commute. -/
theorem window_commute (h : p + k ≤ g) (h' : q + l ≤ g) (hd : p + k ≤ q)
    (α : wordStabilizer k) (β : wordStabilizer l) : Commute (window h α) (window h' β) := by
  have hout : ∀ {p k : ℕ} (h : p + k ≤ g) (α : wordStabilizer k) b, (∀ a, place h a ≠ b) →
      (window h α : Aut g) (FreeGroup.of b) = FreeGroup.of b := fun h α b hb =>
    (windowAut_of h _ _).trans (windowImages_of_ne h _ hb)
  have hne : ∀ a b, place h a ≠ place h' b := fun a b e => by
    have h₁ := (exists_place_iff h _).1 ⟨a, rfl⟩
    have h₂ := (exists_place_iff h' _).1 ⟨b, rfl⟩
    rw [e] at h₁
    omega
  have hfix : ∀ x, (window h α : Aut g) (FreeGroup.map (place h') x) = FreeGroup.map (place h') x :=
    fun x => DFunLike.congr_fun (f := (window h α : Aut g).toMonoidHom.comp (FreeGroup.map _))
      (g := FreeGroup.map (place h')) (FreeGroup.ext_hom _ _ fun b => by
        simp [hout h α _ fun a => hne a b]) x
  have hfix' : ∀ x, (window h' β : Aut g) (FreeGroup.map (place h) x) = FreeGroup.map (place h) x :=
    fun x => DFunLike.congr_fun (f := (window h' β : Aut g).toMonoidHom.comp (FreeGroup.map _))
      (g := FreeGroup.map (place h)) (FreeGroup.ext_hom _ _ fun a => by
        simp [hout h' β _ fun b => (hne a b).symm]) x
  have key : ∀ b, ((window h α * window h' β : wordStabilizer g) : Aut g) (FreeGroup.of b) =
      ((window h' β * window h α : wordStabilizer g) : Aut g) (FreeGroup.of b) := fun b => by
    simp only [Subgroup.coe_mul, MulAut.mul_apply]
    by_cases hb : ∃ a, place h a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [hout h' β _ fun b => (hne a b).symm, window_gen_place, hfix']
    · have hb' : ∀ a, place h a ≠ b := fun a e => hb ⟨a, e⟩
      by_cases hc : ∃ a, place h' a = b
      · obtain ⟨a, rfl⟩ := hc
        rw [hout h α _ hb', window_gen_place, hfix]
      · rw [hout h α _ hb', hout h' β _ fun a e => hc ⟨a, e⟩, hout h α _ hb']
  exact ext_gen (fun j => key (.inl j)) fun j => key (.inr j)

/-- An element conjugating some generators into the group they generate, with each of them in
the image, normalises the group. -/
theorem mem_normalizer_closure {G : Type*} [Group G] {S : Set G} {h : G}
    (h₁ : ∀ s ∈ S, h * s * h⁻¹ ∈ Subgroup.closure S)
    (h₂ : ∀ s ∈ S, s ∈ (Subgroup.closure S).map (MulAut.conj h).toMonoidHom) :
    h ∈ Subgroup.normalizer (Subgroup.closure S : Set G) := by
  have hS : (Subgroup.closure S).map (MulAut.conj h).toMonoidHom = Subgroup.closure S :=
    le_antisymm
      (Subgroup.map_le_iff_le_comap.2 ((Subgroup.closure_le _).2 fun s hs => by
        simpa using h₁ s hs))
      ((Subgroup.closure_le _).2 h₂)
  exact Subgroup.mem_normalizer_iff.2 fun x => by
    conv_rhs => rw [← hS]
    simp [Subgroup.mem_map]

variable (n) in
/-- The exchange of the handles `j`, `j + 1`, the unit when there are none. -/
def shift (j : ℕ) : wordStabilizer (n + 2) :=
  if h : j < n + 1 then exchange ⟨j, h⟩ else 1

/-- The exchange of two handles as a shift. -/
theorem shift_eq (j : Fin (n + 1)) : shift n j = exchange j := dif_pos j.2

/-- An element carried to the handle `k + 1` by the exchanges. -/
def push (u : wordStabilizer (n + 2)) : ℕ → wordStabilizer (n + 2)
  | 0 => u
  | k + 1 => shift n (k + 1) * push u k * (shift n (k + 1))⁻¹

/-- The next one. -/
theorem push_succ (u : wordStabilizer (n + 2)) (k : ℕ) :
    push u (k + 1) = shift n (k + 1) * push u k * (shift n (k + 1))⁻¹ := rfl

/-- The first push of the handle `k + 1` along the handle zero. -/
def pushA (k : Fin (n + 1)) : wordStabilizer (n + 2) := push (handlePushA n) k

/-- The second push of the handle `k + 1` along the handle zero. -/
def pushB (k : Fin (n + 1)) : wordStabilizer (n + 2) := push (handlePushB n) k

/-- The first push of the handle one. -/
@[simp] theorem pushA_zero : pushA (0 : Fin (n + 1)) = handlePushA n := rfl

/-- The second push of the handle one. -/
@[simp] theorem pushB_zero : pushB (0 : Fin (n + 1)) = handlePushB n := rfl

/-- The first push of the next handle. -/
theorem pushA_succ (k : Fin n) :
    pushA k.succ = exchange k.succ * pushA k.castSucc * (exchange k.succ)⁻¹ := by
  simp only [pushA, Fin.val_succ, Fin.val_castSucc, push_succ, ← shift_eq k.succ]

/-- The second push of the next handle. -/
theorem pushB_succ (k : Fin n) :
    pushB k.succ = exchange k.succ * pushB k.castSucc * (exchange k.succ)⁻¹ := by
  simp only [pushB, Fin.val_succ, Fin.val_castSucc, push_succ, ← shift_eq k.succ]

variable (n) in
/-- The generators: `alpha 0` and the pushes of all the handles along the first. -/
def pushGenerators : Set (wordStabilizer (n + 2)) :=
  insert (alpha 0) (Set.range (pushA (n := n)) ∪ Set.range (pushB (n := n)))

variable (n) in
/-- **The group of the pushes along the first handle.** -/
def pushGroup : Subgroup (wordStabilizer (n + 2)) := Subgroup.closure (pushGenerators n)

/-- Each generator lies in the group. -/
theorem alpha_push_mem_pushGroup :
    alpha 0 ∈ pushGroup n ∧ ∀ i ≤ n,
      push (handlePushA n) i ∈ pushGroup n ∧ push (handlePushB n) i ∈ pushGroup n :=
  ⟨Subgroup.subset_closure (Or.inl rfl), fun i hi =>
    ⟨Subgroup.subset_closure (Or.inr (Or.inl ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩)),
      Subgroup.subset_closure (Or.inr (Or.inr ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩))⟩⟩

/-- The pushes of the handle one in a window of the first handles. -/
theorem window_handlePushAB (h : 0 + (k + 2) ≤ n + 2) :
    window h (handlePushA k) = handlePushA n ∧ window h (handlePushB k) = handlePushB n := by
  have e : placeHandle h (1 : Fin (k + 2)) = (1 : Fin (n + 2)) := Fin.ext (by simp)
  have ha : window h (alpha 1) = alpha 1 ∧ window h (beta 1) = beta 1 := by
    rw [(window_alpha_beta h 1).1, (window_alpha_beta h 1).2, e]
    exact ⟨rfl, rfl⟩
  have hg : window h (gamma (0 : Fin (k + 1))) = gamma (0 : Fin (n + 1)) := by
    rw [window_gamma]
    exact congrArg _ (Fin.ext (by simp))
  have hA : window h (handlePushA k) = handlePushA n := by
    rw [handlePushA_eq, handlePushA_eq, map_mul, hg, ha.1]
  exact ⟨hA, by simp only [handlePushB_eq, map_mul, map_inv, hA, ha.1, ha.2]⟩

/-- The shifts are windows of exchanges. -/
theorem window_exchange_eq_shift {m : ℕ} (h : q + (m + 1) ≤ n + 2) (i : Fin m) :
    window h (exchange i) = shift n (q + i) := by
  rw [window_exchange]
  exact (shift_eq _).symm

/-- The twists of a handle as windows. -/
theorem alpha_beta_eq_window (i : Fin g) :
    ∃ h : (i : ℕ) + 1 ≤ g, window h (alpha 0) = alpha i ∧ window h (beta 0) = beta i :=
  ⟨i.2, (window_alpha_beta _ 0).1.trans (congrArg _ (Fin.ext (by simp))),
    (window_alpha_beta _ 0).2.trans (congrArg _ (Fin.ext (by simp)))⟩

/-- An element of the first two handles commutes with the windows behind them. -/
theorem commute_window_of_two {u : wordStabilizer (n + 2)}
    (hu : ∃ w, u = window (p := 0) (by omega : 0 + 2 ≤ n + 2) w) (h : q + l ≤ n + 2) (hq : 2 ≤ q)
    (β : wordStabilizer l) : Commute u (window h β) := by
  obtain ⟨w, rfl⟩ := hu
  exact window_commute _ h (by omega) w β

/-- The exchanges beyond a push commute with it. -/
theorem commute_shift_push {u : wordStabilizer (n + 2)}
    (hu : ∀ {q l} (h : q + l ≤ n + 2), 2 ≤ q → ∀ β : wordStabilizer l, Commute u (window h β)) :
    ∀ i j, i + 2 ≤ j → j ≤ n → Commute (shift n j) (push u i)
  | 0, j, hij, hj => by
    rw [show j = j + ((0 : Fin 1) : ℕ) by simp,
      ← window_exchange_eq_shift (by omega : j + 2 ≤ n + 2) 0]
    exact (hu _ (by omega) _).symm
  | i + 1, j, hij, hj => by
    have h1 : Commute (shift n j) (shift n (i + 1)) := by
      rw [show j = j + ((0 : Fin 1) : ℕ) by simp, show i + 1 = i + 1 + ((0 : Fin 1) : ℕ) by simp,
        ← window_exchange_eq_shift (by omega : j + 2 ≤ n + 2) 0,
        ← window_exchange_eq_shift (by omega : i + 1 + 2 ≤ n + 2) 0]
      exact (window_commute _ _ (by omega) _ _).symm
    exact (h1.mul_right (commute_shift_push hu i j (by omega) hj)).mul_right h1.inv_right

/-- The braid relation of the shifts. -/
theorem shift_braid {i : ℕ} (hi : i + 1 ≤ n) :
    shift n i * shift n (i + 1) * shift n i =
      shift n (i + 1) * shift n i * shift n (i + 1) := by
  have h := congrArg (window (by omega : i + 3 ≤ n + 2)) exchange_braid
  simp only [map_mul, window_exchange_eq_shift] at h
  simpa using h

/-- An exchange strictly inside the handles of a push commutes with it. -/
theorem commute_shift_push_of_lt {u : wordStabilizer (n + 2)}
    (hu : ∀ {q l} (h : q + l ≤ n + 2), 2 ≤ q → ∀ β : wordStabilizer l, Commute u (window h β))
    {i : ℕ} : ∀ j, i + 2 ≤ j → j ≤ n → Commute (shift n (i + 1)) (push u j)
  | 0, h, _ => absurd h (by omega)
  | j + 1, h, hj => by
    rcases (Nat.le_iff_lt_or_eq.1 h) with h' | h'
    · have h1 : Commute (shift n (i + 1)) (shift n (j + 1)) := by
        rw [show i + 1 = i + 1 + ((0 : Fin 1) : ℕ) by simp,
          show j + 1 = j + 1 + ((0 : Fin 1) : ℕ) by simp,
          ← window_exchange_eq_shift (by omega : i + 1 + 2 ≤ n + 2) 0,
          ← window_exchange_eq_shift (by omega : j + 1 + 2 ≤ n + 2) 0]
        exact window_commute _ _ (by omega) _ _
      exact (h1.mul_right (commute_shift_push_of_lt hu j (by omega) (by omega))).mul_right
        h1.inv_right
    · obtain rfl : j = i + 1 := by omega
      have hb := shift_braid (n := n) (i := i + 1) (by omega)
      have hc := commute_shift_push hu i (i + 1 + 1) le_rfl hj
      show shift n (i + 1) * push u (i + 1 + 1) = push u (i + 1 + 1) * shift n (i + 1)
      rw [push_succ, push_succ]
      calc shift n (i + 1) * (shift n (i + 1 + 1) *
            (shift n (i + 1) * push u i * (shift n (i + 1))⁻¹) * (shift n (i + 1 + 1))⁻¹)
          = shift n (i + 1) * shift n (i + 1 + 1) * shift n (i + 1) * push u i *
              ((shift n (i + 1))⁻¹ * (shift n (i + 1 + 1))⁻¹) := by simp [mul_assoc]
        _ = shift n (i + 1 + 1) * shift n (i + 1) * (shift n (i + 1 + 1) * push u i) *
              ((shift n (i + 1))⁻¹ * (shift n (i + 1 + 1))⁻¹) := by rw [hb]; simp [mul_assoc]
        _ = shift n (i + 1 + 1) * shift n (i + 1) * push u i * (shift n (i + 1 + 1) *
              ((shift n (i + 1))⁻¹ * (shift n (i + 1 + 1))⁻¹)) := by rw [hc.eq]; simp [mul_assoc]
        _ = _ := by
          have hb' : (shift n (i + 1))⁻¹ * (shift n (i + 1 + 1))⁻¹ * shift n (i + 1) =
              shift n (i + 1 + 1) * ((shift n (i + 1))⁻¹ * (shift n (i + 1 + 1))⁻¹) := by
            rw [← mul_inv_rev, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
            simpa [mul_assoc] using hb
          rw [← hb']
          simp [mul_assoc]

/-- The pushes of the handle one act on the first two handles. -/
theorem handlePushAB_commute :
    (∀ {q l} (h : q + l ≤ n + 2), 2 ≤ q → ∀ β : wordStabilizer l,
        Commute (handlePushA n) (window h β)) ∧
      ∀ {q l} (h : q + l ≤ n + 2), 2 ≤ q → ∀ β : wordStabilizer l,
        Commute (handlePushB n) (window h β) :=
  ⟨fun h hq β => commute_window_of_two
      ⟨_, (window_handlePushAB (k := 0) (by omega)).1.symm⟩ h hq β,
    fun h hq β => commute_window_of_two
      ⟨_, (window_handlePushAB (k := 0) (by omega)).2.symm⟩ h hq β⟩

/-- The commutator of the two pushes of a handle. -/
def pushCommutator (i : ℕ) : wordStabilizer (n + 2) :=
  (push (handlePushB n) i)⁻¹ * (push (handlePushA n) i)⁻¹ * push (handlePushB n) i *
    push (handlePushA n) i

/-- An exchange carries the pushes of the second handle back, up to a conjugation. -/
theorem shift_conj_push_succ : ∀ i, i + 1 ≤ n →
    shift n (i + 1) * push (handlePushA n) (i + 1) * (shift n (i + 1))⁻¹ =
        (pushCommutator (i + 1))⁻¹ * push (handlePushA n) i * pushCommutator (i + 1) ∧
      shift n (i + 1) * push (handlePushB n) (i + 1) * (shift n (i + 1))⁻¹ =
        (pushCommutator (i + 1))⁻¹ * push (handlePushB n) i * pushCommutator (i + 1)
  | 0, hi => by
    have h3 : 0 + 3 ≤ n + 2 := by omega
    obtain ⟨hA, hB⟩ := window_handlePushAB (k := 1) h3
    have he : window h3 (exchange (1 : Fin 2)) = shift n 1 := by
      rw [window_exchange_eq_shift]; rfl
    have hA2 : window h3 handlePushA₂ = push (handlePushA n) 1 := by
      simp [handlePushA₂, push, hA, he]
    have hB2 : window h3 handlePushB₂ = push (handlePushB n) 1 := by
      simp [handlePushB₂, push, hB, he]
    obtain ⟨e1, e2⟩ := exchange_conj_handlePush₂
    have e1' := congrArg (window h3) e1
    have e2' := congrArg (window h3) e2
    simp only [map_mul, map_inv, hA, hB, he, hA2, hB2] at e1' e2'
    exact ⟨e1', e2'⟩
  | i + 1, hi => by
    obtain ⟨e1, e2⟩ := shift_conj_push_succ i (by omega)
    let S := shift n (i + 1) * shift n (i + 1 + 1)
    have hS : shift n (i + 1 + 1) = MulAut.conj S (shift n (i + 1)) := by
      simp only [MulAut.conj_apply, S]
      rw [shift_braid (n := n) (i := i + 1) (by omega)]
      simp [mul_assoc]
    have h0 : ∀ {u : wordStabilizer (n + 2)}, (∀ {q l} (h : q + l ≤ n + 2), 2 ≤ q →
        ∀ β : wordStabilizer l, Commute u (window h β)) →
        MulAut.conj S (push u i) = push u (i + 1) ∧
          MulAut.conj S (push u (i + 1)) = push u (i + 1 + 1) := fun {u} hu => by
      constructor
      · simp only [MulAut.conj_apply, S, mul_inv_rev, push_succ]
        rw [mul_assoc (shift n (i + 1)), (commute_shift_push hu i (i + 1 + 1) le_rfl hi).eq]
        simp [mul_assoc]
      · simp only [MulAut.conj_apply, S, mul_inv_rev]
        rw [← mul_inv_eq_of_eq_mul (commute_shift_push_of_lt hu (i + 1 + 1) le_rfl hi).eq,
          push_succ u (i + 1)]
        simp [mul_assoc]
    obtain ⟨a0, a1⟩ := h0 (handlePushAB_commute (n := n)).1
    obtain ⟨b0, b1⟩ := h0 (handlePushAB_commute (n := n)).2
    have hC : MulAut.conj S (pushCommutator (i + 1)) = pushCommutator (n := n) (i + 1 + 1) := by
      simp only [pushCommutator, map_mul, map_inv, a1, b1]
    have e1' := congrArg (MulAut.conj S) e1
    have e2' := congrArg (MulAut.conj S) e2
    simp only [map_mul, map_inv, a0, a1, b0, b1, hC, ← hS] at e1' e2'
    exact ⟨e1', e2'⟩

/-- The elements of the handles behind the first commute with `alpha 0`. -/
theorem commute_window_alpha_zero (h : q + l ≤ n + 2) (hq : 1 ≤ q) (β : wordStabilizer l) :
    Commute (window h β) (alpha 0) := by
  obtain ⟨h0, e, -⟩ := alpha_beta_eq_window (0 : Fin (n + 2))
  rw [← e]
  exact (window_commute h0 h (by simpa using hq) _ _).symm

/-- A commuting element fixes a generator and has it in the image. -/
theorem conj_mem_of_commute {U : Subgroup (wordStabilizer g)} {h s : wordStabilizer g}
    (hc : Commute h s) (hs : s ∈ U) :
    h * s * h⁻¹ ∈ U ∧ s ∈ U.map (MulAut.conj h).toMonoidHom :=
  ⟨by rwa [hc.eq, mul_inv_cancel_right],
    ⟨s, hs, by simp [MulAut.conj_apply, hc.eq]⟩⟩

/-- **The exchanges behind the first handle normalise the group of the pushes.** -/
theorem exchange_mem_normalizer (j : Fin (n + 1)) (hj : 1 ≤ (j : ℕ)) :
    exchange j ∈ Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2))) := by
  obtain ⟨i, hi⟩ : ∃ i, (j : ℕ) = i + 1 := ⟨j - 1, by omega⟩
  have hj' : i + 1 ≤ n := by omega
  rw [← shift_eq, hi]
  set E := shift n (i + 1)
  set U := pushGroup n
  obtain ⟨hx, hm⟩ := alpha_push_mem_pushGroup (n := n)
  have hcx : Commute E (alpha 0) := by
    rw [show E = window (by omega : i + 1 + 2 ≤ n + 2) (exchange 0) by
      rw [window_exchange_eq_shift]; simp [E]]
    exact commute_window_alpha_zero _ (by omega) _
  have hC : pushCommutator (i + 1) ∈ U :=
    mul_mem (mul_mem (mul_mem (inv_mem (hm _ hj').2) (inv_mem (hm _ hj').1)) (hm _ hj').2)
      (hm _ hj').1
  have hCi : ∀ {u}, E * push u (i + 1) * E⁻¹ =
      (pushCommutator (i + 1))⁻¹ * push u i * pushCommutator (i + 1) →
      push u (i + 1) ∈ U → E * push u (i + 1) * E⁻¹ ∈ U.map (MulAut.conj E).toMonoidHom :=
    fun {u} _ h => ⟨_, h, rfl⟩
  have hCim : pushCommutator (i + 1) ∈ U.map (MulAut.conj E).toMonoidHom := by
    have hA : push (handlePushA n) (i + 1) ∈ U.map (MulAut.conj E).toMonoidHom :=
      ⟨_, (hm i (by omega)).1, rfl⟩
    have hB : push (handlePushB n) (i + 1) ∈ U.map (MulAut.conj E).toMonoidHom :=
      ⟨_, (hm i (by omega)).2, rfl⟩
    exact mul_mem (mul_mem (mul_mem (inv_mem hB) (inv_mem hA)) hB) hA
  have key : ∀ u, (∀ {q l} (h : q + l ≤ n + 2), 2 ≤ q → ∀ β : wordStabilizer l,
      Commute u (window h β)) → (∀ m ≤ n, push u m ∈ U) →
      E * push u (i + 1) * E⁻¹ =
        (pushCommutator (i + 1))⁻¹ * push u i * pushCommutator (i + 1) → ∀ m ≤ n,
      E * push u m * E⁻¹ ∈ U ∧ push u m ∈ U.map (MulAut.conj E).toMonoidHom := by
    intro u hu hU e m hmn
    rcases (by omega : m + 2 ≤ i + 1 ∨ m = i ∨ m = i + 1 ∨ i + 2 ≤ m) with h | h | h | h
    · exact conj_mem_of_commute (commute_shift_push hu m _ h hj') (hU m hmn)
    · subst h
      refine ⟨hU _ hj', ?_⟩
      have := mul_mem (mul_mem hCim (hCi e (hU _ hj'))) (inv_mem hCim)
      rwa [e, show ∀ c v : wordStabilizer (n + 2), c * (c⁻¹ * v * c) * c⁻¹ = v from
        fun c v => by group] at this
    · subst h
      exact ⟨e ▸ mul_mem (mul_mem (inv_mem hC) (hU i (by omega))) hC, ⟨_, hU i (by omega), rfl⟩⟩
    · exact conj_mem_of_commute (commute_shift_push_of_lt hu m h hmn) (hU m hmn)
  obtain ⟨e1, e2⟩ := shift_conj_push_succ i hj'
  have kA := key _ (handlePushAB_commute (n := n)).1 (fun m h => (hm m h).1) e1
  have kB := key _ (handlePushAB_commute (n := n)).2 (fun m h => (hm m h).2) e2
  refine mem_normalizer_closure ?_ ?_ <;> rintro s (rfl | ⟨⟨m, hm'⟩, rfl⟩ | ⟨⟨m, hm'⟩, rfl⟩)
  exacts [(conj_mem_of_commute hcx hx).1, (kA m (Nat.le_of_lt_succ hm')).1,
    (kB m (Nat.le_of_lt_succ hm')).1, (conj_mem_of_commute hcx hx).2,
    (kA m (Nat.le_of_lt_succ hm')).2, (kB m (Nat.le_of_lt_succ hm')).2]

/-- A twist of the handle one commutes with the pushes of the handles behind it. -/
theorem commute_handle_one {u T T' : wordStabilizer (n + 2)}
    (hT : ∀ j, 2 ≤ j → j ≤ n → Commute T (shift n j))
    (hTT : T * shift n 1 = shift n 1 * T') (hu : Commute T' u) :
    ∀ m, 1 ≤ m → m ≤ n → Commute T (push u m)
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => by
    show T * (shift n 1 * u * (shift n 1)⁻¹) = shift n 1 * u * (shift n 1)⁻¹ * T
    rw [← mul_assoc, ← mul_assoc, hTT, mul_assoc _ T' u, hu.eq]
    have : T' * (shift n 1)⁻¹ = (shift n 1)⁻¹ * T := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hTT]; simp
    simp [mul_assoc, this]
  | m + 2, _, hm =>
    ((hT _ (by omega) hm).mul_right (commute_handle_one hT hTT hu (m + 1) (by omega) (by omega))
      ).mul_right (hT _ (by omega) hm).inv_right

/-- An element of the handle one that maps the pushes of the first handle into their group
normalises the group of all the pushes. -/
theorem mem_normalizer_of_handle_one {T : wordStabilizer (n + 2)} {w : wordStabilizer 1}
    (hw : window (by omega : 1 + 1 ≤ n + 2) w = T)
    (hTT : ∀ h : 1 ≤ n, T * shift n 1 = shift n 1 * window (by omega : 2 + 1 ≤ n + 2) w)
    (h₁ : T * handlePushA n * T⁻¹ ∈ pushGroup n ∧ T * handlePushB n * T⁻¹ ∈ pushGroup n)
    (h₂ : handlePushA n ∈ (pushGroup n).map (MulAut.conj T).toMonoidHom ∧
      handlePushB n ∈ (pushGroup n).map (MulAut.conj T).toMonoidHom) :
    T ∈ Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2))) := by
  obtain ⟨hx, hm⟩ := alpha_push_mem_pushGroup (n := n)
  have hc : ∀ u, (∀ {q l} (h : q + l ≤ n + 2), 2 ≤ q → ∀ β : wordStabilizer l,
      Commute u (window h β)) → ∀ m, 1 ≤ m → m ≤ n → Commute T (push u m) := fun u hu m h1 h2 =>
    commute_handle_one (fun j hj hjn => by
        rw [← hw, show j = j + ((0 : Fin 1) : ℕ) by simp,
          ← window_exchange_eq_shift (by omega : j + 2 ≤ n + 2) 0]
        exact window_commute _ _ (by omega) _ _)
      (hTT (by omega)) (hu _ le_rfl _).symm m h1 h2
  have hx' := conj_mem_of_commute (hw ▸ commute_window_alpha_zero _ le_rfl w) hx
  refine mem_normalizer_closure ?_ ?_ <;> rintro s (rfl | ⟨⟨m, hm'⟩, rfl⟩ | ⟨⟨m, hm'⟩, rfl⟩)
  · exact hx'.1
  all_goals try exact hx'.2
  all_goals have hmn := Nat.le_of_lt_succ hm'
  all_goals rcases Nat.eq_zero_or_pos m with rfl | h
  exacts [h₁.1,
    (conj_mem_of_commute (hc _ (handlePushAB_commute (n := n)).1 m h hmn) (hm m hmn).1).1,
    h₁.2, (conj_mem_of_commute (hc _ (handlePushAB_commute (n := n)).2 m h hmn) (hm m hmn).2).1,
    h₂.1, (conj_mem_of_commute (hc _ (handlePushAB_commute (n := n)).1 m h hmn) (hm m hmn).1).2,
    h₂.2, (conj_mem_of_commute (hc _ (handlePushAB_commute (n := n)).2 m h hmn) (hm m hmn).2).2]

/-- The identities of the twists of the handle one in every genus. -/
theorem window_conj_handlePush :
    (alpha 1 * handlePushA n * (alpha 1)⁻¹ = handlePushA n ∧
      alpha 1 * handlePushB n * (alpha 1)⁻¹ = handlePushA n * handlePushB n) ∧
    beta 1 * handlePushA n * (beta 1)⁻¹ = handlePushB n * handlePushA n ∧
      beta 1 * handlePushB n * (beta 1)⁻¹ = handlePushB n := by
  have h2 : 0 + 2 ≤ n + 2 := by omega
  obtain ⟨hA, hB⟩ := window_handlePushAB (k := 0) h2
  have e : placeHandle h2 (1 : Fin 2) = (1 : Fin (n + 2)) := Fin.ext (by simp)
  have a1 := congrArg (window h2) alpha_conj_handlePush.1
  have a2 := congrArg (window h2) alpha_conj_handlePush.2
  have b1 := congrArg (window h2) beta_conj_handlePush.1
  have b2 := congrArg (window h2) beta_conj_handlePush.2
  simp only [map_mul, map_inv, (window_alpha_beta h2 1).1, (window_alpha_beta h2 1).2, e, hA, hB]
    at a1 a2 b1 b2
  exact ⟨⟨a1, a2⟩, b1, b2⟩

/-- **`alpha 1` normalises the group of the pushes.** -/
theorem alpha_one_mem_normalizer :
    alpha 1 ∈ Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2))) := by
  obtain ⟨-, hm⟩ := alpha_push_mem_pushGroup (n := n)
  obtain ⟨h, e, -⟩ := alpha_beta_eq_window (1 : Fin (n + 2))
  obtain ⟨⟨a1, a2⟩, -⟩ := window_conj_handlePush (n := n)
  have m0 := hm 0 (Nat.zero_le n)
  have iA : handlePushA n ∈ (pushGroup n).map (MulAut.conj (alpha 1)).toMonoidHom := ⟨_, m0.1, a1⟩
  refine mem_normalizer_of_handle_one e (fun hn => ?_) ⟨by rw [a1]; exact m0.1,
      by rw [a2]; exact mul_mem m0.1 m0.2⟩
    ⟨iA, ?_⟩
  · have h2 : 1 + 2 ≤ n + 2 := by omega
    have := congrArg (window h2) exchange_mul_alpha_beta.2.1
    rw [map_mul, map_mul, window_exchange_eq_shift, (window_alpha_beta h2 1).1,
      (window_alpha_beta h2 0).1] at this
    rw [(window_alpha_beta _ 0).1]
    exact this.symm
  · have := mul_mem (inv_mem iA) (⟨_, m0.2, a2⟩ :
      handlePushA n * handlePushB n ∈ (pushGroup n).map (MulAut.conj (alpha 1)).toMonoidHom)
    rwa [inv_mul_cancel_left] at this

/-- **`beta 1` normalises the group of the pushes.** -/
theorem beta_one_mem_normalizer :
    beta 1 ∈ Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2))) := by
  obtain ⟨-, hm⟩ := alpha_push_mem_pushGroup (n := n)
  obtain ⟨h, -, e⟩ := alpha_beta_eq_window (1 : Fin (n + 2))
  obtain ⟨-, b1, b2⟩ := window_conj_handlePush (n := n)
  have m0 := hm 0 (Nat.zero_le n)
  have iB : handlePushB n ∈ (pushGroup n).map (MulAut.conj (beta 1)).toMonoidHom := ⟨_, m0.2, b2⟩
  refine mem_normalizer_of_handle_one e (fun hn => ?_) ⟨by rw [b1]; exact mul_mem m0.2 m0.1,
      by rw [b2]; exact m0.2⟩
    ⟨?_, iB⟩
  · have h2 : 1 + 2 ≤ n + 2 := by omega
    have := congrArg (window h2) exchange_mul_alpha_beta.2.2.2
    rw [map_mul, map_mul, window_exchange_eq_shift, (window_alpha_beta h2 1).2,
      (window_alpha_beta h2 0).2] at this
    rw [(window_alpha_beta _ 0).2]
    exact this.symm
  · have := mul_mem (inv_mem iB) (⟨_, m0.1, b1⟩ :
      handlePushB n * handlePushA n ∈ (pushGroup n).map (MulAut.conj (beta 1)).toMonoidHom)
    rwa [inv_mul_cancel_left] at this

/-- The algebra of the twist along the join of the handles one and two: a subgroup that holds the
four images holds the four elements. -/
theorem mem_of_gamma_images {G : Type*} [Group G] {M : Subgroup G} {x A B A₂ B₂ : G}
    (hxA : Commute x A) (hxm : x ∈ M) (hA : A ∈ M)
    (hB : x * A⁻¹ * B * A * A₂ * A⁻¹ ∈ M)
    (hA₂ : A₂⁻¹ * (B⁻¹ * A⁻¹ * B * A)⁻¹ * A * A₂ * A⁻¹ * (B⁻¹ * A⁻¹ * B * A) * A₂ ∈ M)
    (hB₂ : x⁻¹ * (A₂⁻¹ * (B⁻¹ * A⁻¹ * B * A)⁻¹ * A) * B₂ * A₂ *
      (A₂⁻¹ * (B⁻¹ * A⁻¹ * B * A)⁻¹ * A) * A₂⁻¹ *
        (A₂⁻¹ * (B⁻¹ * A⁻¹ * B * A)⁻¹ * A)⁻¹ ∈ M) :
    B ∈ M ∧ A₂ ∈ M ∧ B₂ ∈ M := by
  have hQ : B⁻¹ * A⁻¹ * B * A * A₂ ∈ M := by
    have h := mul_mem (mul_mem (mul_mem (mul_mem (inv_mem hB) (inv_mem hA)) hB) hA) hA₂
    have e : (x * A⁻¹ * B * A * A₂ * A⁻¹)⁻¹ * A⁻¹ * (x * A⁻¹ * B * A * A₂ * A⁻¹) =
        (A⁻¹ * B * A * A₂ * A⁻¹)⁻¹ * A⁻¹ * (A⁻¹ * B * A * A₂ * A⁻¹) := by
      simp only [mul_inv_rev, mul_assoc, hxA.inv_right.inv_left.left_comm, inv_mul_cancel_left,
        mul_inv_cancel_left, inv_inv]
    rw [e] at h
    convert h using 1
    group
  have hB' : B ∈ M := by
    have h := mul_mem (mul_mem (mul_mem (inv_mem hxm) hB) hA) (inv_mem hQ)
    convert h using 1
    group
  have hA2' : A₂ ∈ M := by
    have hC := mul_mem (mul_mem (mul_mem (inv_mem hB') (inv_mem hA)) hB') hA
    have h := mul_mem (inv_mem hC) hQ
    rwa [inv_mul_cancel_left] at h
  refine ⟨hB', hA2', ?_⟩
  set Gm := A₂⁻¹ * (B⁻¹ * A⁻¹ * B * A)⁻¹ * A
  have hG : Gm ∈ M :=
    mul_mem (mul_mem (inv_mem hA2')
      (inv_mem (mul_mem (mul_mem (mul_mem (inv_mem hB') (inv_mem hA)) hB') hA))) hA
  have h := mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (inv_mem hG) hxm) hB₂) hG) hA2')
    (inv_mem hG)) (inv_mem hA2')
  convert h using 1
  group

/-- The twist along the join of the handles one and two commutes with the pushes behind them. -/
theorem commute_gamma_one_push (hn : 1 ≤ n) {u : wordStabilizer (n + 2)}
    (hu : ∀ {q l} (h : q + l ≤ n + 2), 2 ≤ q → ∀ β : wordStabilizer l, Commute u (window h β)) :
    ∀ m, 2 ≤ m → m ≤ n → Commute (gamma (⟨1, by omega⟩ : Fin (n + 1))) (push u m) := by
  set T := gamma (⟨1, by omega⟩ : Fin (n + 1))
  have hT1 : window (by omega : 1 + 2 ≤ n + 2) (gamma (0 : Fin 1)) = T := window_gamma _ _
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro h hmn
    rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | h'
    · have h' : 1 + 3 ≤ n + 2 := by omega
      have e := congrArg (window h') exchange_conj_gamma_one
      rw [map_mul, map_mul, map_mul, map_mul, window_exchange_eq_shift, window_exchange_eq_shift,
        window_gamma, window_gamma] at e
      set S := shift n 2 * shift n 1
      set T₂ := gamma (⟨2, by omega⟩ : Fin (n + 1))
      have hS : T * S = S * T₂ := e.symm
      have hT2 : Commute T₂ u := by
        have h2 : 2 + (1 + 1) ≤ n + 1 + 1 := by omega
        have e2 : window h2 (gamma (0 : Fin 1)) = T₂ := window_gamma h2 0
        exact e2 ▸ (hu h2 le_rfl (gamma (0 : Fin 1))).symm
      have hc2 : MulAut.conj S T₂ = T := by rw [MulAut.conj_apply, ← hS, mul_inv_cancel_right]
      have hu2 : MulAut.conj S u = push u 2 := by simp [S, push, mul_assoc]
      exact hc2 ▸ hu2 ▸ hT2.map (MulAut.conj S).toMonoidHom
    · have h1 : Commute T (shift n (m + 1)) := by
        rw [← hT1, show m + 1 = m + 1 + ((0 : Fin 1) : ℕ) by simp,
          ← window_exchange_eq_shift (by omega : m + 1 + 2 ≤ n + 2) 0]
        exact window_commute _ _ (by omega) _ _
      exact (h1.mul_right (ih h' (by omega))).mul_right h1.inv_right

/-- The pushes of the handles one and two under the twist along their join. -/
theorem gamma_one_conj_handlePush (hn : 1 ≤ n) :
    let T := gamma (⟨1, by omega⟩ : Fin (n + 1))
    let G := (push (handlePushA n) 1)⁻¹ * ((handlePushB n)⁻¹ * (handlePushA n)⁻¹ * handlePushB n *
      handlePushA n)⁻¹ * handlePushA n
    T * handlePushA n * T⁻¹ = handlePushA n ∧
    T * handlePushB n * T⁻¹ = alpha 0 * (handlePushA n)⁻¹ * handlePushB n * handlePushA n *
      push (handlePushA n) 1 * (handlePushA n)⁻¹ ∧
    T * push (handlePushA n) 1 * T⁻¹ = (push (handlePushA n) 1)⁻¹ * ((handlePushB n)⁻¹ *
      (handlePushA n)⁻¹ * handlePushB n * handlePushA n)⁻¹ * handlePushA n *
      push (handlePushA n) 1 * (handlePushA n)⁻¹ * ((handlePushB n)⁻¹ * (handlePushA n)⁻¹ *
      handlePushB n * handlePushA n) * push (handlePushA n) 1 ∧
    T * push (handlePushB n) 1 * T⁻¹ = (alpha 0)⁻¹ * G * push (handlePushB n) 1 *
      push (handlePushA n) 1 * G * (push (handlePushA n) 1)⁻¹ * G⁻¹ := by
  intro T G
  have h3 : 0 + 3 ≤ n + 2 := by omega
  obtain ⟨hA, hB⟩ := window_handlePushAB (k := 1) h3
  have he : window h3 (exchange (1 : Fin 2)) = shift n 1 := by rw [window_exchange_eq_shift]; rfl
  have hT : window h3 (gamma (1 : Fin 2)) = T := window_gamma _ _
  have h0 : window h3 (alpha (0 : Fin 3)) = alpha 0 :=
    (window_alpha_beta h3 0).1.trans (congrArg _ (Fin.ext (by simp)))
  have hA2 : window h3 handlePushA₂ = push (handlePushA n) 1 := by
    simp [handlePushA₂, push, hA, he]
  have hB2 : window h3 handlePushB₂ = push (handlePushB n) 1 := by
    simp [handlePushB₂, push, hB, he]
  have g1 := congrArg (window h3) gamma_conj_handlePush.1
  have g2 := congrArg (window h3) gamma_conj_handlePush.2
  have g3 := congrArg (window h3) gamma_conj_handlePushA₂
  have g4 := congrArg (window h3) gamma_conj_handlePushB₂
  simp only [map_mul, map_inv, hA, hB, hT, h0, hA2, hB2] at g1 g2 g3 g4
  exact ⟨g1, g2, g3, g4⟩

/-- **`gamma 1` normalises the group of the pushes.** -/
theorem gamma_one_mem_normalizer (hn : 1 ≤ n) :
    gamma (⟨1, by omega⟩ : Fin (n + 1)) ∈
      Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2))) := by
  have h3 : 0 + 3 ≤ n + 2 := by omega
  obtain ⟨hx, hm⟩ := alpha_push_mem_pushGroup (n := n)
  set T := gamma (⟨1, by omega⟩ : Fin (n + 1))
  have hT1 : window (by omega : 1 + 2 ≤ n + 2) (gamma (0 : Fin 1)) = T := window_gamma _ _
  obtain ⟨g1, g2, g3, g4⟩ := gamma_one_conj_handlePush (n := n) hn
  have hxc : Commute (alpha 0) (handlePushA n) := by
    have h2 : 0 + 2 ≤ n + 2 := by omega
    have e : window h2 (alpha (0 : Fin 2)) = alpha 0 :=
      (window_alpha_beta h2 0).1.trans (congrArg _ (Fin.ext (by simp)))
    have a1 := congrArg (window h2) alpha_zero_mul_handlePush
    simp only [map_mul, e, (window_handlePushAB (k := 0) h2).1] at a1
    exact a1
  have hc : ∀ u, (∀ {q l} (h : q + l ≤ n + 2), 2 ≤ q → ∀ β : wordStabilizer l,
      Commute u (window h β)) → ∀ m, 2 ≤ m → m ≤ n → Commute T (push u m) := fun u hu m h1 h2 =>
    commute_gamma_one_push hn hu m h1 h2
  set U := pushGroup n
  set M := U.map (MulAut.conj T).toMonoidHom
  have hx' := conj_mem_of_commute (hT1 ▸ commute_window_alpha_zero _ le_rfl _) hx
  have mA := (hm 0 (by omega)).1
  have mB := (hm 0 (by omega)).2
  have mA2 := (hm 1 hn).1
  have mB2 := (hm 1 hn).2
  have iA : handlePushA n ∈ M := ⟨_, mA, g1⟩
  obtain ⟨iB, iA2, iB2⟩ := mem_of_gamma_images (M := M) hxc hx'.2 iA ⟨_, mB, g2⟩
    ⟨_, mA2, g3⟩ ⟨_, mB2, g4⟩
  have mC := mul_mem (mul_mem (mul_mem (inv_mem mB) (inv_mem mA)) mB) mA
  have mG := mul_mem (mul_mem (inv_mem mA2) (inv_mem mC)) mA
  have hA' : ∀ m, m ≤ n → (T * push (handlePushA n) m * T⁻¹ ∈ U ∧ push (handlePushA n) m ∈ M) ∧
      (T * push (handlePushB n) m * T⁻¹ ∈ U ∧ push (handlePushB n) m ∈ M) := by
    intro m hmn
    rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | h
    · refine ⟨⟨?_, iA⟩, ?_, iB⟩
      · exact (congrArg (· ∈ U) g1).mpr mA
      · exact (congrArg (· ∈ U) g2).mpr (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem hx
          (inv_mem mA)) mB) mA) mA2) (inv_mem mA))
    · exact ⟨⟨g3 ▸ mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (inv_mem mA2) (inv_mem mC))
        mA) mA2) (inv_mem mA)) mC) mA2, iA2⟩,
        g4 ▸ mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (inv_mem hx) mG) mB2) mA2) mG)
          (inv_mem mA2)) (inv_mem mG), iB2⟩
    · exact ⟨conj_mem_of_commute (hc _ (handlePushAB_commute (n := n)).1 m h hmn) (hm m hmn).1,
        conj_mem_of_commute (hc _ (handlePushAB_commute (n := n)).2 m h hmn) (hm m hmn).2⟩
  refine mem_normalizer_closure ?_ ?_ <;> rintro s (rfl | ⟨⟨m, hm'⟩, rfl⟩ | ⟨⟨m, hm'⟩, rfl⟩)
  exacts [hx'.1, (hA' m (Nat.le_of_lt_succ hm')).1.1, (hA' m (Nat.le_of_lt_succ hm')).2.1, hx'.2,
    (hA' m (Nat.le_of_lt_succ hm')).1.2, (hA' m (Nat.le_of_lt_succ hm')).2.2]

end FiniteTypeFoundations.JohnsonKernel
