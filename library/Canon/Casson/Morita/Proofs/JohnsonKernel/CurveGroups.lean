/-
The subgroups of the standard curves and their transport.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.EdgeLifts
import Canon.Casson.Morita.Proofs.JohnsonKernel.EdgeSystem
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.FixingGroup
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.TripleSystem
import Mathlib.GroupTheory.Perm.Sign

/-!
# The subgroups of the standard curves

Let `π` kill the twists of blocks and let the flip of the first handle normalise the image of the
pushes along it that act trivially on the classes. Exchanges of neighbouring handles and quarter
turns carry the first handle to every standard curve, and so this image to one subgroup for each
curve, independent of the way up to the elements that normalise it.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.curveSubgroup`: the subgroup of a standard curve.
* `FiniteTypeFoundations.JohnsonKernel.moves_exchange`,
  `FiniteTypeFoundations.JohnsonKernel.moves_turn`: the exchanges and turns permute them.
* `FiniteTypeFoundations.JohnsonKernel.exists_move`: they move curves to the first handles.
* `FiniteTypeFoundations.JohnsonKernel.carries_alpha`,
  `FiniteTypeFoundations.JohnsonKernel.carries_gamma_zero`: the subgroups that twists keep.
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Vec blockTwist)
open TripleSystem (Curve)

variable {g n : ℕ} {G : Type*} [Group G]

section Handles

/-- A turn behind the first handle. -/
theorem tail_turn (i : Fin n) : tail n (turn i) = turn i.succ := by
  rw [turn, turn, map_mul, map_mul, map_inv, (tail_alpha_beta i).1, (tail_alpha_beta i).2]

/-- An exchange carries the twists and turns of its two handles to each other. -/
theorem exchange_mul_handle : ∀ {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 2)),
    exchange j * alpha i = alpha (Equiv.swap j.castSucc j.succ i) * exchange j ∧
      exchange j * turn i = turn (Equiv.swap j.castSucc j.succ i) * exchange j := by
  intro n
  induction n with
  | zero =>
    intro j i
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    obtain ⟨a0, a1, t0, t1⟩ := exchange_mul_first 0
    fin_cases i
    · exact ⟨by simpa using a0, by simpa using t0⟩
    · exact ⟨by simpa using a1, by simpa using t1⟩
  | succ m ih =>
    intro j i
    induction j using Fin.cases with
    | zero =>
      obtain ⟨a0, a1, t0, t1⟩ := exchange_mul_first (m + 1)
      induction i using Fin.cases with
      | zero => exact ⟨by simpa using a0, by simpa using t0⟩
      | succ i =>
        induction i using Fin.cases with
        | zero => exact ⟨by simpa using a1, by simpa using t1⟩
        | succ k =>
          rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.succ_ne_zero])
            (by simp [Fin.succ_succ_ne_one]), ← (tail_alpha_beta k.succ).1,
            ← (tail_alpha_beta k).1,
            ← tail_turn k.succ, ← tail_turn k]
          exact ⟨commute_exchange_tail _, commute_exchange_tail _⟩
    | succ j =>
      rw [← tail_exchange_blockTwist.1 j]
      induction i using Fin.cases with
      | zero =>
        rw [Equiv.swap_apply_of_ne_of_ne
          (by rw [Fin.castSucc_succ]; exact (Fin.succ_ne_zero _).symm)
          (Fin.succ_ne_zero _).symm]
        exact ⟨(commute_tail _).1, commute_tail_turn _⟩
      | succ i =>
        have hs : Equiv.swap j.succ.castSucc j.succ.succ i.succ =
            (Equiv.swap j.castSucc j.succ i).succ := by
          rw [Fin.castSucc_succ]
          exact ((Fin.succ_injective _).map_swap _ _ _).symm
        rw [hs, ← (tail_alpha_beta i).1, ← tail_turn i, ← tail_turn, ← (tail_alpha_beta _).1,
          ← map_mul, ← map_mul, ← map_mul, ← map_mul, (ih j i).1, (ih j i).2]
        exact ⟨rfl, rfl⟩

variable (n) in
/-- The exchanges carrying the first handle to the handle `k`. -/
def handleLift : ℕ → wordStabilizer (n + 2)
  | 0 => 1
  | k + 1 => shift n k * handleLift k

/-- The lift to the next handle. -/
theorem handleLift_succ (k : ℕ) : handleLift n (k + 1) = shift n k * handleLift n k := rfl

/-- Exchanges without a common handle commute. -/
theorem commute_shift {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ n) :
    Commute (shift n i) (shift n j) := by
  rw [show i = i + ((0 : Fin 1) : ℕ) by simp, show j = j + ((0 : Fin 1) : ℕ) by simp,
    ← window_exchange_eq_shift (by omega : i + 2 ≤ n + 2) 0,
    ← window_exchange_eq_shift (by omega : j + 2 ≤ n + 2) 0]
  exact window_commute _ _ (by omega) _ _

/-- An exchange beyond the lift commutes with it, one before becomes the next. -/
theorem shift_mul_handleLift : ∀ k j : ℕ,
    (k < j → j ≤ n → shift n j * handleLift n k = handleLift n k * shift n j) ∧
      (j + 2 ≤ k → k ≤ n + 1 → shift n j * handleLift n k = handleLift n k * shift n (j + 1))
  | 0, j => ⟨fun _ _ => by simp [handleLift], fun h => by omega⟩
  | k + 1, j => by
    refine ⟨fun h hj => ?_, fun h hk => ?_⟩
    · rw [handleLift_succ, ← mul_assoc, ← (commute_shift (by omega) hj).eq, mul_assoc,
        (shift_mul_handleLift k j).1 (by omega) hj, mul_assoc]
    rcases (by omega : j + 2 ≤ k ∨ k = j + 1) with h' | rfl
    · rw [handleLift_succ, ← mul_assoc, (commute_shift h' (by omega)).eq, mul_assoc,
        (shift_mul_handleLift k j).2 h' (by omega), mul_assoc]
    · rw [handleLift_succ, handleLift_succ, ← mul_assoc, ← mul_assoc,
        shift_braid (n := n) (i := j) (by omega), mul_assoc,
        (shift_mul_handleLift j (j + 1)).1 (by omega) (by omega)]
      simp only [mul_assoc]

/-- The twists and turns of all handles pulled back by a lift. -/
theorem exists_mul_handleLift : ∀ (k : ℕ), k ≤ n + 1 → ∀ i : Fin (n + 2),
    ∃ i' : Fin (n + 2), (i' = 0 ↔ (i : ℕ) = k) ∧
      alpha i * handleLift n k = handleLift n k * alpha i' ∧
      turn i * handleLift n k = handleLift n k * turn i'
  | 0, _, i => ⟨i, Fin.ext_iff, by simp [handleLift]⟩
  | k + 1, hk, i => by
    let j : Fin (n + 1) := ⟨k, by omega⟩
    set s := Equiv.swap j.castSucc j.succ with hsdef
    obtain ⟨i', h0, ha, ht⟩ := exists_mul_handleLift k (by omega) (s i)
    obtain ⟨ea, et⟩ := exchange_mul_handle j (s i)
    rw [← hsdef, hsdef, Equiv.swap_apply_self, ← shift_eq j] at ea et
    refine ⟨i', h0.trans ?_, ?_, ?_⟩
    · have e : ((s i : Fin (n + 2)) : ℕ) = k ↔ s i = j.castSucc := by simp [j, Fin.ext_iff]
      rw [e, ← Equiv.eq_symm_apply, hsdef, Equiv.symm_swap, Equiv.swap_apply_left]
      simp [j, Fin.ext_iff]
    · rw [handleLift_succ, ← mul_assoc, ← ea, mul_assoc, ha, mul_assoc]
    · rw [handleLift_succ, ← mul_assoc, ← et, mul_assoc, ht, mul_assoc]

/-- A lift carries the twists and the turn of the first handle to those of its handle. -/
theorem mul_handleLift_self (k : Fin (n + 2)) :
    alpha k * handleLift n k = handleLift n k * alpha 0 ∧
      turn k * handleLift n k = handleLift n k * turn 0 := by
  obtain ⟨i, h0, ha, ht⟩ := exists_mul_handleLift (k : ℕ) (by omega) k
  rw [h0.2 rfl] at ha ht
  exact ⟨ha, ht⟩

/-- A lift to a handle behind the second carries the join of the first two from behind. -/
theorem gamma_zero_mul_handleLift (hn : 1 ≤ n) : ∀ k, 2 ≤ k → k ≤ n + 1 →
    gamma (0 : Fin (n + 1)) * handleLift n k =
      handleLift n k * gamma (⟨1, by omega⟩ : Fin (n + 1))
  | 0, h, _ | 1, h, _ => absurd h (by omega)
  | 2, _, _ => by
    have h3 : 0 + 3 ≤ n + 2 := by omega
    have h := congrArg (window h3) exchange_conj_gamma_one
    simp only [map_mul, window_exchange_eq_shift, window_gamma] at h
    rw [handleLift_succ, handleLift_succ]
    simpa [handleLift, mul_assoc] using h.symm
  | k + 3, _, hk => by
    have hg : window (p := 0) (by omega : 0 + 2 ≤ n + 2) (gamma (0 : Fin 1)) =
        gamma (0 : Fin (n + 1)) := (window_gamma _ _).trans (congrArg _ (Fin.ext (by simp)))
    have hc : Commute (gamma (0 : Fin (n + 1))) (shift n (k + 2)) := by
      rw [← hg, show k + 2 = k + 2 + ((0 : Fin 1) : ℕ) by simp,
        ← window_exchange_eq_shift (by omega : k + 2 + 2 ≤ n + 2) 0]
      exact window_commute _ _ (by omega) _ _
    rw [handleLift_succ, ← mul_assoc, hc.eq, mul_assoc,
      gamma_zero_mul_handleLift hn (k + 2) (by omega) (by omega), mul_assoc]

/-- The lift of a standard curve. -/
def curveLift (c : Curve (n + 2)) : wordStabilizer (n + 2) :=
  handleLift n c.1 * bif c.2 then turn 0 else 1

/-- The twist `alpha 0` read at a curve of another handle is behind the first. -/
theorem exists_alpha_zero_mul_curveLift {c : Curve (n + 2)} (hc : c.1 ≠ 0) :
    ∃ φ ∈ twistGroup (n + 1), alpha 0 * curveLift c = curveLift c * tail (n + 1) φ := by
  obtain ⟨i, h0, ha, -⟩ := exists_mul_handleLift (c.1 : ℕ) (by omega) (0 : Fin (n + 2))
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun e => hc (Fin.ext (h0.1 e).symm)
  refine ⟨alpha i, ((twists_mem_twistGroup n).1 i).1, ?_⟩
  rw [(tail_alpha_beta i).1, curveLift, ← mul_assoc, ha]
  cases c.2
  · simp
  · rw [cond_true, ← (tail_alpha_beta i).1, mul_assoc, (commute_tail_turn (alpha i)).eq]
    simp only [mul_assoc]

/-- The join of the first two handles read at a curve of another handle is behind the first. -/
theorem exists_gamma_zero_mul_curveLift {c : Curve (n + 2)} (hc : 2 ≤ (c.1 : ℕ)) :
    ∃ φ ∈ twistGroup (n + 1),
      gamma (0 : Fin (n + 1)) * curveLift c = curveLift c * tail (n + 1) φ := by
  have hk := c.1.isLt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨gamma 0, ((twists_mem_twistGroup (m + 1)).2 0).1, ?_⟩
  rw [tail_gamma, curveLift, ← mul_assoc,
    gamma_zero_mul_handleLift (by omega) _ hc (by omega)]
  have e : (⟨1, by omega⟩ : Fin (m + 2)) = (0 : Fin (m + 1)).succ := Fin.ext rfl
  cases c.2
  · simp [e]
  · rw [cond_true, e, ← tail_gamma, mul_assoc, (commute_tail_turn (gamma 0)).eq]
    simp only [mul_assoc]

end Handles

section Classes

/-- The class of a standard curve. -/
def curveClass (c : Curve g) : Vec g :=
  Pi.single (bif c.2 then Sum.inr c.1 else Sum.inl c.1) 1

/-- The classes of the curves of the first handle and of those behind it. -/
theorem curveClass_withHandle :
    curveClass ((0 : Fin (n + 1)), false) = withHandle 1 0 0 ∧
      curveClass ((0 : Fin (n + 1)), true) = withHandle 0 1 0 ∧
      ∀ (i : Fin n) b, curveClass (i.succ, b) = withHandle 0 0 (curveClass (i, b)) := by
  refine ⟨?_, ?_, fun i b => ?_⟩ <;> ext a <;> rcases a with k | k <;>
    induction k using Fin.cases <;> try cases b
  all_goals simp [curveClass, withHandle, Pi.single_apply, Fin.succ_ne_zero]

/-- An exchange exchanges the classes of its two handles. -/
theorem homologyHom_exchange_curveClass : ∀ {n : ℕ} (j : Fin (n + 1)) (c : Curve (n + 2)),
    homologyHom (n + 2) (exchange j) (curveClass c) =
      curveClass (Equiv.swap j.castSucc j.succ c.1, c.2) := by
  have h0 : ∀ (n : ℕ) (c : Curve (n + 2)),
      homologyHom (n + 2) (exchange 0) (curveClass c) =
        curveClass (Equiv.swap (0 : Fin (n + 2)) (0 : Fin (n + 1)).succ c.1, c.2) := by
    intro n ⟨i, b⟩
    obtain ⟨e0, e1, es⟩ := curveClass_withHandle (n := n + 1)
    obtain ⟨f0, f1, fs⟩ := curveClass_withHandle (n := n)
    induction i using Fin.cases with
    | zero =>
      rw [Equiv.swap_apply_left, es]
      cases b
      · rw [e0, ← withHandle_zero_zero (n := n), homologyHom_exchange, f0]
      · rw [e1, ← withHandle_zero_zero (n := n), homologyHom_exchange, f1]
    | succ i =>
      rw [es]
      induction i using Fin.cases with
      | zero =>
        rw [Equiv.swap_apply_right]
        cases b
        · rw [f0, homologyHom_exchange, e0, withHandle_zero_zero]
        · rw [f1, homologyHom_exchange, e1, withHandle_zero_zero]
      | succ k =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun e => Fin.succ_ne_zero k (Fin.succ_injective _ e)), fs, homologyHom_exchange, es, fs]
  intro n
  induction n with
  | zero =>
    intro j c
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact h0 0 c
  | succ m ih =>
    intro j ⟨i, b⟩
    obtain ⟨e0, e1, es⟩ := curveClass_withHandle (n := m + 2)
    induction j using Fin.cases with
    | zero => exact h0 (m + 1) (i, b)
    | succ j =>
      rw [← tail_exchange_blockTwist.1 j]
      induction i using Fin.cases with
      | zero =>
        rw [Equiv.swap_apply_of_ne_of_ne
          (by rw [Fin.castSucc_succ]; exact (Fin.succ_ne_zero _).symm)
          (Fin.succ_ne_zero _).symm]
        cases b <;> simp [e0, e1, homologyHom_tail]
      | succ i =>
        have hs : Equiv.swap j.succ.castSucc j.succ.succ i.succ =
            (Equiv.swap j.castSucc j.succ i).succ := by
          rw [Fin.castSucc_succ]
          exact ((Fin.succ_injective _).map_swap _ _ _).symm
        rw [hs, es, es, homologyHom_tail, ih j (i, b)]

/-- A turn takes a curve of its handle to the other one, up to sign. -/
theorem homologyHom_turn_curveClass : ∀ {n : ℕ} (k : Fin (n + 1)) (c : Curve (n + 1)),
    homologyHom (n + 1) (turn k) (curveClass c) =
        curveClass (Equiv.swap (k, false) (k, true) c) ∨
      homologyHom (n + 1) (turn k) (curveClass c) =
        -curveClass (Equiv.swap (k, false) (k, true) c) := by
  intro n k ⟨i, b⟩
  obtain ⟨e0, e1, es⟩ := curveClass_withHandle (n := n)
  induction k using Fin.cases with
  | zero =>
    induction i using Fin.cases with
    | zero =>
      cases b
      · left
        rw [Equiv.swap_apply_left, e0, e1, turn, homologyHom_turn, neg_zero]
      · right
        rw [Equiv.swap_apply_right, e0, e1, turn, homologyHom_turn, neg_withHandle, neg_zero,
          neg_zero]
    | succ i =>
      left
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.succ_ne_zero]) (by simp [Fin.succ_ne_zero]),
        es, turn, homologyHom_turn, neg_zero]
  | succ k =>
    rw [← tail_turn k]
    induction i using Fin.cases with
    | zero =>
      left
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [Ne.symm (Fin.succ_ne_zero k)])
        (by simp [Ne.symm (Fin.succ_ne_zero k)])]
      cases b <;> simp [e0, e1, homologyHom_tail]
    | succ i =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos k.pos).symm⟩
      have hs : Equiv.swap (k.succ, false) (k.succ, true) (i.succ, b) =
          ((Equiv.swap (k, false) (k, true) (i, b)).1.succ,
            (Equiv.swap (k, false) (k, true) (i, b)).2) :=
        (((Fin.succ_injective (m + 1)).prodMap Function.injective_id).map_swap
          (k, false) (k, true) (i, b)).symm
      rw [hs, es, es, homologyHom_tail]
      exact (homologyHom_turn_curveClass k (i, b)).imp (fun h => by rw [h])
        (fun h => by rw [h, neg_withHandle, neg_zero])

end Classes

section Subgroups

variable (π : wordStabilizer (n + 2) →* G)

/-- The image of the pushes along the first handle that act trivially on the classes. -/
def pushKernel : Subgroup G := (pushGroup n ⊓ (homologyHom (n + 2)).ker).map π

/-- The subgroup of a standard curve. -/
def curveSubgroup (c : Curve (n + 2)) : Subgroup G :=
  (pushKernel π).map (MulAut.conj (π (curveLift c))).toMonoidHom

/-- An element whose translate to the first handle normalises the image of the pushes. -/
def Carries (θ : wordStabilizer (n + 2)) (c c' : Curve (n + 2)) : Prop :=
  π ((curveLift c')⁻¹ * θ * curveLift c) ∈ Subgroup.normalizer (pushKernel π : Set G)

/-- An element permuting the subgroups and the classes of the standard curves. -/
def Moves (θ : wordStabilizer (n + 2)) (σ : Equiv.Perm (Curve (n + 2))) : Prop :=
  ∀ c, Carries π θ c (σ c) ∧
    (homologyHom (n + 2) θ (curveClass c) = curveClass (σ c) ∨
      homologyHom (n + 2) θ (curveClass c) = -curveClass (σ c))

/-- The subgroup of the first curve. -/
theorem curveSubgroup_zero : curveSubgroup π (0, false) = pushKernel π := by
  ext y
  simp [curveSubgroup, curveLift, handleLift, Subgroup.mem_map]

variable {π}

/-- The elements of the subgroup of a curve. -/
theorem mem_curveSubgroup {c : Curve (n + 2)} {y : G} :
    y ∈ curveSubgroup π c ↔
      (π (curveLift c))⁻¹ * y * π (curveLift c) ∈ pushKernel π := by
  refine ⟨?_, fun h => ⟨_, h, by simp [mul_assoc]⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa [mul_assoc] using hx

/-- An element keeping the classes of `a 0` and normalising the pushes normalises their image. -/
theorem map_mem_normalizer_pushKernel {θ : wordStabilizer (n + 2)}
    (h : θ ∈ Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2)))) :
    π θ ∈ Subgroup.normalizer (pushKernel π : Set G) := by
  refine Subgroup.le_normalizer_map π ⟨θ, Subgroup.mem_normalizer_iff.2 fun u => ?_, rfl⟩
  simp only [Subgroup.mem_inf, ← Subgroup.mem_normalizer_iff.1 h u]
  exact and_congr_right fun _ => ((homologyHom (n + 2)).normal_ker.mem_comm_iff.trans
    (by rw [inv_mul_cancel_left]) : _).symm

/-- **The elements fixing `a 0` normalise the image of the pushes.** -/
theorem map_fixingGroup_le_normalizer :
    (fixingGroup n).map π ≤ Subgroup.normalizer (pushKernel π : Set G) := by
  rintro _ ⟨θ, hθ, rfl⟩
  obtain ⟨φ, hφ, u, hu, rfl⟩ := exists_eq_tail_mul hθ
  exact map_mem_normalizer_pushKernel
    (mul_mem (tail_mem_normalizer_pushGroup hφ) (Subgroup.le_normalizer hu))

/-- The twists behind the first handle. -/
theorem map_tail_twistGroup_mem_normalizer_pushKernel {φ : wordStabilizer (n + 1)}
    (hφ : φ ∈ twistGroup (n + 1)) :
    π (tail (n + 1) φ) ∈ Subgroup.normalizer (pushKernel π : Set G) :=
  map_mem_normalizer_pushKernel (tail_mem_normalizer_pushGroup hφ)

/-- An element that is read at the first handle as one normalising the image of the pushes. -/
theorem carries_of_eq {θ r : wordStabilizer (n + 2)} {c c' : Curve (n + 2)}
    (h : π (θ * curveLift c) = π (curveLift c' * r))
    (hr : π r ∈ Subgroup.normalizer (pushKernel π : Set G)) : Carries π θ c c' := by
  rw [Carries, mul_assoc, map_mul, h, ← map_mul, inv_mul_cancel_left]
  exact hr

/-- Carrying composes. -/
theorem Carries.mul {θ φ : wordStabilizer (n + 2)} {c c' c'' : Curve (n + 2)}
    (hφ : Carries π φ c' c'') (hθ : Carries π θ c c') : Carries π (φ * θ) c c'' := by
  have := mul_mem hφ hθ
  rw [← map_mul] at this
  simpa [Carries, mul_assoc] using this

/-- Carrying reverses. -/
theorem Carries.inv {θ : wordStabilizer (n + 2)} {c c' : Curve (n + 2)} (h : Carries π θ c c') :
    Carries π θ⁻¹ c' c := by
  have := inv_mem h
  rw [← map_inv] at this
  simpa [Carries, mul_assoc] using this

/-- **What carrying means for the subgroups.** -/
theorem Carries.map_eq {θ : wordStabilizer (n + 2)} {c c' : Curve (n + 2)}
    (h : Carries π θ c c') :
    (curveSubgroup π c).map (MulAut.conj (π θ)).toMonoidHom = curveSubgroup π c' := by
  have hN := Subgroup.mem_normalizer_iff.1 h
  simp only [map_mul, map_inv] at hN
  ext y
  rw [Subgroup.mem_map_equiv, mem_curveSubgroup, mem_curveSubgroup, hN]
  simp [mul_assoc]

/-- The conjugates of the elements of the subgroup of a curve. -/
theorem Carries.conj_mem {θ : wordStabilizer (n + 2)} {c c' : Curve (n + 2)}
    (h : Carries π θ c c') {y : G} (hy : y ∈ curveSubgroup π c) :
    π θ * y * (π θ)⁻¹ ∈ curveSubgroup π c' :=
  h.map_eq ▸ Subgroup.mem_map_of_mem _ hy

/-- The unit moves nothing. -/
theorem moves_one : Moves π 1 1 := fun c =>
  ⟨by simp [Carries], Or.inl (by rw [map_one]; rfl)⟩

/-- Moves compose. -/
theorem Moves.mul {θ φ : wordStabilizer (n + 2)} {σ τ : Equiv.Perm (Curve (n + 2))}
    (hφ : Moves π φ τ) (hθ : Moves π θ σ) : Moves π (φ * θ) (τ * σ) := fun c => by
  refine ⟨(hφ (σ c)).1.mul (hθ c).1, ?_⟩
  rw [homologyHom_mul_apply, Equiv.Perm.mul_apply]
  rcases (hθ c).2 with e | e <;> rcases (hφ (σ c)).2 with e' | e' <;> simp [e, e']

/-- A move carries the curves whose subgroups an element keeps to those its conjugate keeps. -/
theorem Moves.carries_conj {θ x : wordStabilizer (n + 2)} {σ : Equiv.Perm (Curve (n + 2))}
    (h : Moves π θ σ) {c : Curve (n + 2)} (hx : Carries π x (σ⁻¹ c) (σ⁻¹ c)) :
    Carries π (θ * x * θ⁻¹) c c := by
  have := ((h (σ⁻¹ c)).1.mul hx).mul (h (σ⁻¹ c)).1.inv
  simpa using this

variable (hπ : ∀ p h hph, π (blockTwist p h hph) = 1)

/-- The twist of a handle keeps the subgroups of all curves but the one meeting it. -/
theorem carries_alpha {i : Fin (n + 2)} {c : Curve (n + 2)} (hc : c ≠ (i, true)) :
    Carries π (alpha i) c c := by
  obtain ⟨k, b⟩ := c
  obtain ⟨i', h0, ha, -⟩ := exists_mul_handleLift (k : ℕ) (by omega) i
  induction i' using Fin.cases with
  | zero =>
    obtain rfl : k = i := Fin.ext (h0.1 rfl).symm
    cases b
    · refine carries_of_eq (r := alpha 0) (congrArg π ?_)
        (map_fixingGroup_le_normalizer ⟨_, mem_fixingGroup.1, rfl⟩)
      simpa [curveLift] using ha
    · exact absurd rfl hc
  | succ i' =>
    refine carries_of_eq (r := tail (n + 1) (alpha i')) (congrArg π ?_)
      (map_tail_twistGroup_mem_normalizer_pushKernel ((twists_mem_twistGroup n).1 i').1)
    rw [← (tail_alpha_beta i').1] at ha
    rw [curveLift, ← mul_assoc, ha]
    cases b
    · simp
    · simp only [cond_true, mul_assoc, (commute_tail_turn _).eq]

include hπ in
/-- The square of an exchange dies. -/
theorem map_shift_sq {j : ℕ} (hj : j ≤ n) : π (shift n j) * π (shift n j) = 1 := by
  have h2 : j + 2 ≤ n + 2 := by omega
  have h := congrArg (fun x => π (window h2 x)) exchange_sq
  simp only [map_mul, map_inv, window_exchange_eq_shift, window_blockTwist, hπ] at h
  simpa using h

include hπ in
/-- **The exchanges permute the subgroups.** -/
theorem moves_exchange (j : Fin (n + 1)) :
    Moves π (exchange j)
      ((Equiv.swap j.castSucc j.succ).prodCongr (Equiv.refl Bool)) := by
  rintro ⟨k, b⟩
  refine ⟨?_, Or.inl (homologyHom_exchange_curveClass j (k, b))⟩
  show Carries π (exchange j) (k, b) (Equiv.swap j.castSucc j.succ k, b)
  rw [← shift_eq j]
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by rintro rfl; simp at h)
    refine carries_of_eq (r := tail (m + 2) (exchange i)) (congrArg π ?_)
      (map_tail_twistGroup_mem_normalizer_pushKernel ((twists_mem_twistGroup (m + 1)).2 i).2)
    rw [curveLift, ← mul_assoc, (shift_mul_handleLift (n := m + 1) _ _).1 h (by omega),
      shift_eq, ← tail_exchange_blockTwist.1 i]
    cases b
    · simp
    · simp only [cond_true, mul_assoc, (commute_tail_turn _).eq]
  · obtain rfl : k = j.castSucc := Fin.ext h
    rw [Equiv.swap_apply_left]
    refine carries_of_eq (r := 1) ?_ (by simp)
    simp [curveLift, handleLift_succ, mul_assoc]
  rcases (by omega : (k : ℕ) = j + 1 ∨ (j : ℕ) + 2 ≤ k) with h' | h'
  · obtain rfl : k = j.succ := Fin.ext h'
    rw [Equiv.swap_apply_right]
    refine carries_of_eq (r := 1) ?_ (by simp)
    simp only [curveLift, Fin.val_succ, Fin.val_castSucc, handleLift_succ, map_mul, ← mul_assoc,
      map_shift_sq hπ (Nat.le_of_lt_succ j.2), one_mul, mul_one]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let i : Fin (m + 1) := ⟨j, by omega⟩
    refine carries_of_eq (r := tail (m + 2) (exchange i)) (congrArg π ?_)
      (map_tail_twistGroup_mem_normalizer_pushKernel ((twists_mem_twistGroup (m + 1)).2 i).2)
    rw [curveLift, ← mul_assoc, (shift_mul_handleLift (n := m + 1) _ _).2 h' (by omega),
      show (j : ℕ) + 1 = ((i.succ : Fin (m + 2)) : ℕ) from rfl, shift_eq,
      ← tail_exchange_blockTwist.1 i]
    cases b
    · simp
    · simp only [cond_true, mul_assoc, (commute_tail_turn _).eq]

variable (hJ : π (flip (n + 1)) ∈ Subgroup.normalizer (pushKernel π : Set G))

include hJ in
/-- **The turns permute the subgroups.** -/
theorem moves_turn (i : Fin (n + 2)) :
    Moves π (turn i) (Equiv.swap (i, false) (i, true)) := fun c => by
  refine ⟨?_, homologyHom_turn_curveClass i c⟩
  obtain ⟨k, b⟩ := c
  obtain ⟨i', h0, -, ht⟩ := exists_mul_handleLift (k : ℕ) (by omega) i
  induction i' using Fin.cases with
  | zero =>
    obtain rfl : k = i := Fin.ext (h0.1 rfl).symm
    cases b
    · rw [Equiv.swap_apply_left]
      refine carries_of_eq (r := 1) ?_ (by simp)
      simp [curveLift, ht]
    · rw [Equiv.swap_apply_right]
      refine carries_of_eq (r := flip (n + 1)) ?_ hJ
      simp [curveLift, ← mul_assoc, ht]
  | succ i' =>
    have hk : k ≠ i := fun e => Fin.succ_ne_zero i' (h0.2 (by rw [e]))
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [hk]) (by simp [hk])]
    obtain ⟨hA, -⟩ := twists_mem_twistGroup n
    refine carries_of_eq (r := tail (n + 1) (turn i')) (congrArg π ?_)
      (map_tail_twistGroup_mem_normalizer_pushKernel
        (mul_mem (mul_mem (hA i').2 (inv_mem (hA i').1)) (hA i').2))
    rw [← tail_turn i'] at ht
    rw [curveLift, ← mul_assoc, ht]
    cases b
    · simp
    · simp only [cond_true, mul_assoc, (commute_tail_turn _).eq]

include hπ hJ in
/-- **Curves on distinct handles are moved to the first handles.** -/
theorem exists_move {m : ℕ} (hm : m ≤ n + 2) (c : Fin m → Curve (n + 2))
    (hc : Function.Injective fun i => (c i).1) :
    ∃ θ σ, Moves π θ σ ∧ ∀ i : Fin m, σ (c i) = (Fin.castLE hm i, false) := by
  classical
  have hperm : ∀ s : Equiv.Perm (Fin (n + 2)),
      ∃ θ, Moves π θ (s.prodCongr (Equiv.refl Bool)) := fun s => by
    have hs : s ∈ Submonoid.closure
        (Set.range fun i : Fin (n + 1) => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hs using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨_, moves_exchange hπ j⟩
    | one =>
      exact ⟨1, (Equiv.ext fun _ => rfl :
        (1 : Equiv.Perm (Fin (n + 2))).prodCongr (Equiv.refl Bool) = 1) ▸ moves_one⟩
    | mul x y _ _ hx hy =>
      obtain ⟨θ, hθ⟩ := hx
      obtain ⟨φ, hφ⟩ := hy
      exact ⟨θ * φ, (Equiv.ext fun _ => rfl :
        (x * y).prodCongr (Equiv.refl Bool) =
          x.prodCongr (Equiv.refl Bool) * y.prodCongr (Equiv.refl Bool)) ▸ hθ.mul hφ⟩
  have hflip : ∀ S : Finset (Fin (n + 2)), ∃ θ σ, Moves π θ σ ∧
      ∀ i b, σ (i, b) = (i, xor b (decide (i ∈ S))) := fun S => by
    induction S using Finset.induction with
    | empty => exact ⟨1, 1, moves_one, by simp⟩
    | @insert k S hk ih =>
      obtain ⟨θ, σ, hθ, hσ⟩ := ih
      refine ⟨_, _, (moves_turn hJ k).mul hθ, fun i b => ?_⟩
      rw [Equiv.Perm.mul_apply, hσ]
      by_cases hi : i = k
      · subst hi; cases b <;> simp [hk]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hi]) (by simp [hi])]
        simp [hi]
  let e : {x // x ∈ Set.range fun i => (c i).1} ≃ {x // x ∈ Set.range (Fin.castLE hm)} :=
    (Equiv.ofInjective _ hc).symm.trans (Equiv.ofInjective _ (Fin.castLE_injective hm))
  obtain ⟨θ, hθ⟩ := hperm e.extendSubtype
  obtain ⟨φ, σ, hφ, hσ⟩ := hflip (Finset.univ.filter fun i => ∃ l : Fin m,
    Fin.castLE hm l = i ∧ (c l).2 = true)
  refine ⟨_, _, hφ.mul hθ, fun l => ?_⟩
  have he : e.extendSubtype (c l).1 = Fin.castLE hm l := by
    rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨l, rfl⟩]
    simp [e, Equiv.ofInjective_symm_apply]
  rw [Equiv.Perm.mul_apply, Equiv.prodCongr_apply, Prod.map, he, hσ]
  cases h : (c l).2 <;> simp [h, (Fin.castLE_injective hm).eq_iff]

variable (hinner : ∀ θ w, Realises θ w → π θ = 1)

include hπ hinner in
/-- The join of the first two handles keeps the subgroups of all curves but the two meeting
it. -/
theorem carries_gamma_zero {c : Curve (n + 2)} (h0 : c ≠ (0, true)) (h1 : c ≠ (1, true)) :
    Carries π (gamma 0) c c := by
  obtain ⟨hA, -⟩ := twists_mem_twistGroup n
  obtain ⟨k, b⟩ := c
  rcases (by omega : (k : ℕ) = 0 ∨ (k : ℕ) = 1 ∨ 2 ≤ (k : ℕ)) with h | h | h
  · obtain rfl : k = 0 := Fin.ext h
    cases b
    · refine carries_of_eq (r := gamma 0) (by simp [curveLift, handleLift])
        (map_fixingGroup_le_normalizer ⟨_, ?_, rfl⟩)
      rw [show gamma (0 : Fin (n + 1)) = handlePushA n * (alpha 1)⁻¹ by
        rw [handlePushA_eq, mul_inv_cancel_right], (alpha_turn_one n).1]
      exact mul_mem mem_fixingGroup.2.1 (inv_mem (tail_mem_fixingGroup (hA 0).1))
    · exact absurd rfl h0
  · obtain rfl : k = 1 := Fin.ext (by simpa using h)
    cases b
    · refine carries_of_eq (r := (exchange 0)⁻¹ * gamma 0 * exchange 0) ?_
        (map_fixingGroup_le_normalizer (edge_conj_gamma_mem π hπ hinner))
      simp [curveLift, handleLift, shift, mul_assoc]
    · exact absurd rfl h1
  · obtain ⟨φ, hφ, e⟩ := exists_gamma_zero_mul_curveLift (c := (k, b)) h
    exact carries_of_eq (congrArg π e) (map_tail_twistGroup_mem_normalizer_pushKernel hφ)

include hπ in
/-- **A lift carries the first handle to its handle.** -/
theorem moves_handleLift (i : Fin (n + 2)) :
    ∃ σ, Moves π (handleLift n i) σ ∧ ∀ b, σ (0, b) = (i, b) := by
  induction i using Fin.induction with
  | zero => exact ⟨1, moves_one, fun b => rfl⟩
  | succ i ih =>
    obtain ⟨σ, hσ, h0⟩ := ih
    refine ⟨(Equiv.swap i.castSucc i.succ).prodCongr (Equiv.refl Bool) * σ, ?_,
      fun b => by simp [h0]⟩
    rw [Fin.val_succ, handleLift_succ, shift_eq i]
    exact (moves_exchange hπ i).mul hσ

include hπ hJ in
/-- **Every twist is moved from the first two handles.** -/
theorem exists_moves_twist :
    (∀ i : Fin (n + 2), ∃ θ σ, Moves π θ σ ∧ σ (0, true) = (i, true) ∧
        alpha i = θ * alpha 0 * θ⁻¹) ∧
      (∀ i : Fin (n + 2), ∃ θ σ, Moves π θ σ ∧ σ (0, true) = (i, false) ∧
        beta i = θ * (alpha 0)⁻¹ * θ⁻¹) ∧
      ∀ k : Fin (n + 1), ∃ θ σ, Moves π θ σ ∧ σ (0, true) = (k.castSucc, true) ∧
        σ (1, true) = (k.succ, true) ∧ gamma k = θ * gamma 0 * θ⁻¹ := by
  have hlift : ∀ i : Fin (n + 2), ∃ σ, Moves π (handleLift n i) σ ∧ σ (0, true) = (i, true) :=
    fun i => (moves_handleLift hπ i).imp fun _ h => ⟨h.1, h.2 true⟩
  refine ⟨fun i => ?_, fun i => ?_, fun k => ?_⟩
  · obtain ⟨σ, hσ, h0⟩ := hlift i
    exact ⟨_, _, hσ, h0, by rw [← (mul_handleLift_self i).1, mul_inv_cancel_right]⟩
  · obtain ⟨σ, hσ, h0⟩ := hlift i
    refine ⟨_, _, (moves_turn hJ i).mul hσ, by simp [h0], ?_⟩
    have e : beta i * turn i = turn i * (alpha i)⁻¹ := by
      obtain ⟨hi, ea, eb⟩ := alpha_beta_eq_window i
      have ht : window hi (turn 0) = turn i := by simp [turn, map_mul, map_inv, ea, eb]
      rw [← eb, ← ea, ← ht, ← map_inv, ← map_mul, ← map_mul]
      refine congrArg _ ?_
      have h : turn (0 : Fin 1) * alpha 0 = (beta 0)⁻¹ * turn 0 := by
        conv_lhs => rw [turn_eq]
        rw [turn]; group
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, mul_inv_cancel_left]
    have hc := SemiconjBy.inv_right
      (show SemiconjBy (handleLift n i) (alpha 0) (alpha i) from (mul_handleLift_self i).1.symm)
    rw [mul_assoc (turn i) (handleLift n i), hc.eq, ← mul_assoc, ← e]
    group
  · induction k using Fin.induction with
    | zero => exact ⟨1, 1, moves_one, by simp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨θ, σ, hσ, h0, h1, e⟩ := ih
      refine ⟨_, _, ((moves_exchange hπ k.castSucc).mul (moves_exchange hπ k.succ)).mul hσ,
        ?_, ?_, ?_⟩
      · simp [h0, Equiv.swap_apply_def, Fin.ext_iff,
          Nat.ne_of_lt (Nat.lt_add_right 1 (Nat.lt_succ_self (k : ℕ)))]
      · simp [h1, Equiv.swap_apply_def, Fin.ext_iff,
          Nat.ne_of_gt (Nat.lt_add_right 1 (Nat.lt_succ_self (k : ℕ)))]
      · have h3 : (k : ℕ) + 3 ≤ n + 2 := by omega
        have h := congrArg (window h3) exchange_conj_gamma
        simp only [map_mul, map_inv, window_exchange, window_gamma] at h
        have e0 : (⟨(k : ℕ) + ((0 : Fin 2) : ℕ), by simp⟩ : Fin (n + 1)) = k.castSucc :=
          Fin.ext (by simp)
        have e1 : (⟨(k : ℕ) + ((1 : Fin 2) : ℕ), by simp⟩ : Fin (n + 1)) = k.succ :=
          Fin.ext (by simp)
        rw [e0, e1] at h
        rw [← h, e]
        group

end Subgroups

end FiniteTypeFoundations.JohnsonKernel

end
