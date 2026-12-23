import Canon.Lemmas.BMW.MarkovModel.System
import Canon.Lemmas.BMW.MarkovModel.Ideal

/-!
# The frame of the ideal of the basic construction

Given a system up to `m + 1`, the ideal of the cup over a cap `e m` in the level of `m + 2`
strands has a frame: for a walk `t` of length `m + 1` with end point `a` and a neighbour `ν` of
`a` reached at `m` there are elements `Y t ν` and `Y' t ν` on the two sides of the idempotent of
`t` such that `Y' t ν * Y t ν` is an idempotent depending on `ν` alone, and the corners of the
ideal are spanned by the products `Y t ν * Y' t' ν`. The element `L (m + 1)` acts on `Y t ν` by
the eigenvalue of the step from `a` to `ν`.

## Main results

* `BMW.MarkovModel.IdealFrame`: the properties.
* `BMW.MarkovModel.System.exists_idealFrame`: existence.
-/

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  {M : MarkovModel r q B} {Γ : WalkGraph r q}

/-- A frame of the ideal of the basic construction over a system. -/
structure IdealFrame {m : ℕ} (S : M.System Γ (m + 1)) where
  /-- The idempotent of a vertex. -/
  proj : Γ.V → B
  /-- The element of a walk and a neighbour of its end point. -/
  Y : ∀ {a : Γ.V}, Γ.Walk (m + 1) a → Γ.V → B
  /-- The element on the other side. -/
  Y' : ∀ {a : Γ.V}, Γ.Walk (m + 1) a → Γ.V → B
  /-- It lies in the ideal. -/
  Y_mem : ∀ {a} (t : Γ.Walk (m + 1) a) (ν : Γ.V), Y t ν ∈ M.sandwich m
  /-- So does the one on the other side. -/
  Y'_mem : ∀ {a} (t : Γ.Walk (m + 1) a) (ν : Γ.V), Y' t ν ∈ M.sandwich m
  /-- It lies under the idempotent of the walk. -/
  P_mul_Y : ∀ {a} (t : Γ.Walk (m + 1) a) (ν : Γ.V), S.P t * Y t ν = Y t ν
  /-- So does the one on the other side. -/
  Y'_mul_P : ∀ {a} (t : Γ.Walk (m + 1) a) (ν : Γ.V), Y' t ν * S.P t = Y' t ν
  /-- Their product depends on the vertex alone. -/
  Y'_mul_Y : ∀ {a} (t : Γ.Walk (m + 1) a) (ν : Γ.V), ν ∈ Γ.nbr a → Γ.Reach m ν →
    Y' t ν * Y t ν = proj ν
  /-- Different vertices give orthogonal ranges. -/
  Y'_mul_Y_ne : ∀ {a a'} (t : Γ.Walk (m + 1) a) (t' : Γ.Walk (m + 1) a') (ν ν' : Γ.V),
    ν ≠ ν' → Y' t ν * Y t' ν' = 0
  /-- The idempotent of the vertex absorbs. -/
  Y_mul_proj : ∀ {a} (t : Γ.Walk (m + 1) a) (ν : Γ.V), Y t ν * proj ν = Y t ν
  /-- The same on the other side. -/
  proj_mul_Y' : ∀ {a} (t : Γ.Walk (m + 1) a) (ν : Γ.V), proj ν * Y' t ν = Y' t ν
  /-- The trace of the idempotent of a vertex. -/
  tr_proj : ∀ ν, Γ.Reach m ν → M.tr (proj ν) = Γ.D ν / loop r q ^ (m + 2)
  /-- The Jucys–Murphy element of the step acts by its eigenvalue. -/
  L_mul_Y : ∀ {a} (t : Γ.Walk (m + 1) a) (ν : Γ.V), ν ∈ Γ.nbr a → Γ.Reach m ν →
    (M.L (m + 1) : B) * Y t ν = Γ.val a ν • Y t ν
  /-- The corners of the ideal are spanned by the frame. -/
  span : ∀ X ∈ M.sandwich m, ∀ {a a'} (t : Γ.Walk (m + 1) a) (t' : Γ.Walk (m + 1) a'),
    S.P t * X * S.P t' ∈ Submodule.span ℂ
      {Z | ∃ ν, ν ∈ Γ.nbr a ∧ ν ∈ Γ.nbr a' ∧ Γ.Reach m ν ∧ Z = Y t ν * Y' t' ν}
  /-- The elements come from an equivalence of two walks and the cup over a cap. -/
  exists_pair : ∀ {a} (t : Γ.Walk (m + 1) a) (ν : Γ.V), ν ∈ Γ.nbr a → Γ.Reach m ν →
    ∃ (w : Γ.Walk (m + 1) a) (U U' : B), U ∈ M.level (m + 1) ∧ U' ∈ M.level (m + 1) ∧
      U * U' = S.P t ∧ U' * U = S.P w ∧ S.P t * U = U ∧ U * S.P w = U ∧ S.P w * U' = U' ∧
      U' * S.P t = U' ∧
      Y t ν = U * M.E m ∧ Y' t ν = (Γ.D ν / (loop r q * Γ.D a)) • (M.E m * U')

section SystemLemmas

variable {n : ℕ} (S : M.System Γ n)
include S

/-- The expectation of the idempotent of a prolonged walk. -/
theorem System.cond_cons (hx : loop r q ≠ 0) {m : ℕ} {ν : Γ.V} (s : Γ.Walk m ν) (a : Γ.V)
    (h : a ∈ Γ.nbr ν) (hm : m < n) :
    M.cond m (S.P (.cons s a h)) = (Γ.D a / Γ.D ν) • S.P s := by
  have hs := S.mem s hm.le
  have e : M.cond m (S.P (.cons s a h)) = S.P s * M.cond m (S.P (.cons s a h)) * S.P s := by
    rw [← M.cond_mul_left hs, ← M.cond_mul_right hs, S.mul_cons s a h hm, S.cons_mul s a h hm]
  obtain ⟨l, hl⟩ := S.exists_eq_smul_P s hm.le _ (M.cond_mem m (S.P (.cons s a h)))
  rw [e, hl]
  congr 1
  have ht := congrArg M.tr (e.trans hl)
  rw [map_smul, smul_eq_mul, S.tr_P s hm.le] at ht
  have h2 : M.tr (S.P s * M.cond m (S.P (.cons s a h))) = M.tr (M.cond m (S.P (.cons s a h))) := by
    rw [← M.cond_mul_left hs, S.mul_cons s a h hm]
  rw [M.tr_mul_cond _ hs, S.mul_cons s a h hm, S.tr_P _ hm] at h2
  rw [← h2] at ht
  have hD := Γ.D_ne_zero ν
  field_simp at ht ⊢
  rw [pow_succ] at ht
  field_simp at ht
  linear_combination -ht

/-- The idempotent of a prolonged walk between two new cups over caps. -/
theorem System.E_cons_E (hx : loop r q ≠ 0) {m : ℕ} {ν : Γ.V} (s : Γ.Walk m ν) (a : Γ.V)
    (h : a ∈ Γ.nbr ν) (hm : m < n) :
    M.E m * S.P (.cons s a h) * M.E m = (Γ.D a / Γ.D ν) • (S.P s * M.E m) := by
  rw [M.E_mul_mul_E hx (S.mem _ hm), S.cond_cons hx s a h hm, smul_mul_assoc]

end SystemLemmas

/-- **The ideal of the basic construction has a frame.** -/
theorem System.exists_idealFrame (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {m : ℕ}
    (S : M.System Γ (m + 1)) : Nonempty (M.IdealFrame S) := by
  classical
  have hm : m < m + 1 := Nat.lt_succ_self m
  obtain ⟨s₀⟩ : Nonempty (∀ ν, Γ.Reach m ν → Γ.Walk m ν) :=
    ⟨fun ν h => Classical.choice (Γ.exists_walk hx h)⟩
  choose U hUm U' hU'm hUU hU'U hPU hUP hPU' hU'P using
    fun a (t t' : Γ.Walk (m + 1) a) => S.corner_eq t t' le_rfl
  let κ : Γ.V → Γ.V → ℂ := fun a ν => Γ.D ν / (loop r q * Γ.D a)
  let Y : ∀ {a : Γ.V}, Γ.Walk (m + 1) a → Γ.V → B := fun {a} t ν =>
    if h : ν ∈ Γ.nbr a ∧ Γ.Reach m ν then
      U a t (.cons (s₀ ν h.2) a (Γ.mem_nbr_symm h.1)) * M.E m else 0
  let Y' : ∀ {a : Γ.V}, Γ.Walk (m + 1) a → Γ.V → B := fun {a} t ν =>
    if h : ν ∈ Γ.nbr a ∧ Γ.Reach m ν then
      κ a ν • (M.E m * U' a t (.cons (s₀ ν h.2) a (Γ.mem_nbr_symm h.1))) else 0
  let proj : Γ.V → B := fun ν =>
    if h : Γ.Reach m ν then (loop r q)⁻¹ • (S.P (s₀ ν h) * M.E m) else 0
  have hYpos : ∀ {a} (t : Γ.Walk (m + 1) a) {ν} (h1 : ν ∈ Γ.nbr a) (h2 : Γ.Reach m ν),
      Y t ν = U a t (.cons (s₀ ν h2) a (Γ.mem_nbr_symm h1)) * M.E m :=
    fun t ν h1 h2 => dif_pos ⟨h1, h2⟩
  have hY'pos : ∀ {a} (t : Γ.Walk (m + 1) a) {ν} (h1 : ν ∈ Γ.nbr a) (h2 : Γ.Reach m ν),
      Y' t ν = κ a ν • (M.E m * U' a t (.cons (s₀ ν h2) a (Γ.mem_nbr_symm h1))) :=
    fun t ν h1 h2 => dif_pos ⟨h1, h2⟩
  have hYneg : ∀ {a} (t : Γ.Walk (m + 1) a) {ν}, ¬(ν ∈ Γ.nbr a ∧ Γ.Reach m ν) →
      Y t ν = 0 ∧ Y' t ν = 0 :=
    fun t ν h => ⟨dif_neg h, dif_neg h⟩
  have hEs : ∀ {ν} (s : Γ.Walk m ν), Commute (S.P s) (M.E m) := fun s =>
    M.commute_E_of_mem le_rfl (S.mem s hm.le)
  have hEE : M.E m * M.E m = loop r q • M.E m := M.E_mul_E m
  refine ⟨{
    proj := proj
    Y := Y
    Y' := Y'
    Y_mem := ?_
    Y'_mem := ?_
    P_mul_Y := ?_
    Y'_mul_P := ?_
    Y'_mul_Y := ?_
    Y'_mul_Y_ne := ?_
    Y_mul_proj := ?_
    proj_mul_Y' := ?_
    tr_proj := ?_
    L_mul_Y := ?_
    span := ?_
    exists_pair := fun t ν h1 h2 => ⟨_, _, _, hUm _ _ _, hU'm _ _ _, hUU _ _ _, hU'U _ _ _,
      hPU _ _ _, hUP _ _ _, hPU' _ _ _, hU'P _ _ _, hYpos t h1 h2, hY'pos t h1 h2⟩ }⟩
  · intro a t ν
    by_cases h : ν ∈ Γ.nbr a ∧ Γ.Reach m ν
    · rw [hYpos t h.1 h.2, ← mul_one (U a t _ * M.E m)]
      exact M.mul_E_mul_mem_sandwich (hUm _ _ _) (one_mem _)
    · rw [(hYneg t h).1]
      exact zero_mem _
  · intro a t ν
    by_cases h : ν ∈ Γ.nbr a ∧ Γ.Reach m ν
    · rw [hY'pos t h.1 h.2, ← one_mul (M.E m)]
      exact Submodule.smul_mem _ _ (M.mul_E_mul_mem_sandwich (one_mem _) (hU'm _ _ _))
    · rw [(hYneg t h).2]
      exact zero_mem _
  · intro a t ν
    by_cases h : ν ∈ Γ.nbr a ∧ Γ.Reach m ν
    · rw [hYpos t h.1 h.2, ← mul_assoc, hPU]
    · rw [(hYneg t h).1, mul_zero]
  · intro a t ν
    by_cases h : ν ∈ Γ.nbr a ∧ Γ.Reach m ν
    · rw [hY'pos t h.1 h.2, smul_mul_assoc, mul_assoc, hU'P]
    · rw [(hYneg t h).2, zero_mul]
  · intro a t ν h1 h2
    rw [hYpos t h1 h2, hY'pos t h1 h2, show proj ν = _ from dif_pos h2, smul_mul_assoc,
      mul_assoc (M.E m), ← mul_assoc (U' a t _) _ (M.E m), hU'U, ← mul_assoc,
      S.E_cons_E hx _ _ _ hm, smul_smul]
    congr 1
    have := Γ.D_ne_zero a
    have := Γ.D_ne_zero ν
    simp only [κ]
    field_simp
  · intro a a' t t' ν ν' hne
    by_cases h : ν ∈ Γ.nbr a ∧ Γ.Reach m ν
    swap
    · rw [(hYneg t h).2, zero_mul]
    by_cases h' : ν' ∈ Γ.nbr a' ∧ Γ.Reach m ν'
    swap
    · rw [(hYneg t' h').1, mul_zero]
    rw [hY'pos t h.1 h.2, hYpos t' h'.1 h'.2, smul_mul_assoc]
    set s := s₀ ν h.2
    set s' := s₀ ν' h'.2
    set W := U' a t (.cons s a (Γ.mem_nbr_symm h.1))
    set W' := U a' t' (.cons s' a' (Γ.mem_nbr_symm h'.1))
    have hW : W = S.P s * W := by
      rw [show W = S.P (.cons s a (Γ.mem_nbr_symm h.1)) * W from (hPU' _ _ _).symm, ← mul_assoc,
        S.mul_cons s a _ hm]
    have hW' : W' = W' * S.P s' := by
      rw [show W' = W' * S.P (.cons s' a' (Γ.mem_nbr_symm h'.1)) from (hUP _ _ _).symm, mul_assoc,
        S.cons_mul s' a' _ hm]
    have hmem : W * W' ∈ M.level (m + 1) := mul_mem (hU'm _ _ _) (hUm _ _ _)
    have e : M.E m * W * (W' * M.E m) = M.cond m (W * W') * M.E m := by
      rw [← M.E_mul_mul_E hx hmem]
      simp only [mul_assoc]
    have e' : M.cond m (W * W') = 0 := by
      have h2 : W * W' = S.P s * (W * W') * S.P s' := by
        conv_lhs => rw [hW, hW']
        simp only [mul_assoc]
      rw [h2, M.cond_mul_right (S.mem s' hm.le), M.cond_mul_left (S.mem s hm.le)]
      exact S.corner_ne s s' hm.le hne _ (M.cond_mem _ _)
    rw [e, e', zero_mul, smul_zero]
  · intro a t ν
    by_cases h : ν ∈ Γ.nbr a ∧ Γ.Reach m ν
    · rw [hYpos t h.1 h.2, show proj ν = _ from dif_pos h.2]
      set s := s₀ ν h.2
      set w : Γ.Walk (m + 1) a := .cons s a (Γ.mem_nbr_symm h.1)
      have hUs : U a t w * S.P s = U a t w := by
        calc U a t w * S.P s = U a t w * S.P w * S.P s := by rw [hUP]
          _ = U a t w := by rw [mul_assoc, S.cons_mul _ _ _ hm, hUP]
      have e : U a t w * M.E m * (S.P s * M.E m) = loop r q • (U a t w * M.E m) := by
        rw [mul_assoc, ← mul_assoc (M.E m), ← (hEs s).eq, mul_assoc (S.P s), hEE, mul_smul_comm,
          mul_smul_comm, ← mul_assoc, hUs]
      rw [mul_smul_comm, e, smul_smul, inv_mul_cancel₀ hx, one_smul]
    · rw [(hYneg t h).1, zero_mul]
  · intro a t ν
    by_cases h : ν ∈ Γ.nbr a ∧ Γ.Reach m ν
    · rw [hY'pos t h.1 h.2, show proj ν = _ from dif_pos h.2]
      set s := s₀ ν h.2
      set w : Γ.Walk (m + 1) a := .cons s a (Γ.mem_nbr_symm h.1)
      have hsU : S.P s * U' a t w = U' a t w := by
        calc S.P s * U' a t w = S.P s * (S.P w * U' a t w) := by rw [hPU']
          _ = U' a t w := by rw [← mul_assoc, S.mul_cons _ _ _ hm, hPU']
      have e : S.P s * M.E m * (M.E m * U' a t w) = loop r q • (M.E m * U' a t w) := by
        rw [mul_assoc, ← mul_assoc (M.E m) (M.E m), hEE, smul_mul_assoc, mul_smul_comm,
          ← mul_assoc, (hEs s).eq, mul_assoc, hsU]
      rw [smul_mul_smul_comm, e, smul_smul, mul_right_comm, inv_mul_cancel₀ hx, one_mul]
    · rw [(hYneg t h).2, mul_zero]
  · intro ν hν
    rw [show proj ν = _ from dif_pos hν, map_smul, smul_eq_mul,
      M.tr_mul_E m _ (M.mem_level_of_le (Nat.le_succ m) (S.mem _ hm.le)), S.tr_P _ hm.le,
      ← mul_assoc, ← mul_inv, ← pow_two, pow_add _ m 2, mul_comm (loop r q ^ m),
      inv_mul_eq_div, div_div, mul_comm (loop r q ^ m)]
  · intro a t ν h1 h2
    rw [hYpos t h1 h2]
    set s := s₀ ν h2
    set w : Γ.Walk (m + 1) a := .cons s a (Γ.mem_nbr_symm h1)
    set v := Γ.val ν a
    have hv : v ≠ 0 := Γ.val_ne_zero (Γ.mem_nbr_symm h1)
    have hright : S.P w * (((M.L m)⁻¹ : Bˣ) : B) = v⁻¹ • S.P w := by
      have e := congrArg (fun x => x * (((M.L m)⁻¹ : Bˣ) : B))
        (S.cons_mul_L s a (Γ.mem_nbr_symm h1) hm)
      simp only [Units.mul_inv_cancel_right, smul_mul_assoc] at e
      rw [eq_inv_smul_iff₀ hv]
      exact e.symm
    have hval : Γ.val a ν = ((r : ℂ) ^ 2)⁻¹ * v⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hv).mpr (Γ.val_mul_val h1)
    rw [← mul_assoc, (M.commute_L hη (hUm a t w)).eq, mul_assoc, M.L_succ_mul_E hη,
      mul_smul_comm, hval, mul_smul]
    congr 1
    calc U a t w * ((((M.L m)⁻¹ : Bˣ) : B) * M.E m)
        = U a t w * (S.P w * (((M.L m)⁻¹ : Bˣ) : B)) * M.E m := by
          rw [← mul_assoc, ← mul_assoc, hUP]
      _ = v⁻¹ • (U a t w * M.E m) := by
          rw [hright, mul_smul_comm, hUP, smul_mul_assoc]
  · intro X hX a a' t t'
    induction hX using Submodule.span_induction with
    | zero => rw [mul_zero, zero_mul]; exact zero_mem _
    | add X X' _ _ hX hX' => rw [mul_add, add_mul]; exact add_mem hX hX'
    | smul c X _ hX => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hX
    | mem X hX =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hX
      have e : S.P t * (u * M.E m * v) * S.P t' =
          ∑ w ∈ Γ.walks (m + 1), ∑ w' ∈ Γ.walks (m + 1),
            S.P t * u * (S.P w.2 * M.E m * S.P w'.2) * (v * S.P t') := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, S.sum_P _ le_rfl, one_mul,
          mul_assoc]
      rw [e]
      refine Submodule.sum_mem _ fun w _ => Submodule.sum_mem _ fun w' _ => ?_
      obtain ⟨b, w⟩ := w
      obtain ⟨b', w'⟩ := w'
      cases w with
      | @cons _ ν s b hb =>
      cases w' with
      | @cons _ ν' s' b' hb' =>
      simp only
      have e2 : S.P (.cons s b hb) * M.E m * S.P (.cons s' b' hb') =
          S.P (.cons s b hb) * M.E m * (S.P s * S.P s') * S.P (.cons s' b' hb') := by
        calc S.P (.cons s b hb) * M.E m * S.P (.cons s' b' hb')
            = S.P (.cons s b hb) * S.P s * M.E m * (S.P s' * S.P (.cons s' b' hb')) := by
              rw [S.cons_mul s b hb hm, S.mul_cons s' b' hb' hm]
          _ = _ := by rw [mul_assoc _ (S.P s) (M.E m), (hEs s).eq]; simp only [mul_assoc]
      by_cases hss : (⟨ν, s⟩ : Σ a, Γ.Walk m a) = ⟨ν', s'⟩
      swap
      · rw [e2, S.orth s s' hm.le hss, mul_zero, zero_mul, mul_zero, zero_mul]
        exact zero_mem _
      cases hss
      have hν : Γ.Reach m ν := s.reach
      obtain ⟨V, hVm, V', hV'm, hVV, -, hsV, hVs, hsV', hV's⟩ :=
        S.corner_eq s (s₀ ν hν) hm.le
      have e3 : S.P t * u * (S.P (.cons s b hb) * M.E m * S.P (.cons s b' hb')) * (v * S.P t') =
          S.P t * (u * V) * S.P (.cons (s₀ ν hν) b hb) * M.E m *
            (S.P (.cons (s₀ ν hν) b' hb') * (V' * v) * S.P t') := by
        calc S.P t * u * (S.P (.cons s b hb) * M.E m * S.P (.cons s b' hb')) * (v * S.P t')
            = S.P t * u * (S.P (.cons s b hb) * M.E m * (S.P s * S.P (.cons s b' hb'))) *
                (v * S.P t') := by rw [S.mul_cons s b' hb' hm]
          _ = S.P t * u * (S.P (.cons s b hb) * (M.E m * V) *
                (V' * S.P (.cons s b' hb'))) * (v * S.P t') := by
              rw [← hVV]; simp only [mul_assoc]
          _ = S.P t * u * ((S.P (.cons s b hb) * V) * M.E m *
                (V' * S.P (.cons s b' hb'))) * (v * S.P t') := by
              rw [← (M.commute_E_of_mem le_rfl hVm).eq]; simp only [mul_assoc]
          _ = _ := by
              rw [← S.mul_cons_eq hVm hsV hVs b hb hm, S.mul_cons_eq hV'm hsV' hV's b' hb' hm]
              simp only [mul_assoc]
      rw [e3]
      have hc1 : u * V ∈ M.level (m + 1) := mul_mem hu (M.mem_level_of_le hm.le hVm)
      have hc2 : V' * v ∈ M.level (m + 1) := mul_mem (M.mem_level_of_le hm.le hV'm) hv
      rcases eq_or_ne a b with rfl | hab
      swap
      · rw [S.corner_ne _ _ le_rfl hab _ hc1, zero_mul, zero_mul]
        exact zero_mem _
      rcases eq_or_ne b' a' with rfl | hab'
      swap
      · rw [S.corner_ne _ _ le_rfl hab' _ hc2, mul_zero]
        exact zero_mem _
      obtain ⟨l, hl⟩ := S.exists_eq_smul_corner (t := t) (s := .cons (s₀ ν hν) a hb) le_rfl
        (hU'm _ _ _) (hU'U _ _ _) (hPU _ _ _) (hU'P _ _ _) hc1
      obtain ⟨l', hl'⟩ := S.exists_eq_smul_corner (t := .cons (s₀ ν hν) b' hb') (s := t') le_rfl
        (hUm _ _ _) (hUU b' t' (.cons (s₀ ν hν) b' hb')) (hPU' _ _ _) (hUP _ _ _) hc2
      rw [hl, hl']
      simp only [smul_mul_assoc, mul_smul_comm]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
      have hκ : κ b' ν * loop r q ≠ 0 :=
        mul_ne_zero (div_ne_zero (Γ.D_ne_zero ν) (mul_ne_zero hx (Γ.D_ne_zero b'))) hx
      have e4 : U a t (.cons (s₀ ν hν) a hb) * M.E m * U' b' t' (.cons (s₀ ν hν) b' hb') =
          (κ b' ν * loop r q)⁻¹ • (Y t ν * Y' t' ν) := by
        have e5 : ∀ W W' : B, W * M.E m * (M.E m * W') = loop r q • (W * M.E m * W') := fun W W' => by
          rw [mul_assoc W, ← mul_assoc (M.E m) (M.E m), hEE, smul_mul_assoc, mul_smul_comm,
            mul_assoc W]
        rw [hYpos t (Γ.mem_nbr_symm hb) hν, hY'pos t' (Γ.mem_nbr_symm hb') hν, mul_smul_comm,
          e5, smul_smul, smul_smul, mul_assoc (κ b' ν * loop r q)⁻¹, inv_mul_cancel₀ hκ,
          one_smul]
      rw [e4]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨ν, Γ.mem_nbr_symm hb, Γ.mem_nbr_symm hb', hν, rfl⟩

end MarkovModel

end BMW
