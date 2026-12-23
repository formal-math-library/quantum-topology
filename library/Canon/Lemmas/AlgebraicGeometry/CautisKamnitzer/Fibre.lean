/-
The next member of a chain framed by two stacks of coordinates.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Chains

/-!
# The fibre over a framed member

Let `L` lie in the kernel of `z ^ k`, `k < N`, and be framed by the coordinates forming two stacks
of heights `a 0` and `a 1`.  The vectors of `z⁻¹ L` which vanish on the stacks are then given
freely by their values at the two coordinates on top of the stacks.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule Matrix

variable {A B : Type} [CommRing A] [CommRing B] {N k : ℕ}

/-- The coordinates `f` form two stacks of heights `a`. -/
def IsStack (f : Fin k → Fin 2 × Fin N) (a : Fin 2 → ℕ) : Prop :=
  (∀ c, a c < N) ∧ (∀ l, ((f l).2 : ℕ) < a (f l).1) ∧
    ∀ (c : Fin 2) (j : Fin N), (j : ℕ) < a c → ∃ l, f l = (c, j)

/-- The coordinate on top of the stack of the block `c`. -/
def top {a : Fin 2 → ℕ} {f : Fin k → Fin 2 × Fin N} (h : IsStack f a) (c : Fin 2) : Fin 2 × Fin N :=
  (c, ⟨a c, h.1 c⟩)

/-- The coordinates on the frame of `z v`, where `v` has the values `α` on top of the stacks. -/
def liftCoeff (f : Fin k → Fin 2 × Fin N) (a : Fin 2 → ℕ) :
    (Fin 2 → A) →ₗ[A] (Fin k → A) where
  toFun α l := if ((f l).2 : ℕ) + 1 = a (f l).1 then α (f l).1 else 0
  map_add' α β := by funext l; by_cases h : ((f l).2 : ℕ) + 1 = a (f l).1 <;> simp [h]
  map_smul' r α := by funext l; by_cases h : ((f l).2 : ℕ) + 1 = a (f l).1 <;> simp [h]

/-- The vector of `z⁻¹ L` which vanishes on the frame and has the values `α` on top. -/
def lift (M : Matrix (Fin 2 × Fin N) (Fin k) A) (f : Fin k → Fin 2 × Fin N) (a : Fin 2 → ℕ) :
    (Fin 2 → A) →ₗ[A] (Fin 2 × Fin N → A) :=
  LinearMap.pi fun p =>
    if (p.2 : ℕ) = 0 then (if a p.1 = 0 then LinearMap.proj p.1 else 0)
    else LinearMap.proj (p.1, (⟨(p.2 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.2.2⟩ : Fin N))
      ∘ₗ M.mulVecLin ∘ₗ liftCoeff f a

variable {f : Fin k → Fin 2 × Fin N} {a : Fin 2 → ℕ}
  {L : Submodule A (Fin 2 × Fin N → A)} {M : Matrix (Fin 2 × Fin N) (Fin k) A}

theorem lift_apply_zero (α : Fin 2 → A) (c : Fin 2) (j : Fin N) (hj : (j : ℕ) = 0) :
    lift M f a α (c, j) = if a c = 0 then α c else 0 := by
  rw [lift, LinearMap.pi_apply, if_pos hj]
  split_ifs <;> rfl

theorem lift_apply_succ (α : Fin 2 → A) (c : Fin 2) (j : Fin N) (h : (j : ℕ) + 1 < N) :
    lift M f a α (c, ⟨j + 1, h⟩) = (M *ᵥ liftCoeff f a α) (c, j) := by
  rw [lift, LinearMap.pi_apply, if_neg (Nat.succ_ne_zero _)]
  rfl

theorem shift_lift (hM : L.IsFrameMatrix f M)
    (hker : L ≤ LinearMap.ker (shift A N ^ k)) (hk : k < N) (α : Fin 2 → A) :
    shift A N (lift M f a α) = M *ᵥ liftCoeff f a α := by
  funext ⟨c, j⟩
  by_cases h : (j : ℕ) + 1 < N
  · rw [shift_apply_of_lt _ _ _ h, lift_apply_succ]
  · rw [shift_apply_of_le _ _ _ (Nat.le_of_not_lt h),
      mem_ker_shift_pow.1 (hker (hM.mulVec_mem _)) c j (by omega)]

theorem shift_lift_mem (hM : L.IsFrameMatrix f M)
    (hker : L ≤ LinearMap.ker (shift A N ^ k)) (hk : k < N) (α : Fin 2 → A) :
    shift A N (lift M f a α) ∈ L :=
  shift_lift hM hker hk α ▸ hM.mulVec_mem _

theorem lift_apply_eq (hf : IsStack f a) (hM : L.IsFrameMatrix f M) (α : Fin 2 → A) (c : Fin 2)
    (j : Fin N) (hj : (j : ℕ) ≤ a c) :
    lift M f a α (c, j) = if (j : ℕ) = a c then α c else 0 := by
  rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
  · rw [lift_apply_zero _ _ _ h0, h0]
    simp [eq_comm]
  · obtain ⟨l, hl⟩ := hf.2.2 c ⟨(j : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
      (show (j : ℕ) - 1 < a c by omega)
    have hjj : j = ⟨(j : ℕ) - 1 + 1, by omega⟩ := Fin.ext (show (j : ℕ) = (j : ℕ) - 1 + 1 by omega)
    conv_lhs => rw [hjj]
    rw [lift_apply_succ α c ⟨(j : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ (by
      show (j : ℕ) - 1 + 1 < N; omega), ← hl]
    change ((M *ᵥ liftCoeff f a α) ∘ f) l = _
    rw [hM.mulVec_comp]
    simp only [liftCoeff, LinearMap.coe_mk, AddHom.coe_mk, hl]
    simp [Nat.sub_add_cancel h0]

theorem lift_comp (hf : IsStack f a) (hM : L.IsFrameMatrix f M) (α : Fin 2 → A) :
    lift M f a α ∘ f = 0 := by
  funext l
  rw [Function.comp_apply, Pi.zero_apply, lift_apply_eq hf hM α (f l).1 (f l).2 (hf.2.1 l).le,
    if_neg (hf.2.1 l).ne]

theorem lift_top (hf : IsStack f a) (hM : L.IsFrameMatrix f M) (α : Fin 2 → A) (c : Fin 2) :
    lift M f a α (top hf c) = α c := by
  rw [top, lift_apply_eq hf hM α c ⟨a c, hf.1 c⟩ le_rfl, if_pos rfl]

/-- A vector of `z⁻¹ L` which vanishes on the stacks and on their tops is zero. -/
theorem eq_zero_of_shift_mem (hf : IsStack f a) (hM : L.IsFrameMatrix f M)
    {v : Fin 2 × Fin N → A} (hv : shift A N v ∈ L)
    (h0 : v ∘ f = 0) (htop : ∀ c, v (top hf c) = 0) : v = 0 := by
  have hle (c : Fin 2) (j : Fin N) (hj : (j : ℕ) ≤ a c) : v (c, j) = 0 := by
    rcases hj.eq_or_lt with hj | hj
    · have := htop c
      rwa [top, show (⟨a c, hf.1 c⟩ : Fin N) = j from Fin.ext hj.symm] at this
    · obtain ⟨l, hl⟩ := hf.2.2 c j hj
      simpa [hl] using congrFun h0 l
  have hz : shift A N v = 0 := by
    refine hM.eq_zero_of_comp hv (funext fun l => ?_)
    rw [Function.comp_apply, Pi.zero_apply]
    by_cases h : ((f l).2 : ℕ) + 1 < N
    · exact (shift_apply_of_lt v _ _ h).trans (hle _ _ (hf.2.1 l))
    · exact shift_apply_of_le v _ _ (Nat.le_of_not_lt h)
  funext ⟨c, j⟩
  rcases Nat.eq_zero_or_pos (j : ℕ) with h0' | h0'
  · exact hle c j (by omega)
  · have := congrFun hz (c, ⟨(j : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩)
    rw [shift_apply_of_lt _ _ _ (show (j : ℕ) - 1 + 1 < N by omega), Pi.zero_apply] at this
    rwa [show (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin N) = j from
      Fin.ext (show (j : ℕ) - 1 + 1 = j by omega)] at this

/-- A vector of `z⁻¹ L` vanishing on the stacks is the lift of its values on top. -/
theorem eq_lift_of_shift_mem (hf : IsStack f a) (hM : L.IsFrameMatrix f M)
    (hker : L ≤ LinearMap.ker (shift A N ^ k)) (hk : k < N) {v : Fin 2 × Fin N → A}
    (hv : shift A N v ∈ L) (h0 : v ∘ f = 0) :
    v = lift M f a fun c => v (top hf c) := by
  refine sub_eq_zero.1 (eq_zero_of_shift_mem hf hM ?_ ?_ fun c => ?_)
  · rw [map_sub]
    exact sub_mem hv (shift_lift_mem hM hker hk _)
  · funext l
    have h1 := congrFun h0 l
    have h2 := congrFun (lift_comp hf hM fun c => v (top hf c)) l
    simp only [Function.comp_apply, Pi.zero_apply] at h1 h2
    simp only [Function.comp_apply, Pi.sub_apply, Pi.zero_apply, h1, h2, sub_zero]
  · rw [Pi.sub_apply, lift_top hf hM, sub_self]

/-- The part of a vector outside the frame. -/
def residual (M : Matrix (Fin 2 × Fin N) (Fin k) A) (f : Fin k → Fin 2 × Fin N)
    (v : Fin 2 × Fin N → A) : Fin 2 × Fin N → A :=
  v - M *ᵥ (v ∘ f)

theorem residual_comp (hM : L.IsFrameMatrix f M) (v : Fin 2 × Fin N → A) :
    residual M f v ∘ f = 0 := by
  have := hM.mulVec_comp (v ∘ f)
  funext l
  have hl := congrFun this l
  simp only [Function.comp_apply] at hl
  simp [residual, hl]

/-- The frame matrix of the member after `L` through the vector `v`. -/
def extendMatrix (M : Matrix (Fin 2 × Fin N) (Fin k) A) (p : Fin 2 × Fin N)
    (v : Fin 2 × Fin N → A) : Matrix (Fin 2 × Fin N) (Fin (k + 1)) A :=
  Matrix.of fun x => Fin.snoc (fun b => M x b - M p b * v x) (v x)

theorem isFrameMatrix_extend (hM : L.IsFrameMatrix f M) {p : Fin 2 × Fin N}
    {v : Fin 2 × Fin N → A} (hv : v ∘ f = 0) (hp : v p = 1) :
    (L ⊔ span A {v}).IsFrameMatrix (Fin.snoc f p) (extendMatrix M p v) := by
  refine ⟨?_, le_antisymm (sup_le ?_ ?_) ?_⟩
  · ext r b
    have hM1 (r' b' : Fin k) : M (f r') b' = (1 : Matrix _ _ A) r' b' := by
      rw [← hM.1]; rfl
    have hv1 (r' : Fin k) : v (f r') = 0 := congrFun hv r'
    refine Fin.lastCases ?_ (fun r' => ?_) r <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;>
      simp [extendMatrix, hp, hv1, hM1, one_apply, Fin.castSucc_ne_last,
        (Fin.castSucc_ne_last _).symm,
        Fin.castSucc_inj]
  · rintro u hu
    refine ⟨Fin.snoc (u ∘ f) (u p), funext fun x => ?_⟩
    have h1 := congrFun (hM.mem_iff.1 hu) x
    have h2 := congrFun (hM.mem_iff.1 hu) p
    simp only [mulVec, dotProduct] at h1 h2
    simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_castSucc, extendMatrix,
      Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, sub_mul, Finset.sum_sub_distrib, h1]
    rw [show ∑ b, M p b * v x * (u ∘ f) b = v x * ∑ b, M p b * (u ∘ f) b by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring, h2]
    ring
  · rw [span_singleton_le_iff_mem]
    refine ⟨Pi.single (Fin.last k) 1, funext fun x => ?_⟩
    simp [extendMatrix, mulVec, dotProduct, Pi.single_apply]
  · rintro _ ⟨x, rfl⟩
    have : (extendMatrix M p v).mulVecLin x = ∑ b, x b • fun c => extendMatrix M p v c b := by
      funext c
      simp [mulVec, dotProduct, mul_comm]
    rw [this]
    refine sum_mem fun b _ => smul_mem _ _ ?_
    refine Fin.lastCases ?_ (fun b' => ?_) b
    · simpa [extendMatrix] using mem_sup_right (S := L) (mem_span_singleton_self v)
    · rw [show (fun c => extendMatrix M p v c b'.castSucc) = (fun c => M c b') - M p b' • v by
        funext c; simp [extendMatrix]]
      exact sub_mem (mem_sup_left (hM.col_mem b'))
        (smul_mem _ _ (mem_sup_right (mem_span_singleton_self v)))

end CautisKamnitzer
