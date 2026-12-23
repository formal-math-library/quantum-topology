/-
Coordinates of deformed chains on stack charts.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedChain
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Coordinates of deformed chains on stack charts

Let `e` square to zero and let `z` be deformed to `z - c k e` at the step `k`. A deformed chain
framed by the stacks of a word is determined by one coordinate for each step, as a vector killed by
`z - q` which vanishes on the stacks and their tops is zero. Conversely all coordinates occur as
long as the chain is shorter than the Jordan blocks: then the entries of the member `k` vanish in
the rows above `k`, and those in the row `k` are killed by `e`.

## Main definitions and results

* `CautisKamnitzer.deformationParam`: the parameters `c k e`.
* `CautisKamnitzer.HasStepCoords`: the coordinates of a deformed chain.
* `CautisKamnitzer.exists_hasStepCoords`, `CautisKamnitzer.IsDeformedChain.eq_of_hasStepCoords`
* `CautisKamnitzer.exists_isDeformedChain`: all coordinates occur.
-/

noncomputable section

namespace Submodule

/-- Two submodules with one frame, one inside the other, are equal. -/
theorem IsFramed.eq_of_le {A : Type*} [CommRing A] {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {S T : Submodule A (ι → A)} {s : κ → ι} (hS : S.IsFramed s) (hT : T.IsFramed s) (h : S ≤ T) :
    S = T := by
  obtain ⟨M, hM⟩ := hS
  obtain ⟨M', hM'⟩ := hT
  refine le_antisymm h fun x hx => ?_
  have h0 : x - M.mulVec (x ∘ s) = 0 := by
    refine hM'.eq_zero_of_comp (sub_mem hx (h (hM.mulVec_mem _))) (funext fun l => ?_)
    have := congrFun (hM.mulVec_comp (x ∘ s)) l
    simp only [Function.comp_apply] at this
    simp [this]
  rw [sub_eq_zero.1 h0]
  exact hM.mulVec_mem _

end Submodule

namespace CautisKamnitzer

open Submodule Matrix

variable {A B : Type} [CommRing A] [CommRing B] {N n k : ℕ}

/-- The parameters `c k e` of a deformation in the direction `c`, zero beyond the chain. -/
def deformationParam [Algebra ℂ A] (c : Fin n → ℂ) (e : A) : ℕ → A :=
  fun k => if h : k < n then algebraMap ℂ A (c ⟨k, h⟩) * e else 0

/-- They are multiples of `e`. -/
theorem deformationParam_eq [Algebra ℂ A] (c : Fin n → ℂ) (e : A) (k : ℕ) :
    ∃ γ : A, deformationParam c e k = γ * e := by
  unfold deformationParam
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, (zero_mul e).symm⟩

/-- They vanish with `e`. -/
theorem deformationParam_zero [Algebra ℂ A] (c : Fin n → ℂ) (k : ℕ) :
    deformationParam c (0 : A) k = 0 := by
  simp [deformationParam]

/-- An algebra map carries them to those of the image of `e`. -/
theorem map_deformationParam [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (c : Fin n → ℂ) (e : A)
    (k : ℕ) : f (deformationParam c e k) = deformationParam c (f e) k := by
  unfold deformationParam
  split_ifs <;> simp

/-- A vector vanishing on the stacks and their tops which `z - q` maps into the member is zero. -/
theorem eq_zero_of_shift_sub_mem {f : Fin k → Fin 2 × Fin N} {a : Fin 2 → ℕ}
    {S : Submodule A (Fin 2 × Fin N → A)} {M : Matrix (Fin 2 × Fin N) (Fin k) A}
    (hf : IsStack f a) (hM : S.IsFrameMatrix f M) {q : A} {d : Fin 2 × Fin N → A}
    (hd : shift A N d - q • d ∈ S) (h0 : d ∘ f = 0) (htop : ∀ c, d (top hf c) = 0) : d = 0 := by
  have hle (c : Fin 2) (j : Fin N) (hj : (j : ℕ) ≤ a c) : d (c, j) = 0 := by
    rcases hj.eq_or_lt with hj | hj
    · have := htop c
      rwa [top, show (⟨a c, hf.1 c⟩ : Fin N) = j from Fin.ext hj.symm] at this
    · obtain ⟨l, hl⟩ := hf.2.2 c j hj
      simpa [hl] using congrFun h0 l
  have hz : shift A N d - q • d = 0 := by
    refine hM.eq_zero_of_comp hd (funext fun l => ?_)
    rw [Function.comp_apply, Pi.sub_apply, Pi.smul_apply,
      show d (f l) = 0 from congrFun h0 l, smul_zero, sub_zero, Pi.zero_apply]
    by_cases h : ((f l).2 : ℕ) + 1 < N
    · exact (shift_apply_of_lt d _ _ h).trans (hle _ _ (hf.2.1 l))
    · exact shift_apply_of_le d _ _ (Nat.le_of_not_lt h)
  funext ⟨c, j⟩
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact hle c ⟨0, hj⟩ (Nat.zero_le _)
  | succ j ih =>
    have h1 := congrFun hz (c, ⟨j, Nat.lt_of_succ_lt hj⟩)
    rw [Pi.sub_apply, Pi.smul_apply, shift_apply_of_lt d c ⟨j, Nat.lt_of_succ_lt hj⟩ hj,
      ih (Nat.lt_of_succ_lt hj), Pi.zero_apply, smul_zero, sub_zero] at h1
    exact h1

/-- The entries vanish in the rows above `k`, and those in the row `k` are killed by `e`. -/
def IsLow (e : A) (k : ℕ) (v : Fin 2 × Fin N → A) : Prop :=
  ∀ (b : Fin 2) (j : Fin N),
    (k < (j : ℕ) → v (b, j) = 0) ∧ (k ≤ (j : ℕ) → e * v (b, j) = 0)

/-- One more step of a deformed chain keeps this one row higher. -/
theorem IsLow.succ {e γ : A} (he : e * e = 0) {v : Fin 2 × Fin N → A}
    (h : IsLow e k (shift A N v - (γ * e) • v)) : IsLow e (k + 1) v := by
  have hrow (b : Fin 2) (j : ℕ) (hj : j + 1 < N) : v (b, ⟨j + 1, hj⟩) =
      (shift A N v - (γ * e) • v) (b, ⟨j, Nat.lt_of_succ_lt hj⟩) +
        γ * (e * v (b, ⟨j, Nat.lt_of_succ_lt hj⟩)) := by
    rw [Pi.sub_apply, Pi.smul_apply, shift_apply_of_lt v b ⟨j, Nat.lt_of_succ_lt hj⟩ hj, smul_eq_mul]
    ring
  have hkill (b : Fin 2) (j : ℕ) (hj : j < N) (hk : k + 1 ≤ j) : e * v (b, ⟨j, hj⟩) = 0 := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hrow b i hj, mul_add, (h b ⟨i, Nat.lt_of_succ_lt hj⟩).2 (by show k ≤ i; omega), zero_add,
      show e * (γ * (e * v (b, ⟨i, Nat.lt_of_succ_lt hj⟩))) =
        γ * (e * e * v (b, ⟨i, Nat.lt_of_succ_lt hj⟩)) by ring, he, zero_mul, mul_zero]
  refine fun b j => ⟨fun hk => ?_, fun hk => hkill b j j.2 hk⟩
  obtain ⟨j, hj⟩ := j
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp only at hk; omega⟩
  simp only at hk
  rw [hrow b i hj, (h b ⟨i, Nat.lt_of_succ_lt hj⟩).1 (by show k < i; omega),
    hkill b i _ (by omega), mul_zero, add_zero]

/-- The members of a deformed chain are low. -/
theorem IsDeformedChain.isLow {p : ℕ → A} {L : ℕ → Submodule A (Fin 2 × Fin N → A)}
    (h : IsDeformedChain n p L) {e : A} (he : e * e = 0) (hp : ∀ k, ∃ γ, p k = γ * e) {k : ℕ}
    (hk : k ≤ n) {v : Fin 2 × Fin N → A} (hv : v ∈ L k) : IsLow e k v := by
  induction k generalizing v with
  | zero =>
    rw [h.1, Submodule.mem_bot] at hv
    subst hv
    exact fun b j => ⟨fun _ => rfl, fun _ => mul_zero e⟩
  | succ k ih =>
    obtain ⟨γ, hγ⟩ := hp k
    have := ih (Nat.le_of_succ_le hk) ((h.2 k hk).2 v hv)
    rw [hγ] at this
    exact this.succ he

/-- The vector below a member in the rows read from the bottom by `z - q`. -/
def deformedRow (M : Matrix (Fin 2 × Fin N) (Fin k) A) (f : Fin k → Fin 2 × Fin N)
    (a : Fin 2 → ℕ) (q : A) (α : Fin 2 → A) (b : Fin 2) : ℕ → A
  | 0 => if a b = 0 then α b else 0
  | j + 1 => (if h : j < N then (M *ᵥ liftCoeff f a α) (b, ⟨j, h⟩) else 0) +
      q * deformedRow M f a q α b j

/-- Up to the tops of the stacks the rows are as prescribed. -/
theorem deformedRow_of_le {f : Fin k → Fin 2 × Fin N} {a : Fin 2 → ℕ}
    {S : Submodule A (Fin 2 × Fin N → A)} {M : Matrix (Fin 2 × Fin N) (Fin k) A}
    (hf : IsStack f a) (hM : S.IsFrameMatrix f M) (q : A) (α : Fin 2 → A) (b : Fin 2) {j : ℕ}
    (hj : j ≤ a b) : deformedRow M f a q α b j = if j = a b then α b else 0 := by
  induction j with
  | zero => simp [deformedRow, eq_comm]
  | succ j ih =>
    have hjN : j < N := by have := hf.1 b; omega
    obtain ⟨l, hl⟩ := hf.2.2 b ⟨j, hjN⟩ (show j < a b by omega)
    have h1 := congrFun (hM.mulVec_comp (liftCoeff f a α)) l
    simp only [Function.comp_apply, hl] at h1
    rw [deformedRow, dif_pos hjN, h1, ih (by omega), if_neg (by omega), mul_zero, add_zero]
    simp [liftCoeff, hl]

/-- **One step of a deformed chain**: below the Jordan blocks every pair of values on the tops is
that of a vector which `z - q` maps into a low member and which vanishes on the stacks. -/
theorem exists_vector_of_isLow {f : Fin k → Fin 2 × Fin N} {a : Fin 2 → ℕ}
    {S : Submodule A (Fin 2 × Fin N → A)} {M : Matrix (Fin 2 × Fin N) (Fin k) A}
    (hf : IsStack f a) (hM : S.IsFrameMatrix f M) {e γ : A} (he : e * e = 0)
    (hS : ∀ u ∈ S, IsLow e k u) (hkN : k + 1 < N) (α : Fin 2 → A) :
    ∃ v : Fin 2 × Fin N → A, shift A N v - (γ * e) • v ∈ S ∧ v ∘ f = 0 ∧
      ∀ c, v (top hf c) = α c := by
  let row := deformedRow M f a (γ * e) α
  refine ⟨fun x => row x.1 x.2, ?_, ?_, fun c => ?_⟩
  · have hu := hS _ (hM.mulVec_mem (liftCoeff f a α))
    convert hM.mulVec_mem (liftCoeff f a α) using 1
    funext ⟨b, j⟩
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : (j : ℕ) + 1 < N
    · rw [shift_apply_of_lt _ b j hj]
      show row b ((j : ℕ) + 1) - γ * e * row b j = _
      simp only [row, deformedRow, dif_pos j.2, Fin.eta]
      ring
    · rw [shift_apply_of_le _ b j (Nat.le_of_not_lt hj), (hu b j).1 (by omega), zero_sub,
        neg_eq_zero]
      show γ * e * row b j = 0
      obtain ⟨i, hi⟩ : ∃ i, (j : ℕ) = i + 1 := ⟨(j : ℕ) - 1, by omega⟩
      have hiN : i < N := by omega
      rw [hi]
      simp only [row, deformedRow, dif_pos hiN]
      linear_combination γ * (hu b ⟨i, hiN⟩).2 (show k ≤ i by omega) +
        γ * γ * deformedRow M f a (γ * e) α b i * he
  · funext l
    show row (f l).1 (f l).2 = 0
    rw [show row = deformedRow M f a (γ * e) α from rfl,
      deformedRow_of_le hf hM _ _ _ (hf.2.1 l).le, if_neg (hf.2.1 l).ne]
  · show row c (a c) = α c
    rw [show row = deformedRow M f a (γ * e) α from rfl, deformedRow_of_le hf hM _ _ _ le_rfl,
      if_pos rfl]

/-- The members are framed by the stacks of the word. -/
def IsStackFramed (w : ℕ → Fin 2) (hn : n ≤ N) (L : ℕ → Submodule A (Fin 2 × Fin N → A)) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ n), (L k).IsFramed (stack w (hk.trans hn))

/-- The coordinates of a deformed chain on a stack chart: the values off the word of the vectors
normalised on the stacks. -/
def HasStepCoords (w : ℕ → Fin 2) (hn : n ≤ N) (L : ℕ → Submodule A (Fin 2 × Fin N → A))
    (t : Fin n → A) : Prop :=
  ∀ i : Fin n, ∃ v ∈ L (i + 1), v ∘ stack w ((i.2.trans_le hn).le) = 0 ∧
    v (top (isStack_stack w (i.2.trans_le hn)) (w i)) = 1 ∧
    v (top (isStack_stack w (i.2.trans_le hn)) (1 - w i)) = t i

/-- Base change keeps coordinates. -/
theorem HasStepCoords.map {w : ℕ → Fin 2} {hn : n ≤ N}
    {L : ℕ → Submodule A (Fin 2 × Fin N → A)} {t : Fin n → A} (h : HasStepCoords w hn L t)
    (f : A →+* B) : HasStepCoords w hn (fun k => coordMap f (L k)) (f ∘ t) := fun i => by
  obtain ⟨v, hv, h0, h1, ht⟩ := h i
  refine ⟨f ∘ v, comp_mem_coordMap hv, funext fun l => ?_, ?_, ?_⟩
  · show f ((v ∘ stack w _) l) = 0
    rw [h0, Pi.zero_apply, map_zero]
  · rw [Function.comp_apply, h1, map_one]
  · rw [Function.comp_apply, ht]
    rfl

/-- Every deformed chain framed by stacks has coordinates. -/
theorem exists_hasStepCoords {w : ℕ → Fin 2} {hn : n ≤ N}
    {L : ℕ → Submodule A (Fin 2 × Fin N → A)} (hL : IsStackFramed w hn L) :
    ∃ t : Fin n → A, HasStepCoords w hn L t := by
  choose M hM using fun i : Fin n => hL (i + 1) i.2
  refine ⟨fun i => M i (top (isStack_stack w (i.2.trans_le hn)) (1 - w i)) (Fin.last _),
    fun i => ⟨fun x => M i x (Fin.last _), (hM i).col_mem _, funext fun l => ?_, ?_, rfl⟩⟩
  · have := congrFun (congrFun (hM i).1 l.castSucc) (Fin.last _)
    rw [one_apply_ne (Fin.castSucc_ne_last l)] at this
    exact this
  · have := congrFun (congrFun (hM i).1 (Fin.last _)) (Fin.last _)
    rw [one_apply_eq, stack_succ w (i.2.trans_le hn), submatrix_apply, Fin.snoc_last] at this
    exact this

/-- **Coordinates determine a deformed chain.** -/
theorem IsDeformedChain.eq_of_hasStepCoords {p : ℕ → A}
    {L L' : ℕ → Submodule A (Fin 2 × Fin N → A)} (h : IsDeformedChain n p L)
    (h' : IsDeformedChain n p L') {w : ℕ → Fin 2} {hn : n ≤ N} (hL : IsStackFramed w hn L)
    (hL' : IsStackFramed w hn L') {t : Fin n → A} (ht : HasStepCoords w hn L t)
    (ht' : HasStepCoords w hn L' t) {k : ℕ} (hk : k ≤ n) : L k = L' k := by
  induction k with
  | zero => rw [h.1, h'.1]
  | succ k ih =>
    have hk' : k < n := hk
    have hkN : k < N := hk'.trans_le hn
    have e := ih hk'.le
    obtain ⟨M, hM⟩ := hL k hk'.le
    obtain ⟨v, hv, hv0, hv1, hvt⟩ := ht ⟨k, hk'⟩
    obtain ⟨v', hv', hv0', hv1', hvt'⟩ := ht' ⟨k, hk'⟩
    have hd : v - v' = 0 := by
      refine eq_zero_of_shift_sub_mem (isStack_stack w hkN) hM (q := p k) ?_ ?_ fun c => ?_
      · have h1 := (h.2 k hk').2 v hv
        have h2 := e.symm ▸ (h'.2 k hk').2 v' hv'
        convert sub_mem h1 h2 using 1
        rw [map_sub]
        module
      · funext l
        rw [Function.comp_apply, Pi.sub_apply,
          show v (stack w _ l) = 0 from congrFun hv0 l,
          show v' (stack w _ l) = 0 from congrFun hv0' l, sub_zero]
        rfl
      · rw [Pi.sub_apply]
        rcases eq_or_ne c (w k) with rfl | hc
        · rw [hv1, hv1', sub_self]
        · rw [show c = 1 - w k by omega, hvt, hvt', sub_self]
    obtain rfl := sub_eq_zero.1 hd
    have hfr : (L k ⊔ span A {v}).IsFramed (stack w (hk.trans hn)) := by
      rw [stack_succ w hkN]
      exact ⟨_, isFrameMatrix_extend hM hv0 hv1⟩
    rw [← hfr.eq_of_le (hL (k + 1) hk) (sup_le (h.2 k hk').1 ((span_singleton_le_iff_mem _ _).2 hv)),
      hfr.eq_of_le (hL' (k + 1) hk)
        (sup_le (e.symm ▸ (h'.2 k hk').1) ((span_singleton_le_iff_mem _ _).2 hv'))]

/-- **All coordinates occur** for chains shorter than the Jordan blocks. -/
theorem exists_isDeformedChain [Algebra ℂ A] (w : ℕ → Fin 2) (hn : n < N) (c : Fin n → ℂ) {e : A}
    (he : e * e = 0) (t : Fin n → A) :
    ∃ L : ℕ → Submodule A (Fin 2 × Fin N → A), IsDeformedChain n (deformationParam c e) L ∧
      IsStackFramed w hn.le L ∧ HasStepCoords w hn.le L t := by
  suffices h : ∀ m, ∀ hm : m ≤ n, ∃ L : ℕ → Submodule A (Fin 2 × Fin N → A),
      IsDeformedChain m (deformationParam c e) L ∧ IsStackFramed w (hm.trans hn.le) L ∧
        HasStepCoords w (hm.trans hn.le) L fun i => t (Fin.castLE hm i) from h n le_rfl
  intro m
  induction m with
  | zero =>
    exact fun _ => ⟨fun _ => ⊥, ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩, fun k hk => by
      obtain rfl := Nat.le_zero.1 hk
      exact ⟨0, Matrix.ext fun i => i.elim0,
        by rw [Matrix.mulVecLin_zero, LinearMap.range_zero]⟩, fun i => i.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨L, hL, hfr, hco⟩ := ih (Nat.le_of_succ_le hm)
    have hmN : m + 1 < N := lt_of_le_of_lt hm hn
    obtain ⟨M, hM⟩ := hfr m le_rfl
    obtain ⟨γ, hγ⟩ := deformationParam_eq c e m
    obtain ⟨v, hvz, hv0, hvtop⟩ := exists_vector_of_isLow (isStack_stack w (by omega)) hM
      (γ := γ) he (fun u hu => hL.isLow he (deformationParam_eq c e) le_rfl hu) hmN
      (Chain.stepValues (w m) (t ⟨m, hm⟩))
    set P := L m ⊔ span A {v}
    have hv1 : v (top (isStack_stack w (show m < N by omega)) (w m)) = 1 :=
      (hvtop _).trans (if_pos rfl)
    refine ⟨Function.update L (m + 1) P, ⟨?_, fun k hk => ?_⟩, fun k hk => ?_, fun i => ?_⟩
    · rw [Function.update_of_ne (by omega)]
      exact hL.1
    · rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hk'
      · rw [Function.update_of_ne (show k ≠ k + 1 by omega), Function.update_self]
        refine ⟨le_sup_left, fun y hy => ?_⟩
        obtain ⟨l, hl, z, hz, rfl⟩ := mem_sup.1 hy
        obtain ⟨r, rfl⟩ := mem_span_singleton.1 hz
        have := add_mem (hL.shift_sub_mem le_rfl (deformationParam c e k) hl)
          ((L k).smul_mem r hvz)
        convert this using 1
        rw [map_add, map_smul, hγ]
        module
      · rw [Function.update_of_ne (show k ≠ m + 1 by omega),
          Function.update_of_ne (show k + 1 ≠ m + 1 by omega)]
        exact hL.2 k hk'
    · rcases hk.eq_or_lt with rfl | hk'
      · rw [Function.update_self, stack_succ w (show m < N by omega)]
        exact ⟨_, isFrameMatrix_extend hM hv0 hv1⟩
      · rw [Function.update_of_ne (by omega)]
        exact hfr k (Nat.le_of_lt_succ hk')
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · refine ⟨v, ?_, hv0, hv1, (hvtop _).trans (if_neg ?_)⟩
        · show v ∈ Function.update L (m + 1) P (m + 1)
          rw [Function.update_self]
          exact mem_sup_right (mem_span_singleton_self v)
        · show 1 - w m ≠ w m
          omega
      · obtain ⟨u, hu, h0, h1, h2⟩ := hco j
        refine ⟨u, ?_, h0, h1, h2⟩
        show u ∈ Function.update L (m + 1) P (j + 1)
        rw [Function.update_of_ne (show (j : ℕ) + 1 ≠ m + 1 by omega)]
        exact hu

end CautisKamnitzer

end
