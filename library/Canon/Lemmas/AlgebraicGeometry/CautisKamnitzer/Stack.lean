/-
The stack charts of the varieties of chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ChartRing
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Fibre
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Stack charts

A word `w` in the two blocks builds, one letter at a time, two stacks of coordinates; for `n ≤ N`
the chains framed by the stacks of `w` are the points of an affine space of dimension `n`, and
these charts cover all chains.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule Matrix

variable {A B : Type} [CommRing A] [CommRing B] {N n : ℕ}

namespace Chain

/-- The chain obtained by appending a member. -/
def snoc (L : Chain A N n) (P : Submodule A (Fin 2 × Fin N → A))
    (h₁ : L.space (Fin.last n) ≤ P) (h₂ : P.map (shift A N) ≤ L.space (Fin.last n))
    (h₃ : Module.Finite A ((Fin 2 × Fin N → A) ⧸ P))
    (h₄ : Module.Projective A ((Fin 2 × Fin N → A) ⧸ P))
    (h₅ : ∀ q : PrimeSpectrum A,
      Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ P) q + (n + 1) = 2 * N) :
    Chain A N (n + 1) where
  space := Fin.snoc (α := fun _ => Submodule A (Fin 2 × Fin N → A)) L.space P
  space_zero := by
    rw [show (0 : Fin (n + 1 + 1)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc, L.space_zero]
  le_succ i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Fin.succ_last] using h₁
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact L.le_succ j
  map_shift_le i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Fin.succ_last] using h₂
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact L.map_shift_le j
  finite_quotient i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      exact L.finite_quotient j
  projective_quotient i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      exact L.projective_quotient j
  rankAtStalk_quotient i q := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      simpa using h₅ q
    · rw [Fin.snoc_castSucc]
      simpa using L.rankAtStalk_quotient j q

theorem truncate_snoc (L : Chain A N n) (P h₁ h₂ h₃ h₄ h₅) :
    (L.snoc P h₁ h₂ h₃ h₄ h₅).truncate = L :=
  Chain.ext (funext fun i => by simp [truncate, snoc])

theorem snoc_space_last (L : Chain A N n) (P h₁ h₂ h₃ h₄ h₅) :
    (L.snoc P h₁ h₂ h₃ h₄ h₅).space (Fin.last (n + 1)) = P := by
  simp [snoc]

theorem ext_truncate {L L' : Chain A N (n + 1)} (h : L.truncate = L'.truncate)
    (hl : L.space (Fin.last (n + 1)) = L'.space (Fin.last (n + 1))) : L = L' := by
  refine Chain.ext (funext fun i => ?_)
  refine Fin.lastCases hl (fun j => ?_) i
  exact congrArg (fun K : Chain A N n => K.space j) h

theorem truncate_map (f : A →+* B) (L : Chain A N (n + 1)) :
    (L.map f).truncate = L.truncate.map f :=
  rfl

theorem subsingleton_zero : Subsingleton (Chain A N 0) :=
  ⟨fun L L' => Chain.ext (funext fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    rw [L.space_zero, L'.space_zero])⟩

theorem shift_mem_truncate (L : Chain A N (n + 1)) {v : Fin 2 × Fin N → A}
    (hv : v ∈ L.space (Fin.last (n + 1))) : shift A N v ∈ L.truncate.space (Fin.last n) :=
  L.shift_mem (Fin.last n) (by rwa [Fin.succ_last])

theorem truncate_last_le (L : Chain A N (n + 1)) :
    L.truncate.space (Fin.last n) ≤ L.space (Fin.last (n + 1)) := by
  have := L.le_succ (Fin.last n)
  rwa [Fin.succ_last] at this

end Chain

/-- The number of letters `c` among the first `k` letters of `w`. -/
def height (w : ℕ → Fin 2) (k : ℕ) (c : Fin 2) : ℕ :=
  ((Finset.range k).filter fun l => w l = c).card

theorem height_succ (w : ℕ → Fin 2) (k : ℕ) (c : Fin 2) :
    height w (k + 1) c = height w k c + if w k = c then 1 else 0 := by
  rw [height, height, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem height_le (w : ℕ → Fin 2) (k : ℕ) (c : Fin 2) : height w k c ≤ k :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem height_mono (w : ℕ → Fin 2) {k l : ℕ} (h : k ≤ l) (c : Fin 2) :
    height w k c ≤ height w l c :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem exists_height_eq (w : ℕ → Fin 2) {k : ℕ} {c : Fin 2} {j : ℕ} (h : j < height w k c) :
    ∃ l < k, w l = c ∧ height w l c = j := by
  induction k with
  | zero => simp [height] at h
  | succ k ih =>
    by_cases hj : j < height w k c
    · obtain ⟨l, hl, h'⟩ := ih hj
      exact ⟨l, hl.trans k.lt_succ_self, h'⟩
    · rw [height_succ] at h
      split_ifs at h with hk
      · exact ⟨k, k.lt_succ_self, hk, by omega⟩
      · omega

/-- The coordinates of the stacks of `w` after `k` steps, in the order of their arrival. -/
def stack (w : ℕ → Fin 2) {k : ℕ} (hk : k ≤ N) : Fin k → Fin 2 × Fin N :=
  fun l => (w l, ⟨height w l (w l), lt_of_le_of_lt (height_le w l _) (lt_of_lt_of_le l.2 hk)⟩)

theorem isStack_stack (w : ℕ → Fin 2) {k : ℕ} (hk : k < N) :
    IsStack (stack w hk.le) (height w k) := by
  refine ⟨fun c => lt_of_le_of_lt (height_le w k c) hk, fun l => ?_, fun c j hj => ?_⟩
  · have h1 := height_mono w (show (l : ℕ) + 1 ≤ k from l.2) (w l)
    rw [height_succ, if_pos rfl] at h1
    exact Nat.lt_of_succ_le h1
  · obtain ⟨l, hl, rfl, hlj⟩ := exists_height_eq w hj
    exact ⟨⟨l, hl⟩, Prod.ext rfl (Fin.ext hlj)⟩

theorem stack_succ (w : ℕ → Fin 2) {k : ℕ} (hk : k < N) :
    stack w (Nat.succ_le_of_lt hk) =
      Fin.snoc (stack w hk.le) (top (isStack_stack w hk) (w k)) := by
  funext l
  refine Fin.lastCases ?_ (fun j => ?_) l
  · rw [Fin.snoc_last]
    rfl
  · rw [Fin.snoc_castSucc]
    rfl

/-- The tuple of the stacks of a word. -/
def stackFrame (w : ℕ → Fin 2) (hn : n ≤ N) : Chain.Frame N n :=
  fun i => stack w (le_trans (Nat.le_of_lt_succ i.2) hn)

namespace Chain

theorem isFramedBy_stackFrame_succ (w : ℕ → Fin 2) (hn : n < N) (L : Chain A N (n + 1)) :
    L.IsFramedBy (stackFrame w (Nat.succ_le_of_lt hn)) ↔
      L.truncate.IsFramedBy (stackFrame w hn.le) ∧
        (L.space (Fin.last (n + 1))).IsFramed (stack w (Nat.succ_le_of_lt hn)) := by
  refine ⟨fun h => ⟨fun i => h i.castSucc, h (Fin.last _)⟩, fun h i => ?_⟩
  exact Fin.lastCases (motive := fun i => (L.space i).IsFramed (stackFrame w _ i)) h.2
    (fun j => h.1 j) i

variable (w : ℕ → Fin 2) (hn : n < N)

/-- The values on top of the stacks of the next vector in the chart coordinate `t`. -/
def stepValues (c : Fin 2) (t : A) : Fin 2 → A := fun d => if d = c then 1 else t

/-- The next vector in the chart coordinate `t`. -/
def stepVector (M : Matrix (Fin 2 × Fin N) (Fin n) A) (t : A) : Fin 2 × Fin N → A :=
  lift M (stack w hn.le) (height w n) (stepValues (w n) t)

variable {w hn}

theorem isFrameMatrix_step {L : Chain A N n} {M : Matrix (Fin 2 × Fin N) (Fin n) A}
    (hM : (L.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M) (t : A) :
    (L.space (Fin.last n) ⊔ span A {stepVector w hn M t}).IsFrameMatrix
      (stack w (Nat.succ_le_of_lt hn))
      (extendMatrix M (top (isStack_stack w hn) (w n)) (stepVector w hn M t)) := by
  rw [stack_succ w hn]
  refine isFrameMatrix_extend hM (lift_comp (isStack_stack w hn) hM _) ?_
  rw [stepVector, lift_top (isStack_stack w hn) hM, stepValues, if_pos rfl]

/-- The chain extended by the next vector in the chart coordinate `t`. -/
def step (L : Chain A N n) {M : Matrix (Fin 2 × Fin N) (Fin n) A}
    (hM : (L.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M) (t : A) : Chain A N (n + 1) :=
  L.snoc (L.space (Fin.last n) ⊔ span A {stepVector w hn M t}) le_sup_left
    (map_le_iff_le_comap.2 (sup_le
      (map_le_iff_le_comap.1 (by
        rintro _ ⟨v, hv, rfl⟩
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0
          rw [SetLike.mem_coe, show (Fin.last 0) = 0 from rfl, L.space_zero, Submodule.mem_bot]
            at hv
          rw [hv, map_zero]
          exact zero_mem _
        · have hlast : (Fin.last n) = Fin.succ ⟨n - 1, by omega⟩ :=
            Fin.ext (show n = n - 1 + 1 by omega)
          have hv' : v ∈ L.space (Fin.succ ⟨n - 1, by omega⟩) := hlast ▸ hv
          exact hlast ▸ L.le_succ _ (L.shift_mem _ hv')))
      ((span_singleton_le_iff_mem _ _).2 (shift_lift_mem hM
        (fun v hv => by simpa using L.space_le_ker_shift_pow (Fin.last n) hv) hn _))))
    (IsFramed.finite_quotient ⟨_, isFrameMatrix_step (hn := hn) hM t⟩)
    (IsFramed.projective_quotient ⟨_, isFrameMatrix_step (hn := hn) hM t⟩)
    (fun q => by
      have := IsFramed.rankAtStalk_quotient ⟨_, isFrameMatrix_step (hn := hn) hM t⟩ q
      rwa [Fintype.card_fin, card_index] at this)

theorem truncate_step (L : Chain A N n) {M : Matrix (Fin 2 × Fin N) (Fin n) A}
    (hM : (L.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M) (t : A) :
    (L.step (hn := hn) hM t).truncate = L :=
  truncate_snoc _ _ _ _ _ _ _

theorem step_space_last (L : Chain A N n) {M : Matrix (Fin 2 × Fin N) (Fin n) A}
    (hM : (L.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M) (t : A) :
    (L.step (hn := hn) hM t).space (Fin.last (n + 1)) =
      L.space (Fin.last n) ⊔ span A {stepVector w hn M t} :=
  snoc_space_last _ _ _ _ _ _ _

/-- Every chain framed by the stacks is a step over its truncation. -/
theorem exists_space_last_eq {L : Chain A N (n + 1)} {M : Matrix (Fin 2 × Fin N) (Fin n) A}
    (hM : (L.truncate.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M)
    (hL : (L.space (Fin.last (n + 1))).IsFramed (stack w (Nat.succ_le_of_lt hn))) :
    ∃ t : A, L.space (Fin.last (n + 1)) =
      L.truncate.space (Fin.last n) ⊔ span A {stepVector w hn M t} := by
  obtain ⟨K, hK⟩ := hL
  let v : Fin 2 × Fin N → A := fun x => K x (Fin.last n)
  have hv : v ∈ L.space (Fin.last (n + 1)) := hK.col_mem _
  have hKs (l : Fin (n + 1)) : v (stack w (Nat.succ_le_of_lt hn) l) =
      if l = Fin.last n then 1 else 0 := by
    have := congrFun (congrFun hK.1 l) (Fin.last n)
    rwa [one_apply] at this
  have h0 : v ∘ stack w hn.le = 0 := by
    funext l
    have := hKs l.castSucc
    rw [if_neg (Fin.castSucc_ne_last l)] at this
    exact this
  have htop : v (top (isStack_stack w hn) (w n)) = 1 := by
    have := hKs (Fin.last n)
    rwa [stack_succ w hn, Fin.snoc_last, if_pos rfl] at this
  have hlift := eq_lift_of_shift_mem (isStack_stack w hn) hM
    (fun u hu => by simpa using L.truncate.space_le_ker_shift_pow (Fin.last n) hu) hn
    (L.shift_mem_truncate hv) h0
  refine ⟨v (top (isStack_stack w hn) (1 - w n)), ?_⟩
  have hval : (fun c => v (top (isStack_stack w hn) c)) =
      stepValues (w n) (v (top (isStack_stack w hn) (1 - w n))) := by
    funext c
    rw [stepValues]
    split_ifs with h
    · rw [h, htop]
    · rw [show c = 1 - w n by omega]
  rw [hval] at hlift
  have hle : L.truncate.space (Fin.last n) ⊔
      span A {stepVector w hn M (v (top (isStack_stack w hn) (1 - w n)))} ≤
        L.space (Fin.last (n + 1)) :=
    sup_le L.truncate_last_le ((span_singleton_le_iff_mem _ _).2
      (by rw [stepVector, ← hlift]; exact hv))
  refine le_antisymm (fun u hu => ?_) hle
  have hE := isFrameMatrix_step (w := w) (hn := hn) hM (v (top (isStack_stack w hn) (1 - w n)))
  have hEK : K = extendMatrix M (top (isStack_stack w hn) (w n))
      (stepVector w hn M (v (top (isStack_stack w hn) (1 - w n)))) := by
    have := hK.eq_mul_submatrix fun b => hle (hE.col_mem b)
    rwa [hE.1, Matrix.mul_one] at this
  rw [← hK.mem_iff.1 hu, hEK]
  exact hE.mulVec_mem _

theorem stepVector_injective {M : Matrix (Fin 2 × Fin N) (Fin n) A}
  {L : Submodule A (Fin 2 × Fin N → A)}
    (hM : L.IsFrameMatrix (stack w hn.le) M) {t t' : A}
    (h : L ⊔ span A {stepVector w hn M t} = L ⊔ span A {stepVector w hn M t'}) : t = t' := by
  have hmem : stepVector w hn M t ∈ L ⊔ span A {stepVector w hn M t'} :=
    h ▸ mem_sup_right (mem_span_singleton_self _)
  obtain ⟨l, hl, x, hx, hlx⟩ := mem_sup.1 hmem
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx
  have hl0 : l = 0 := by
    refine hM.eq_zero_of_comp hl (funext fun i => ?_)
    have := congrFun hlx (stack w hn.le i)
    have e := fun s : A => congrFun (lift_comp (isStack_stack w hn) hM (stepValues (w n) s)) i
    simp only [Function.comp_apply, Pi.zero_apply] at e
    simpa [stepVector, e] using this
  have h1 := congrFun hlx (top (isStack_stack w hn) (w n))
  have h2 := congrFun hlx (top (isStack_stack w hn) (1 - w n))
  simp [hl0, stepVector, lift_top (isStack_stack w hn) hM, stepValues] at h1 h2
  rw [if_neg (by omega), if_neg (by omega)] at h2
  rw [← h2, h1, one_mul]

end Chain

end CautisKamnitzer
