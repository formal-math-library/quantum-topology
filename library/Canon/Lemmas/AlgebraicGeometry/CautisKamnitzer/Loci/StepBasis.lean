/-
The two factors of the equation of a crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Relations

/-!
# The two factors of the equation of a crossing

Let a vector `e` and a form `c` give a basis of the step from `L k` to `L (k+1)`.  For chains `L`,
`L'` related by the crossing at `a`, with bases `(c, e)` of the step from `L (a+1)` to `L (a+2)` and
`(c', e')` of the one from `L' a` to `L' (a+1)`, the inclusion and `z` give `s = ⟨c, e'⟩` and
`q = ⟨c', z e⟩`.  The pairs with `s = 0` are the equal ones, those with `q = 0` lie over the
correspondence of the cap, and `s q = 0`: the two components of the crossing of Cautis and
Kamnitzer.

## Main definitions and results

* `CautisKamnitzer.Chain.IsStepBasis`, `CautisKamnitzer.Chain.exists_isStepBasis`
* `CautisKamnitzer.Chain.CrossRel.eq_iff_dotProduct`
* `CautisKamnitzer.Chain.CrossRel.map_shift_le_iff_dotProduct`
* `CautisKamnitzer.Chain.CrossRel.dotProduct_mul_dotProduct`
* `CautisKamnitzer.Chain.CrossRel.dotProduct_shift_eq`
-/

noncomputable section

namespace CautisKamnitzer.Chain

open Submodule Matrix

variable {A B : Type} [CommRing A] [CommRing B] {N n a k : ℕ} {L L' : Chain A N n}
  {c c' e e' : Fin 2 × Fin N → A}

/-- The vector `e` and the form `c` are dual bases of `L (k+1) / L k`. -/
def IsStepBasis (L : Chain A N n) (k : ℕ) (c e : Fin 2 × Fin N → A) : Prop :=
  e ∈ L.member (k + 1) ∧ c ⬝ᵥ e = 1 ∧ (∀ x ∈ L.member k, c ⬝ᵥ x = 0) ∧
    ∀ x ∈ L.member (k + 1), x - (c ⬝ᵥ x) • e ∈ L.member k

namespace IsStepBasis

variable (h : IsStepBasis L k c e)
include h

/-- The form cuts out the smaller member. -/
theorem mem_iff {x : Fin 2 × Fin N → A} (hx : x ∈ L.member (k + 1)) :
    x ∈ L.member k ↔ c ⬝ᵥ x = 0 :=
  ⟨h.2.2.1 x, fun h0 => by simpa [h0] using h.2.2.2 x hx⟩

/-- The larger member is the smaller one and the vector. -/
theorem member_succ : L.member (k + 1) = L.member k ⊔ span A {e} :=
  le_antisymm (fun x hx => mem_sup.2 ⟨_, h.2.2.2 x hx, (c ⬝ᵥ x) • e,
      smul_mem _ _ (mem_span_singleton_self e), sub_add_cancel x _⟩)
    (sup_le (L.member_mono k.le_succ) ((span_singleton_le_iff_mem _ _).2 h.1))

/-- Base change keeps bases of steps. -/
theorem map (f : A →+* B) : IsStepBasis (L.map f) k (f ∘ c) (f ∘ e) := by
  have hdot (x : Fin 2 × Fin N → A) : (f ∘ c) ⬝ᵥ (f ∘ x) = f (c ⬝ᵥ x) :=
    (f.map_dotProduct c x).symm
  refine ⟨?_, by rw [hdot, h.2.1, map_one], fun x hx => ?_, fun x hx => ?_⟩
  · rw [member_map]
    exact comp_mem_coordMap h.1
  · rw [member_map] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact (hdot y).trans ((congrArg f (h.2.2.1 y hy)).trans (map_zero f))
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul r x _ hx => rw [dotProduct_smul, hx, smul_zero]
  · rw [member_map] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      rw [show (f ∘ c) ⬝ᵥ (f ∘ y) = f (c ⬝ᵥ y) from hdot y]
      have := comp_mem_coordMap (f := f) (h.2.2.2 y hy)
      rwa [show f ∘ (y - (c ⬝ᵥ y) • e) = (f ∘ y) - f (c ⬝ᵥ y) • (f ∘ e) from
        funext fun p => by simp] at this
    | zero => simp
    | add x y _ _ hx hy =>
      rw [dotProduct_add, add_smul, add_sub_add_comm]
      exact add_mem hx hy
    | smul r x _ hx =>
      rw [dotProduct_smul, smul_eq_mul, mul_smul, ← smul_sub]
      exact smul_mem _ r hx

end IsStepBasis

/-- Frames of a submodule in `k + 1` coordinates and of one inside it in the first `k` give dual
bases of the quotient: the last column of the larger one and the equation of the smaller one at
the last coordinate. -/
theorem isDualBasis_of_isFrameMatrix {S T : Submodule A (Fin 2 × Fin N → A)} (hST : S ≤ T)
    {f : Fin (k + 1) → Fin 2 × Fin N}
    {M : Matrix (Fin 2 × Fin N) (Fin k) A} {M' : Matrix (Fin 2 × Fin N) (Fin (k + 1)) A}
    (hM : S.IsFrameMatrix (f ∘ Fin.castSucc) M) (hM' : T.IsFrameMatrix f M') :
    let c : Fin 2 × Fin N → A := Pi.single (f (Fin.last k)) 1 -
      ∑ i, M (f (Fin.last k)) i • Pi.single (f i.castSucc) 1
    let e : Fin 2 × Fin N → A := fun x => M' x (Fin.last k)
    e ∈ T ∧ c ⬝ᵥ e = 1 ∧ (∀ x ∈ S, c ⬝ᵥ x = 0) ∧ ∀ x ∈ T, x - (c ⬝ᵥ x) • e ∈ S := by
  set p := f (Fin.last k)
  set c : Fin 2 × Fin N → A := Pi.single p 1 - ∑ i, M p i • Pi.single (f i.castSucc) 1
  have hc (x : Fin 2 × Fin N → A) : c ⬝ᵥ x = x p - (M *ᵥ (x ∘ f ∘ Fin.castSucc)) p := by
    simp only [c, sub_dotProduct, sum_dotProduct, smul_dotProduct, single_dotProduct, one_mul,
      smul_eq_mul]
    rfl
  have he (l : Fin (k + 1)) : M' (f l) (Fin.last k) = (1 : Matrix _ _ A) l (Fin.last k) := by
    rw [← hM'.1]
    rfl
  have hce : c ⬝ᵥ (fun x => M' x (Fin.last k)) = 1 := by
    rw [hc, show (fun x => M' x (Fin.last k)) ∘ f ∘ Fin.castSucc = (0 : Fin k → A) from
      funext fun i => (he _).trans (one_apply_ne (Fin.castSucc_lt_last i).ne), mulVec_zero,
      Pi.zero_apply, sub_zero]
    exact (he _).trans (one_apply_eq _)
  refine ⟨hM'.col_mem _, hce, fun x hx => by rw [hc, hM.mem_iff.1 hx, sub_self],
    fun x hx => ?_⟩
  set y := x - (c ⬝ᵥ x) • fun x => M' x (Fin.last k) with hy
  have hy' : y ∈ T := sub_mem hx (smul_mem _ _ (hM'.col_mem _))
  have hcy : c ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_sub, dotProduct_smul, hce, smul_eq_mul, mul_one, sub_self]
  have hl := hM.mulVec_mem (y ∘ f ∘ Fin.castSucc)
  have h0 : y - M *ᵥ (y ∘ f ∘ Fin.castSucc) = 0 :=
    hM'.eq_zero_of_comp (sub_mem hy' (hST hl)) <| funext fun l =>
      Fin.lastCases ((hc y).symm.trans hcy)
        (fun i => sub_eq_zero.2 (congrFun (hM.mulVec_comp (y ∘ f ∘ Fin.castSucc)) i).symm) l
  rw [sub_eq_zero.1 h0]
  exact hl

/-- Frames of two neighbouring members give a basis of the step: the last column of the larger
one and the equation of the smaller one at the last coordinate. -/
theorem isStepBasis_of_isFrameMatrix {f : Fin (k + 1) → Fin 2 × Fin N}
    {M : Matrix (Fin 2 × Fin N) (Fin k) A} {M' : Matrix (Fin 2 × Fin N) (Fin (k + 1)) A}
    (hM : (L.member k).IsFrameMatrix (f ∘ Fin.castSucc) M)
    (hM' : (L.member (k + 1)).IsFrameMatrix f M') :
    IsStepBasis L k
      (Pi.single (f (Fin.last k)) 1 -
        ∑ i, M (f (Fin.last k)) i • Pi.single (f i.castSucc) 1)
      fun x => M' x (Fin.last k) :=
  isDualBasis_of_isFrameMatrix (L.member_mono k.le_succ) hM hM'

/-- **In a stack chart every step has a basis.** -/
theorem exists_isStepBasis {w : ℕ → Fin 2} {hn : n ≤ N} (hL : L.IsFramedBy (stackFrame w hn))
    (hk : k < n) : ∃ c e, IsStepBasis L k c e := by
  obtain ⟨M', hM'⟩ := hL ⟨k + 1, by omega⟩
  obtain ⟨M, hM⟩ := hL ⟨k, by omega⟩
  rw [← L.member_eq_space (k := k) (by omega)] at hM
  rw [← L.member_eq_space (k := k + 1) (by omega)] at hM'
  exact ⟨_, _, isStepBasis_of_isFrameMatrix (f := stack w (hk.trans_le hn)) hM hM'⟩

namespace CrossRel

variable (h : CrossRel a L L') (ha : a + 2 ≤ n) (hb : IsStepBasis L (a + 1) c e)
  (hb' : IsStepBasis L' a c' e')
include h ha

/-- The changed member lies in the member of index `a + 2`. -/
theorem member_le : L'.member (a + 1) ≤ L.member (a + 2) := by
  rw [h (a + 2) ha (by omega)]
  exact L'.member_mono (a + 1).le_succ

include hb hb'

/-- **The pairs with `s = 0` are the equal ones.** -/
theorem eq_iff_dotProduct : L = L' ↔ c ⬝ᵥ e' = 0 := by
  refine ⟨fun he => hb.2.2.1 e' (he ▸ hb'.1), fun h0 => ?_⟩
  have hle : L'.member (a + 1) ≤ L.member (a + 1) := by
    rw [hb'.member_succ, ← h a (by omega) (by omega)]
    exact sup_le (L.member_mono a.le_succ) ((span_singleton_le_iff_mem _ _).2
      ((hb.mem_iff (h.member_le ha hb'.1)).2 h0))
  exact h.eq_of_member_eq
    ((L'.isMemberOfIndex_member (by omega)).eq_of_le (L.isMemberOfIndex_member (by omega)) hle).symm

omit hb' in
/-- `z e` lies in the changed member. -/
theorem shift_mem : shift A N e ∈ L'.member (a + 1) :=
  L'.map_shift_member (k := a + 1) (by omega)
    ⟨e, (h (a + 2) ha (by omega)) ▸ hb.1, rfl⟩

/-- **The pairs with `q = 0` lie over the correspondence of the cap.** -/
theorem map_shift_le_iff_dotProduct :
    (L.member (a + 2)).map (shift A N) ≤ L.member a ↔ c' ⬝ᵥ shift A N e = 0 := by
  rw [← hb'.mem_iff (h.shift_mem ha hb), ← h a (by omega) (by omega)]
  refine ⟨fun hle => hle ⟨e, hb.1, rfl⟩, fun he => ?_⟩
  rw [hb.member_succ, Submodule.map_sup, map_span, Set.image_singleton]
  exact sup_le (L.map_shift_member (by omega)) ((span_singleton_le_iff_mem _ _).2 he)

/-- **The product of the two factors vanishes.** -/
theorem dotProduct_mul_dotProduct : (c ⬝ᵥ e') * (c' ⬝ᵥ shift A N e) = 0 := by
  set r := c' ⬝ᵥ shift A N e
  have h1 : shift A N e - r • e' ∈ L.member a := by
    rw [h a (by omega) (by omega)]
    exact hb'.2.2.2 _ (h.shift_mem ha hb)
  have h2 : c ⬝ᵥ (shift A N e - r • e') = 0 := hb.2.2.1 _ (L.member_mono a.le_succ h1)
  have h3 : c ⬝ᵥ shift A N e = 0 :=
    hb.2.2.1 _ (L.map_shift_member (k := a + 1) (by omega) ⟨e, hb.1, rfl⟩)
  rw [dotProduct_sub, dotProduct_smul, h3, zero_sub, neg_eq_zero, smul_eq_mul] at h2
  rw [mul_comm]
  exact h2

omit hb hb' in
/-- **The factor `q` in two pairs of bases.** -/
theorem dotProduct_shift_eq {c₁ c₁' e₁ e₁' : Fin 2 × Fin N → A} (hb : IsStepBasis L (a + 1) c e)
    (hb' : IsStepBasis L' a c' e') (hb₁ : IsStepBasis L (a + 1) c₁ e₁)
    (hb₁' : IsStepBasis L' a c₁' e₁') :
    c' ⬝ᵥ shift A N e = (c₁ ⬝ᵥ e) * ((c' ⬝ᵥ e₁') * (c₁' ⬝ᵥ shift A N e₁)) := by
  have h1 : c' ⬝ᵥ shift A N (e - (c₁ ⬝ᵥ e) • e₁) = 0 :=
    hb'.2.2.1 _ <| h a (by omega) (by omega) ▸
      L.map_shift_member (k := a) (by omega) ⟨_, hb₁.2.2.2 e hb.1, rfl⟩
  have h2 : c' ⬝ᵥ (shift A N e₁ - (c₁' ⬝ᵥ shift A N e₁) • e₁') = 0 :=
    hb'.2.2.1 _ (hb₁'.2.2.2 _ (h.shift_mem ha hb₁))
  simp only [map_sub, map_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero] at h1 h2
  rw [h1, h2]
  ring

end CrossRel

end CautisKamnitzer.Chain
