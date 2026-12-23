import Canon.Lemmas.BMW.MarkovModel.GenStep
import Canon.Lemmas.BMW.MarkovModel.System

/-!
# The walk projections of at most one strand

With at most one strand the algebra consists of the scalars, and there is one walk of each of the
lengths `0` and `1`.
-/

open Filter

namespace BMW

namespace WalkGraph

variable {r q : ℂˣ} {Γ : WalkGraph r q}

/-- There is at most one walk of length at most one. -/
theorem Walk.eq_of_le_one {m : ℕ} {a b : Γ.V} (t : Γ.Walk m a) (s : Γ.Walk m b) (hm : m ≤ 1) :
    (⟨a, t⟩ : Σ a, Γ.Walk m a) = ⟨b, s⟩ := by
  cases t with
  | nil => cases s; rfl
  | @cons k a' t _ h =>
    obtain rfl : k = 0 := by omega
    cases t
    cases s with
    | @cons _ _ s _ h' =>
    cases s
    cases eq_of_mem_nbr_root h h'
    rfl

end WalkGraph

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  (M : MarkovModel r q B) (Γ : WalkGraph r q)

/-- The system up to one strand. -/
theorem exists_system_one (hx : loop r q ≠ 0) (hη : eta q ≠ 0) : Nonempty (M.System Γ 1) := by
  classical
  obtain ⟨b₀, hb₀⟩ := WalkGraph.nbr_nonempty hx Γ.root
  have hnbr : (Γ.nbr Γ.root).attach = {⟨b₀, hb₀⟩} := by
    ext c
    simpa using Subtype.ext (WalkGraph.eq_of_mem_nbr_root c.2 hb₀)
  have hcorner : ∀ {m : ℕ}, m ≤ 1 → ∀ c ∈ M.level m, ∃ l : ℂ, (1 : B) * c * 1 = l • 1 :=
    fun hm c hc => by simpa using M.exists_eq_smul_one hm hc
  have hgen0 : ∀ᶠ u : ℂ in cofinite, ∀ R ∈ M.level (0 + 1), R * (u • 1 - (M.L 0 : B)) = 1 →
      (u • 1 - (M.L 0 : B)) * R = 1 → M.cond 0 R * 1 = Γ.gen Γ.root u • (1 : B) := by
    filter_upwards [(Set.finite_singleton (1 : ℂ)).eventually_cofinite_notMem] with u hu R _ hR _
    have hu' : u - 1 ≠ 0 := sub_ne_zero.mpr hu
    have hR' : R = (u - 1)⁻¹ • (1 : B) := by
      rw [M.L_zero, Units.val_one] at hR
      rw [eq_inv_smul_iff₀ hu', ← hR, mul_sub, mul_smul_comm, mul_one, sub_smul, one_smul]
    rw [hR', map_smul, M.cond_one, Γ.gen_root u, mul_one, smul_smul, inv_mul_eq_div]
  refine ⟨{
    P := fun _ => 1
    mem := fun _ _ => one_mem _
    mul_self := fun _ _ => mul_one 1
    orth := fun t s hm hne => absurd (t.eq_of_le_one s hm) hne
    sum_P := ?_
    sum_cons := ?_
    tr_P := ?_
    L_cons := ?_
    corner_ne := fun t s hm hne => absurd (congrArg Sigma.fst (t.eq_of_le_one s hm)) hne
    exists_eq_smul_P := fun _ hm => hcorner hm
    corner_eq := fun _ _ _ => ⟨1, one_mem _, 1, one_mem _, mul_one 1, mul_one 1, mul_one 1,
      mul_one 1, mul_one 1, mul_one 1⟩
    cond_gen := ?_ }⟩
  · intro m hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · rw [Γ.sum_walks_zero]
    · rw [Γ.sum_walks_succ, Γ.sum_walks_zero, hnbr, Finset.sum_singleton]
  · intro m a t hm
    obtain rfl : m = 0 := by omega
    cases t
    rw [hnbr, Finset.sum_singleton]
  · intro m a t hm
    cases t with
    | nil => rw [M.tr_one, Γ.D_root]; simp
    | @cons k a' t _ h =>
      obtain rfl : k = 0 := by omega
      cases t
      have hD : Γ.D a = loop r q := by
        have e := Γ.sum_D Γ.root
        rw [Γ.D_root, mul_one, ← Finset.sum_attach, hnbr, Finset.sum_singleton] at e
        rw [WalkGraph.eq_of_mem_nbr_root h hb₀]
        exact e
      rw [M.tr_one, hD, zero_add, pow_one, div_self hx]
  · intro m a t b h hm
    obtain rfl : m = 0 := by omega
    cases t
    rw [M.L_zero, Units.val_one, mul_one, Γ.val_root h, one_smul]
  · intro m a t hm
    cases t with
    | nil => exact hgen0
    | @cons k a' t _ h =>
      obtain rfl : k = 0 := by omega
      cases t
      exact M.cond_gen_step hx hη h (mul_one 1)
        (by rw [M.L_zero, Units.val_one, mul_one, Γ.val_root h, one_smul]) hgen0

/-- A system restricts to fewer strands. -/
def System.restrict {M : MarkovModel r q B} {Γ : WalkGraph r q} {n k : ℕ} (S : M.System Γ n)
    (hk : k ≤ n) : M.System Γ k where
  P := S.P
  mem t h := S.mem t (h.trans hk)
  mul_self t h := S.mul_self t (h.trans hk)
  orth t s h := S.orth t s (h.trans hk)
  sum_P m h := S.sum_P m (h.trans hk)
  sum_cons t h := S.sum_cons t (h.trans_le hk)
  tr_P t h := S.tr_P t (h.trans hk)
  L_cons t b hb h := S.L_cons t b hb (h.trans_le hk)
  corner_ne t s h := S.corner_ne t s (h.trans hk)
  exists_eq_smul_P t h := S.exists_eq_smul_P t (h.trans hk)
  corner_eq t s h := S.corner_eq t s (h.trans hk)
  cond_gen t h := S.cond_gen t (h.trans hk)

end MarkovModel

end BMW
