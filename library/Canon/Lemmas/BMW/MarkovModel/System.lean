import Canon.Lemmas.BMW.MarkovModel.Recursion
import Canon.Lemmas.BMW.MarkovModel.Spectral
import Canon.Lemmas.BMW.MarkovModel.Walk

/-!
# Systems of walk projections

A system up to `n` assigns to every walk of length `m ≤ n` from the root of the graph an
idempotent of the level of `m` strands: the idempotents of one length form a resolution of `1`,
they refine one another along the walks, their traces are the weights divided by `x ^ m`, the
Jucys–Murphy element of the last step acts by the eigenvalue of that step, and the corner between
two of them is a line for equal end points and zero otherwise. Such a system shows that the level
of `m` strands is a sum of full matrix algebras, one for each vertex reached at `m`, of size the
number of walks to it.

## Main results

* `BMW.MarkovModel.System.eq_sum`: an element is the sum of its corners.
* `BMW.MarkovModel.System.exists_eq_smul_corner`: a corner is a line.
* `BMW.MarkovModel.System.mul_cons_eq`: elements between two walks carry the refined idempotents
  to one another.
-/

open Filter

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]

/-- A system of walk projections up to `n` strands. -/
structure System (M : MarkovModel r q B) (Γ : WalkGraph r q) (n : ℕ) where
  /-- The idempotent of a walk. -/
  P : ∀ {m : ℕ} {a : Γ.V}, Γ.Walk m a → B
  /-- It belongs to the level of the length of the walk. -/
  mem : ∀ {m a} (t : Γ.Walk m a), m ≤ n → P t ∈ M.level m
  /-- It is idempotent. -/
  mul_self : ∀ {m a} (t : Γ.Walk m a), m ≤ n → P t * P t = P t
  /-- Different walks of one length give orthogonal idempotents. -/
  orth : ∀ {m a b} (t : Γ.Walk m a) (s : Γ.Walk m b), m ≤ n →
    (⟨a, t⟩ : Σ a, Γ.Walk m a) ≠ ⟨b, s⟩ → P t * P s = 0
  /-- The idempotents of one length add up to `1`. -/
  sum_P : ∀ m, m ≤ n → ∑ t ∈ Γ.walks m, P t.2 = 1
  /-- The prolongations of a walk add up to it. -/
  sum_cons : ∀ {m a} (t : Γ.Walk m a), m < n →
    ∑ b ∈ (Γ.nbr a).attach, P (.cons t b.1 b.2) = P t
  /-- The trace of the idempotent of a walk. -/
  tr_P : ∀ {m a} (t : Γ.Walk m a), m ≤ n → M.tr (P t) = Γ.D a / loop r q ^ m
  /-- The Jucys–Murphy element of the last step acts by the eigenvalue of the step. -/
  L_cons : ∀ {m a} (t : Γ.Walk m a) (b : Γ.V) (h : b ∈ Γ.nbr a), m < n →
    (M.L m : B) * P (.cons t b h) = Γ.val a b • P (.cons t b h)
  /-- The corner between walks with different end points is zero. -/
  corner_ne : ∀ {m a b} (t : Γ.Walk m a) (s : Γ.Walk m b), m ≤ n → a ≠ b →
    ∀ c ∈ M.level m, P t * c * P s = 0
  /-- The idempotents are minimal. -/
  exists_eq_smul_P : ∀ {m a} (t : Γ.Walk m a), m ≤ n → ∀ c ∈ M.level m,
    ∃ l : ℂ, P t * c * P t = l • P t
  /-- The idempotents of the walks with one end point are equivalent. -/
  corner_eq : ∀ {m a} (t s : Γ.Walk m a), m ≤ n →
    ∃ U ∈ M.level m, ∃ U' ∈ M.level m, U * U' = P t ∧ U' * U = P s ∧
      P t * U = U ∧ U * P s = U ∧ P s * U' = U' ∧ U' * P t = U'
  /-- The expectation of the resolvent of the next Jucys–Murphy element acts on the idempotent of
  a walk by the generating function of its end point. -/
  cond_gen : ∀ {m a} (t : Γ.Walk m a), m ≤ n → ∀ᶠ u : ℂ in cofinite,
    ∀ R ∈ M.level (m + 1), R * (u • 1 - (M.L m : B)) = 1 → (u • 1 - (M.L m : B)) * R = 1 →
      M.cond m R * P t = Γ.gen a u • P t

section SystemLemmas

variable {M : MarkovModel r q B} {Γ : WalkGraph r q} {n : ℕ} (S : M.System Γ n)
include S

/-- The idempotent of a prolonged walk lies under that of the walk. -/
theorem System.mul_cons {m : ℕ} {a : Γ.V} (t : Γ.Walk m a) (b : Γ.V) (h : b ∈ Γ.nbr a)
    (hm : m < n) : S.P t * S.P (.cons t b h) = S.P (.cons t b h) := by
  rw [← S.sum_cons t hm, Finset.sum_mul,
    Finset.sum_eq_single_of_mem ⟨b, h⟩ (Finset.mem_attach _ _) fun c _ hc =>
      S.orth _ _ hm fun e => hc (Subtype.ext (congrArg Sigma.fst e))]
  exact S.mul_self _ hm

/-- The same on the other side. -/
theorem System.cons_mul {m : ℕ} {a : Γ.V} (t : Γ.Walk m a) (b : Γ.V) (h : b ∈ Γ.nbr a)
    (hm : m < n) : S.P (.cons t b h) * S.P t = S.P (.cons t b h) := by
  rw [← S.sum_cons t hm, Finset.mul_sum,
    Finset.sum_eq_single_of_mem ⟨b, h⟩ (Finset.mem_attach _ _) fun c _ hc =>
      S.orth _ _ hm fun e => hc (Subtype.ext (congrArg Sigma.fst e).symm)]
  exact S.mul_self _ hm

/-- An element of a level is the sum of its corners. -/
theorem System.eq_sum {m : ℕ} (hm : m ≤ n) (c : B) :
    c = ∑ t ∈ Γ.walks m, ∑ s ∈ Γ.walks m, S.P t.2 * c * S.P s.2 := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, S.sum_P m hm, one_mul, mul_one]

/-- The Jucys–Murphy element of the last step acts on the other side by the same eigenvalue. -/
theorem System.cons_mul_L {m : ℕ} {a : Γ.V} (t : Γ.Walk m a) (b : Γ.V) (h : b ∈ Γ.nbr a)
    (hm : m < n) :
    S.P (.cons t b h) * (M.L m : B) = Γ.val a b • S.P (.cons t b h) := by
  classical
  set w : Σ c, Γ.Walk (m + 1) c := ⟨b, .cons t b h⟩
  calc S.P w.2 * (M.L m : B)
      = ∑ w' ∈ Γ.walks (m + 1), S.P w.2 * (M.L m : B) * S.P w'.2 := by
        rw [← Finset.mul_sum, S.sum_P (m + 1) hm, mul_one]
    _ = S.P w.2 * (M.L m : B) * S.P w.2 := by
        refine Finset.sum_eq_single_of_mem w (Γ.mem_walks _) fun ⟨b', w'⟩ _ hne => ?_
        cases w' with
        | @cons _ a' t' _ h' =>
        rw [mul_assoc, S.L_cons t' b' h' hm, mul_smul_comm, S.orth _ _ hm hne.symm, smul_zero]
    _ = _ := by rw [mul_assoc, S.L_cons t b h hm, mul_smul_comm, S.mul_self _ hm]

/-- The trace of the idempotent of a walk is not zero. -/
theorem System.tr_P_ne_zero (hx : loop r q ≠ 0) {m : ℕ} {a : Γ.V} (t : Γ.Walk m a) (hm : m ≤ n) :
    M.tr (S.P t) ≠ 0 := by
  rw [S.tr_P t hm]
  exact div_ne_zero (Γ.D_ne_zero a) (pow_ne_zero m hx)

/-- The idempotent of a walk is not zero. -/
theorem System.P_ne_zero (hx : loop r q ≠ 0) {m : ℕ} {a : Γ.V} (t : Γ.Walk m a) (hm : m ≤ n) :
    S.P t ≠ 0 := fun h => S.tr_P_ne_zero hx t hm (by rw [h, map_zero])

/-- A corner between walks with one end point consists of the multiples of any element that has
an inverse between them. -/
theorem System.exists_eq_smul_corner {m : ℕ} {a : Γ.V} {t s : Γ.Walk m a} {U U' : B}
    (hm : m ≤ n) (hU' : U' ∈ M.level m) (hU'U : U' * U = S.P s) (htU : S.P t * U = U)
    (hU't : U' * S.P t = U') {c : B} (hc : c ∈ M.level m) :
    ∃ l : ℂ, S.P t * c * S.P s = l • U := by
  obtain ⟨l, hl⟩ := S.exists_eq_smul_P t hm _ (mul_mem hc hU')
  refine ⟨l, ?_⟩
  calc S.P t * c * S.P s = S.P t * c * (U' * S.P t) * U := by
        rw [hU't, mul_assoc (S.P t * c), hU'U]
    _ = l • U := by rw [← mul_assoc, mul_assoc (S.P t) c, hl, smul_mul_assoc, htU]

/-- An element between two walks with one end point carries the prolongations of one walk to
those of the other with the same last step. -/
theorem System.mul_cons_eq {m : ℕ} {a : Γ.V} {t s : Γ.Walk m a} {U : B} (hU : U ∈ M.level m)
    (htU : S.P t * U = U) (hUs : U * S.P s = U) (b : Γ.V) (h : b ∈ Γ.nbr a) (hm : m < n) :
    U * S.P (.cons s b h) = S.P (.cons t b h) * U := by
  classical
  have hU' : U ∈ M.level (m + 1) := M.mem_level_of_le (Nat.le_succ m) hU
  have h1 : ∀ c ∈ (Γ.nbr a).attach, c ≠ ⟨b, h⟩ →
      S.P (.cons t c.1 c.2) * U * S.P (.cons s b h) = 0 := fun c _ hc =>
    S.corner_ne _ _ hm (fun h' => hc (Subtype.ext h')) U hU'
  have h2 : ∀ c ∈ (Γ.nbr a).attach, c ≠ ⟨b, h⟩ →
      S.P (.cons t b h) * U * S.P (.cons s c.1 c.2) = 0 := fun c _ hc =>
    S.corner_ne _ _ hm (fun h' => hc (Subtype.ext h'.symm)) U hU'
  have e1 : U * S.P (.cons s b h) = S.P (.cons t b h) * U * S.P (.cons s b h) := by
    calc U * S.P (.cons s b h)
        = ∑ c ∈ (Γ.nbr a).attach, S.P (.cons t c.1 c.2) * U * S.P (.cons s b h) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, S.sum_cons t hm, htU]
      _ = _ := Finset.sum_eq_single_of_mem ⟨b, h⟩ (Finset.mem_attach _ _) h1
  have e2 : S.P (.cons t b h) * U = S.P (.cons t b h) * U * S.P (.cons s b h) := by
    calc S.P (.cons t b h) * U
        = ∑ c ∈ (Γ.nbr a).attach, S.P (.cons t b h) * U * S.P (.cons s c.1 c.2) := by
          rw [← Finset.mul_sum, S.sum_cons s hm, mul_assoc, hUs]
      _ = _ := Finset.sum_eq_single_of_mem ⟨b, h⟩ (Finset.mem_attach _ _) h2
  rw [e1, ← e2]

end SystemLemmas

end MarkovModel

end BMW
