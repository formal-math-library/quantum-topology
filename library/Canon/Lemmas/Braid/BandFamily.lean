import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Tactic.Group
import Canon.Lemmas.Braid.ArtinFamily

/-!
# Families of monoid elements satisfying the band (Birman–Ko–Lee) relations

Let `a t s`, for `s < t ≤ m`, be elements of a monoid satisfying the relations of the band
presentation of the braid group on the strands `0, …, m`: two of them commute when their index
pairs are disjoint and do not interlace, and `a t s * a s r = a t r * a t s = a s r * a t r` for
`r < s < t`. Let `δ = a m (m-1) * ⋯ * a 2 1 * a 1 0`. Using no inverses, this file proves that

* every `a t s` is a left divisor of `δ` (`Rel.exists_delta_eq_mul`);
* `a t s * δ = δ * a (t+1) (s+1)` for `t < m` and `a m s * δ = δ * a (s+1) 0`
  (`Rel.mul_delta`, `Rel.mul_delta_top`);
* every product of the `a t s` is a left divisor of a power of `δ`, so that any two such products
  have a common right multiple (`Rel.exists_common_right_mul`).

In a group, the band relations for `a` and the braid relations for `s i = a (i+1) i` are two
forms of the same thing: `Rel.artinRel`, `Rel.band_eq` and `ArtinFamily.Rel.bandRel`.
-/

namespace BandFamily

variable {M : Type*} [Monoid M]

/-- The relations of the band presentation among the members `a t s`, `s < t ≤ m`, of a family:
commutation of disjoint pairs, one below the other or one nested in the other, and the two
triangle relations `a t s * a s r = a t r * a t s` and `a t r * a t s = a s r * a t r`. -/
structure Rel (a : ℕ → ℕ → M) (m : ℕ) : Prop where
  comm_lt : ∀ t s r q, s < t → t < q → q < r → r ≤ m → a t s * a r q = a r q * a t s
  comm_nested : ∀ t s r q, q < s → s < t → t < r → r ≤ m → a t s * a r q = a r q * a t s
  tri : ∀ t s r, r < s → s < t → t ≤ m → a t s * a s r = a t r * a t s
  tri' : ∀ t s r, r < s → s < t → t ≤ m → a t r * a t s = a s r * a t r

/-- The descending cycle `a (s+k) (s+k-1) * ⋯ * a (s+2) (s+1) * a (s+1) s` on the strands
`s, …, s + k`. -/
def desc (a : ℕ → ℕ → M) (s : ℕ) : ℕ → M
  | 0 => 1
  | k + 1 => a (s + k + 1) (s + k) * desc a s k

/-- The set of generators `a t s`, `s < t ≤ m`. -/
def gens (a : ℕ → ℕ → M) (m : ℕ) : Set M :=
  {x | ∃ t s, s < t ∧ t ≤ m ∧ x = a t s}

variable {a : ℕ → ℕ → M} {m : ℕ}

@[simp] lemma desc_zero (s : ℕ) : desc a s 0 = 1 := rfl

lemma desc_succ (s k : ℕ) : desc a s (k + 1) = a (s + k + 1) (s + k) * desc a s k := rfl

omit [Monoid M] in
lemma mem_gens {t s : ℕ} (hs : s < t) (ht : t ≤ m) : a t s ∈ gens a m := ⟨t, s, hs, ht, rfl⟩

/-- Descending cycles are products of generators. -/
lemma desc_mem_closure {s k : ℕ} (h : s + k ≤ m) : desc a s k ∈ Submonoid.closure (gens a m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [desc_succ]
    exact mul_mem (Submonoid.subset_closure (mem_gens (by omega) (by omega))) (ih (by omega))

/-- Splitting a descending cycle at the strand `s + k`. -/
lemma desc_add (s k l : ℕ) : desc a s (k + l) = desc a (s + k) l * desc a s k := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← add_assoc, desc_succ, ih, desc_succ, mul_assoc]
    simp [add_assoc]

/-- A generator below a descending cycle commutes with it. -/
lemma Rel.commute_desc_of_lt (h : Rel a m) {t s r k : ℕ} (hs : s < t) (ht : t < r)
    (hm : r + k ≤ m) : Commute (a t s) (desc a r k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [desc_succ]
    have hc : Commute (a t s) (a (r + k + 1) (r + k)) :=
      h.comm_lt t s (r + k + 1) (r + k) hs (by omega) (by omega) (by omega)
    exact hc.mul_right (ih (by omega))

/-- A generator above a descending cycle commutes with it. -/
lemma Rel.commute_desc_of_gt (h : Rel a m) {t s r k : ℕ} (hs : s < t) (ht : t ≤ m)
    (hr : r + k < s) : Commute (a t s) (desc a r k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [desc_succ]
    have hc : Commute (a t s) (a (r + k + 1) (r + k)) :=
      (h.comm_lt (r + k + 1) (r + k) t s (by omega) (by omega) hs ht).symm
    exact hc.mul_right (ih (by omega))

/-- The left form of a descending cycle: the generator joining its two extreme strands is a left
divisor, `D[t..s] = a t s * D[t..s+1]`. -/
lemma Rel.desc_succ_left (h : Rel a m) {s k : ℕ} (hm : s + k + 1 ≤ m) :
    desc a s (k + 1) = a (s + k + 1) s * desc a (s + 1) k := by
  induction k with
  | zero => simp [desc_succ]
  | succ k ih =>
    have h1 := h.tri (s + k + 1 + 1) (s + k + 1) s (by omega) (by omega) (by omega)
    have e : desc a (s + 1) (k + 1) = a (s + k + 1 + 1) (s + k + 1) * desc a (s + 1) k := by
      rw [desc_succ]
      have e1 : s + 1 + k + 1 = s + k + 1 + 1 := by omega
      have e2 : s + 1 + k = s + k + 1 := by omega
      rw [e1, e2]
    calc desc a s (k + 1 + 1)
        = a (s + k + 1 + 1) (s + k + 1) * (a (s + k + 1) s * desc a (s + 1) k) := by
          rw [desc_succ, ih (by omega)]; rfl
      _ = a (s + k + 1 + 1) s * (a (s + k + 1 + 1) (s + k + 1) * desc a (s + 1) k) := by
          rw [← mul_assoc, h1, mul_assoc]
      _ = a (s + (k + 1) + 1) s * desc a (s + 1) (k + 1) := by rw [e]; rfl

/-- The right form of a descending cycle: the generator joining its two extreme strands is a
right divisor, `D[t..s] = D[t-1..s] * a t s`. -/
lemma Rel.desc_succ_right (h : Rel a m) {s k : ℕ} (hm : s + k + 1 ≤ m) :
    desc a s (k + 1) = desc a s k * a (s + k + 1) s := by
  induction k with
  | zero => simp [desc_succ]
  | succ k ih =>
    have hc : Commute (a (s + k + 1 + 1) (s + k + 1)) (desc a s k) :=
      h.commute_desc_of_gt (by omega) (by omega) (by omega)
    have h1 := h.tri (s + k + 1 + 1) (s + k + 1) s (by omega) (by omega) (by omega)
    have h2 := h.tri' (s + k + 1 + 1) (s + k + 1) s (by omega) (by omega) (by omega)
    calc desc a s (k + 1 + 1)
        = a (s + k + 1 + 1) (s + k + 1) * (desc a s k * a (s + k + 1) s) := by
          rw [desc_succ, ih (by omega)]; rfl
      _ = desc a s k * (a (s + k + 1 + 1) (s + k + 1) * a (s + k + 1) s) := by
          rw [← mul_assoc, hc.eq, mul_assoc]
      _ = desc a s k * (a (s + k + 1) s * a (s + k + 1 + 1) s) := by rw [h1, h2]
      _ = desc a s (k + 1) * a (s + (k + 1) + 1) s := by
          rw [← mul_assoc, ← ih (by omega)]; rfl

/-- Splitting a descending cycle that starts at the strand `0`. -/
lemma desc_zero_add (k l : ℕ) : desc a 0 (k + l) = desc a k l * desc a 0 k := by
  have := desc_add (a := a) 0 k l
  simpa using this

/-- Splitting a descending cycle that starts at the strand `0`, with the length given up to an
equation. -/
lemma desc_zero_add' {n k l : ℕ} (hn : n = k + l) : desc a 0 n = desc a k l * desc a 0 k := by
  subst hn; exact desc_zero_add k l

/-- The last step of a descending cycle that starts at the strand `0`. -/
lemma desc_zero_succ (k : ℕ) : desc a 0 (k + 1) = a (k + 1) k * desc a 0 k := by
  have := desc_succ (a := a) 0 k
  simpa using this

/-- For `s < m`: `δ = a m s * X` and `X * a (s+1) 0 = δ`, where
`X = D[m..s+1] * D[s..0]`. -/
lemma Rel.delta_top (h : Rel a m) {s : ℕ} (hs : s < m) :
    ∃ X ∈ Submonoid.closure (gens a m),
      desc a 0 m = a m s * X ∧ X * a (s + 1) 0 = desc a 0 m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = s + j + 1 := ⟨m - s - 1, by omega⟩
  refine ⟨desc a (s + 1) j * desc a 0 s,
    mul_mem (desc_mem_closure (by omega)) (desc_mem_closure (by omega)), ?_, ?_⟩
  · rw [desc_zero_add' (k := s) (l := j + 1) (by omega), h.desc_succ_left (by omega), mul_assoc]
  · have hR := h.desc_succ_right (s := 0) (k := s) (by omega)
    simp only [zero_add] at hR
    rw [mul_assoc, ← hR, desc_zero_add' (n := s + j + 1) (k := s + 1) (l := j) (by omega)]

/-- For `s < t < m`: `δ = a t s * X` and `X * a (t+1) (s+1) = δ`, where
`X = D[m..t+1] * a (t+1) s * D[t..s+1] * D[s..0]`. -/
lemma Rel.delta_mid (h : Rel a m) {t s : ℕ} (hs : s < t) (ht : t < m) :
    ∃ X ∈ Submonoid.closure (gens a m),
      desc a 0 m = a t s * X ∧ X * a (t + 1) (s + 1) = desc a 0 m := by
  obtain ⟨k, rfl⟩ : ∃ k, t = s + k + 1 := ⟨t - s - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = s + k + 1 + 1 + j := ⟨m - (s + k + 1 + 1), by omega⟩
  have hc1 : Commute (a (s + k + 1) s) (desc a (s + k + 1 + 1) j) :=
    h.commute_desc_of_lt (by omega) (by omega) (by omega)
  have hc2 : Commute (a (s + k + 1 + 1) (s + 1)) (desc a 0 s) :=
    h.commute_desc_of_gt (by omega) (by omega) (by omega)
  have h1 := h.tri (s + k + 1 + 1) (s + k + 1) s (by omega) (by omega) (by omega)
  have h2 := h.tri' (s + k + 1 + 1) (s + k + 1) s (by omega) (by omega) (by omega)
  have hL : desc a s (k + 1) = a (s + k + 1) s * desc a (s + 1) k :=
    h.desc_succ_left (by omega)
  have hL' : desc a s (k + 1 + 1) = a (s + k + 1 + 1) s * desc a (s + 1) (k + 1) :=
    h.desc_succ_left (s := s) (k := k + 1) (by omega)
  have hR : desc a (s + 1) (k + 1) = desc a (s + 1) k * a (s + k + 1 + 1) (s + 1) := by
    have := h.desc_succ_right (s := s + 1) (k := k) (by omega)
    have e : s + 1 + k + 1 = s + k + 1 + 1 := by omega
    rwa [e] at this
  have e1 : desc a 0 (s + k + 1 + 1 + j)
      = desc a (s + k + 1 + 1) j * (a (s + k + 1 + 1) (s + k + 1)
        * (desc a s (k + 1) * desc a 0 s)) := by
    rw [desc_zero_add, desc_zero_succ,
      desc_zero_add' (n := s + k + 1) (k := s) (l := k + 1) (by omega)]
  have e2 : desc a 0 (s + k + 1 + 1 + j)
      = desc a (s + k + 1 + 1) j * (desc a s (k + 1 + 1) * desc a 0 s) := by
    rw [desc_zero_add,
      desc_zero_add' (n := s + k + 1 + 1) (k := s) (l := k + 1 + 1) (by omega)]
  refine ⟨desc a (s + k + 1 + 1) j * (a (s + k + 1 + 1) s * (desc a (s + 1) k * desc a 0 s)),
    mul_mem (desc_mem_closure (by omega)) (mul_mem (Submonoid.subset_closure
      (mem_gens (by omega) (by omega))) (mul_mem (desc_mem_closure (by omega))
      (desc_mem_closure (by omega)))), ?_, ?_⟩
  · calc desc a 0 (s + k + 1 + 1 + j)
        = desc a (s + k + 1 + 1) j * (a (s + k + 1 + 1) (s + k + 1)
          * (a (s + k + 1) s * desc a (s + 1) k * desc a 0 s)) := by rw [e1, hL]
      _ = desc a (s + k + 1 + 1) j * ((a (s + k + 1 + 1) (s + k + 1) * a (s + k + 1) s)
          * (desc a (s + 1) k * desc a 0 s)) := by simp only [mul_assoc]
      _ = desc a (s + k + 1 + 1) j * ((a (s + k + 1) s * a (s + k + 1 + 1) s)
          * (desc a (s + 1) k * desc a 0 s)) := by rw [h1, h2]
      _ = (desc a (s + k + 1 + 1) j * a (s + k + 1) s) * (a (s + k + 1 + 1) s
          * (desc a (s + 1) k * desc a 0 s)) := by simp only [mul_assoc]
      _ = a (s + k + 1) s * (desc a (s + k + 1 + 1) j * (a (s + k + 1 + 1) s
          * (desc a (s + 1) k * desc a 0 s))) := by rw [← hc1.eq]; simp only [mul_assoc]
  · calc desc a (s + k + 1 + 1) j * (a (s + k + 1 + 1) s * (desc a (s + 1) k * desc a 0 s))
          * a (s + k + 1 + 1) (s + 1)
        = desc a (s + k + 1 + 1) j * (a (s + k + 1 + 1) s * (desc a (s + 1) k
          * (desc a 0 s * a (s + k + 1 + 1) (s + 1)))) := by simp only [mul_assoc]
      _ = desc a (s + k + 1 + 1) j * (a (s + k + 1 + 1) s * ((desc a (s + 1) k
          * a (s + k + 1 + 1) (s + 1)) * desc a 0 s)) := by rw [← hc2.eq]; simp only [mul_assoc]
      _ = desc a (s + k + 1 + 1) j * ((a (s + k + 1 + 1) s * desc a (s + 1) (k + 1))
          * desc a 0 s) := by rw [← hR]; simp only [mul_assoc]
      _ = desc a 0 (s + k + 1 + 1 + j) := by rw [← hL', e2]

/-- Every generator is a left divisor of `δ`, with quotient a product of generators. -/
lemma Rel.exists_delta_eq_mul (h : Rel a m) {x : M} (hx : x ∈ gens a m) :
    ∃ X ∈ Submonoid.closure (gens a m), desc a 0 m = x * X := by
  obtain ⟨t, s, hs, ht, rfl⟩ := hx
  rcases Nat.lt_or_ge t m with hlt | hge
  · obtain ⟨X, hX, e, -⟩ := h.delta_mid hs hlt
    exact ⟨X, hX, e⟩
  · obtain rfl : t = m := by omega
    obtain ⟨X, hX, e, -⟩ := h.delta_top hs
    exact ⟨X, hX, e⟩

/-- Moving a generator through `δ`: `a t s * δ = δ * a (t+1) (s+1)` for `s < t < m`. -/
lemma Rel.mul_delta (h : Rel a m) {t s : ℕ} (hs : s < t) (ht : t < m) :
    a t s * desc a 0 m = desc a 0 m * a (t + 1) (s + 1) := by
  obtain ⟨X, -, e1, e2⟩ := h.delta_mid hs ht
  calc a t s * desc a 0 m = a t s * (X * a (t + 1) (s + 1)) := by rw [e2]
    _ = desc a 0 m * a (t + 1) (s + 1) := by rw [← mul_assoc, ← e1]

/-- Moving a generator through `δ`: `a m s * δ = δ * a (s+1) 0` for `s < m`. -/
lemma Rel.mul_delta_top (h : Rel a m) {s : ℕ} (hs : s < m) :
    a m s * desc a 0 m = desc a 0 m * a (s + 1) 0 := by
  obtain ⟨X, -, e1, e2⟩ := h.delta_top hs
  calc a m s * desc a 0 m = a m s * (X * a (s + 1) 0) := by rw [e2]
    _ = desc a 0 m * a (s + 1) 0 := by rw [← mul_assoc, ← e1]

/-- A generator times `δ` is `δ` times a generator. -/
lemma Rel.exists_gen_mul_delta (h : Rel a m) {x : M} (hx : x ∈ gens a m) :
    ∃ y ∈ gens a m, x * desc a 0 m = desc a 0 m * y := by
  obtain ⟨t, s, hs, ht, rfl⟩ := hx
  rcases Nat.lt_or_ge t m with hlt | hge
  · exact ⟨_, mem_gens (by omega) (by omega), h.mul_delta hs hlt⟩
  · obtain rfl : t = m := by omega
    exact ⟨_, mem_gens (by omega) (by omega), h.mul_delta_top hs⟩

/-- A product of generators times `δ` is `δ` times a product of generators. -/
lemma Rel.exists_mul_delta (h : Rel a m) {x : M} (hx : x ∈ Submonoid.closure (gens a m)) :
    ∃ y ∈ Submonoid.closure (gens a m), x * desc a 0 m = desc a 0 m * y := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy, e⟩ := h.exists_gen_mul_delta hx
    exact ⟨y, Submonoid.subset_closure hy, e⟩
  | one => exact ⟨1, one_mem _, by simp⟩
  | mul x₁ x₂ _ _ ih₁ ih₂ =>
    obtain ⟨y₁, hy₁, e₁⟩ := ih₁
    obtain ⟨y₂, hy₂, e₂⟩ := ih₂
    exact ⟨y₁ * y₂, mul_mem hy₁ hy₂, by rw [mul_assoc, e₂, ← mul_assoc, e₁, mul_assoc]⟩

/-- A product of generators times a power of `δ` is that power times a product of generators. -/
lemma Rel.exists_mul_delta_pow (h : Rel a m) {x : M} (hx : x ∈ Submonoid.closure (gens a m))
    (k : ℕ) : ∃ y ∈ Submonoid.closure (gens a m), x * desc a 0 m ^ k = desc a 0 m ^ k * y := by
  induction k generalizing x with
  | zero => exact ⟨x, hx, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy, e⟩ := h.exists_mul_delta hx
    obtain ⟨z, hz, e'⟩ := ih hy
    exact ⟨z, hz, by rw [pow_succ', ← mul_assoc, e, mul_assoc, e', mul_assoc]⟩

/-- Every product of generators is a left divisor of a power of `δ`. -/
lemma Rel.exists_mul_eq_delta_pow (h : Rel a m) {x : M}
    (hx : x ∈ Submonoid.closure (gens a m)) :
    ∃ k : ℕ, ∃ y ∈ Submonoid.closure (gens a m), x * y = desc a 0 m ^ k := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨X, hX, e⟩ := h.exists_delta_eq_mul hx
    exact ⟨1, X, hX, by rw [pow_one, e]⟩
  | one => exact ⟨0, 1, one_mem _, by simp⟩
  | mul x₁ x₂ _ _ ih₁ ih₂ =>
    obtain ⟨k₁, y₁, hy₁, e₁⟩ := ih₁
    obtain ⟨k₂, y₂, hy₂, e₂⟩ := ih₂
    obtain ⟨z, hz, e⟩ := h.exists_mul_delta_pow hy₁ k₂
    refine ⟨k₁ + k₂, y₂ * z, mul_mem hy₂ hz, ?_⟩
    calc x₁ * x₂ * (y₂ * z) = x₁ * (x₂ * y₂ * z) := by simp only [mul_assoc]
      _ = x₁ * (y₁ * desc a 0 m ^ k₂) := by rw [e₂, e]
      _ = desc a 0 m ^ (k₁ + k₂) := by rw [← mul_assoc, e₁, pow_add]

/-- Any two products of generators have a common right multiple. -/
theorem Rel.exists_common_right_mul (h : Rel a m) {x y : M}
    (hx : x ∈ Submonoid.closure (gens a m)) (hy : y ∈ Submonoid.closure (gens a m)) :
    ∃ c ∈ Submonoid.closure (gens a m), ∃ d ∈ Submonoid.closure (gens a m), x * c = y * d := by
  obtain ⟨k, c, hc, e₁⟩ := h.exists_mul_eq_delta_pow hx
  obtain ⟨l, d, hd, e₂⟩ := h.exists_mul_eq_delta_pow hy
  have hδ : desc a 0 m ∈ Submonoid.closure (gens a m) := desc_mem_closure (by omega)
  refine ⟨c * desc a 0 m ^ l, mul_mem hc (pow_mem hδ l), d * desc a 0 m ^ k,
    mul_mem hd (pow_mem hδ k), ?_⟩
  rw [← mul_assoc, e₁, ← mul_assoc, e₂, ← pow_add, ← pow_add, add_comm]

/-! ### Band relations and braid relations in a group -/

section Group

variable {H : Type*} [Group H] {b : ℕ → ℕ → H}

/-- In a group, the members `b (i+1) i` of a family with the band relations satisfy the braid
relations. -/
lemma Rel.artinRel (h : Rel b m) : ArtinFamily.Rel (fun i => b (i + 1) i) m where
  comm i j hij hj := h.comm_lt (i + 1) i (j + 1) j (by omega) (by omega) (by omega) (by omega)
  braid i hi := by
    have h1 := h.tri (i + 1 + 1) (i + 1) i (by omega) (by omega) (by omega)
    have h2 := h.tri' (i + 1 + 1) (i + 1) i (by omega) (by omega) (by omega)
    show b (i + 1) i * b (i + 1 + 1) (i + 1) * b (i + 1) i
      = b (i + 1 + 1) (i + 1) * b (i + 1) i * b (i + 1 + 1) (i + 1)
    rw [mul_assoc, h1, ← mul_assoc, ← h2]

/-- In a group, a family with the band relations is determined by its members `b (i+1) i`:
`b (r+k) r` is the band generator built from them. -/
lemma Rel.band_eq (h : Rel b m) {r k : ℕ} (hk : 0 < k) (hm : r + k ≤ m) :
    ArtinFamily.band (fun i => b (i + 1) i) r k = b (r + k) r := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp
    · rw [ArtinFamily.band_succ, ih hk' (by omega)]
      have h1 := h.tri (r + k + 1) (r + k) r (by omega) (by omega) (by omega)
      show b (r + k + 1) (r + k) * b (r + k) r * (b (r + k + 1) (r + k))⁻¹ = b (r + k + 1) r
      rw [h1, mul_assoc, mul_inv_cancel, mul_one]

end Group

end BandFamily

namespace ArtinFamily

variable {G : Type*} [Group G] {s : ℕ → G} {m : ℕ}

/-- The band generators built from a family with the braid relations satisfy the band
relations. -/
lemma Rel.bandRel (h : Rel s m) : BandFamily.Rel (fun t r => band s r (t - r)) m where
  comm_lt t r' u q hr ht hq hu :=
    h.band_comm_of_lt (by omega) (by omega) (by omega) (by omega)
  comm_nested t r' u q hq hr ht hu :=
    h.band_comm_nested (by omega) (by omega) (by omega) (by omega)
  tri t p r hr hp ht := by
    have := h.band_add (r := r) (k := p - r) (l := t - p) (by omega) (by omega) (by omega)
    have e1 : p - r + (t - p) = t - r := by omega
    have e2 : r + (p - r) = p := by omega
    rw [e1, e2] at this
    show band s p (t - p) * band s r (p - r) = band s r (t - r) * band s p (t - p)
    rw [this]; group
  tri' t p r hr hp ht := by
    have h1 := h.band_add (r := r) (k := p - r) (l := t - p) (by omega) (by omega) (by omega)
    have h2 := h.band_add' (r := r) (k := p - r) (l := t - p) (by omega) (by omega) (by omega)
    have e1 : p - r + (t - p) = t - r := by omega
    have e2 : r + (p - r) = p := by omega
    rw [e1, e2] at h1 h2
    have e3 : band s r (t - r) * band s p (t - p) = band s p (t - p) * band s r (p - r) := by
      rw [h1]; group
    have e4 : band s r (p - r) * band s r (t - r) = band s p (t - p) * band s r (p - r) := by
      rw [h2]; group
    exact e3.trans e4.symm

end ArtinFamily
