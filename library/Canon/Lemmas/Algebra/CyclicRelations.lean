/-
Algebras on three generators with straightening rules: ordered monomials span, and identities
transfer from a faithful model.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Three generators with straightening rules

Let `a`, `b`, `c` be elements of an algebra over a commutative ring `k` which satisfy three
straightening rules
`b a = p₀ a b + q₀ c`, `c b = p₁ b c + q₁ a`, `c a = p₂ a c + q₂ b`
with scalars `p i`, `q i`.  The cyclic relations
`A a b - A⁻¹ b a = (A² - A⁻²) c`, `A b c - A⁻¹ c b = (A² - A⁻²) a`,
`A c a - A⁻¹ a c = (A² - A⁻²) b` of the skein algebra of the once-punctured torus are of this
kind.

* Every noncommutative polynomial in `a`, `b`, `c` is a linear combination of the ordered
  monomials `a ^ i * b ^ j * c ^ l`.
* Hence, if in one algebra `T` with such elements `G₀`, `G₁`, `G₂` the ordered monomials are
  linearly independent, every noncommutative polynomial identity between `G₀`, `G₁`, `G₂` holds
  between `a`, `b`, `c` in every algebra with the same rules.

## Main results

* `CyclicRelations.Rules.of_cyclic`: the cyclic relations give straightening rules.
* `CyclicRelations.lift_mem_span`: ordered monomials span.
* `CyclicRelations.lift_eq_zero_of_model`, `CyclicRelations.lift_eq_lift_of_model`: transfer of
  identities from a faithful model.
* `CyclicRelations.aeval_eq_of_model`: transfer of an identity
  `f (α a b - α² c) = e f(a) f(b) - e' f(c)` for a polynomial `f`.
-/

open FreeAlgebra

namespace CyclicRelations

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- The elements `a`, `b`, `c` of an algebra satisfy the three straightening rules
`b a = p₀ a b + q₀ c`, `c b = p₁ b c + q₁ a`, `c a = p₂ a c + q₂ b` with the scalars `p i` and
`q i`. -/
structure Rules (p q : Fin 3 → k) (a b c : B) : Prop where
  /-- The rule for `b a`. -/
  ba : b * a = p 0 • (a * b) + q 0 • c
  /-- The rule for `c b`. -/
  cb : c * b = p 1 • (b * c) + q 1 • a
  /-- The rule for `c a`. -/
  ca : c * a = p 2 • (a * c) + q 2 • b

/-- The cyclic relations `α a b - β b a = (α² - β²) c`, `α b c - β c b = (α² - β²) a`,
`α c a - β a c = (α² - β²) b` with `α β = 1` give the straightening rules
`b a = α² a b - α (α² - β²) c`, `c b = α² b c - α (α² - β²) a`,
`c a = β² a c + β (α² - β²) b`. -/
theorem Rules.of_cyclic {α β : k} (hαβ : α * β = 1) {a b c : B}
    (h₁ : α • (a * b) - β • (b * a) = (α ^ 2 - β ^ 2) • c)
    (h₂ : α • (b * c) - β • (c * b) = (α ^ 2 - β ^ 2) • a)
    (h₃ : α • (c * a) - β • (a * c) = (α ^ 2 - β ^ 2) • b) :
    Rules ![α ^ 2, α ^ 2, β ^ 2]
      ![-(α * (α ^ 2 - β ^ 2)), -(α * (α ^ 2 - β ^ 2)), β * (α ^ 2 - β ^ 2)] a b c := by
  have e : ∀ x : B, x = (α * β) • x := fun x => by rw [hαβ, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · show b * a = α ^ 2 • (a * b) + (-(α * (α ^ 2 - β ^ 2))) • c
    rw [e (b * a)]
    linear_combination (norm := module) (-α) • h₁
  · show c * b = α ^ 2 • (b * c) + (-(α * (α ^ 2 - β ^ 2))) • a
    rw [e (c * b)]
    linear_combination (norm := module) (-α) • h₂
  · show c * a = β ^ 2 • (a * c) + (β * (α ^ 2 - β ^ 2)) • b
    rw [e (c * a)]
    linear_combination (norm := module) β • h₃

variable (k) in
/-- The span of the ordered monomials `a ^ i * b ^ j * c ^ l` of degree `i + j + l ≤ n`. -/
def degSpan (a b c : B) (n : ℕ) : Submodule k B :=
  Submodule.span k {x | ∃ i j l : ℕ, i + j + l ≤ n ∧ x = a ^ i * b ^ j * c ^ l}

/-- An ordered monomial of degree at most `n` lies in the `n`-th span. -/
theorem mon_mem_degSpan (a b c : B) {i j l n : ℕ} (h : i + j + l ≤ n) :
    a ^ i * b ^ j * c ^ l ∈ degSpan k a b c n :=
  Submodule.subset_span ⟨i, j, l, h, rfl⟩

/-- The spans of the ordered monomials of bounded degree increase with the bound. -/
theorem degSpan_mono (a b c : B) {m n : ℕ} (h : m ≤ n) :
    degSpan k a b c m ≤ degSpan k a b c n :=
  Submodule.span_mono fun _ ⟨i, j, l, hd, hx⟩ => ⟨i, j, l, hd.trans h, hx⟩

/-- Left multiplication by an element `y` maps the `n`-th span into a submodule as soon as it
maps the ordered monomials of degree at most `n` into it. -/
theorem mul_mem_of_forall_mon {a b c y : B} {n : ℕ} {S : Submodule k B}
    (h : ∀ i j l : ℕ, i + j + l ≤ n → y * (a ^ i * b ^ j * c ^ l) ∈ S) {x : B}
    (hx : x ∈ degSpan k a b c n) : y * x ∈ S := by
  refine Submodule.span_induction (p := fun x _ => y * x ∈ S) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, j, l, hd, rfl⟩
    exact h i j l hd
  · rw [mul_zero]
    exact S.zero_mem
  · intro x₁ x₂ _ _ h₁ h₂
    rw [mul_add]
    exact S.add_mem h₁ h₂
  · intro r x₁ _ h₁
    rw [mul_smul_comm]
    exact S.smul_mem r h₁

/-- Left multiplication by the first generator raises the degree of the ordered monomials by at
most one. -/
theorem a_mul_mem (a b c : B) {n : ℕ} {x : B} (hx : x ∈ degSpan k a b c n) :
    a * x ∈ degSpan k a b c (n + 1) := by
  refine mul_mem_of_forall_mon (fun i j l hd => ?_) hx
  rw [← mul_assoc, ← mul_assoc, ← pow_succ']
  exact mon_mem_degSpan a b c (by omega)

/-- **Straightening.**  Under the three straightening rules, left multiplication by the second
and by the third generator raises the degree of the ordered monomials by at most one. -/
theorem b_mul_mem_and_c_mul_mem {p q : Fin 3 → k} {a b c : B} (h : Rules p q a b c) (n : ℕ) :
    (∀ x ∈ degSpan k a b c n, b * x ∈ degSpan k a b c (n + 1)) ∧
      ∀ x ∈ degSpan k a b c n, c * x ∈ degSpan k a b c (n + 1) := by
  induction n with
  | zero =>
    have h0 : ∀ i j l : ℕ, i + j + l ≤ 0 → i = 0 ∧ j = 0 ∧ l = 0 := fun i j l hd => by omega
    refine ⟨fun x hx => mul_mem_of_forall_mon (fun i j l hd => ?_) hx,
      fun x hx => mul_mem_of_forall_mon (fun i j l hd => ?_) hx⟩
    · obtain ⟨rfl, rfl, rfl⟩ := h0 i j l hd
      have e : b * (a ^ 0 * b ^ 0 * c ^ 0) = a ^ 0 * b ^ 1 * c ^ 0 := by simp
      rw [e]
      exact mon_mem_degSpan a b c (by omega)
    · obtain ⟨rfl, rfl, rfl⟩ := h0 i j l hd
      have e : c * (a ^ 0 * b ^ 0 * c ^ 0) = a ^ 0 * b ^ 0 * c ^ 1 := by simp
      rw [e]
      exact mon_mem_degSpan a b c (by omega)
  | succ n ih =>
    obtain ⟨ihb, ihc⟩ := ih
    have hb : ∀ x ∈ degSpan k a b c (n + 1), b * x ∈ degSpan k a b c (n + 1 + 1) := by
      intro x hx
      refine mul_mem_of_forall_mon (fun i j l hd => ?_) hx
      rcases i with _ | i
      · have e : b * (a ^ 0 * b ^ j * c ^ l) = a ^ 0 * b ^ (j + 1) * c ^ l := by
          simp [pow_succ', mul_assoc]
        rw [e]
        exact mon_mem_degSpan a b c (by omega)
      · have hm : a ^ i * b ^ j * c ^ l ∈ degSpan k a b c n := mon_mem_degSpan a b c (by omega)
        have e : b * (a ^ (i + 1) * b ^ j * c ^ l) =
            p 0 • (a * (b * (a ^ i * b ^ j * c ^ l))) + q 0 • (c * (a ^ i * b ^ j * c ^ l)) := by
          rw [pow_succ', mul_assoc a, mul_assoc a, ← mul_assoc b a, h.ba, add_mul, smul_mul_assoc,
            smul_mul_assoc, mul_assoc a b]
        rw [e]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (a_mul_mem a b c (ihb _ hm)))
          (Submodule.smul_mem _ _ (degSpan_mono a b c (Nat.le_succ _) (ihc _ hm)))
    refine ⟨hb, fun x hx => mul_mem_of_forall_mon (fun i j l hd => ?_) hx⟩
    rcases i with _ | i
    · rcases j with _ | j
      · have e : c * (a ^ 0 * b ^ 0 * c ^ l) = a ^ 0 * b ^ 0 * c ^ (l + 1) := by
          simp [pow_succ']
        rw [e]
        exact mon_mem_degSpan a b c (by omega)
      · have hm : a ^ 0 * b ^ j * c ^ l ∈ degSpan k a b c n := mon_mem_degSpan a b c (by omega)
        have e : c * (a ^ 0 * b ^ (j + 1) * c ^ l) =
            p 1 • (b * (c * (a ^ 0 * b ^ j * c ^ l))) + q 1 • (a * (a ^ 0 * b ^ j * c ^ l)) := by
          rw [pow_zero, one_mul, one_mul, pow_succ', mul_assoc b, ← mul_assoc c b, h.cb, add_mul,
            smul_mul_assoc, smul_mul_assoc, mul_assoc b c]
        rw [e]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hb _ (ihc _ hm)))
          (Submodule.smul_mem _ _ (degSpan_mono a b c (Nat.le_succ _) (a_mul_mem a b c hm)))
    · have hm : a ^ i * b ^ j * c ^ l ∈ degSpan k a b c n := mon_mem_degSpan a b c (by omega)
      have e : c * (a ^ (i + 1) * b ^ j * c ^ l) =
          p 2 • (a * (c * (a ^ i * b ^ j * c ^ l))) + q 2 • (b * (a ^ i * b ^ j * c ^ l)) := by
        rw [pow_succ', mul_assoc a, mul_assoc a, ← mul_assoc c a, h.ca, add_mul, smul_mul_assoc,
          smul_mul_assoc, mul_assoc a c]
      rw [e]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (a_mul_mem a b c (ihc _ hm)))
        (Submodule.smul_mem _ _ (degSpan_mono a b c (Nat.le_succ _) (ihb _ hm)))

/-- The span of all ordered monomials `a ^ i * b ^ j * c ^ l`. -/
abbrev monSpan (k : Type*) [CommRing k] {B : Type*} [Ring B] [Algebra k B] (a b c : B) :
    Submodule k B :=
  Submodule.span k (Set.range fun n : ℕ × ℕ × ℕ => a ^ n.1 * b ^ n.2.1 * c ^ n.2.2)

/-- The span of the ordered monomials of bounded degree lies in the span of all of them. -/
theorem degSpan_le_monSpan (a b c : B) (n : ℕ) : degSpan k a b c n ≤ monSpan k a b c :=
  Submodule.span_mono fun _ ⟨i, j, l, _, hx⟩ => ⟨(i, j, l), hx.symm⟩

/-- Under the three straightening rules, the span of the ordered monomials is stable under left
multiplication by each of the three generators. -/
theorem gen_mul_mem_monSpan {p q : Fin 3 → k} {a b c : B} (h : Rules p q a b c) (i : Fin 3)
    {x : B} (hx : x ∈ monSpan k a b c) : ![a, b, c] i * x ∈ monSpan k a b c := by
  refine Submodule.span_induction (p := fun x _ => ![a, b, c] i * x ∈ monSpan k a b c)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, rfl⟩
    have hm : a ^ n.1 * b ^ n.2.1 * c ^ n.2.2 ∈ degSpan k a b c (n.1 + n.2.1 + n.2.2) :=
      mon_mem_degSpan a b c le_rfl
    fin_cases i
    · exact degSpan_le_monSpan a b c _ (a_mul_mem a b c hm)
    · exact degSpan_le_monSpan a b c _ ((b_mul_mem_and_c_mul_mem h _).1 _ hm)
    · exact degSpan_le_monSpan a b c _ ((b_mul_mem_and_c_mul_mem h _).2 _ hm)
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro x₁ x₂ _ _ h₁ h₂
    rw [mul_add]
    exact Submodule.add_mem _ h₁ h₂
  · intro r x₁ _ h₁
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r h₁

/-- **Ordered monomials span.**  Under the three straightening rules, every noncommutative
polynomial in `a`, `b`, `c` is a linear combination of the ordered monomials
`a ^ i * b ^ j * c ^ l`. -/
theorem lift_mem_span {p q : Fin 3 → k} {a b c : B} (h : Rules p q a b c)
    (P : FreeAlgebra k (Fin 3)) : lift k ![a, b, c] P ∈ monSpan k a b c := by
  have key : ∀ P : FreeAlgebra k (Fin 3), ∀ x ∈ monSpan k a b c,
      lift k ![a, b, c] P * x ∈ monSpan k a b c := by
    intro P
    induction P using FreeAlgebra.induction with
    | grade0 r =>
      intro x hx
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hx
    | grade1 i =>
      intro x hx
      rw [lift_ι_apply]
      exact gen_mul_mem_monSpan h i hx
    | mul P Q hP hQ =>
      intro x hx
      rw [map_mul, mul_assoc]
      exact hP _ (hQ _ hx)
    | add P Q hP hQ =>
      intro x hx
      rw [map_add, add_mul]
      exact Submodule.add_mem _ (hP _ hx) (hQ _ hx)
  have h1 : (1 : B) ∈ monSpan k a b c :=
    Submodule.subset_span ⟨(0, 0, 0), by simp⟩
  have := key P 1 h1
  rwa [mul_one] at this

/-! ### Transfer of identities from a faithful model -/

/-- The three straightening rules as relations on the free algebra on three generators. -/
inductive Rel (p q : Fin 3 → k) : FreeAlgebra k (Fin 3) → FreeAlgebra k (Fin 3) → Prop
  | ba : Rel p q (ι k 1 * ι k 0) (p 0 • (ι k 0 * ι k 1) + q 0 • ι k 2)
  | cb : Rel p q (ι k 2 * ι k 1) (p 1 • (ι k 1 * ι k 2) + q 1 • ι k 0)
  | ca : Rel p q (ι k 2 * ι k 0) (p 2 • (ι k 0 * ι k 2) + q 2 • ι k 1)

/-- Evaluation at three elements satisfying the straightening rules respects the relations. -/
theorem lift_rel {p q : Fin 3 → k} {a b c : B} (h : Rules p q a b c)
    ⦃x y : FreeAlgebra k (Fin 3)⦄ (hxy : Rel p q x y) :
    lift k ![a, b, c] x = lift k ![a, b, c] y := by
  cases hxy with
  | ba => simpa using h.ba
  | cb => simpa using h.cb
  | ca => simpa using h.ca

/-- **Transfer of identities.**  Let `G₀`, `G₁`, `G₂` be elements of an algebra `T` which satisfy
the three straightening rules and whose ordered monomials `G₀ ^ i * G₁ ^ j * G₂ ^ l` are linearly
independent.  Then every noncommutative polynomial which vanishes at `G₀`, `G₁`, `G₂` vanishes at
every triple `a`, `b`, `c` of elements of an algebra which satisfies the same rules. -/
theorem lift_eq_zero_of_model {p q : Fin 3 → k} {T : Type*} [Ring T] [Algebra k T]
    {G₀ G₁ G₂ : T} (hG : Rules p q G₀ G₁ G₂)
    (hli : LinearIndependent k fun n : ℕ × ℕ × ℕ => G₀ ^ n.1 * G₁ ^ n.2.1 * G₂ ^ n.2.2)
    {a b c : B} (h : Rules p q a b c) {P : FreeAlgebra k (Fin 3)}
    (hP : lift k ![G₀, G₁, G₂] P = 0) : lift k ![a, b, c] P = 0 := by
  -- the universal algebra with the three rules
  let π : FreeAlgebra k (Fin 3) →ₐ[k] RingQuot (Rel p q) := RingQuot.mkAlgHom k (Rel p q)
  have hU : Rules p q (π (ι k 0)) (π (ι k 1)) (π (ι k 2)) :=
    ⟨by simpa using RingQuot.mkAlgHom_rel k (Rel.ba (p := p) (q := q)),
      by simpa using RingQuot.mkAlgHom_rel k (Rel.cb (p := p) (q := q)),
      by simpa using RingQuot.mkAlgHom_rel k (Rel.ca (p := p) (q := q))⟩
  have hπ : lift k ![π (ι k 0), π (ι k 1), π (ι k 2)] = π := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    simp only [Function.comp_apply, lift_ι_apply]
    fin_cases i <;> rfl
  -- the class of `P` is a combination of ordered monomials
  have hmem := lift_mem_span hU P
  rw [hπ] at hmem
  obtain ⟨w, hw⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hmem
  -- which maps to a vanishing combination in the model
  let φ : RingQuot (Rel p q) →ₐ[k] T := RingQuot.liftAlgHom k ⟨lift k ![G₀, G₁, G₂], lift_rel hG⟩
  have hφ : ∀ x, φ (π x) = lift k ![G₀, G₁, G₂] x := fun x =>
    RingQuot.liftAlgHom_mkAlgHom_apply k _ _ x
  have h0 : (w.sum fun n r => r • (G₀ ^ n.1 * G₁ ^ n.2.1 * G₂ ^ n.2.2)) = 0 := by
    have h1 := congrArg φ hw
    rw [hφ, hP, map_finsuppSum] at h1
    rw [← h1]
    refine Finsupp.sum_congr fun n _ => ?_
    rw [map_smul, map_mul, map_mul, map_pow, map_pow, map_pow, hφ, hφ, hφ]
    simp
  have hw0 : w = 0 := (linearIndependent_iff.1 hli) w h0
  rw [hw0, Finsupp.sum_zero_index] at hw
  -- hence the class of `P` vanishes, and so does its value in every algebra with the rules
  let ψ : RingQuot (Rel p q) →ₐ[k] B := RingQuot.liftAlgHom k ⟨lift k ![a, b, c], lift_rel h⟩
  have hψ : ψ (π P) = lift k ![a, b, c] P := RingQuot.liftAlgHom_mkAlgHom_apply k _ _ P
  rw [← hψ, ← hw, map_zero]

/-- Transfer of identities, for two sides: two noncommutative polynomials with the same value at
the generators of a model in which the ordered monomials are linearly independent have the same
value at every triple which satisfies the same straightening rules. -/
theorem lift_eq_lift_of_model {p q : Fin 3 → k} {T : Type*} [Ring T] [Algebra k T]
    {G₀ G₁ G₂ : T} (hG : Rules p q G₀ G₁ G₂)
    (hli : LinearIndependent k fun n : ℕ × ℕ × ℕ => G₀ ^ n.1 * G₁ ^ n.2.1 * G₂ ^ n.2.2)
    {a b c : B} (h : Rules p q a b c) {P Q : FreeAlgebra k (Fin 3)}
    (hPQ : lift k ![G₀, G₁, G₂] P = lift k ![G₀, G₁, G₂] Q) :
    lift k ![a, b, c] P = lift k ![a, b, c] Q := by
  have h0 : lift k ![G₀, G₁, G₂] (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
  have h1 := lift_eq_zero_of_model hG hli h h0
  rwa [map_sub, sub_eq_zero] at h1

/-- Evaluating the two sides of the identity `f (α x y - α² z) = e f(x) f(y) - e' f(z)`, written
in the free algebra on three generators, at three elements of an algebra. -/
theorem lift_aeval_sides (x y z : B) (f : Polynomial k) (α e e' : k) :
    lift k ![x, y, z] (Polynomial.aeval (α • (ι k 0 * ι k 1) - α ^ 2 • ι k 2) f) =
        Polynomial.aeval (α • (x * y) - α ^ 2 • z) f ∧
      lift k ![x, y, z] (e • (Polynomial.aeval (ι k 0) f * Polynomial.aeval (ι k 1) f) -
          e' • Polynomial.aeval (ι k 2) f) =
        e • (Polynomial.aeval x f * Polynomial.aeval y f) - e' • Polynomial.aeval z f := by
  constructor
  · rw [← Polynomial.aeval_algHom_apply]
    simp
  · rw [map_sub, map_smul, map_smul, map_mul, ← Polynomial.aeval_algHom_apply,
      ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
    simp

/-- Transfer of a product-to-sum identity for a polynomial `f`: if the generators `G₀`, `G₁`, `G₂`
of a model in which the ordered monomials are linearly independent satisfy
`f (α G₀ G₁ - α² G₂) = e f(G₀) f(G₁) - e' f(G₂)`, then so does every triple `a`, `b`, `c`
which satisfies the same straightening rules. -/
theorem aeval_eq_of_model {p q : Fin 3 → k} {T : Type*} [Ring T] [Algebra k T]
    {G₀ G₁ G₂ : T} (hG : Rules p q G₀ G₁ G₂)
    (hli : LinearIndependent k fun n : ℕ × ℕ × ℕ => G₀ ^ n.1 * G₁ ^ n.2.1 * G₂ ^ n.2.2)
    {a b c : B} (h : Rules p q a b c) (f : Polynomial k) (α e e' : k)
    (hT : Polynomial.aeval (α • (G₀ * G₁) - α ^ 2 • G₂) f =
      e • (Polynomial.aeval G₀ f * Polynomial.aeval G₁ f) - e' • Polynomial.aeval G₂ f) :
    Polynomial.aeval (α • (a * b) - α ^ 2 • c) f =
      e • (Polynomial.aeval a f * Polynomial.aeval b f) - e' • Polynomial.aeval c f := by
  have h1 := lift_eq_lift_of_model hG hli h
    (P := Polynomial.aeval (α • (ι k 0 * ι k 1) - α ^ 2 • ι k 2) f)
    (Q := e • (Polynomial.aeval (ι k 0) f * Polynomial.aeval (ι k 1) f) -
      e' • Polynomial.aeval (ι k 2) f)
    (by rw [(lift_aeval_sides G₀ G₁ G₂ f α e e').1, (lift_aeval_sides G₀ G₁ G₂ f α e e').2, hT])
  rwa [(lift_aeval_sides a b c f α e e').1, (lift_aeval_sides a b c f α e e').2] at h1

end CyclicRelations
