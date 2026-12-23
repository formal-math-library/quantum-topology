/-
Diagonal dominance and positivity of universal pairings.
-/
import Canon.Lemmas.UniversalPairing.WellDefined
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Order.Lex
import Mathlib.Order.PiLex

/-!
# Diagonal dominance

Let `u : α → α → γ` be a product and `c : γ → O` a complexity with values in a linear order.
The complexity is dominant up to a relation `R` on a set `s` when for `a, b ∈ s` either
`c (u a b)` is less than one of `c (u a a)`, `c (u b b)`, or the three values agree and `R a b`.
A complexity dominant up to equality makes the sesquilinear square of every non-zero combination
supported in `s` non-zero.  Complexities combine lexicographically, finitely or along a
well-founded index, and the values of a positive definite inner product are dominant up to
equality of the vectors.

## Main results

* `FieldTheoryResults.UniversalPairing.DominatesUpTo.sum_sum_single_ne_zero`: dominance gives positivity.
* `FieldTheoryResults.UniversalPairing.DominatesUpTo.prod`,
  `FieldTheoryResults.UniversalPairing.DominatesUpTo.pi`: lexicographic combinations.
* `FieldTheoryResults.UniversalPairing.dominatesUpTo_of_inner`: values of inner products.
* `FieldTheoryResults.UniversalPairing.apply_self_ne_zero_of_dominatesUpTo`: the universal pairing along
  a manifold is positive where a dominant complexity exists.
-/

open scoped ComplexConjugate

noncomputable section

namespace FieldTheoryResults.UniversalPairing

variable {α γ O O' : Type*} {u : α → α → γ} {s : Set α}

/-- On the set `s` the complexity `c` of the product `u` is diagonally dominant up to the
relation `R`: off the diagonal it is beaten by a diagonal value, or all values agree and the
two elements are related. -/
def DominatesUpTo [LinearOrder O] (u : α → α → γ) (s : Set α) (c : γ → O)
    (R : α → α → Prop) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, (c (u a b) < c (u a a) ∨ c (u a b) < c (u b b)) ∨
    (c (u a b) = c (u a a) ∧ c (u a b) = c (u b b) ∧ R a b)

/-- Dominance up to a relation gives dominance up to every weaker relation on the set. -/
theorem DominatesUpTo.mono [LinearOrder O] {c : γ → O} {R R' : α → α → Prop}
    (h : DominatesUpTo u s c R) (hR : ∀ a ∈ s, ∀ b ∈ s, R a b → R' a b) :
    DominatesUpTo u s c R' := fun a ha b hb =>
  (h a ha b hb).imp_right fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, hR a ha b hb h₃⟩

/-- A complexity dominant up to equality makes the sesquilinear square of a non-zero
combination supported in the set non-zero: at a product `u a a` of greatest complexity only
diagonal terms contribute, with positive coefficients. -/
theorem DominatesUpTo.sum_sum_single_ne_zero [LinearOrder O] {c : γ → O}
    (h : DominatesUpTo u s c (· = ·)) {x : α →₀ ℂ} (hs : (x.support : Set α) ⊆ s)
    (hx : x ≠ 0) :
    (x.sum fun a p => x.sum fun b q => Finsupp.single (u a b) (p * conj q)) ≠ 0 := by
  classical
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image x.support (fun a => c (u a a))
    (Finsupp.support_nonempty_iff.2 hx)
  have hoff : ∀ a ∈ x.support, ∀ b ∈ x.support, a ≠ b → u a b ≠ u a₀ a₀ := by
    intro a ha b hb hab heq
    rcases h a (hs ha) b (hs hb) with (h1 | h1) | ⟨-, -, h1⟩
    · exact (h1.trans_le (hmax a ha)).ne (congrArg c heq)
    · exact (h1.trans_le (hmax b hb)).ne (congrArg c heq)
    · exact hab h1
  intro h0
  have hval : ∑ a ∈ x.support, (if u a a = u a₀ a₀ then Complex.normSq (x a) else 0 : ℝ) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, Complex.ofReal_sum]
    refine Eq.trans ?_ (DFunLike.congr_fun h0 (u a₀ a₀))
    rw [Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single_of_mem a ha fun b hb hba => ?_]
    · rw [Finsupp.single_apply, Complex.mul_conj]
      split_ifs <;> simp
    · rw [Finsupp.single_apply, if_neg (hoff a ha b hb (Ne.symm hba))]
  refine (Finset.sum_pos' (fun a _ => ?_) ⟨a₀, ha₀, ?_⟩).ne' hval
  · split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  · rw [if_pos rfl]
    exact Complex.normSq_pos.2 (Finsupp.mem_support_iff.1 ha₀)

/-- Two complexities combine lexicographically, the second needing dominance only between
elements which the first does not separate. -/
theorem DominatesUpTo.prod [LinearOrder O] [LinearOrder O'] {c : γ → O} {c' : γ → O'}
    {R R' : α → α → Prop} (h : DominatesUpTo u s c R)
    (h' : ∀ a ∈ s, ∀ b ∈ s, R a b →
      (c' (u a b) < c' (u a a) ∨ c' (u a b) < c' (u b b)) ∨
        (c' (u a b) = c' (u a a) ∧ c' (u a b) = c' (u b b) ∧ R' a b)) :
    DominatesUpTo u s (fun z => toLex (c z, c' z)) fun a b => R a b ∧ R' a b := by
  intro a ha b hb
  rcases h a ha b hb with (h1 | h1) | ⟨h1, h2, hR⟩
  · exact Or.inl (Or.inl (Prod.Lex.lt_iff.2 (Or.inl h1)))
  · exact Or.inl (Or.inr (Prod.Lex.lt_iff.2 (Or.inl h1)))
  rcases h' a ha b hb hR with (h3 | h3) | ⟨h3, h4, hR'⟩
  · exact Or.inl (Or.inl (Prod.Lex.lt_iff.2 (Or.inr ⟨h1, h3⟩)))
  · exact Or.inl (Or.inr (Prod.Lex.lt_iff.2 (Or.inr ⟨h2, h3⟩)))
  exact Or.inr ⟨congrArg toLex (Prod.ext h1 h3), congrArg toLex (Prod.ext h2 h4), hR, hR'⟩

/-- A family of complexities indexed by a well-ordered type combines lexicographically. -/
theorem DominatesUpTo.pi {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] [LinearOrder O]
    {c : ι → γ → O} {R : ι → α → α → Prop} (h : ∀ i, DominatesUpTo u s (c i) (R i)) :
    DominatesUpTo u s (fun z => toLex fun i => c i z) fun a b => ∀ i, R i a b := by
  classical
  intro a ha b hb
  by_cases hs' : ∀ i, c i (u a b) = c i (u a a) ∧ c i (u a b) = c i (u b b) ∧ R i a b
  · exact Or.inr ⟨congrArg toLex (funext fun i => (hs' i).1),
      congrArg toLex (funext fun i => (hs' i).2.1), fun i => (hs' i).2.2⟩
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min
    {i | ¬ (c i (u a b) = c i (u a a) ∧ c i (u a b) = c i (u b b) ∧ R i a b)}
    (not_forall.1 hs')
  have heq : ∀ j < i, c j (u a b) = c j (u a a) ∧ c j (u a b) = c j (u b b) := fun j hj =>
    have hj' := not_not.1 fun h' => hmin j h' hj
    ⟨hj'.1, hj'.2.1⟩
  rcases h i a ha b hb with (h1 | h1) | h1
  · exact Or.inl (Or.inl ⟨i, fun j hj => (heq j hj).1, h1⟩)
  · exact Or.inl (Or.inr ⟨i, fun j hj => (heq j hj).2, h1⟩)
  · exact absurd h1 hi

/-- A complexity at most the mean of the diagonal values is dominant up to any relation which
holds when the three values agree. -/
theorem dominatesUpTo_of_add_le [AddCommMonoid O] [LinearOrder O] [IsOrderedCancelAddMonoid O]
    {c : γ → O} {R : α → α → Prop}
    (hle : ∀ a ∈ s, ∀ b ∈ s, c (u a b) + c (u a b) ≤ c (u a a) + c (u b b))
    (heq : ∀ a ∈ s, ∀ b ∈ s, c (u a b) = c (u a a) → c (u a b) = c (u b b) → R a b) :
    DominatesUpTo u s c R := by
  intro a ha b hb
  by_cases hlt : c (u a b) < c (u a a) ∨ c (u a b) < c (u b b)
  · exact Or.inl hlt
  obtain ⟨h1, h2⟩ := not_or.1 hlt
  rw [not_lt] at h1 h2
  have h3 : c (u a b) = c (u a a) := le_antisymm
    (le_of_add_le_add_right ((hle a ha b hb).trans (add_le_add le_rfl h2))) h1
  have h4 : c (u a b) = c (u b b) := le_antisymm
    (le_of_add_le_add_left ((hle a ha b hb).trans (add_le_add h1 le_rfl))) h2
  exact Or.inr ⟨h3, h4, heq a ha b hb h3 h4⟩

/-- Values of an inner product on vectors attached to the elements are dominant up to equality
of the vectors. -/
theorem dominatesUpTo_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : γ → ℝ} {v : α → E} (h : ∀ a ∈ s, ∀ b ∈ s, c (u a b) = inner ℝ (v a) (v b)) :
    DominatesUpTo u s c fun a b => v a = v b := by
  have hsub : ∀ a ∈ s, ∀ b ∈ s,
      ‖v a - v b‖ ^ 2 = c (u a a) + c (u b b) - 2 * c (u a b) := fun a ha b hb => by
    rw [h a ha a ha, h b hb b hb, h a ha b hb, norm_sub_sq_real,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  refine dominatesUpTo_of_add_le (fun a ha b hb => ?_) fun a ha b hb h1 h2 => ?_
  · nlinarith [hsub a ha b hb, sq_nonneg ‖v a - v b‖]
  · refine sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ?_))
    rw [hsub a ha b hb, ← h1, ← h2]
    ring

open BordismB

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- The class of the union along `S` of representatives of two classes, the second reversed. -/
def unionClass (P Q : SigmaManifold.Class S) : DiffeoClass (m + 1) :=
  DiffeoClass.mk (SigmaManifold.exists_isUnion P.out Q.out).choose

/-- The union class is computed by any union of any representatives. -/
theorem unionClass_mk {A B : SigmaManifold S} {X : ClosedOrientedManifold (m + 1)}
    (h : A.IsUnion B X) :
    unionClass (SigmaManifold.Class.mk A) (SigmaManifold.Class.mk B) = DiffeoClass.mk X :=
  (SigmaManifold.exists_isUnion _ _).choose_spec.mk_eq_mk (Quotient.out_eq _)
    (Quotient.out_eq _) h

/-- A universal pairing is the sesquilinear extension of the union of classes. -/
theorem apply_self_eq_sum
    {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f) (x : SigmaManifold.Class S →₀ ℂ) :
    f x x = x.sum fun P p => x.sum fun Q q =>
      Finsupp.single (unionClass P Q) (p * conj q) := by
  classical
  have hval : ∀ P Q, f (Finsupp.single P 1) (Finsupp.single Q 1) =
      Finsupp.single (unionClass P Q) 1 := by
    intro P Q
    induction P using Quotient.ind with
    | _ A =>
      induction Q using Quotient.ind with
      | _ B =>
        obtain ⟨X, hX⟩ := SigmaManifold.exists_isUnion A B
        exact (hf A B X hX).trans (congrArg (Finsupp.single · 1) (unionClass_mk hX).symm)
  have hx : x = ∑ P ∈ x.support, x P • Finsupp.single P (1 : ℂ) :=
    calc x = ∑ P ∈ x.support, Finsupp.single P (x P) := x.sum_single.symm
      _ = _ := Finset.sum_congr rfl fun P _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hx]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
    LinearMap.map_smulₛₗ, hval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact congrArg (Finsupp.single _) (mul_comm _ _)

/-- The universal pairing along `S` is positive on the combinations supported in a set on which
some complexity of the unions is diagonally dominant. -/
theorem apply_self_ne_zero_of_dominatesUpTo [LinearOrder O] {c : DiffeoClass (m + 1) → O}
    {s : Set (SigmaManifold.Class S)} (hc : DominatesUpTo unionClass s c (· = ·))
    {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f) {x : SigmaManifold.Class S →₀ ℂ}
    (hs : (x.support : Set (SigmaManifold.Class S)) ⊆ s) (hx : x ≠ 0) : f x x ≠ 0 := by
  rw [apply_self_eq_sum hf]
  exact hc.sum_sum_single_ne_zero hs hx

end FieldTheoryResults.UniversalPairing
