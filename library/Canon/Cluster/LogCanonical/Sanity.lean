import Canon.Cluster.FieldSeedMutationAt.Sanity
import Canon.Cluster.LogCanonical
import Canon.Cluster.XMutation
import Canon.Lemmas.Poisson.DerivationFamily
import Canon.Lemmas.Poisson.LogCanonicalSpace
import Canon.RingTheory.ClusterAlgebra.Geometric
import Mathlib.Tactic

/-!
# Tests for log-canonical Poisson brackets and their compatibility with cluster algebras

For nonzero elements of a field it is enough that the bracket of any two is a constant multiple of
their product.  Values: `{X₀, X₁} = X₀ X₁` is log-canonical in `(X₀, X₁)` and in `(X₀ X₁, X₁)`, with
the matrix `!![0, 1; -1, 0]` and no other, and not in `(X₀, X₀ + X₁)`.  The seeds reached from the
pair `(1, 1)` with the zero matrix include the one two steps away, and reachability on seeds is the
mutation equivalence of seeds over `ℚ`.  The bracket is compatible with the cluster algebra of a
column `(0, b)`; with `X₂` added and central it is log-canonical in `(X₀, X₁, X₂)` but not in the
neighbouring cluster `(X₀, X₁, (X₀ + 1) / X₂)`.
-/

noncomputable section

open Cluster.SkewSymmetrizableSeed

namespace PoissonAlgebra

section General

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] (P : PoissonAlgebra k F)

/-- The coefficient matrix of a family of nonzero elements of a field is unique. -/
theorem IsLogCanonicalWith.unique {x : ι → F} {Ω Ω' : Matrix ι ι k} (hx : ∀ i, x i ≠ 0)
    (h : P.IsLogCanonicalWith x Ω) (h' : P.IsLogCanonicalWith x Ω') : Ω = Ω' := by
  ext i j
  have e := (h.2 i j).symm.trans (h'.2 i j)
  rw [Algebra.smul_def, Algebra.smul_def] at e
  exact (algebraMap k F).injective (mul_right_cancel₀ (mul_ne_zero (hx i) (hx j)) e)

/-- For nonzero elements of a field the coefficients are skew-symmetric by themselves: the formula
for the brackets is the whole condition. -/
theorem isLogCanonicalWith_iff {x : ι → F} (hx : ∀ i, x i ≠ 0) {Ω : Matrix ι ι k} :
    P.IsLogCanonicalWith x Ω ↔ ∀ i j, P.bracket (x i) (x j) = Ω i j • (x i * x j) := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  ext i j
  have e := PoissonPlane.bracket_swap P (x i) (x j)
  rw [h, h, mul_comm (x j), ← neg_smul, Algebra.smul_def, Algebra.smul_def] at e
  exact (algebraMap k F).injective (mul_right_cancel₀ (mul_ne_zero (hx i) (hx j)) e)

/-- For nonzero elements of a field a bracket is log-canonical if the bracket of any two of them is
some constant multiple of their product. -/
theorem isLogCanonical_iff {x : ι → F} (hx : ∀ i, x i ≠ 0) :
    P.IsLogCanonical x ↔ ∀ i j, ∃ c : k, P.bracket (x i) (x j) = c • (x i * x j) := by
  refine ⟨fun ⟨Ω, h⟩ i j => ⟨_, h.2 i j⟩, fun h => ?_⟩
  choose Ω hΩ using h
  exact ⟨Matrix.of Ω, (P.isLogCanonicalWith_iff hx).2 hΩ⟩

/-- The coordinates of a cluster `X`-mutation are log-canonical, with the matrix of the brackets
read in the ground field. -/
theorem isLogCanonicalWith_of_isXMutation [CharZero k] {I : Type*} [DecidableEq I] {ε : Matrix I I ℤ}
    {x : I → F} {i : I} {μ : F ≃ₐ[k] F} (h : Cluster.IsXMutation P ε x i μ) :
    P.IsLogCanonicalWith x (ε.map fun a : ℤ => (a : k)) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  refine ⟨?_, fun a b => ?_⟩
  · ext a b
    have e : (ε b a : F) * (x b * x a) = -((ε a b : F) * (x a * x b)) := by
      rw [← h.bracket_eq b a, ← h.bracket_eq a b, PoissonPlane.bracket_swap]
    have e' : ((ε b a + ε a b : ℤ) : F) * (x a * x b) = 0 := by
      push_cast
      linear_combination e
    have e'' : ε b a + ε a b = 0 := by
      exact_mod_cast (mul_eq_zero.1 e').resolve_right
        (mul_ne_zero (h.algebraicIndependent.ne_zero a) (h.algebraicIndependent.ne_zero b))
    simp [eq_neg_of_add_eq_zero_left e'']
  · rw [h.bracket_eq, Algebra.smul_def, Matrix.map_apply, map_intCast]

end General

/-- The bracket `{X₀, X₁} = X₀ X₁` is log-canonical in the coordinates, with the coefficient
matrix `!![0, 1; -1, 0]`. -/
theorem isLogCanonicalWith_coord :
    (RationalPlane.poisson ℂ).IsLogCanonicalWith (RationalPlane.coord ℂ) !![0, 1; -1, 0] := by
  refine ⟨?_, RationalPlane.poisson_bracket_coord_smul⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The sign of the coefficient matrix matters. -/
theorem not_isLogCanonicalWith_coord_neg :
    ¬(RationalPlane.poisson ℂ).IsLogCanonicalWith (RationalPlane.coord ℂ) !![0, -1; 1, 0] := by
  intro h
  have := congrFun (congrFun (IsLogCanonicalWith.unique _ RationalPlane.coord_ne_zero h
    isLogCanonicalWith_coord) 0) 1
  norm_num at this

/-- The coefficient matrix is skew-symmetric, also where the bracket does not force it. -/
theorem not_isLogCanonicalWith_of_not_skew :
    ¬(RationalPlane.poisson ℂ).IsLogCanonicalWith ![RationalPlane.coord ℂ 0, 0]
      !![0, 5; 3, 0] := by
  intro h
  have := congrFun (congrFun h.1 0) 1
  norm_num at this

/-- The bracket is log-canonical in the monomial coordinates `(X₀ X₁, X₁)`, with the same
matrix. -/
theorem isLogCanonicalWith_monomial :
    (RationalPlane.poisson ℂ).IsLogCanonicalWith
      ![RationalPlane.coord ℂ 0 * RationalPlane.coord ℂ 1, RationalPlane.coord ℂ 1]
      !![0, 1; -1, 0] := by
  refine ⟨isLogCanonicalWith_coord.1, ?_⟩
  have e : (RationalPlane.poisson ℂ).bracket
      (RationalPlane.coord ℂ 0 * RationalPlane.coord ℂ 1) (RationalPlane.coord ℂ 1) =
      RationalPlane.coord ℂ 0 * RationalPlane.coord ℂ 1 * RationalPlane.coord ℂ 1 := by
    rw [PoissonPlane.bracket_mul_left, RationalPlane.poisson_bracket_coord_smul, bracket_self]
    simp [Algebra.smul_def]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [bracket_self]
  · simpa using e
  · simp [PoissonPlane.bracket_swap _ (RationalPlane.coord ℂ 0 * RationalPlane.coord ℂ 1), e,
      Algebra.smul_def]
    ring
  · simp [bracket_self]

/-- The bracket is not log-canonical in the coordinates `(X₀, X₀ + X₁)`. -/
theorem not_isLogCanonical_add :
    ¬(RationalPlane.poisson ℂ).IsLogCanonical
      ![RationalPlane.coord ℂ 0, RationalPlane.coord ℂ 0 + RationalPlane.coord ℂ 1] := by
  rintro ⟨Ω, h⟩
  exact RationalPlane.bracket_coord_add_ne (Ω 0 1) (by simpa using h.2 0 1)

/-- The bracket is log-canonical in the coordinates. -/
theorem isLogCanonical_coord :
    (RationalPlane.poisson ℂ).IsLogCanonical (RationalPlane.coord ℂ) :=
  ⟨_, isLogCanonicalWith_coord⟩

/-- Every skew-symmetric matrix of constants with zero diagonal is the coefficient matrix of a
bracket on the rational functions that is log-canonical in the coordinates. -/
theorem exists_isLogCanonicalWith {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
    {x : ι → F} (hx : AlgebraicIndependent k x)
    (hx' : IntermediateField.adjoin k (Set.range x) = ⊤) {Ω : Matrix ι ι k}
    (hΩ : Ω.transpose = -Ω) (hΩ₀ : ∀ i, Ω i i = 0) :
    ∃ P : PoissonAlgebra k F, P.IsLogCanonicalWith x Ω := by
  obtain ⟨P, hP⟩ := exists_bracket_eq_smul_mul hx hx' Ω
    (fun i j => congrFun (congrFun hΩ j) i) hΩ₀
  exact ⟨P, hΩ, hP⟩

/-- The constants need not be integers: a bracket on `ℂ(X₀, X₁)` with `{X₀, X₁} = X₀ X₁ / 2` is
log-canonical in the coordinates. -/
theorem exists_isLogCanonical_half : ∃ P : PoissonAlgebra ℂ (RationalPlane.FunctionField ℂ),
    P.IsLogCanonical (RationalPlane.coord ℂ) ∧
      P.bracket (RationalPlane.coord ℂ 0) (RationalPlane.coord ℂ 1) =
        (1 / 2 : ℂ) • (RationalPlane.coord ℂ 0 * RationalPlane.coord ℂ 1) := by
  obtain ⟨P, hP⟩ := exists_isLogCanonicalWith (RationalPlane.algebraicIndependent_coord ℂ)
    (RationalPlane.adjoin_range_coord ℂ) (Ω := !![0, 1 / 2; -(1 / 2), 0])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (fun i => by fin_cases i <;> simp)
  exact ⟨P, ⟨_, hP⟩, hP.2 0 1⟩

end PoissonAlgebra

namespace Cluster.SkewSymmetrizableSeed

section General

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}

/-- A pair is reachable from itself. -/
theorem LabelledReachable.refl (S : (Fin m → F) × Matrix (Fin m) ex ℤ) :
    LabelledReachable S S :=
  Relation.ReflTransGen.refl

/-- A mutation of a pair is reachable from it. -/
theorem labelledReachable_mutationAt (S : (Fin m → F) × Matrix (Fin m) ex ℤ) (k : ex) :
    LabelledReachable S (mutationAt k S.1 S.2) :=
  Relation.ReflTransGen.single ⟨k, rfl⟩

/-- Reachability is transitive. -/
theorem LabelledReachable.trans {S T U : (Fin m → F) × Matrix (Fin m) ex ℤ}
    (h : LabelledReachable S T) (h' : LabelledReachable T U) : LabelledReachable S U :=
  Relation.ReflTransGen.trans h h'

/-- The elements at the labels that are not exchangeable are kept. -/
theorem LabelledReachable.apply_of_notMem {S T : (Fin m → F) × Matrix (Fin m) ex ℤ}
    (h : LabelledReachable S T) {i : Fin m} (hi : i ∉ ex) : T.1 i = S.1 i := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨k, rfl⟩ := hbc
    exact (mutationAt_fst_apply_of_ne k _ _ fun e : i = k => hi (e ▸ k.2)).trans ih

end General

/-- Two steps are allowed: from the pair `(1, 1)` with the zero matrix, both labels
exchangeable, the pair `(2, 2)` is reached. -/
theorem labelledReachable_two_two :
    LabelledReachable (F := ℚ) (![1, 1], (0 : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ))
      (![2, 2], 0) := by
  have e0 : mutationAt (F := ℚ) (ex := Finset.univ) ⟨0, Finset.mem_univ _⟩ ![1, 1] 0 =
      (![2, 1], (0 : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ)) := by
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i <;> norm_num [mutationAt]
    · ext i j
      simp [mutationAt, matrixMutation]
  have e1 : mutationAt (F := ℚ) (ex := Finset.univ) ⟨1, Finset.mem_univ _⟩ ![2, 1] 0 =
      (![2, 2], (0 : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ)) := by
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i <;> norm_num [mutationAt]
    · ext i j
      simp [mutationAt, matrixMutation]
  have h0 := labelledReachable_mutationAt (F := ℚ)
    (![1, 1], (0 : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ)) ⟨0, Finset.mem_univ _⟩
  rw [e0] at h0
  have h1 := labelledReachable_mutationAt (F := ℚ)
    (![2, 1], (0 : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ)) ⟨1, Finset.mem_univ _⟩
  rw [e1] at h1
  exact h0.trans h1

/-- The matrix moves with the family: in type `A₂` the pair `(4, 3)` with the opposite matrix is
reached from `(1, 3)`. -/
theorem labelledReachable_a2 :
    LabelledReachable (F := ℚ) (![1, 3], Matrix.of fun i (j : (Finset.univ : Finset (Fin 2))) =>
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j)
      (![4, 3], Matrix.of fun i (j : (Finset.univ : Finset (Fin 2))) =>
        (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
  have h := labelledReachable_mutationAt (F := ℚ) (![1, 3], a2) ⟨0, Finset.mem_univ _⟩
  rw [mutationAt_a2_rat.1] at h
  have e : (-a2 : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ) =
      Matrix.of fun i (j : (Finset.univ : Finset (Fin 2))) =>
        (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j := by decide
  rw [e] at h
  exact h

/-- A frozen element does not move: with no exchangeable label only the pair itself is
reached. -/
theorem not_labelledReachable_of_no_exchangeable :
    ¬LabelledReachable (F := ℚ) (![1], (0 : Matrix (Fin 1) (∅ : Finset (Fin 1)) ℤ))
      (![2], 0) := by
  intro h
  have := h.apply_of_notMem (i := 0) (by simp)
  norm_num at this

/-- With no exchangeable label a pair still reaches itself, by the empty sequence. -/
theorem labelledReachable_self_of_no_exchangeable :
    LabelledReachable (F := ℚ) (![1], (0 : Matrix (Fin 1) (∅ : Finset (Fin 1)) ℤ)) (![1], 0) :=
  LabelledReachable.refl _

/-- The labels are kept: without arrows the pair `(1, 3)` does not lead to `(3, 1)`, the same
variables in the other order. -/
theorem not_labelledReachable_swap :
    ¬LabelledReachable (F := ℚ) (![1, 3], (0 : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ))
      (![3, 1], 0) := by
  suffices key : ∀ T : (Fin 2 → ℚ) × Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ,
      LabelledReachable (![1, 3], 0) T → T.2 = 0 ∧ (T.1 0 = 1 ∨ T.1 0 = 2) by
    intro h
    have := (key _ h).2
    norm_num at this
  intro T h
  induction h with
  | refl => exact ⟨rfl, .inl rfl⟩
  | @tail U V _ hbc ih =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := hbc
    obtain ⟨x, B⟩ := U
    obtain ⟨rfl, h0⟩ := ih
    refine ⟨by ext i j; simp [mutationAt, matrixMutation], ?_⟩
    fin_cases k
    · rcases h0 with h0 | h0 <;> simp [mutationAt] at h0 ⊢ <;> norm_num [h0]
    · simpa [mutationAt] using h0

section Seeds

variable {F : Type*} [Field F] [Algebra ℚ F] {m n : ℕ} {ex : Finset (Fin m)}

/-- A pair reached from a seed is a seed, mutation equivalent to the first. -/
theorem LabelledReachable.mutationEquivalent {S T : (Fin m → F) × Matrix (Fin m) ex ℤ}
    (hS : IsLabelling n S.1 ex S.2) (h : LabelledReachable S T) :
    ∃ hT : IsLabelling n T.1 ex T.2, MutationEquivalent (mk S.1 ex S.2 hS) (mk T.1 ex T.2 hT) := by
  induction h with
  | refl => exact ⟨hS, .refl _⟩
  | tail _ hbc ih =>
    obtain ⟨k, rfl⟩ := hbc
    obtain ⟨hb, he⟩ := ih
    exact ⟨isLabelling_mutationAt hb k, he.trans (IsMutation.mutationEquivalent
      ((isMutation_mk_iff_exists_mutationAt hb _).2 ⟨k, rfl⟩))⟩

/-- Every seed mutation equivalent to a seed is given, up to relabelling, by a pair reached from
any pair that gives the first seed. -/
theorem exists_labelledReachable_of_mutationEquivalent {S : (Fin m → F) × Matrix (Fin m) ex ℤ}
    (hS : IsLabelling n S.1 ex S.2) {Q : SkewSymmetrizableSeed F m n}
    (h : MutationEquivalent (mk S.1 ex S.2 hS) Q) :
    ∃ (T : (Fin m → F) × Matrix (Fin m) ex ℤ) (hT : IsLabelling n T.1 ex T.2),
      LabelledReachable S T ∧ Q = mk T.1 ex T.2 hT := by
  induction h with
  | refl => exact ⟨S, hS, .refl _, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨T, hT, hr, rfl⟩ := ih
    obtain ⟨k, rfl⟩ := (isMutation_mk_iff_exists_mutationAt hT _).1 hbc
    exact ⟨_, isLabelling_mutationAt hT k, hr.trans (labelledReachable_mutationAt T k), rfl⟩

/-- Between seeds reachability is symmetric. -/
theorem LabelledReachable.symm {S T : (Fin m → F) × Matrix (Fin m) ex ℤ}
    (hS : IsLabelling n S.1 ex S.2) (h : LabelledReachable S T) : LabelledReachable T S := by
  induction h with
  | refl => exact .refl _
  | @tail U V hU hbc ih =>
    obtain ⟨k, rfl⟩ := hbc
    obtain ⟨hb, -⟩ := LabelledReachable.mutationEquivalent hS hU
    have := labelledReachable_mutationAt (mutationAt k U.1 U.2) k
    rw [mutationAt_mutationAt hb k] at this
    exact this.trans ih

end Seeds

end Cluster.SkewSymmetrizableSeed

namespace PoissonAlgebra

section Seeds

variable {k F : Type*} [CommRing k] [Field F] [Algebra k F] {P : PoissonAlgebra k F} {m : ℕ}
  {ex : Finset (Fin m)} {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}

/-- A compatible bracket is log-canonical in the initial extended cluster. -/
theorem IsClusterCompatible.isLogCanonical (h : P.IsClusterCompatible x B) :
    P.IsLogCanonical x :=
  h _ (LabelledReachable.refl _)

/-- Compatibility does not depend on which reached pair is taken as the initial one. -/
theorem IsClusterCompatible.of_labelledReachable (h : P.IsClusterCompatible x B)
    {T : (Fin m → F) × Matrix (Fin m) ex ℤ} (hT : LabelledReachable (x, B) T) :
    P.IsClusterCompatible T.1 T.2 :=
  fun _ hU => h _ (hT.trans hU)

end Seeds

/-- The example of a compatible bracket: with the column `(0, b)`, one exchangeable label, the
seeds are `(X₀, X₁)` and `((X₁ ^ b + 1) / X₀, X₁)`, and `{X₀, X₁} = X₀ X₁` is log-canonical in
both, with opposite coefficients. -/
theorem isClusterCompatible_column (b : ℕ) :
    (RationalPlane.poisson ℂ).IsClusterCompatible (RationalPlane.coord ℂ)
      (Matrix.of fun i (_ : ({0} : Finset (Fin 2))) => ![0, (b : ℤ)] i) := by
  set B : Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ := Matrix.of fun i _ => ![0, (b : ℤ)] i
  set c := RationalPlane.coord ℂ
  set y := (c 1 ^ b + 1) / c 0
  have h0 := RationalPlane.coord_ne_zero 0
  have hk : ∀ k : ({0} : Finset (Fin 2)), k = ⟨0, Finset.mem_singleton_self _⟩ := fun k =>
    Subtype.ext (Finset.mem_singleton.1 k.2)
  have hB' : ∀ x : Fin 2 → RationalPlane.FunctionField ℂ, ∀ C,
      (C = B ∨ C = -B) → ∀ k, (mutationAt k x C).2 = -C := fun x C hC k => by
    ext i j
    rw [hk j, hk k, mutationAt_snd_apply_col, Matrix.neg_apply]
  have e1 : ∀ k, mutationAt k c B = (![y, c 1], -B) := fun k => by
    refine Prod.ext (funext fun i => ?_) (hB' c B (.inl rfl) k)
    rw [hk k]
    fin_cases i <;> simp [mutationAt, B, y, Fin.prod_univ_two]
  have e2 : ∀ k, mutationAt k ![y, c 1] (-B) = (c, B) := fun k => by
    refine Prod.ext (funext fun i => ?_) ((hB' _ _ (.inr rfl) k).trans (neg_neg B))
    rw [hk k]
    fin_cases i
    · have h1 := RationalPlane.coord_pow_add_one_ne_zero b
      simp [mutationAt, B, y, Fin.prod_univ_two]
      rw [add_comm (1 : RationalPlane.FunctionField ℂ)]
      exact div_div_cancel₀ h1
    · simp [mutationAt]
  have hy : (RationalPlane.poisson ℂ).bracket y (c 1) = -(y * c 1) := by
    have hc : (RationalPlane.poisson ℂ).bracket (c 1 ^ b + 1) (c 1) = 0 := by
      rw [map_add, LinearMap.add_apply, PoissonPlane.bracket_swap _ (c 1) 1,
        bracket_one_eq_zero, neg_zero, add_zero]
      suffices ∀ n : ℕ, (RationalPlane.poisson ℂ).bracket (c 1 ^ n) (c 1) = 0 from this b
      intro n
      induction n with
      | zero => rw [pow_zero, PoissonPlane.bracket_swap _ (c 1) 1, bracket_one_eq_zero, neg_zero]
      | succ n ih => rw [pow_succ, PoissonPlane.bracket_mul_left, ih, bracket_self]; simp
    rw [show y = (c 1 ^ b + 1) / c 0 from rfl, bracket_div_left _ h0 hc,
      RationalPlane.poisson_bracket_coord_smul]
    simp [Algebra.smul_def]
    simp only [c]
    field_simp
  have hc1 : (RationalPlane.poisson ℂ).IsLogCanonical ![y, c 1] := by
    refine ⟨!![0, -1; 1, 0], ?_, fun i j => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j
      · simp [bracket_self]
      · simp [hy, Algebra.smul_def]
      · simp [PoissonPlane.bracket_swap _ y (c 1), hy, Algebra.smul_def, mul_comm]
      · simp [bracket_self]
  intro T hT
  suffices T = (c, B) ∨ T = (![y, c 1], -B) by
    rcases this with rfl | rfl
    exacts [isLogCanonical_coord, hc1]
  induction hT with
  | refl => exact .inl rfl
  | tail _ hbc ih =>
    obtain ⟨k, rfl⟩ := hbc
    rcases ih with rfl | rfl
    exacts [.inr (e1 k), .inl (e2 k)]

/-- Log-canonical in the initial extended cluster is not enough: with the one exchangeable label
`2` and the column `(1, 0, 0)`, the bracket `{X₀, X₁} = X₀ X₁` on `ℚ(X₀, X₁, X₂)` is not
log-canonical after the mutation, which gives `(X₀, X₁, (X₀ + 1) / X₂)`. -/
theorem not_isClusterCompatible_space :
    ¬RationalSpace.poisson.IsClusterCompatible RationalSpace.coord
      (Matrix.of fun i (_ : ({2} : Finset (Fin 3))) => ![(1 : ℤ), 0, 0] i) := by
  intro h
  obtain ⟨Ω, hΩ⟩ := h _ (labelledReachable_mutationAt _ ⟨2, Finset.mem_singleton_self _⟩)
  have := hΩ.2 1 2
  simp [mutationAt, Fin.prod_univ_three] at this
  exact RationalSpace.bracket_exchange_ne _ this

/-- The initial extended cluster of that example is log-canonical. -/
theorem isLogCanonical_space : RationalSpace.poisson.IsLogCanonical RationalSpace.coord := by
  refine ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 0], ?_, RationalSpace.poisson_bracket_coord⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end PoissonAlgebra

end
