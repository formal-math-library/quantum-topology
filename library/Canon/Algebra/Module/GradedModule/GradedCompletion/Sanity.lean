import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Canon.Algebra.Module.GradedModule.GradedCompletion
import Canon.Algebra.Module.GradedModule.GradedCompletion.Operations
import Canon.RingTheory.GradedAlgebra.Completion
import Canon.RingTheory.GradedCompletion
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the graded completion of a graded vector space

* The completion is the full product of the pieces: every sequence `(xₙ)` with `xₙ ∈ 𝒜 n` is the
  sequence of terms of exactly one element, the operations are componentwise, and the graded space
  sits inside as the sequences with finitely many nonzero terms. In the completion of `ℚ[x]` the
  geometric series `1 + x + x² + ⋯` is an element that is not a polynomial, and an element is
  determined by the coefficients `cₙ` of its terms `cₙ xⁿ`.
* The product `DirectSum.GradedCompletion.mul` of the completion of a graded algebra: the term of
  degree `n` of a product is `∑_{p+q=n} a_p b_q`, the product restricts to that of the algebra,
  it is the product of the power series `∑ aₙ Tⁿ`, it is associative with the unit of the algebra
  as unit, and the square of the geometric series is `1 + 2x + 3x² + ⋯`. It is the product of
  `GradedAlgebra.Completion` and of the algebra `GradedCompletion` of power series.
* The coproduct `DirectSum.GradedCompletion.comul` of the completion of a graded coalgebra: the
  term of degree `n` of `δ̂ a` is `δ(aₙ)`, the coproduct restricts to that of the coalgebra, and in
  the completion of `ℚ[t]` with `t` primitive the exponential series is group-like. For the
  coproduct of `ℚ[x]` with `x` group-like, which does not respect the degree, there is no such
  map.
-/

noncomputable section

namespace GradedCompletionSanity

open MvPolynomial

section Space

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] (𝒜 : ℕ → Submodule K A)

/-- The elements of the graded completion are the arbitrary sequences `(a₀, a₁, …)` with
`aᵢ ∈ 𝒜 i`: each such sequence is the sequence of components of exactly one element. -/
theorem existsUnique_apply_eq (x : ℕ → A) (hx : ∀ n, x n ∈ 𝒜 n) :
    ∃! a : DirectSum.GradedCompletion 𝒜, ∀ n, (a n : A) = x n :=
  ⟨fun n => ⟨x n, hx n⟩, fun _ => rfl, fun _ h => funext fun n => Subtype.ext (h n)⟩

/-- Addition and scalar multiplication of the graded completion act componentwise. -/
theorem add_smul_apply (c : K) (a b : DirectSum.GradedCompletion 𝒜) (n : ℕ) :
    ((a + c • b) n : A) = (a n : A) + c • (b n : A) :=
  rfl

/-- The graded completion of a graded space all of whose pieces are zero is zero. -/
theorem subsingleton_of_bot :
    Subsingleton (DirectSum.GradedCompletion (fun _ : ℕ => (⊥ : Submodule K A))) :=
  ⟨fun a b => funext fun n => Subtype.ext <| by
    rw [(Submodule.mem_bot K).1 (a n).2, (Submodule.mem_bot K).1 (b n).2]⟩

/-- The graded space sits inside its graded completion as the sequences with only finitely many
nonzero terms. -/
theorem range_of [DirectSum.Decomposition 𝒜] :
    Set.range (DirectSum.GradedCompletion.of 𝒜) =
      {a : DirectSum.GradedCompletion 𝒜 | {n | a n ≠ 0}.Finite} := by
  classical
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    refine ((DirectSum.decompose 𝒜 x).support.finite_toSet).subset fun n hn => ?_
    rw [Finset.mem_coe, DFinsupp.mem_support_iff]
    exact hn
  · intro ha
    refine ⟨∑ n ∈ ha.toFinset, (a n : A), funext fun n => ?_⟩
    show DirectSum.decompose 𝒜 (∑ n ∈ ha.toFinset, (a n : A)) n = a n
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply]
    simp only [DirectSum.decompose_coe]
    by_cases hn : n ∈ ha.toFinset
    · rw [Finset.sum_eq_single n]
      · exact DirectSum.of_eq_same _ _
      · intro m _ hm
        exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm)
      · exact fun h => absurd hn h
    · rw [Finset.sum_eq_zero]
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hn
        exact hn.symm
      · intro m hm
        refine DirectSum.of_eq_of_ne _ _ _ ?_
        rintro rfl
        exact hn hm

/-- The graded completion of the graded space `ℚ`, concentrated in degree `0`, is not zero. -/
theorem nontrivial_of_degree_zero :
    Nontrivial (DirectSum.GradedCompletion
      (fun i : ℕ => if i = 0 then (⊤ : Submodule ℚ ℚ) else ⊥)) :=
  ⟨⟨0, Pi.single 0 ⟨1, by simp⟩, fun h => by
    have h1 := congrArg (fun a => (a 0 : ℚ)) h
    simp at h1⟩⟩

/-- The graded completion is the graded completion `GradedCompletion.space` of a graded space,
the sequences `ℕ → A` with `d`-th term in the `d`-th piece: the two correspond term by term. -/
theorem exists_linearEquiv_space :
    ∃ e : DirectSum.GradedCompletion 𝒜 ≃ₗ[K] _root_.GradedCompletion.space 𝒜,
      ∀ (a : DirectSum.GradedCompletion 𝒜) (d : ℕ), (e a : ℕ → A) d = a d :=
  ⟨{ toFun := fun a => ⟨fun d => (a d : A), fun d => (a d).2⟩
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     invFun := fun v d => ⟨(v : ℕ → A) d, v.2 d⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ => rfl⟩

end Space

section Geometric

/-- The geometric series `1 + x + x² + ⋯`, an element of the graded completion of the
polynomials `ℚ[x]` graded by the degree. -/
def geom : DirectSum.GradedCompletion (homogeneousSubmodule Unit ℚ) :=
  fun n => ⟨X () ^ n, by simpa using (isHomogeneous_X ℚ ()).pow n⟩

/-- The term of degree `n` of the geometric series is `xⁿ`. -/
theorem geom_apply (n : ℕ) : (geom n : MvPolynomial Unit ℚ) = X () ^ n :=
  rfl

/-- The graded completion of `ℚ[x]` has an element with the term `xⁿ` in every degree `n`. -/
theorem exists_apply_eq_X_pow :
    ∃ a : DirectSum.GradedCompletion (homogeneousSubmodule Unit ℚ),
      ∀ n, (a n : MvPolynomial Unit ℚ) = X () ^ n :=
  ⟨geom, geom_apply⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The geometric series is not a polynomial: the graded completion of `ℚ[x]` is bigger than
`ℚ[x]`. -/
theorem geom_notMem_range_of :
    geom ∉ Set.range (DirectSum.GradedCompletion.of (homogeneousSubmodule Unit ℚ)) := by
  rw [range_of]
  intro h
  refine Set.not_infinite.2 h (Set.infinite_of_forall_exists_gt fun n => ⟨n + 1, ?_, n.lt_succ_self⟩)
  rw [Set.mem_ofPred_eq, Ne, Subtype.ext_iff, geom_apply]
  exact pow_ne_zero _ (X_ne_zero ())

/-- An element of the graded completion of `ℚ[x]` is determined by the coefficients `cₙ` of its
terms `cₙ xⁿ`: if they all vanish, the element is zero. -/
theorem eq_zero_of_coeff_eq_zero (a : DirectSum.GradedCompletion (homogeneousSubmodule Unit ℚ))
    (h : ∀ n, coeff (Finsupp.single () n) (a n : MvPolynomial Unit ℚ) = 0) : a = 0 := by
  refine funext fun n => Subtype.ext (MvPolynomial.ext _ _ fun d => ?_)
  rw [Pi.zero_apply, Submodule.coe_zero, coeff_zero]
  by_cases hd : d = Finsupp.single () n
  · rw [hd]
    exact h n
  · refine IsHomogeneous.coeff_eq_zero (a n).2 fun hdeg => hd ?_
    rw [Finsupp.unique_single d] at hdeg ⊢
    rw [Finsupp.degree_single] at hdeg
    rw [hdeg]

/-- The graded completion of `ℚ[x]` is uncountable, whereas `ℚ[x]` is countable: for a sequence
`f 0, f 1, …` of elements, the element with terms `(f n)ₙ + xⁿ` is not in the sequence. -/
theorem uncountable_gradedCompletion :
    Uncountable (DirectSum.GradedCompletion (homogeneousSubmodule Unit ℚ)) := by
  rw [← not_countable_iff]
  intro h
  obtain ⟨f, hf⟩ :=
    exists_surjective_nat (DirectSum.GradedCompletion (homogeneousSubmodule Unit ℚ))
  obtain ⟨n, hn⟩ := hf fun n => f n n + geom n
  have h0 : geom n = 0 := by simpa using congrFun hn n
  exact pow_ne_zero n (X_ne_zero ()) (congrArg Subtype.val h0)

end Geometric

section Product

variable {K B : Type*} [Field K] [Ring B] [Algebra K B] (ℬ : ℕ → Submodule K B)

/-- The product of the graded completion is computed degree by degree:
`(ab)ₙ = ∑_{p+q=n} a_p b_q`. -/
theorem mul_apply [SetLike.GradedMul ℬ] (a b : DirectSum.GradedCompletion ℬ) (n : ℕ) :
    (DirectSum.GradedCompletion.mul ℬ a b n : B) =
      ∑ ij ∈ Finset.antidiagonal n, (a ij.1 : B) * (b ij.2 : B) :=
  rfl

/-- The product of the graded completion restricts to the product of the graded algebra: the
inclusion of the algebra in its completion is multiplicative. -/
theorem of_mul [GradedRing ℬ] (x y : B) :
    DirectSum.GradedCompletion.of ℬ (x * y) =
      DirectSum.GradedCompletion.mul ℬ (DirectSum.GradedCompletion.of ℬ x)
        (DirectSum.GradedCompletion.of ℬ y) := by
  refine funext fun n => Subtype.ext ?_
  rw [mul_apply]
  show ((DirectSum.decompose ℬ (x * y)) n : B) = _
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  rfl

/-- An element `(aₙ)` of the graded completion read as the power series `∑ aₙ Tⁿ` over
the algebra. -/
def toPowerSeries : DirectSum.GradedCompletion ℬ →ₗ[K] PowerSeries B where
  toFun a := PowerSeries.mk fun n => (a n : B)
  map_add' _ _ := PowerSeries.ext fun _ => by simp
  map_smul' _ _ := PowerSeries.ext fun _ => by simp

/-- The coefficient of `Tⁿ` in the power series of an element of the graded completion is its
term of degree `n`. -/
theorem coeff_toPowerSeries (a : DirectSum.GradedCompletion ℬ) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries ℬ a) = (a n : B) :=
  PowerSeries.coeff_mk n fun k => (a k : B)

/-- An element of the graded completion is determined by its power series, and the product of
the graded completion is the product of power series. -/
theorem toPowerSeries_injective_mul [SetLike.GradedMul ℬ] :
    Function.Injective (toPowerSeries ℬ) ∧
      ∀ a b : DirectSum.GradedCompletion ℬ,
        toPowerSeries ℬ (DirectSum.GradedCompletion.mul ℬ a b) =
          toPowerSeries ℬ a * toPowerSeries ℬ b := by
  refine ⟨fun a b h => funext fun n => Subtype.ext ?_, fun a b => PowerSeries.ext fun n => ?_⟩
  · simpa only [coeff_toPowerSeries] using congrArg (PowerSeries.coeff n) h
  · simp only [coeff_toPowerSeries, PowerSeries.coeff_mul, mul_apply]

/-- The product of the graded completion of a graded algebra is associative. -/
theorem mul_assoc [SetLike.GradedMul ℬ] (a b c : DirectSum.GradedCompletion ℬ) :
    DirectSum.GradedCompletion.mul ℬ (DirectSum.GradedCompletion.mul ℬ a b) c =
      DirectSum.GradedCompletion.mul ℬ a (DirectSum.GradedCompletion.mul ℬ b c) := by
  obtain ⟨hinj, hmul⟩ := toPowerSeries_injective_mul ℬ
  apply hinj
  rw [hmul, hmul, hmul, hmul, _root_.mul_assoc]

/-- The unit of a graded algebra is a two-sided unit for the product of its graded completion. -/
theorem of_one_mul [GradedRing ℬ] (a : DirectSum.GradedCompletion ℬ) :
    DirectSum.GradedCompletion.mul ℬ (DirectSum.GradedCompletion.of ℬ 1) a = a ∧
      DirectSum.GradedCompletion.mul ℬ a (DirectSum.GradedCompletion.of ℬ 1) = a := by
  obtain ⟨hinj, hmul⟩ := toPowerSeries_injective_mul ℬ
  have h1 : toPowerSeries ℬ (DirectSum.GradedCompletion.of ℬ 1) = 1 := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_one, coeff_toPowerSeries]
    show ((DirectSum.decompose ℬ (1 : B)) n : B) = _
    split_ifs with h
    · subst h
      exact DirectSum.decompose_of_mem_same ℬ SetLike.GradedOne.one_mem
    · exact DirectSum.decompose_of_mem_ne ℬ SetLike.GradedOne.one_mem (Ne.symm h)
  exact ⟨hinj (by rw [hmul, h1, one_mul]), hinj (by rw [hmul, h1, mul_one])⟩

/-- The graded completion has the same elements as `GradedAlgebra.Completion`, and the same
product. -/
theorem eq_completion_and_mul_eq [SetLike.GradedMul ℬ] :
    DirectSum.GradedCompletion ℬ = GradedAlgebra.Completion ℬ ∧
      ∀ a b : GradedAlgebra.Completion ℬ, DirectSum.GradedCompletion.mul ℬ a b = a * b :=
  ⟨rfl, fun _ _ => rfl⟩

/-- The graded completion of a graded algebra, with its product, is the algebra
`GradedCompletion ℬ` of the power series `∑ aₙ Tⁿ` with `aₙ ∈ ℬ n`: the two correspond term by
term, and the products agree. -/
theorem exists_linearEquiv_gradedCompletion [SetLike.GradedMonoid ℬ] :
    ∃ e : DirectSum.GradedCompletion ℬ ≃ₗ[K] _root_.GradedCompletion ℬ,
      (∀ a n, _root_.GradedCompletion.component ℬ n (e a) = (a n : B)) ∧
        ∀ a b, e (DirectSum.GradedCompletion.mul ℬ a b) = e a * e b := by
  refine ⟨{ toFun := fun a => ⟨toPowerSeries ℬ a, fun d => by
              rw [coeff_toPowerSeries]; exact (a d).2⟩
            map_add' := fun a b => Subtype.ext (map_add _ a b)
            map_smul' := fun c a => Subtype.ext (map_smul _ c a)
            invFun := fun f n => ⟨PowerSeries.coeff n (f : PowerSeries B), f.2 n⟩
            left_inv := fun a => funext fun n => Subtype.ext (coeff_toPowerSeries ℬ a n)
            right_inv := fun f => Subtype.ext (PowerSeries.ext fun n => coeff_toPowerSeries ℬ _ n) },
    fun a n => coeff_toPowerSeries ℬ a n, fun a b => ?_⟩
  exact Subtype.ext ((toPowerSeries_injective_mul ℬ).2 a b)

end Product

section GeometricProduct

/-- The square of the geometric series `1 + x + x² + ⋯` in the graded completion of `ℚ[x]` is
`1 + 2x + 3x² + ⋯`: its term of degree `n` is `(n + 1) xⁿ`. -/
theorem geom_mul_geom (n : ℕ) :
    (DirectSum.GradedCompletion.mul (homogeneousSubmodule Unit ℚ) geom geom n :
      MvPolynomial Unit ℚ) = (n + 1 : ℚ) • X () ^ n := by
  rw [mul_apply]
  rw [Finset.sum_congr rfl fun ij hij => by
    rw [geom_apply, geom_apply, ← pow_add, Finset.mem_antidiagonal.1 hij]]
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, ← Nat.cast_smul_eq_nsmul ℚ]
  push_cast
  rfl

end GeometricProduct

section CompletedTensor

open TensorProduct

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] (𝒜 : ℕ → Submodule K A)

/-- The tensor product `a ⊗̂ b` of two elements of the graded completion, an element of
the completed tensor product: `(a ⊗̂ b)ₙ = ∑_{p+q=n} a_p ⊗ b_q`. -/
def tmul (a b : DirectSum.GradedCompletion 𝒜) :
    DirectSum.GradedCompletion (DirectSum.tensorGrading 𝒜) :=
  fun n => ⟨∑ ij ∈ Finset.antidiagonal n, (a ij.1 : A) ⊗ₜ[K] (b ij.2 : A),
    Submodule.sum_mem _ fun ij hij =>
      Submodule.mem_iSup_of_mem ij (Submodule.mem_iSup_of_mem hij ⟨a ij.1 ⊗ₜ b ij.2, rfl⟩)⟩

/-- The term of degree `n` of `a ⊗̂ b` is `∑_{p+q=n} a_p ⊗ b_q`. -/
theorem tmul_apply (a b : DirectSum.GradedCompletion 𝒜) (n : ℕ) :
    (tmul 𝒜 a b n : A ⊗[K] A) = ∑ ij ∈ Finset.antidiagonal n, (a ij.1 : A) ⊗ₜ[K] (b ij.2 : A) :=
  rfl

/-- The terms of degree `n` of the elements of the completed tensor product `Â ⊗̂ Â` are the
elements of `⨁_{p+q=n} A_p ⊗ A_q`: the span of the tensors `a ⊗ b` with `a ∈ A_p`, `b ∈ A_q` and
`p + q = n`. -/
theorem exists_apply_eq_iff_mem_span (n : ℕ) (z : A ⊗[K] A) :
    (∃ c : DirectSum.GradedCompletion (DirectSum.tensorGrading 𝒜), (c n : A ⊗[K] A) = z) ↔
      z ∈ Submodule.span K
        {z | ∃ p q, p + q = n ∧ ∃ a ∈ 𝒜 p, ∃ b ∈ 𝒜 q, a ⊗ₜ[K] b = z} := by
  have key : DirectSum.tensorGrading 𝒜 n = Submodule.span K
      {z | ∃ p q, p + q = n ∧ ∃ a ∈ 𝒜 p, ∃ b ∈ 𝒜 q, a ⊗ₜ[K] b = z} := by
    apply le_antisymm
    · refine iSup₂_le fun ij hij => ?_
      rintro _ ⟨w, rfl⟩
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        exact Submodule.subset_span
          ⟨ij.1, ij.2, Finset.mem_antidiagonal.1 hij, x, x.2, y, y.2, rfl⟩
      | add w w' hw hw' =>
        rw [map_add]
        exact Submodule.add_mem _ hw hw'
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨p, q, hpq, a, ha, b, hb, rfl⟩
      exact Submodule.mem_iSup_of_mem (p, q) (Submodule.mem_iSup_of_mem
        (Finset.mem_antidiagonal.2 hpq) ⟨⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩, rfl⟩)
  rw [← key]
  exact ⟨fun ⟨c, hc⟩ => hc ▸ (c n).2, fun hz => ⟨Pi.single n ⟨z, hz⟩, by simp⟩⟩

variable [Coalgebra K A]
  (h : ∀ n, ∀ a ∈ 𝒜 n, Coalgebra.comul (R := K) a ∈ DirectSum.tensorGrading 𝒜 n)

/-- The coproduct of the graded completion is computed degree by degree: `(δ̂ a)ₙ = δ(aₙ)`. -/
theorem comul_apply (a : DirectSum.GradedCompletion 𝒜) (n : ℕ) :
    (DirectSum.GradedCompletion.comul 𝒜 h a n : A ⊗[K] A) = Coalgebra.comul (R := K) (a n : A) :=
  rfl

/-- The coproduct of the graded completion restricts to the coproduct of the graded coalgebra:
on a homogeneous element `x` of degree `n` it is `δ x`, in degree `n`. -/
theorem comul_of_mem [DirectSum.Decomposition 𝒜] {n : ℕ} {x : A} (hx : x ∈ 𝒜 n) (m : ℕ) :
    (DirectSum.GradedCompletion.comul 𝒜 h (DirectSum.GradedCompletion.of 𝒜 x) m : A ⊗[K] A) =
      if m = n then Coalgebra.comul (R := K) x else 0 := by
  rw [comul_apply]
  show Coalgebra.comul (R := K) ((DirectSum.decompose 𝒜 x m : 𝒜 m) : A) = _
  split_ifs with hm
  · subst hm
    rw [DirectSum.decompose_of_mem_same 𝒜 hx]
  · rw [DirectSum.decompose_of_mem_ne 𝒜 hx (Ne.symm hm), map_zero]

open Classical in
/-- The coproduct of an element of the graded coalgebra is the sum of the terms of the coproduct
of its image in the graded completion. -/
theorem comul_eq_sum_comul_of [DirectSum.Decomposition 𝒜] (x : A) :
    Coalgebra.comul (R := K) x = ∑ n ∈ (DirectSum.decompose 𝒜 x).support,
      (DirectSum.GradedCompletion.comul 𝒜 h (DirectSum.GradedCompletion.of 𝒜 x) n : A ⊗[K] A) := by
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum]
  rfl

end CompletedTensor

section Symmetric

open TensorProduct

/-- The generator `t` of the symmetric algebra `S(ℚ) = ℚ[t]`, a bialgebra in which `t` is
primitive: `δ t = t ⊗ 1 + 1 ⊗ t`. -/
def t : SymmetricAlgebra ℚ ℚ := SymmetricAlgebra.ι ℚ ℚ 1

/-- The piece `ℚ tⁿ` of degree `n` of `ℚ[t]`. -/
def symPiece (n : ℕ) : Submodule ℚ (SymmetricAlgebra ℚ ℚ) := Submodule.span ℚ {t ^ n}

/-- The coproduct of `tⁿ` is `∑_{p+q=n} (n choose p) t^p ⊗ t^q`. -/
theorem comul_t_pow (n : ℕ) :
    Coalgebra.comul (R := ℚ) (t ^ n) =
      ∑ ij ∈ Finset.antidiagonal n, ((n.choose ij.1 : ℕ) : ℚ) • ((t ^ ij.1) ⊗ₜ[ℚ] (t ^ ij.2)) := by
  have h1 : Coalgebra.comul (R := ℚ) (t ^ n) = (t ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] t) ^ n := by
    rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply, t,
      SymmetricAlgebra.comul_ι]
  rw [h1, (Commute.all _ _).add_pow' n]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Nat.cast_smul_eq_nsmul]

/-- `ℚ[t]` with the pieces `ℚ tⁿ` is a graded coalgebra: `δ(Aₙ) ⊆ ⨁_{p+q=n} A_p ⊗ A_q`. -/
theorem comul_mem_symPiece (n : ℕ) (a : SymmetricAlgebra ℚ ℚ) (ha : a ∈ symPiece n) :
    Coalgebra.comul (R := ℚ) a ∈ DirectSum.tensorGrading symPiece n := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [map_smul, comul_t_pow]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ij hij => Submodule.smul_mem _ _ ?_)
  exact Submodule.mem_iSup_of_mem ij (Submodule.mem_iSup_of_mem hij
    ⟨⟨t ^ ij.1, Submodule.mem_span_singleton_self _⟩ ⊗ₜ
      ⟨t ^ ij.2, Submodule.mem_span_singleton_self _⟩, rfl⟩)

/-- The exponential series `∑ tⁿ / n!` in the graded completion of `ℚ[t]`. -/
def symExp : DirectSum.GradedCompletion symPiece :=
  fun n => ⟨(n.factorial : ℚ)⁻¹ • t ^ n,
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

/-- The term of degree `n` of the coproduct of the exponential series of the primitive element
`t` is `∑_{p+q=n} t^p / p! ⊗ t^q / q!`: the exponential series is group-like,
`δ̂(exp t) = exp t ⊗̂ exp t`. -/
theorem comul_symExp :
    DirectSum.GradedCompletion.comul symPiece comul_mem_symPiece symExp =
      tmul symPiece symExp symExp := by
  refine funext fun n => Subtype.ext ?_
  rw [comul_apply, tmul_apply]
  show Coalgebra.comul (R := ℚ) ((n.factorial : ℚ)⁻¹ • t ^ n) = _
  rw [map_smul, comul_t_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  show _ = ((ij.1.factorial : ℚ)⁻¹ • t ^ ij.1) ⊗ₜ[ℚ] ((ij.2.factorial : ℚ)⁻¹ • t ^ ij.2)
  rw [TensorProduct.smul_tmul_smul, smul_smul]
  congr 1
  have hn := Finset.mem_antidiagonal.1 hij
  have h := Nat.add_choose_mul_factorial_mul_factorial ij.2 ij.1
  rw [add_comm, hn] at h
  have h' : ((n.choose ij.1 : ℕ) : ℚ) * ij.2.factorial * ij.1.factorial = n.factorial := by
    exact_mod_cast h
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h1 : (ij.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 ij.1.factorial_ne_zero
  have h2 : (ij.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 ij.2.factorial_ne_zero
  have hc : ((n.choose ij.1 : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (hn ▸ Nat.le_add_right _ _)).ne'
  rw [← h']
  field_simp

/-- The term of degree `1` of the coproduct of the exponential series is `t ⊗ 1 + 1 ⊗ t`. -/
theorem comul_symExp_one :
    (DirectSum.GradedCompletion.comul symPiece comul_mem_symPiece symExp 1 :
      SymmetricAlgebra ℚ ℚ ⊗[ℚ] SymmetricAlgebra ℚ ℚ) = t ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] t := by
  rw [comul_apply]
  show Coalgebra.comul (R := ℚ) ((Nat.factorial 1 : ℚ)⁻¹ • t ^ 1) = _
  rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, t, SymmetricAlgebra.comul_ι]

end Symmetric

section GroupLike

open TensorProduct

/-- The coproduct of `ℚ[x]` in which every monomial is group-like, `δ x = x ⊗ x`, does not
respect the grading by the degree: no linear map on the graded completion of `ℚ[x]` is given
degree by degree by this coproduct. -/
theorem not_exists_comul_groupLike :
    ¬ ∃ δ' : DirectSum.GradedCompletion (homogeneousSubmodule Unit ℚ) →ₗ[ℚ]
        DirectSum.GradedCompletion (DirectSum.tensorGrading (homogeneousSubmodule Unit ℚ)),
      ∀ a n, (δ' a n : MvPolynomial Unit ℚ ⊗[ℚ] MvPolynomial Unit ℚ) =
        Coalgebra.comul (R := ℚ) (a n : MvPolynomial Unit ℚ) := by
  rintro ⟨δ', h⟩
  have hmem := (δ' (Pi.single 1 ⟨X (), isHomogeneous_X ℚ ()⟩) 1).2
  rw [h, Pi.single_eq_same] at hmem
  have hX : Coalgebra.comul (R := ℚ) (X () : MvPolynomial Unit ℚ) = X () ⊗ₜ[ℚ] X () := by
    show Coalgebra.comul (R := ℚ) (AddMonoidAlgebra.single (Finsupp.single () 1) (1 : ℚ)) = _
    rw [AddMonoidAlgebra.comul_single]
    rfl
  set φ : MvPolynomial Unit ℚ ⊗[ℚ] MvPolynomial Unit ℚ →ₗ[ℚ] ℚ :=
    LinearMap.mul' ℚ ℚ ∘ₗ
      TensorProduct.map (lcoeff ℚ (Finsupp.single () 1)) (lcoeff ℚ (Finsupp.single () 1)) with hφ
  have hker : DirectSum.tensorGrading (homogeneousSubmodule Unit ℚ) 1 ≤ LinearMap.ker φ := by
    refine iSup₂_le fun ij hij => ?_
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have hd : Finsupp.degree (Finsupp.single () 1) = 1 := by simp
      rw [LinearMap.mem_ker, hφ]
      simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
        Submodule.subtype_apply, lcoeff_apply, LinearMap.mul'_apply]
      rw [Finset.mem_antidiagonal] at hij
      rcases Nat.eq_zero_or_pos ij.1 with h0 | h0
      · rw [IsHomogeneous.coeff_eq_zero x.2 (by omega), zero_mul]
      · rw [IsHomogeneous.coeff_eq_zero y.2 (by omega), mul_zero]
    | add z w hz hw =>
      rw [map_add]
      exact Submodule.add_mem _ hz hw
  have h0 := hker hmem
  rw [LinearMap.mem_ker, hX, hφ] at h0
  simp at h0

end GroupLike

end GradedCompletionSanity

end
