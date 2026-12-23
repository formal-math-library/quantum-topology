import Canon.BorderedFloer.BorderedAlgebra.Sanity
import Canon.BorderedFloer.GroundedAlgebra
import Canon.BorderedFloer.TorusAlgebra
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Abel

/-!
# Tests for differential algebras over idempotents
-/

namespace BorderedFloer.GroundedAlgebraTest

open BorderedFloer

/-- The field with two elements has two elements. -/
theorem zmodTwo : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

/-- Example. The source's first example: the torus algebra with its two idempotents and no
differential. -/
def torusDGA : GroundedDGA TorusAlgebra (ZMod 2) where
  d := 0
  d_d _ := rfl
  d_mul a b := by simp
  ι := TorusAlgebra.ι
  ι_mul_ι := by decide +kernel
  sum_ι := by decide +kernel
  d_ι _ := rfl
  ι_ne_zero := by decide +kernel

/-- The square zero element above the diagonal. -/
def corner : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![0, 1; 0, 0]

/-- The commutator with the corner. -/
def bracket : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  LinearMap.mulLeft (ZMod 2) corner + LinearMap.mulRight (ZMod 2) corner

/-- Example. Two by two matrices with a differential that is not zero, over the ground field. -/
def matrixDGA : GroundedDGA (Matrix (Fin 2) (Fin 2) (ZMod 2)) Unit where
  d := bracket
  d_d a := by
    revert a
    change ∀ a, corner * (corner * a + a * corner) + (corner * a + a * corner) * corner = 0
    decide +kernel
  d_mul a b := by
    revert a b
    change ∀ a b : Matrix (Fin 2) (Fin 2) (ZMod 2), corner * (a * b) + a * b * corner =
      (corner * a + a * corner) * b + a * (corner * b + b * corner)
    decide +kernel
  ι _ := 1
  ι_mul_ι _ _ := by simp
  sum_ι := by simp
  d_ι _ := by
    change corner * 1 + 1 * corner = 0
    decide +kernel
  ι_ne_zero _ := one_ne_zero

/-- Value. That differential takes a matrix to the identity. -/
theorem matrixDGA_d : matrixDGA.d !![0, 0; 1, 0] = 1 ∧ matrixDGA.d ≠ 0 := by
  have h : matrixDGA.d !![0, 0; 1, 0] = 1 := by
    change corner * !![0, 0; 1, 0] + !![0, 0; 1, 0] * corner = 1
    decide +kernel
  exact ⟨h, fun e => one_ne_zero (h.symm.trans (LinearMap.congr_fun e _))⟩

/-- Non-example. The two idempotents on the diagonal are not cycles of that differential, so cannot
serve as the ground ring. -/
theorem not_diagonal : ¬ ∃ D : GroundedDGA (Matrix (Fin 2) (Fin 2) (ZMod 2)) (Fin 2),
    D.d = bracket ∧ D.ι 0 = !![1, 0; 0, 0] := by
  rintro ⟨D, hd, hι⟩
  have h := D.d_ι 0
  rw [hd, hι] at h
  change corner * !![1, 0; 0, 0] + !![1, 0; 0, 0] * corner = 0 at h
  exact absurd h (by decide +kernel)

/-- Non-example. The same with the commutator written out. -/
theorem not_diagonal_commutator :
    ¬ ∃ D : GroundedDGA (Matrix (Fin 2) (Fin 2) (ZMod 2)) (Fin 2),
      D.d = LinearMap.mulLeft (ZMod 2) !![0, 1; 0, 0] + LinearMap.mulRight (ZMod 2) !![0, 1; 0, 0] ∧
        D.ι 0 = !![1, 0; 0, 0] :=
  not_diagonal

/-- Non-example. The identity is not a differential. -/
theorem not_identity : ¬ ∃ D : GroundedDGA TorusAlgebra (ZMod 2), D.d = LinearMap.id := by
  rintro ⟨D, hd⟩
  have h := D.d_d (1 : TorusAlgebra)
  rw [hd] at h
  exact absurd h (by decide)

/-- Non-example. The commutator with an idempotent is a derivation that kills one, but not a
differential. -/
theorem not_idempotent_bracket : ¬ ∃ D : GroundedDGA (Matrix (Fin 2) (Fin 2) (ZMod 2)) Unit,
    D.d = LinearMap.mulLeft (ZMod 2) !![1, 0; 0, 0] +
      LinearMap.mulRight (ZMod 2) !![1, 0; 0, 0] := by
  rintro ⟨D, hd⟩
  have h := D.d_d !![0, 1; 0, 0]
  rw [hd] at h
  change (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) *
      (!![1, 0; 0, 0] * !![0, 1; 0, 0] + !![0, 1; 0, 0] * !![1, 0; 0, 0]) +
    (!![1, 0; 0, 0] * !![0, 1; 0, 0] + !![0, 1; 0, 0] * !![1, 0; 0, 0]) * !![1, 0; 0, 0] = 0 at h
  exact absurd h (by decide +kernel)

/-- Non-example. Two copies of one are not orthogonal idempotents. -/
theorem not_ones : ¬ ∃ D : GroundedDGA TorusAlgebra (ZMod 2), D.ι = fun _ => 1 := by
  rintro ⟨D, hι⟩
  have h := D.ι_mul_ι 0 1
  rw [hι] at h
  exact absurd h (by decide)

/-- Non-example. A square zero map that kills one and is not a derivation is not a differential. -/
theorem not_nonderivation :
    ¬ ∃ D : GroundedDGA (Matrix (Fin 2) (Fin 2) (ZMod 2)) Unit, D.d =
      (LinearMap.toSpanSingleton (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) 1).comp
        (Matrix.entryLinearMap (ZMod 2) (ZMod 2) (1 : Fin 2) (0 : Fin 2)) := by
  rintro ⟨D, hd⟩
  have h := D.d_mul !![0, 0; 1, 0] !![0, 1; 0, 0]
  rw [hd] at h
  revert h
  change (!![0, 0; 1, 0] * !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 •
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
    ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 • 1) * !![0, 1; 0, 0] +
      !![0, 0; 1, 0] * ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 • 1) → False
  decide +kernel

/-- Non-example. Three copies of one sum to one but are not orthogonal. -/
theorem not_three_ones :
    ¬ ∃ D : GroundedDGA (Matrix (Fin 2) (Fin 2) (ZMod 2)) (Fin 3), D.ι = fun _ => 1 := by
  rintro ⟨D, hι⟩
  have h := D.ι_mul_ι 0 1
  rw [hι, if_neg (by decide), one_mul] at h
  exact one_ne_zero h

/-- Non-example. The zero idempotent is not complete. -/
theorem not_zero_idempotent :
    ¬ ∃ D : GroundedDGA (Matrix (Fin 2) (Fin 2) (ZMod 2)) Unit, D.ι = 0 := by
  rintro ⟨D, hι⟩
  have h := D.sum_ι
  simp [hι] at h

/-- Non-example. The first idempotent on the diagonal is not complete either. -/
theorem not_one_corner :
    ¬ ∃ D : GroundedDGA (Matrix (Fin 2) (Fin 2) (ZMod 2)) Unit, D.ι = fun _ => !![1, 0; 0, 0] := by
  rintro ⟨D, hι⟩
  have h := D.sum_ι
  rw [hι] at h
  exact absurd h (by decide +kernel)

/-- Non-example. The field itself does not contain two copies of the field, so it is no algebra over
`F₂²`, although one and zero are orthogonal idempotents with sum one. -/
theorem not_field_two : ¬ Nonempty (GroundedDGA (ZMod 2) (Fin 2)) := by
  rintro ⟨D⟩
  have h := D.ι_mul_ι 0 1
  rw [if_neg (by decide), mul_eq_zero] at h
  exact h.elim (D.ι_ne_zero 0) (D.ι_ne_zero 1)

/-- Example. The differential can be non-zero. -/
theorem exists_d_ne_zero : ∃ D : GroundedDGA (Matrix (Fin 2) (Fin 2) (ZMod 2)) Unit, D.d ≠ 0 :=
  ⟨matrixDGA, matrixDGA_d.2⟩

/-- Example. The bordered algebra of the torus, whose ground ring has four idempotents, has a
differential that is not zero. -/
theorem exists_torus_d_ne_zero :
    ∃ D : GroundedDGA (MatchedAlgebra MatchedAlgebraTest.torus) (Finset (Fin 2)), D.d ≠ 0 := by
  refine ⟨borderedDGA _, fun e => ?_⟩
  obtain ⟨h, h₀⟩ := BorderedAlgebraTest.differential_product_torus
  exact h₀ (h.symm.trans (LinearMap.congr_fun e _))

/-- Property. In any such algebra one is a cycle. -/
theorem d_one {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
    (D : GroundedDGA A I) : D.d 1 = 0 := by
  rw [← D.sum_ι, map_sum]
  exact Finset.sum_eq_zero fun i _ => D.d_ι i

/-- Property. The ground ring `F₂^I` embeds: the idempotents are linearly independent. -/
theorem linearIndependent_ι {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I]
    [DecidableEq I] (D : GroundedDGA A I) : LinearIndependent (ZMod 2) D.ι := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (D.ι i * ·) hc
  simp only [Finset.mul_sum, mul_smul_comm, D.ι_mul_ι, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, mul_zero] at h
  exact (zmodTwo (c i)).resolve_right fun h1 => D.ι_ne_zero i (by rwa [h1, one_smul] at h)

/-- Property. Every element is the sum of its parts between idempotents. -/
theorem decomposition {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I]
    [DecidableEq I] (D : GroundedDGA A I) (a : A) : a = ∑ i, ∑ j, D.ι i * a * D.ι j := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, D.sum_ι, one_mul, mul_one]

section AInfinity

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A]

/-- The operations `μ_i` of an A∞ algebra in which those with more than two inputs vanish: the
differential, and the product. -/
def lowProducts (d : A →ₗ[ZMod 2] A) : List A → A
  | [a] => d a
  | [a, b] => a * b
  | _ => 0

/-- The left side of the A∞ relation at the inputs `as`: every consecutive block of `j ≥ 1`
inputs, the one after the first `l`, is fed to the operations and the result to the
operations again. -/
def stasheffSum (d : A →ₗ[ZMod 2] A) (as : List A) : A :=
  ∑ j ∈ Finset.Icc 1 as.length, ∑ l ∈ Finset.range (as.length + 1 - j),
    lowProducts d (as.take l ++ lowProducts d ((as.drop l).take j) :: as.drop (l + j))

/-- One input: the square of the differential. -/
theorem stasheffSum_one (d : A →ₗ[ZMod 2] A) (a : A) : stasheffSum d [a] = d (d a) := by
  simp [stasheffSum, lowProducts]

/-- Two inputs: the Leibniz terms. -/
theorem stasheffSum_two (d : A →ₗ[ZMod 2] A) (a b : A) :
    stasheffSum d [a, b] = d a * b + a * d b + d (a * b) := by
  simp [stasheffSum, lowProducts, Finset.sum_Icc_succ_top, Finset.sum_range_succ]

/-- Three or more inputs: what is left is associativity, which holds in a ring. -/
theorem stasheffSum_of_three_le (d : A →ₗ[ZMod 2] A) {as : List A} (h : 3 ≤ as.length) :
    stasheffSum d as = 0 := by
  have two : ∀ x : A, x + x = 0 := fun x => by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  match as, h with
  | [a, b, c], _ =>
    simp [stasheffSum, lowProducts, Finset.sum_Icc_succ_top, Finset.sum_range_succ, mul_assoc,
      two]
  | a :: b :: c :: e :: t, _ =>
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range] at hl
    have long : ∀ as : List A, 3 ≤ as.length → lowProducts d as = 0 := by
      rintro (_ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩) hr <;> first | rfl | simp at hr
    have zero : ∀ pre post : List A, lowProducts d (pre ++ 0 :: post) = 0 := by
      rintro (_ | ⟨x, _ | ⟨y, r⟩⟩) (_ | ⟨u, _ | ⟨v, q⟩⟩) <;> simp [lowProducts]
    by_cases hj' : 3 ≤ j
    · rw [long ((List.drop l _).take j) (by simp at hj hl ⊢; omega), zero]
    · rw [long]
      simp at hj hl ⊢
      omega

/-- Property. The source's notion back: over a copy of `F₂^I` such structures are exactly the
families `μ₁, μ₂, 0, 0, …` with `μ₂` the product that are linear over the ground ring on both sides,
strictly unital and satisfy every A∞ relation. -/
theorem iff_ainfty {I : Type*} [Fintype I] [DecidableEq I] (d : A →ₗ[ZMod 2] A) (ι : I → A)
    (hι : ∀ i j, ι i * ι j = if i = j then ι i else 0) (hsum : ∑ i, ι i = 1)
    (hne : ∀ i, ι i ≠ 0) :
    (∃ D : GroundedDGA A I, D.d = d ∧ D.ι = ι) ↔
      (∀ i j a, d (ι i * a * ι j) = ι i * d a * ι j) ∧ d 1 = 0 ∧
        ∀ as, stasheffSum d as = 0 := by
  have two : ∀ x : A, x + x = 0 := fun x => by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  constructor
  · rintro ⟨D, rfl, rfl⟩
    refine ⟨fun i j a => ?_, d_one D, fun as => ?_⟩
    · simp [D.d_mul, D.d_ι]
    · match as with
      | [] => simp [stasheffSum]
      | [a] => rw [stasheffSum_one, D.d_d]
      | [a, b] => rw [stasheffSum_two, D.d_mul, two]
      | a :: b :: c :: t => exact stasheffSum_of_three_le D.d (by simp)
  · rintro ⟨hlin, hone, hrel⟩
    refine ⟨⟨d, fun a => ?_, fun a b => ?_, ι, hι, hsum, fun i => ?_, hne⟩, rfl, rfl⟩
    · simpa [stasheffSum_one] using hrel [a]
    · have h := hrel [a, b]
      rw [stasheffSum_two] at h
      calc d (a * b) = d (a * b) + (d a * b + a * d b + d (a * b)) := by rw [h, add_zero]
        _ = d a * b + a * d b + (d (a * b) + d (a * b)) := by abel
        _ = d a * b + a * d b := by rw [two, add_zero]
    · have h := hlin i i 1
      rwa [mul_one, hι, if_pos rfl, hone, mul_zero, zero_mul] at h

/-- Property. The ground ring as a subalgebra: such structures are exactly the differential algebras
with a distinguished copy of `F₂^I`, with the same unit, on which the differential vanishes. -/
theorem iff_groundRing {I : Type*} [Fintype I] [DecidableEq I] (d : A →ₗ[ZMod 2] A) (ι : I → A) :
    (∃ D : GroundedDGA A I, D.d = d ∧ D.ι = ι) ↔
      (∀ a, d (d a) = 0) ∧ (∀ a b, d (a * b) = d a * b + a * d b) ∧
        ∃ φ : (I → ZMod 2) →ₐ[ZMod 2] A, Function.Injective φ ∧ (∀ k, d (φ k) = 0) ∧
          ∀ i, φ (Pi.single i 1) = ι i := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    have hmul : ∀ k l : I → ZMod 2,
        ∑ i, (k * l) i • D.ι i = (∑ i, k i • D.ι i) * ∑ i, l i • D.ι i := by
      intro k l
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, D.ι_mul_ι, smul_ite,
        smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.mul_apply]
    let φ : (I → ZMod 2) →ₐ[ZMod 2] A := AlgHom.ofLinearMap
      (Fintype.linearCombination (ZMod 2) D.ι) (by simp [Fintype.linearCombination_apply, D.sum_ι])
      (fun k l => by simpa [Fintype.linearCombination_apply] using hmul k l)
    have hφ : ∀ k, φ k = ∑ i, k i • D.ι i := fun k => Fintype.linearCombination_apply _ _ _
    refine ⟨D.d_d, D.d_mul, φ, (injective_iff_map_eq_zero φ).2 fun k hk => ?_, fun k => ?_,
      fun i => ?_⟩
    · funext i
      have h : D.ι i * φ k = 0 := by rw [hk, mul_zero]
      rw [hφ, Finset.mul_sum, Finset.sum_eq_single i, mul_smul_comm, D.ι_mul_ι, if_pos rfl] at h
      · exact (zmodTwo (k i)).resolve_right fun h1 => D.ι_ne_zero i (by rwa [h1, one_smul] at h)
      · intro j _ hj
        rw [mul_smul_comm, D.ι_mul_ι, if_neg hj.symm, smul_zero]
      · simp
    · simp [hφ, D.d_ι]
    · rw [hφ, Finset.sum_eq_single i] <;> simp +contextual
  · rintro ⟨hdd, hmul, φ, hφ, hd, hι⟩
    refine ⟨⟨d, hdd, hmul, ι, fun i j => ?_, ?_, fun i => ?_, fun i h => ?_⟩, rfl, rfl⟩
    · rw [← hι, ← hι, ← map_mul]
      split_ifs with h
      · subst h; congr 1; ext k; by_cases hk : k = i <;> simp [hk]
      · rw [← map_zero φ]; congr 1; ext k
        by_cases hk : k = i
        · subst hk; simp [h]
        · simp [Pi.single_apply, hk]
    · rw [← map_one φ]
      simp only [← hι, ← map_sum]
      congr 1
      exact Finset.univ_sum_single _
    · rw [← hι]; exact hd _
    · rw [← hι, map_eq_zero_iff φ hφ] at h
      simpa using congrFun h i

end AInfinity

end BorderedFloer.GroundedAlgebraTest
