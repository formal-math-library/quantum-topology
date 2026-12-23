import Canon.GarsideBaxter.FrozenUpperAlgebras
import Canon.Cluster.UpperAlgebras.Sanity
import Canon.Lemmas.Cluster.UpperAlgebraExamples
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PrincipalLift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests for regular functions on cluster varieties with frozen indices

With every index exchangeable these are the algebras of the library, with none the Laurent
polynomials.  For the quiver with one arrow between an exchangeable and a frozen vertex the
regular functions of both seeds are computed in part, with functions that are not regular; so
are some of the functions that are not regular when the arrow is reversed or doubled.

For any number of exchangeable indices every seed may be taken as the first, the regular functions
on the Poisson variety are those whose pullback to `A_prin` is regular, and a monomial orthogonal
to the exchangeable columns is regular.  An example has two exchangeable indices and a frozen one.
-/

noncomputable section

namespace GarsideBaxter.FrozenUpperAlgebrasSanity

open MvPolynomial
open Cluster Cluster.UpperAlgebraExamples

-- over `ℚ` too the field of fractions is an algebra as a localisation
attribute [local instance 2000] OreLocalization.instAlgebra

section General

variable {J : Type*} [DecidableEq J] (ε : Matrix J J ℤ) (k : Type*) [Field k]

/-- Property: with every index exchangeable it is the algebra of the cluster Poisson variety. -/
theorem frozenX_univ [Fintype J] :
    frozenXUpperAlgebra ε Finset.univ k = Cluster.xUpperAlgebra ε k :=
  Function.Surjective.iInf_comp (g := fun ks : List J =>
    let y := Cluster.xMutationRun ε ks fun i =>
      algebraMap (MvPolynomial J k) (FractionRing (MvPolynomial J k)) (X i)
    Algebra.adjoin k (Set.range y ∪ Set.range fun i => (y i)⁻¹))
    (List.map_surjective_iff.2 fun i : J => ⟨(⟨i, Finset.mem_univ i⟩ : Finset.univ), rfl⟩)

/-- Property: with every index exchangeable it is the upper algebra with principal coefficients. -/
theorem frozenAPrin_univ [Fintype J] :
    frozenAPrinUpperAlgebra ε Finset.univ k = Cluster.aPrinUpperAlgebra ε k :=
  Function.Surjective.iInf_comp (g := fun ks : List J =>
    let y := Cluster.principalARun ε ks fun i =>
      algebraMap (MvPolynomial (J ⊕ J) k) (FractionRing (MvPolynomial (J ⊕ J) k)) (X i)
    Algebra.adjoin k (Set.range y ∪ Set.range fun i => (y i)⁻¹))
    (List.map_surjective_iff.2 fun i : J => ⟨(⟨i, Finset.mem_univ i⟩ : Finset.univ), rfl⟩)

/-- Property: with no exchangeable index there is one seed, and all Laurent polynomials in the
coordinates are regular. -/
theorem frozenX_empty :
    frozenXUpperAlgebra ε ∅ k = Algebra.adjoin k
      (Set.range (fun i => algebraMap (MvPolynomial J k) (FractionRing (MvPolynomial J k)) (X i)) ∪
        Set.range fun i =>
          (algebraMap (MvPolynomial J k) (FractionRing (MvPolynomial J k)) (X i))⁻¹) := by
  refine le_antisymm (iInf_le _ []) (le_iInf fun ks => ?_)
  cases ks with
  | nil => exact le_rfl
  | cons i _ => exact absurd i.2 (Finset.notMem_empty _)

/-- Property: the variable of a frozen index is the same in every seed of `A_prin`, so it and its
inverse are regular. -/
theorem frozen_variable_mem [Fintype J] {ex : Finset J} {j : J} (hj : j ∉ ex) :
    algebraMap (MvPolynomial (J ⊕ J) k) (FractionRing (MvPolynomial (J ⊕ J) k)) (X (Sum.inl j)) ∈
        frozenAPrinUpperAlgebra ε ex k ∧
      (algebraMap (MvPolynomial (J ⊕ J) k) (FractionRing (MvPolynomial (J ⊕ J) k))
          (X (Sum.inl j)))⁻¹ ∈ frozenAPrinUpperAlgebra ε ex k := by
  have h : ∀ (ks : List ex) (η : Matrix J J ℤ)
      (z : J ⊕ J → FractionRing (MvPolynomial (J ⊕ J) k)),
      principalARun η (ks.map Subtype.val) z (Sum.inl j) = z (Sum.inl j) := by
    intro ks
    induction ks with
    | nil => exact fun η z => rfl
    | cons i ks ih =>
      intro η z
      rw [List.map_cons, principalARun, ih]
      simp [principalAMutation, show j ≠ i.1 from fun e => hj (e ▸ i.2)]
  constructor <;> refine Algebra.mem_iInf.2 fun ks => Algebra.subset_adjoin ?_
  · exact Or.inl ⟨Sum.inl j, h ks _ _⟩
  · exact Or.inr ⟨Sum.inl j, congrArg Inv.inv (h ks _ _)⟩

/-- Property: every coefficient and its inverse are regular on `A_prin`, those of each seed being
Laurent monomials in the initial ones. -/
theorem coefficient_mem [Fintype J] (ex : Finset J) (i : J) :
    algebraMap (MvPolynomial (J ⊕ J) k) (FractionRing (MvPolynomial (J ⊕ J) k)) (X (Sum.inr i)) ∈
        frozenAPrinUpperAlgebra ε ex k ∧
      (algebraMap (MvPolynomial (J ⊕ J) k) (FractionRing (MvPolynomial (J ⊕ J) k))
          (X (Sum.inr i)))⁻¹ ∈ frozenAPrinUpperAlgebra ε ex k := by
  suffices h : ∀ (ks : List J) (η : Matrix J J ℤ)
      (z : J ⊕ J → FractionRing (MvPolynomial (J ⊕ J) k))
      (S : Subalgebra k (FractionRing (MvPolynomial (J ⊕ J) k))),
      (∀ j, z (.inr j) ≠ 0) →
      (∀ j, principalARun η ks z (.inr j) ∈ S ∧ (principalARun η ks z (.inr j))⁻¹ ∈ S) →
      ∀ j, z (.inr j) ∈ S ∧ (z (.inr j))⁻¹ ∈ S by
    have h0 : ∀ j : J ⊕ J,
        algebraMap (MvPolynomial (J ⊕ J) k) (FractionRing (MvPolynomial (J ⊕ J) k)) (X j) ≠ 0 :=
      fun j => (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero j)
    constructor <;> refine Algebra.mem_iInf.2 fun ks => ?_
    · refine (h (ks.map Subtype.val) ε (fun j => algebraMap (MvPolynomial (J ⊕ J) k)
        (FractionRing (MvPolynomial (J ⊕ J) k)) (X j)) _ (fun j => h0 _) (fun j => ?_) i).1
      exact ⟨Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self _)),
        Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range_self (Sum.inr j)))⟩
    · refine (h (ks.map Subtype.val) ε (fun j => algebraMap (MvPolynomial (J ⊕ J) k)
        (FractionRing (MvPolynomial (J ⊕ J) k)) (X j)) _ (fun j => h0 _) (fun j => ?_) i).2
      exact ⟨Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self _)),
        Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range_self (Sum.inr j)))⟩
  intro ks
  induction ks with
  | nil => exact fun η z S _ h => h
  | cons c ks ih =>
    intro η z S hz hrun j
    have hw := ih (matrixMutation id η c) (principalAMutation η c z) S
      (fun j => by by_cases e : j = c <;> simp [principalAMutation, e, hz c, hz j]) hrun
    have hc : z (.inr c) ∈ S ∧ (z (.inr c))⁻¹ ∈ S := by
      have := hw c
      simp only [principalAMutation, Sum.elim_inr, if_pos, inv_inv] at this
      exact ⟨this.2, this.1⟩
    by_cases e : j = c
    · exact e ▸ hc
    · have := hw j
      simp only [principalAMutation, Sum.elim_inr, if_neg e] at this
      have hp := pow_ne_zero (η j c).toNat (hz c)
      refine ⟨?_, ?_⟩
      · rw [← mul_inv_cancel_right₀ hp (z (.inr j)), ← inv_pow]
        exact mul_mem this.1 (pow_mem hc.2 _)
      · have e' : (z (.inr j))⁻¹ = (z (.inr j) * z (.inr c) ^ (η j c).toNat)⁻¹ *
            z (.inr c) ^ (η j c).toNat := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ hp, mul_one]
        exact e' ▸ mul_mem this.2 (pow_mem hc.1 _)

end General

/-! ### An arrow from an exchangeable to a frozen vertex -/

/-- The only exchangeable index is `0`. -/
def firstOnly : Finset (Fin 2) := {0}

theorem coord_add_one_ne_zero {σ K : Type} [Field K] (i : σ) : coord K i + 1 ≠ 0 := by
  rw [show coord K i + 1 = algebraMap (MvPolynomial σ K) _ (X i + 1) by rw [map_add, map_one]]
  refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial σ K)
    (FractionRing (MvPolynomial σ K)))).2 fun e => ?_
  simpa using congrArg constantCoeff e

theorem mutation_typeATwo :
    matrixMutation id typeATwo 0 = -typeATwo ∧ matrixMutation id (-typeATwo) 0 = typeATwo := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide +kernel

/-- The coordinates after the mutation at `0`. -/
def flipX {K : Type} [Field K] (x : Fin 2 → K) : Fin 2 → K :=
  ![(x 0)⁻¹, x 1 * (1 + x 0)]

theorem xRun_firstOnly {K : Type} [Field K] (x : Fin 2 → K) (h0 : x 0 ≠ 0) (h1 : 1 + x 0 ≠ 0) :
    ∀ ks : List firstOnly,
      (xMutationRun typeATwo (ks.map Subtype.val) x = x ∨
        xMutationRun typeATwo (ks.map Subtype.val) x = flipX x) ∧
      (xMutationRun (-typeATwo) (ks.map Subtype.val) (flipX x) = x ∨
        xMutationRun (-typeATwo) (ks.map Subtype.val) (flipX x) = flipX x) := by
  have e1 : xMutationValue typeATwo 0 x = flipX x := by
    funext i
    fin_cases i <;> simp [xMutationValue, typeATwo, flipX]
  have e2 : xMutationValue (-typeATwo) 0 (flipX x) = x := by
    funext i
    fin_cases i <;> simp [xMutationValue, typeATwo, flipX] <;> field_simp
  intro ks
  induction ks with
  | nil => exact ⟨Or.inl rfl, Or.inr rfl⟩
  | cons i ks ih =>
    have hi : i.1 = 0 := Finset.mem_singleton.1 i.2
    rw [List.map_cons, hi, xMutationRun, xMutationRun, mutation_typeATwo.1, mutation_typeATwo.2,
      e1, e2]
    exact ⟨ih.2, ih.1⟩

/-- With the arrow from `0` to the frozen `1` the functions `X 0`, `1 / X 0`, `1 / X 1` and
`X 1 * (1 + X 0)` are regular. -/
theorem frozenX_members :
    coord ℚ (0 : Fin 2) ∈ frozenXUpperAlgebra typeATwo firstOnly ℚ ∧
      (coord ℚ (0 : Fin 2))⁻¹ ∈ frozenXUpperAlgebra typeATwo firstOnly ℚ ∧
      (coord ℚ (1 : Fin 2))⁻¹ ∈ frozenXUpperAlgebra typeATwo firstOnly ℚ ∧
      coord ℚ 1 * (1 + coord ℚ (0 : Fin 2)) ∈ frozenXUpperAlgebra typeATwo firstOnly ℚ := by
  have h0 : coord ℚ (0 : Fin 2) ≠ 0 := coord_ne_zero 0
  have h1 : 1 + coord ℚ (0 : Fin 2) ≠ 0 := by rw [add_comm]; exact coord_add_one_ne_zero 0
  have key : ∀ ks : List firstOnly, let y := xMutationRun typeATwo (ks.map Subtype.val) (coord ℚ)
      let S := Algebra.adjoin ℚ (Set.range y ∪ Set.range fun i => (y i)⁻¹)
      coord ℚ (0 : Fin 2) ∈ S ∧ (coord ℚ (0 : Fin 2))⁻¹ ∈ S ∧ (coord ℚ (1 : Fin 2))⁻¹ ∈ S ∧
        coord ℚ 1 * (1 + coord ℚ (0 : Fin 2)) ∈ S := by
    intro ks y S
    have hy : ∀ i, y i ∈ S ∧ (y i)⁻¹ ∈ S := fun i =>
      ⟨Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
    rcases (xRun_firstOnly (coord ℚ) h0 h1 ks).1 with e | e
    · replace e : y = coord ℚ := e
      rw [e] at hy
      exact ⟨(hy 0).1, (hy 0).2, (hy 1).2, mul_mem (hy 1).1 (add_mem (one_mem _) (hy 0).1)⟩
    · replace e : y = flipX (coord ℚ) := e
      rw [e] at hy
      have a : (coord ℚ (0 : Fin 2))⁻¹ ∈ S := (hy 0).1
      have b : coord ℚ (0 : Fin 2) ∈ S := by simpa [flipX] using (hy 0).2
      have c : (coord ℚ 1 * (1 + coord ℚ (0 : Fin 2)))⁻¹ * (1 + coord ℚ (0 : Fin 2)) ∈ S :=
        mul_mem (hy 1).2 (add_mem (one_mem _) b)
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ h1, mul_one] at c
      exact ⟨b, a, c, (hy 1).1⟩
  exact ⟨Algebra.mem_iInf.2 fun ks => (key ks).1, Algebra.mem_iInf.2 fun ks => (key ks).2.1,
    Algebra.mem_iInf.2 fun ks => (key ks).2.2.1, Algebra.mem_iInf.2 fun ks => (key ks).2.2.2⟩

/-- With the arrow reversed the inverse of the frozen coordinate is not regular, though every
seed inverts its own. -/
theorem inv_frozen_notMem_frozenX :
    (coord ℚ (1 : Fin 2))⁻¹ ∉ frozenXUpperAlgebra (-typeATwo) firstOnly ℚ := by
  intro h
  have h' := Algebra.mem_iInf.1 h [⟨0, Finset.mem_singleton_self 0⟩]
  set c : Fin 2 → Polynomial ℚ := ![-1 + Polynomial.X, Polynomial.X] with hc
  refine not_isFiniteAlong_inv (c := c) (i := 1) rfl (isFiniteAlong_of_mem_adjoin ?_ h')
  have h0 : coord ℚ (0 : Fin 2) ≠ 0 := coord_ne_zero 0
  have h1 : coord ℚ (1 : Fin 2) ≠ 0 := coord_ne_zero 1
  have h2 : coord ℚ (0 : Fin 2) + 1 ≠ 0 := coord_add_one_ne_zero 0
  have y0 : xMutationRun (-typeATwo) [0] (coord ℚ) 0 = (coord ℚ (0 : Fin 2))⁻¹ := by
    simp [xMutationRun, xMutationValue]
  have y1 : xMutationRun (-typeATwo) [0] (coord ℚ) 1 =
      coord ℚ 0 * coord ℚ 1 / (coord ℚ (0 : Fin 2) + 1) := by
    simp [xMutationRun, xMutationValue, typeATwo]
    field_simp
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
  · refine ⟨1, X 0, 0, -1 + Polynomial.X, 1, ?_, by simp, by simp [hc], by simp⟩
    change xMutationRun (-typeATwo) [0] (coord ℚ) 0 * _ = _
    rw [y0, map_one, inv_mul_cancel₀ h0]
  · refine ⟨X 0 * X 1, X 0 + 1, 1, 1, -1 + Polynomial.X, ?_, by simp, by simp [hc], ?_⟩
    · change xMutationRun (-typeATwo) [0] (coord ℚ) 1 * _ = _
      rw [y1, map_add, map_one, map_mul]
      field_simp
    · simp [hc]
      ring
  · refine ⟨X 0, 1, 0, 1, -1 + Polynomial.X, ?_, by simp, by simp, by simp [hc]⟩
    change (xMutationRun (-typeATwo) [0] (coord ℚ) 0)⁻¹ * _ = _
    rw [y0, inv_inv, map_one, mul_one]
  · refine ⟨X 0 + 1, X 0 * X 1, 1, -1 + Polynomial.X, 1, ?_, by simp, ?_, by simp [hc]⟩
    · change (xMutationRun (-typeATwo) [0] (coord ℚ) 1)⁻¹ * _ = _
      rw [y1, map_add, map_one, map_mul]
      field_simp
    · simp [hc]
      ring

/-- The members of a seed of `A_prin` that are read off from its coordinates. -/
theorem members_of_coordinates {F : Type} [Field F] [Algebra ℚ F] (S : Subalgebra ℚ F)
    {a b t s : F} (ht : t ≠ 0) (hn : t * b + 1 ≠ 0)
    (z : Fin 2 ⊕ Fin 2 → F) (hz : ∀ i, z i ∈ S ∧ (z i)⁻¹ ∈ S)
    (i j : ℤ) (hb : z (.inl 1) = b) (hs : z (.inr 1) = s * t ^ i)
    (h : (z (.inr 0) = t ∧ z (.inl 0) = a * t ^ j) ∨
      (z (.inr 0) = t⁻¹ ∧ z (.inl 0) = (t * b + 1) / a * t ^ j)) :
    a ∈ S ∧ b ∈ S ∧ b⁻¹ ∈ S ∧ s ∈ S ∧ s⁻¹ ∈ S ∧ t⁻¹ ∈ S ∧ (t * b + 1) / a ∈ S := by
  have htS : t ∈ S ∧ t⁻¹ ∈ S := by
    rcases h with ⟨e, -⟩ | ⟨e, -⟩ <;> have := hz (.inr 0) <;> rw [e] at this
    · exact this
    · exact ⟨by simpa using this.2, this.1⟩
  have pw : ∀ n : ℤ, t ^ n ∈ S := by
    rintro (n | n)
    · simpa using pow_mem htS.1 n
    · simpa [← inv_pow] using pow_mem htS.2 (n + 1)
  have hbS := hz (.inl 1)
  rw [hb] at hbS
  have hsS := hz (.inr 1)
  rw [hs] at hsS
  have hsum : t * b + 1 ∈ S := add_mem (mul_mem htS.1 hbS.1) (one_mem _)
  have es : s = s * t ^ i * t ^ (-i) := by
    rw [zpow_neg, mul_inv_cancel_right₀ (zpow_ne_zero _ ht)]
  have es' : s⁻¹ = (s * t ^ i)⁻¹ * t ^ i := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ ht), mul_one]
  have hA := hz (.inl 0)
  refine ⟨?_, hbS.1, hbS.2, es ▸ mul_mem hsS.1 (pw _), es' ▸ mul_mem hsS.2 (pw _), htS.2, ?_⟩
  · rcases h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hA
    · have e' : a = a * t ^ j * t ^ (-j) := by
        rw [zpow_neg, mul_inv_cancel_right₀ (zpow_ne_zero _ ht)]
      exact e' ▸ mul_mem hA.1 (pw _)
    · have e' : a = (t * b + 1) * (((t * b + 1) / a * t ^ j)⁻¹ * t ^ j) := by
        field_simp
      exact e' ▸ mul_mem hsum (mul_mem hA.2 (pw _))
  · rcases h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hA
    · have e' : (t * b + 1) / a = (t * b + 1) * ((a * t ^ j)⁻¹ * t ^ j) := by
        field_simp
      exact e' ▸ mul_mem hsum (mul_mem hA.2 (pw _))
    · have e' : (t * b + 1) / a = (t * b + 1) / a * t ^ j * t ^ (-j) := by
        rw [zpow_neg, mul_inv_cancel_right₀ (zpow_ne_zero _ ht)]
      exact e' ▸ mul_mem hA.1 (pw _)

/-- With the arrow from `0` to the frozen `1` the variables, the inverses of the frozen variable
and of both coefficients, and the new variable `(t 0 * A 1 + 1) / A 0` are regular on `A_prin`. -/
theorem frozenAPrin_members :
    coord ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2) ∈ frozenAPrinUpperAlgebra typeATwo firstOnly ℚ ∧
      (coord ℚ (Sum.inl 1 : Fin 2 ⊕ Fin 2))⁻¹ ∈ frozenAPrinUpperAlgebra typeATwo firstOnly ℚ ∧
      (coord ℚ (Sum.inr 0 : Fin 2 ⊕ Fin 2))⁻¹ ∈ frozenAPrinUpperAlgebra typeATwo firstOnly ℚ ∧
      (coord ℚ (Sum.inr 1 : Fin 2 ⊕ Fin 2))⁻¹ ∈ frozenAPrinUpperAlgebra typeATwo firstOnly ℚ ∧
      (coord ℚ (Sum.inr 0) * coord ℚ (Sum.inl 1) + 1) / coord ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2) ∈
        frozenAPrinUpperAlgebra typeATwo firstOnly ℚ := by
  set a := coord ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2)
  set b := coord ℚ (Sum.inl 1 : Fin 2 ⊕ Fin 2) with hb
  set t := coord ℚ (Sum.inr 0 : Fin 2 ⊕ Fin 2) with ht
  set s := coord ℚ (Sum.inr 1 : Fin 2 ⊕ Fin 2)
  have ha0 : a ≠ 0 := coord_ne_zero _
  have ht0 : t ≠ 0 := coord_ne_zero _
  have hn : t * b + 1 ≠ 0 := by
    rw [hb, ht, show coord ℚ (Sum.inr 0 : Fin 2 ⊕ Fin 2) * coord ℚ (Sum.inl 1) + 1 =
      algebraMap (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) _ (X (Sum.inr 0) * X (Sum.inl 1) + 1) by
        rw [map_add, map_one, map_mul]]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)))).2 fun e => ?_
    simpa using congrArg constantCoeff e
  have main : ∀ (ks : List firstOnly) (η : Matrix (Fin 2) (Fin 2) ℤ)
      (z : Fin 2 ⊕ Fin 2 → FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)) (i j : ℤ),
      z (.inl 1) = b → z (.inr 1) = s * t ^ i →
      ((η = typeATwo ∧ z (.inr 0) = t ∧ z (.inl 0) = a * t ^ j) ∨
        (η = -typeATwo ∧ z (.inr 0) = t⁻¹ ∧ z (.inl 0) = (t * b + 1) / a * t ^ j)) →
      let y := principalARun η (ks.map Subtype.val) z
      ∃ i j : ℤ, y (.inl 1) = b ∧ y (.inr 1) = s * t ^ i ∧
        ((y (.inr 0) = t ∧ y (.inl 0) = a * t ^ j) ∨
          (y (.inr 0) = t⁻¹ ∧ y (.inl 0) = (t * b + 1) / a * t ^ j)) := by
    intro ks
    induction ks with
    | nil =>
      intro η z i j h1 h2 h
      exact ⟨i, j, h1, h2, h.imp And.right And.right⟩
    | cons k ks ih =>
      intro η z i j h1 h2 h
      have hk : k.1 = 0 := Finset.mem_singleton.1 k.2
      simp only [List.map_cons, hk, principalARun]
      rcases h with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
      · refine ih _ _ i (-j) ?_ ?_ (Or.inr ⟨mutation_typeATwo.1, ?_, ?_⟩)
        · simp [principalAMutation, h1]
        · simp [principalAMutation, typeATwo, h2]
        · simp [principalAMutation, h3]
        · simp [principalAMutation, typeATwo, h1, h3, h4, zpow_neg]
          field_simp
      · refine ih _ _ (i - 1) (-j - 1) ?_ ?_ (Or.inl ⟨mutation_typeATwo.2, ?_, ?_⟩)
        · simp [principalAMutation, h1]
        · simp [principalAMutation, typeATwo, h2, h3, zpow_sub₀ ht0]
          ring
        · simp [principalAMutation, h3]
        · simp [principalAMutation, typeATwo, h1, h3, h4, zpow_sub₀ ht0, zpow_neg]
          field_simp
          ring
  have key : ∀ ks : List firstOnly,
      let y := principalARun typeATwo (ks.map Subtype.val) (coord ℚ)
      let S := Algebra.adjoin ℚ (Set.range y ∪ Set.range fun i => (y i)⁻¹)
      a ∈ S ∧ b ∈ S ∧ b⁻¹ ∈ S ∧ s ∈ S ∧ s⁻¹ ∈ S ∧ t⁻¹ ∈ S ∧ (t * b + 1) / a ∈ S := by
    intro ks y S
    obtain ⟨i, j, h1, h2, h⟩ := main ks typeATwo (coord ℚ) 0 0 rfl (by simp [s])
      (Or.inl ⟨rfl, rfl, by simp [a]⟩)
    exact members_of_coordinates S ht0 hn y
      (fun i => ⟨Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩),
        Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩) i j h1 h2 h
  exact ⟨Algebra.mem_iInf.2 fun ks => (key ks).1, Algebra.mem_iInf.2 fun ks => (key ks).2.2.1,
    Algebra.mem_iInf.2 fun ks => (key ks).2.2.2.2.2.1,
    Algebra.mem_iInf.2 fun ks => (key ks).2.2.2.2.1,
    Algebra.mem_iInf.2 fun ks => (key ks).2.2.2.2.2.2⟩

/-- The inverse of the exchangeable variable is not regular on `A_prin`. -/
theorem inv_exchangeable_notMem_frozenAPrin :
    (coord ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2))⁻¹ ∉ frozenAPrinUpperAlgebra typeATwo firstOnly ℚ := by
  intro h
  have h' := Algebra.mem_iInf.1 h [⟨0, Finset.mem_singleton_self 0⟩]
  set c : Fin 2 ⊕ Fin 2 → Polynomial ℚ :=
    Sum.elim ![Polynomial.X, 1] ![-1 + Polynomial.X, 1] with hc
  refine not_isFiniteAlong_inv (c := c) (i := .inl 0) rfl (isFiniteAlong_of_mem_adjoin ?_ h')
  set y := principalARun typeATwo [0] (coord ℚ (σ := Fin 2 ⊕ Fin 2)) with hy
  have ha : coord ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ 0 := coord_ne_zero _
  have ht : coord ℚ (Sum.inr 0 : Fin 2 ⊕ Fin 2) ≠ 0 := coord_ne_zero _
  have hb : coord ℚ (Sum.inl 1 : Fin 2 ⊕ Fin 2) ≠ 0 := coord_ne_zero _
  have hs : coord ℚ (Sum.inr 1 : Fin 2 ⊕ Fin 2) ≠ 0 := coord_ne_zero _
  have hn : coord ℚ (Sum.inr 0) * coord ℚ (Sum.inl 1 : Fin 2 ⊕ Fin 2) + 1 ≠ 0 := by
    rw [show coord ℚ (Sum.inr 0 : Fin 2 ⊕ Fin 2) * coord ℚ (Sum.inl 1) + 1 =
      algebraMap (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) _ (X (Sum.inr 0) * X (Sum.inl 1) + 1) by
        rw [map_add, map_one, map_mul]]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)))).2 fun e => ?_
    simpa using congrArg constantCoeff e
  have yA : y (.inl 0) =
      (coord ℚ (Sum.inr 0) * coord ℚ (Sum.inl 1) + 1) / coord ℚ (Sum.inl 0) := by
    simp [hy, principalARun, principalAMutation, -Sum.elim_update_left, typeATwo, div_eq_inv_mul]
  have yb : y (.inl 1) = coord ℚ (Sum.inl 1) := by
    simp [hy, principalARun, principalAMutation, -Sum.elim_update_left]
  have yt : y (.inr 0) = (coord ℚ (Sum.inr 0))⁻¹ := by
    simp [hy, principalARun, principalAMutation, -Sum.elim_update_left]
  have ys : y (.inr 1) = coord ℚ (Sum.inr 1) := by
    simp [hy, principalARun, principalAMutation, -Sum.elim_update_left, typeATwo]
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> rcases i with i | i <;> fin_cases i
  · refine ⟨X (.inr 0) * X (.inl 1) + 1, X (.inl 0), 1, 1, 1, ?_, by simp, by simp [hc],
      by simp [hc]⟩
    change y (.inl 0) * _ = _
    rw [yA, map_add, map_one, map_mul, div_mul_cancel₀ _ ha]
  · refine ⟨X (.inl 1), 1, 0, 1, 1, ?_, by simp, by simp, by simp [hc]⟩
    change y (.inl 1) * _ = _
    rw [yb, map_one, mul_one]
  · refine ⟨1, X (.inr 0), 0, -1 + Polynomial.X, 1, ?_, by simp, by simp [hc], by simp⟩
    change y (.inr 0) * _ = _
    rw [yt, map_one, inv_mul_cancel₀ ht]
  · refine ⟨X (.inr 1), 1, 0, 1, 1, ?_, by simp, by simp, by simp [hc]⟩
    change y (.inr 1) * _ = _
    rw [ys, map_one, mul_one]
  · refine ⟨X (.inl 0), X (.inr 0) * X (.inl 1) + 1, 1, 1, 1, ?_, by simp, by simp [hc],
      by simp [hc]⟩
    change (y (.inl 0))⁻¹ * _ = _
    rw [yA, map_add, map_one, map_mul, inv_div, div_mul_cancel₀ _ hn]
  · refine ⟨1, X (.inl 1), 0, 1, 1, ?_, by simp, by simp [hc], by simp⟩
    change (y (.inl 1))⁻¹ * _ = _
    rw [yb, map_one, inv_mul_cancel₀ hb]
  · refine ⟨X (.inr 0), 1, 0, 1, -1 + Polynomial.X, ?_, by simp, by simp, by simp [hc]⟩
    change (y (.inr 0))⁻¹ * _ = _
    rw [yt, inv_inv, map_one, mul_one]
  · refine ⟨1, X (.inr 1), 0, 1, 1, ?_, by simp, by simp [hc], by simp⟩
    change (y (.inr 1))⁻¹ * _ = _
    rw [ys, map_one, inv_mul_cancel₀ hs]

/-- The coordinate of the frozen index is not regular, although that of `A_prin` is. -/
theorem frozen_notMem_frozenX :
    coord ℚ (1 : Fin 2) ∉ frozenXUpperAlgebra typeATwo firstOnly ℚ := by
  intro h
  have h' := Algebra.mem_iInf.1 h [⟨0, Finset.mem_singleton_self 0⟩]
  have h0 : coord ℚ (0 : Fin 2) ≠ 0 := coord_ne_zero 0
  have h1 : coord ℚ (0 : Fin 2) + 1 ≠ 0 := coord_add_one_ne_zero 0
  have y0 : xMutationRun typeATwo [0] (coord ℚ) 0 = (coord ℚ (0 : Fin 2))⁻¹ := by
    simp [xMutationRun, xMutationValue]
  have y1 : xMutationRun typeATwo [0] (coord ℚ) 1 = coord ℚ 1 * (coord ℚ (0 : Fin 2) + 1) := by
    simp [xMutationRun, xMutationValue, typeATwo, add_comm]
  -- a Laurent polynomial in the new seed, times a power of `W`, is a polynomial in `v`
  set v : Fin 2 → FractionRing (MvPolynomial (Fin 2) ℚ) :=
    ![coord ℚ 0, coord ℚ 1 * (coord ℚ (0 : Fin 2) + 1)] with hv
  have key : ∀ z ∈ Algebra.adjoin ℚ
      (Set.range (xMutationRun typeATwo [0] (coord ℚ)) ∪
        Set.range fun i => (xMutationRun typeATwo [0] (coord ℚ) i)⁻¹),
      ∃ (N : ℕ) (P : MvPolynomial (Fin 2) ℚ), z * (v 0 * v 1) ^ N = aeval v P := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i
      · refine ⟨1, X 1, ?_⟩
        simp [hv, y0, h0]
      · exact ⟨0, X 1, by simp [hv, y1]⟩
      · exact ⟨0, X 0, by simp [hv, y0]⟩
      · refine ⟨1, X 0, ?_⟩
        simp [hv, y1]
        field_simp
    | algebraMap r => exact ⟨0, C r, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨N, P, e⟩ := ha
      obtain ⟨N', P', e'⟩ := hb
      refine ⟨N + N', P * (X 0 * X 1) ^ N' + P' * (X 0 * X 1) ^ N, ?_⟩
      simp only [map_add, map_mul, map_pow, aeval_X, ← e, ← e', pow_add]
      ring
    | mul a b _ _ ha hb =>
      obtain ⟨N, P, e⟩ := ha
      obtain ⟨N', P', e'⟩ := hb
      refine ⟨N + N', P * P', ?_⟩
      simp only [map_mul, ← e, ← e', pow_add]
      ring
  obtain ⟨N, P, e⟩ := key _ h'
  set w : Fin 2 → MvPolynomial (Fin 2) ℚ := ![X 0, X 1 * (X 0 + 1)] with hw
  have hvw : v = fun i => algebraMap (MvPolynomial (Fin 2) ℚ) _ (w i) := by
    funext i
    fin_cases i <;> simp [hv, hw]
  have e' : X 1 * (w 0 * w 1) ^ N = aeval w P := by
    refine IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin 2) ℚ)) ?_
    rw [map_mul, map_pow, map_mul, ← aeval_algebraMap_apply]
    simpa [hvw, Function.comp_def] using e
  -- along the curve `(s - 1, 1 / s)` the left side has a pole and the right side none
  set c : Fin 2 → FractionRing (MvPolynomial (Fin 1) ℚ) :=
    ![coord ℚ 0 - 1, (coord ℚ 0)⁻¹] with hc
  have hcw : (fun i => aeval c (w i)) =
      algebraMap (MvPolynomial (Fin 1) ℚ) (FractionRing (MvPolynomial (Fin 1) ℚ)) ∘
        ![X 0 - 1, 1] := by
    funext i
    fin_cases i <;> simp [hc, hw]
  have e'' := congrArg (aeval c) e'
  rw [← AlgHom.comp_apply, comp_aeval, hcw, aeval_algebraMap_apply] at e''
  have e3 : algebraMap (MvPolynomial (Fin 1) ℚ) (FractionRing (MvPolynomial (Fin 1) ℚ))
      ((X 0 - 1) ^ N) =
        algebraMap _ _ (X 0 * aeval (![X 0 - 1, 1] : Fin 2 → MvPolynomial (Fin 1) ℚ) P) := by
    rw [map_mul, ← e'', map_mul, map_pow, map_pow, map_mul, congrFun hcw 0, congrFun hcw 1,
      aeval_X]
    simp [hc]
  have := congrArg constantCoeff (IsFractionRing.injective _ _ e3)
  simp at this

/-! ### The arrow reversed or doubled -/

/-- `z` has neither a pole nor a zero at the end `s = 0` of the curve `c`. -/
def IsUnitAlong {σ K : Type} [Field K] (c : σ → Polynomial K)
    (z : FractionRing (MvPolynomial σ K)) : Prop :=
  ∃ (p q : MvPolynomial σ K) (e : ℕ) (u v : Polynomial K),
    z * algebraMap _ _ q = algebraMap _ _ p ∧ u.eval 0 ≠ 0 ∧ v.eval 0 ≠ 0 ∧
      aeval c q = Polynomial.X ^ e * u ∧ aeval c p = Polynomial.X ^ e * v

/-- Such a function and its inverse have no pole. -/
theorem isFiniteAlong_of_isUnitAlong {σ K : Type} [Field K] {c : σ → Polynomial K}
    {z : FractionRing (MvPolynomial σ K)} (h : IsUnitAlong c z) :
    IsFiniteAlong c z ∧ IsFiniteAlong c z⁻¹ := by
  obtain ⟨p, q, e, u, v, h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨p, q, e, u, v, h1, h2, h4, h5⟩, q, p, e, v, u, ?_, h3, h5, h4⟩
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_mul, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h1
    rw [h1, map_zero, zero_eq_mul] at h5
    rcases h5 with h5 | h5
    · exact pow_ne_zero e Polynomial.X_ne_zero h5
    · exact h3 (by simp [h5])
  rw [← h1, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

/-- A quotient whose denominator vanishes to a higher order along the curve than its numerator
has a pole there. -/
theorem not_isFiniteAlong_div {σ K : Type} [Field K] {c : σ → Polynomial K}
    {a b : MvPolynomial σ K} {z : FractionRing (MvPolynomial σ K)}
    (hz : z * algebraMap _ _ b = algebraMap _ _ a) {n : ℕ} {w : Polynomial K}
    (hb : aeval c b = Polynomial.X ^ (n + 1)) (ha : aeval c a = Polynomial.X ^ n * w)
    (hw : w.eval 0 ≠ 0) : ¬ IsFiniteAlong c z := by
  rintro ⟨p, q, e, u, v, h1, h2, h3, h4⟩
  have h : p * b = a * q := IsFractionRing.injective _ (FractionRing (MvPolynomial σ K))
    (by rw [map_mul, map_mul, ← h1, ← hz]; ring)
  have h5 := congrArg (aeval c) h
  rw [map_mul, map_mul, hb, ha, h3, h4, pow_succ] at h5
  have h6 : Polynomial.X * v = w * u :=
    mul_left_cancel₀ (pow_ne_zero (e + n) Polynomial.X_ne_zero)
      (by rw [pow_add]; linear_combination h5)
  exact mul_ne_zero hw h2 (by simpa using (congrArg (Polynomial.eval 0) h6).symm)

/-- Two arrows from `0` to `1`. -/
def double : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; -2, 0]

/-- The number of arrows counts: with two arrows from the frozen `1` to `0` the function
`(1 + X 0) / X 1` is not regular. -/
theorem double_notMem_frozenX :
    (coord ℚ (0 : Fin 2) + 1) / coord ℚ 1 ∉ frozenXUpperAlgebra (-double) firstOnly ℚ := by
  intro h
  have h' := Algebra.mem_iInf.1 h [⟨0, Finset.mem_singleton_self 0⟩]
  set c : Fin 2 → Polynomial ℚ := ![-1 + Polynomial.X, Polynomial.X ^ 2] with hc
  have h0 : coord ℚ (0 : Fin 2) ≠ 0 := coord_ne_zero 0
  have h2 : coord ℚ (0 : Fin 2) + 1 ≠ 0 := coord_add_one_ne_zero 0
  have hu : ∀ i, IsUnitAlong c (xMutationRun (-double) [0] (coord ℚ) i) := by
    intro i
    fin_cases i
    · refine ⟨1, X 0, 0, -1 + Polynomial.X, 1, ?_, by simp, by simp, by simp [hc], by simp⟩
      simp [xMutationRun, xMutationValue, h0]
    · refine ⟨X 0 ^ 2 * X 1, (X 0 + 1) ^ 2, 2, 1, (-1 + Polynomial.X) ^ 2, ?_, by simp, by simp,
        by simp [hc], by simp [hc]; ring⟩
      simp [xMutationRun, xMutationValue, double, show Int.sign 2 = 1 from rfl]
      field_simp
  refine not_isFiniteAlong_div (c := c) (a := X 0 + 1) (b := X 1) (n := 1) (w := 1) ?_ ?_ ?_ ?_
    (isFiniteAlong_of_mem_adjoin ?_ h')
  · simp
  · simp [hc]
  · simp [hc]
  · simp
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  exacts [(isFiniteAlong_of_isUnitAlong (hu i)).1, (isFiniteAlong_of_isUnitAlong (hu i)).2]

/-- If along a curve the new variable of the seed after the mutation at `0` is a unit, and so are
the other coordinates, a quotient by `A 0` with the numerator a unit is not regular. -/
theorem div_notMem_frozenAPrin (η : Matrix (Fin 2) (Fin 2) ℤ)
    (a : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) (c : Fin 2 ⊕ Fin 2 → Polynomial ℚ)
    (hA : c (.inl 0) = Polynomial.X) (ha : (aeval c a).eval 0 ≠ 0)
    (hy : ∀ i, IsUnitAlong c (principalARun η [0] (coord ℚ) i)) :
    algebraMap _ _ a / coord ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2) ∉
      frozenAPrinUpperAlgebra η firstOnly ℚ := by
  intro h
  have h' := Algebra.mem_iInf.1 h [⟨0, Finset.mem_singleton_self 0⟩]
  refine not_isFiniteAlong_div (c := c) (a := a) (b := X (.inl 0)) (n := 0) (w := aeval c a)
    (div_mul_cancel₀ _ (coord_ne_zero _)) (by simp [hA]) (by simp) ha
    (isFiniteAlong_of_mem_adjoin ?_ h')
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  exacts [(isFiniteAlong_of_isUnitAlong (hy i)).1, (isFiniteAlong_of_isUnitAlong (hy i)).2]

/-- The number of arrows counts on `A_prin`: with two arrows to the frozen `1` the quotient
`(t 0 * A 1 + 1) / A 0` is not regular. -/
theorem double_notMem_frozenAPrin :
    (coord ℚ (Sum.inr 0) * coord ℚ (Sum.inl 1) + 1) / coord ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2) ∉
      frozenAPrinUpperAlgebra double firstOnly ℚ := by
  have e := div_notMem_frozenAPrin double (X (.inr 0) * X (.inl 1) + 1)
    (Sum.elim ![Polynomial.X, 2] ![Polynomial.C (1 / 4) * (Polynomial.X - 1), 1]) rfl
    (by simp; norm_num) ?_
  · simpa using e
  rintro (i | i) <;> fin_cases i
  · refine ⟨X (.inr 0) * X (.inl 1) ^ 2 + 1, X (.inl 0), 1, 1, 1, ?_, by simp, by simp, by simp, ?_⟩
    · simp [principalARun, principalAMutation, -Sum.elim_update_left, double,
        inv_mul_eq_div]
    · have h4 : Polynomial.C (1 / 4 : ℚ) * 4 = 1 := by
        rw [← map_ofNat Polynomial.C, ← map_mul]
        norm_num
      simp at h4 ⊢
      linear_combination (Polynomial.X - 1) * h4
  · refine ⟨X (.inl 1), 1, 0, 1, 2, ?_, by simp, by simp, by simp, by simp⟩
    simp [principalARun, principalAMutation, -Sum.elim_update_left]
  · refine ⟨1, X (.inr 0), 0, Polynomial.C (1 / 4) * (Polynomial.X - 1), 1, ?_, by simp,
      by simp, by simp, by simp⟩
    simp [principalARun, principalAMutation, -Sum.elim_update_left]
  · refine ⟨X (.inr 1), 1, 0, 1, 1, ?_, by simp, by simp, by simp, by simp⟩
    simp [principalARun, principalAMutation, -Sum.elim_update_left, double]

/-- The arrows into an exchangeable index count on `A_prin`: with the arrow from the frozen `1`
to `0` the quotient `(t 0 + 1) / A 0` is not regular. -/
theorem reversed_notMem_frozenAPrin :
    (coord ℚ (Sum.inr 0) + 1) / coord ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2) ∉
      frozenAPrinUpperAlgebra (-typeATwo) firstOnly ℚ := by
  have e := div_notMem_frozenAPrin (-typeATwo) (X (.inr 0) + 1)
    (Sum.elim ![Polynomial.X, 2] ![Polynomial.X - 2, 1]) rfl (by norm_num) ?_
  · simpa using e
  rintro (i | i) <;> fin_cases i
  · refine ⟨X (.inr 0) + X (.inl 1), X (.inl 0), 1, 1, 1, ?_, by simp, by simp, by simp, by simp⟩
    simp [principalARun, principalAMutation, -Sum.elim_update_left, typeATwo, inv_mul_eq_div]
  · refine ⟨X (.inl 1), 1, 0, 1, 2, ?_, by simp, by simp, by simp, by simp⟩
    simp [principalARun, principalAMutation, -Sum.elim_update_left]
  · refine ⟨1, X (.inr 0), 0, Polynomial.X - 2, 1, ?_, by simp, by simp, by simp, by simp⟩
    simp [principalARun, principalAMutation, -Sum.elim_update_left]
  · refine ⟨X (.inr 1) * X (.inr 0), 1, 0, 1, Polynomial.X - 2, ?_, by simp, by simp, by simp,
      by simp⟩
    simp [principalARun, principalAMutation, -Sum.elim_update_left, typeATwo]

/-! ### Any number of exchangeable indices -/

section Seeds

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type} [Field K] {η : Matrix I I ℤ}
  {ex : Finset I}

omit [Fintype I] in
/-- Two mutations of Poisson coordinates at one index cancel. -/
theorem xMutationValue_twice {F : Type} [Field F] (η : Matrix I I ℤ) (k : I) {x : I → F}
    (h : ∀ i, i ≠ k → η i k ≠ 0 → 1 + x k ^ (-(η i k).sign) ≠ 0) :
    xMutationValue (matrixMutation id η k) k (xMutationValue η k x) = x := by
  funext i
  by_cases hi : i = k
  · simp [xMutationValue, hi]
  · simp only [xMutationValue, if_neg hi, if_true,
      matrixMutation_of_eq id η k i k (.inr rfl), Int.sign_neg, neg_neg, inv_zpow']
    rcases eq_or_ne (η i k) 0 with e | e
    · simp [e]
    · rw [mul_assoc, ← zpow_add₀ (h i hi e), neg_add_cancel, zpow_zero, mul_one]

/-- Property: every seed may be taken as the first.  The substitution of the coordinates after the
mutation at an exchangeable index turns the regular functions for the mutated matrix into those
for the matrix, whatever the length of the runs of mutations from either. -/
theorem exists_seed_change (η : Matrix I I ℤ) {k : I} (hk : k ∈ ex) :
    ∃ φ : FractionRing (MvPolynomial I K) →ₐ[K] FractionRing (MvPolynomial I K),
      (∀ i, φ (coord K i) = xMutationValue η k (coord K) i) ∧
      ∀ f, φ f ∈ frozenXUpperAlgebra η ex K ↔
        f ∈ frozenXUpperAlgebra (matrixMutation id η k) ex K := by
  have hind : AlgebraicIndependent K (coord K (σ := I)) :=
    (isTranscendenceBasis_algebraMap_X I K).1
  have hval := DonaldsonThomas.coordinates_xMutationValue η k hind
    (MvPolynomial.adjoin_range_algebraMap_X I K)
  let φ : FractionRing (MvPolynomial I K) →ₐ[K] FractionRing (MvPolynomial I K) :=
    IsFractionRing.liftAlgHom (g := aeval (xMutationValue η k (coord K)))
      (algebraicIndependent_iff_injective_aeval.1 hval.1)
  have hφ : ∀ i, φ (coord K i) = xMutationValue η k (coord K) i := fun i => by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact aeval_X _ i
  let S : Matrix I I ℤ → List ex → Subalgebra K (FractionRing (MvPolynomial I K)) := fun ε ks =>
    let y := xMutationRun ε (ks.map Subtype.val) (coord K)
    Algebra.adjoin K (Set.range y ∪ Set.range fun i => (y i)⁻¹)
  have hS : ∀ ks, (S (matrixMutation id η k) ks).map φ = S η (⟨k, hk⟩ :: ks) := fun ks => by
    simp only [S, List.map_cons, xMutationRun, AlgHom.map_adjoin, Set.image_union,
      ← Set.range_comp]
    have e : ∀ i, φ (xMutationRun (matrixMutation id η k) (ks.map Subtype.val) (coord K) i) =
        xMutationRun (matrixMutation id η k) (ks.map Subtype.val)
          (xMutationValue η k (coord K)) i :=
      fun i => (DonaldsonThomas.map_xMutationRun φ.toRingHom _ _ _ i).trans
        (congrArg (fun x => xMutationRun _ _ x i) (funext hφ))
    congr 3 <;> funext i <;> simp only [Function.comp_apply, map_inv₀, e]
  have h2 : ∀ ks, S η (⟨k, hk⟩ :: ⟨k, hk⟩ :: ks) = S η ks := fun ks => by
    simp only [S, List.map_cons, xMutationRun, matrixMutation_matrixMutation]
    rw [xMutationValue_twice η k]
    intro i _ hik
    rcases lt_or_gt_of_ne hik with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one, add_comm]
      exact coord_add_one_ne_zero k
    · rw [Int.sign_eq_one_of_pos h, zpow_neg_one]
      intro e
      refine coord_add_one_ne_zero (K := K) k ?_
      have := congrArg (coord K k * ·) e
      simpa [mul_add, coord_ne_zero] using this
  refine ⟨φ, hφ, fun f => ?_⟩
  simp only [frozenXUpperAlgebra, Algebra.mem_iInf]
  refine ⟨fun h ks => ?_, fun h ks => ?_⟩
  · have h' : φ f ∈ S η (⟨k, hk⟩ :: ks) := h _
    rw [← hS] at h'
    obtain ⟨g, hg, e⟩ := h'
    exact φ.toRingHom.injective e ▸ hg
  · change φ f ∈ S η ks
    rw [← h2, ← hS]
    exact ⟨f, h _, rfl⟩

/-- Property: a function on the Poisson variety is regular exactly when its pullback to `A_prin`
by `X i = t i * ∏ j, A j ^ η i j` is. -/
theorem exists_pullback (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) :
    ∃ φ : FractionRing (MvPolynomial I K) →ₐ[K] FractionRing (MvPolynomial (I ⊕ I) K),
      (∀ i, φ (coord K i) = coord K (Sum.inr i) * ∏ j, coord K (Sum.inl j) ^ η i j) ∧
      ∀ f, φ f ∈ frozenAPrinUpperAlgebra η ex K ↔ f ∈ frozenXUpperAlgebra η ex K :=
  ⟨DonaldsonThomas.principalChart K η, DonaldsonThomas.principalChart_X K η,
    fun _ => DonaldsonThomas.principalChart_mem_frozenAPrinUpperAlgebra_iff hη⟩

/-- Property: a monomial whose exponents are orthogonal to the exchangeable columns is regular
in all the seeds. -/
theorem monomial_mem_frozenX (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) {v : I → ℤ}
    (hv : ∀ j ∈ ex, ∑ i, v i * η i j = 0) :
    ∏ i, coord K i ^ v i ∈ frozenXUpperAlgebra η ex K := by
  obtain ⟨φ, hφ, hmem⟩ := exists_pullback (K := K) hη
  rw [← hmem, map_prod]
  have pw : ∀ {z : FractionRing (MvPolynomial (I ⊕ I) K)},
      z ∈ frozenAPrinUpperAlgebra η ex K ∧ z⁻¹ ∈ frozenAPrinUpperAlgebra η ex K →
        ∀ n : ℤ, z ^ n ∈ frozenAPrinUpperAlgebra η ex K := by
    rintro z hz (n | n)
    · simpa using pow_mem hz.1 n
    · simpa [← inv_pow] using pow_mem hz.2 (n + 1)
  simp only [map_zpow₀, hφ, mul_zpow, Finset.prod_mul_distrib, ← Finset.prod_zpow, ← zpow_mul]
  refine mul_mem (prod_mem fun i _ => pw (coefficient_mem η K ex i) _) ?_
  rw [Finset.prod_comm]
  refine prod_mem fun j _ => ?_
  rw [show ∏ i, coord K (Sum.inl j : I ⊕ I) ^ (η i j * v i) =
      coord K (Sum.inl j) ^ ∑ i, η i j * v i from by
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ (coord_ne_zero _), ih]]
  by_cases hj : j ∈ ex
  · rw [Finset.sum_congr rfl fun i _ => mul_comm (η i j) (v i), hv j hj, zpow_zero]
    exact one_mem _
  · exact pw (frozen_variable_mem η K hj) _

omit [Fintype I] in
/-- Property: what is regular for the quiver of the exchangeable indices alone is regular with
the frozen ones. -/
theorem mem_frozenX_of_block {κ : Type} [Fintype κ] [DecidableEq κ] {e : κ → I}
    (he : Function.Injective e) (hex : ∀ j ∈ ex, ∃ l, e l = j)
    (φ : FractionRing (MvPolynomial κ K) →ₐ[K] FractionRing (MvPolynomial I K))
    (hφ : ∀ l, φ (coord K l) = coord K (e l)) {f : FractionRing (MvPolynomial κ K)}
    (hf : f ∈ Cluster.xUpperAlgebra (η.submatrix e e) K) :
    φ f ∈ frozenXUpperAlgebra η ex K := by
  refine Algebra.mem_iInf.2 fun ks => ?_
  obtain ⟨ls, hls⟩ : ∃ ls : List κ, ls.map e = ks.map Subtype.val := by
    induction ks with
    | nil => exact ⟨[], rfl⟩
    | cons k ks ih =>
      obtain ⟨l, hl⟩ := hex k.1 k.2
      obtain ⟨ls, hls⟩ := ih
      exact ⟨l :: ls, by simp [hl, hls]⟩
  have h := Algebra.mem_iInf.1 hf ls
  have hmap : φ f ∈ (Algebra.adjoin K
      (Set.range (xMutationRun (η.submatrix e e) ls (coord K)) ∪
        Set.range fun i => (xMutationRun (η.submatrix e e) ls (coord K) i)⁻¹)).map φ :=
    ⟨f, h, rfl⟩
  rw [AlgHom.map_adjoin] at hmap
  refine (Algebra.adjoin_le ?_) hmap
  have hrun : ∀ l, φ (xMutationRun (η.submatrix e e) ls (coord K) l) =
      xMutationRun η (ks.map Subtype.val) (coord K) (e l) := fun l => by
    rw [← hls, DonaldsonThomas.xMutationRun_comp he]
    exact (DonaldsonThomas.map_xMutationRun φ.toRingHom _ _ _ l).trans
      (congrArg (fun x => xMutationRun _ _ x l) (funext hφ))
  rintro _ ⟨_, ⟨l, rfl⟩ | ⟨l, rfl⟩, rfl⟩
  · exact Algebra.subset_adjoin (Or.inl ⟨e l, (hrun l).symm⟩)
  · exact Algebra.subset_adjoin (Or.inr ⟨e l, by rw [map_inv₀, hrun]⟩)

end Seeds

/-- The arrows `0 → 1 ← 2`. -/
def meeting : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, -1; 0, 1, 0]

/-- The exchangeable indices `0` and `1`. -/
def firstTwo : Finset (Fin 3) := {0, 1}

/-- With two exchangeable indices `X 0 / X 2` is regular in all the seeds, and `1 / X 0` is not:
the mutation at the second exchangeable index excludes it. -/
theorem two_exchangeable :
    coord ℚ (0 : Fin 3) * (coord ℚ (2 : Fin 3))⁻¹ ∈ frozenXUpperAlgebra meeting firstTwo ℚ ∧
      (coord ℚ (0 : Fin 3))⁻¹ ∉ frozenXUpperAlgebra meeting firstTwo ℚ := by
  refine ⟨?_, fun h => ?_⟩
  · have := monomial_mem_frozenX (K := ℚ) (η := meeting) (ex := firstTwo)
      (by intro i _ j; fin_cases i <;> fin_cases j <;> decide) (v := ![1, 0, -1])
      (by intro j hj; fin_cases j <;> simp_all [meeting, firstTwo, Fin.sum_univ_three])
    simpa [Fin.prod_univ_three] using this
  · have h' := Algebra.mem_iInf.1 h [⟨1, by decide⟩]
    set c : Fin 3 → Polynomial ℚ := ![Polynomial.X, -1 + Polynomial.X, Polynomial.X] with hc
    have h1 : coord ℚ (1 : Fin 3) ≠ 0 := coord_ne_zero 1
    have h2 : coord ℚ (1 : Fin 3) + 1 ≠ 0 := coord_add_one_ne_zero 1
    have hu : ∀ i, IsUnitAlong c (xMutationRun meeting [1] (coord ℚ) i) := by
      intro i
      fin_cases i
      · refine ⟨X 0 * X 1, X 1 + 1, 1, 1, -1 + Polynomial.X, ?_, by simp, by simp, by simp [hc],
          by simp [hc]⟩
        simp [xMutationRun, xMutationValue, meeting]
        field_simp
      · refine ⟨1, X 1, 0, -1 + Polynomial.X, 1, ?_, by simp, by simp, by simp [hc], by simp⟩
        simp [xMutationRun, xMutationValue, h1]
      · refine ⟨X 2 * X 1, X 1 + 1, 1, 1, -1 + Polynomial.X, ?_, by simp, by simp, by simp [hc],
          by simp [hc]⟩
        simp [xMutationRun, xMutationValue, meeting]
        field_simp
    refine not_isFiniteAlong_inv (c := c) (i := 0) rfl (isFiniteAlong_of_mem_adjoin ?_ h')
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(isFiniteAlong_of_isUnitAlong (hu i)).1, (isFiniteAlong_of_isUnitAlong (hu i)).2]

/-- The five functions of two images are the images of the five functions. -/
theorem exists_map_eq_of_mem_fiveFunctions {F G : Type} [Field F] [Field G] [Algebra ℚ F]
    [Algebra ℚ G] (φ : F →ₐ[ℚ] G) {a b : F} {z : G} (hz : z ∈ fiveFunctions (φ a) (φ b)) :
    ∃ f ∈ fiveFunctions a b, φ f = z := by
  simp only [fiveFunctions, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Or.inl rfl, rfl⟩
  · exact ⟨_, Or.inr (Or.inl rfl), map_inv₀ φ _⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp⟩

/-- The five functions of the quiver of type `A₂` are regular with the frozen index, in all the
seeds, and so is `1 - Z + Z ^ 2` for `Z = X 0 / X 2`, positive coefficients not being asked. -/
theorem two_exchangeable_members :
    fiveFunctions (coord ℚ (0 : Fin 3)) (coord ℚ 1) ⊆
        (frozenXUpperAlgebra meeting firstTwo ℚ : Set (FractionRing (MvPolynomial (Fin 3) ℚ))) ∧
      1 - coord ℚ (0 : Fin 3) * (coord ℚ (2 : Fin 3))⁻¹ +
          (coord ℚ (0 : Fin 3) * (coord ℚ (2 : Fin 3))⁻¹) ^ 2 ∈
        frozenXUpperAlgebra meeting firstTwo ℚ := by
  refine ⟨?_, add_mem (sub_mem (one_mem _) two_exchangeable.1) (pow_mem two_exchangeable.1 2)⟩
  let e : Fin 2 → Fin 3 := Fin.castSucc
  have he : Function.Injective e := Fin.castSucc_injective 2
  let φ : FractionRing (MvPolynomial (Fin 2) ℚ) →ₐ[ℚ] FractionRing (MvPolynomial (Fin 3) ℚ) :=
    IsFractionRing.liftAlgHom (g := aeval (coord ℚ ∘ e))
      (algebraicIndependent_iff_injective_aeval.1
        ((isTranscendenceBasis_algebraMap_X (Fin 3) ℚ).1.comp e he))
  have hφ : ∀ l, φ (coord ℚ l) = coord ℚ (e l) := fun l => by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact aeval_X _ l
  have hsub : meeting.submatrix e e = typeATwo := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro z hz
  rw [show coord ℚ (0 : Fin 3) = φ (coord ℚ 0) from (hφ 0).symm,
    show coord ℚ (1 : Fin 3) = φ (coord ℚ 1) from (hφ 1).symm] at hz
  obtain ⟨f, hf, rfl⟩ := exists_map_eq_of_mem_fiveFunctions φ hz
  exact mem_frozenX_of_block he (by decide) φ hφ
    (hsub ▸ Cluster.UpperAlgebrasSanity.fiveFunctions_subset_xUpperAlgebra hf)

/-- With two exchangeable indices the five cluster variables are regular on `A_prin`: the
initial two, those after one mutation and the one with three terms. -/
theorem two_exchangeable_variables :
    let a := fun i => coord ℚ (Sum.inl i : Fin 3 ⊕ Fin 3)
    let t := fun i => coord ℚ (Sum.inr i : Fin 3 ⊕ Fin 3)
    a 0 ∈ frozenAPrinUpperAlgebra meeting firstTwo ℚ ∧
      a 1 ∈ frozenAPrinUpperAlgebra meeting firstTwo ℚ ∧
      (t 0 * a 1 + 1) / a 0 ∈ frozenAPrinUpperAlgebra meeting firstTwo ℚ ∧
      (a 0 * a 2 + t 1) / a 1 ∈ frozenAPrinUpperAlgebra meeting firstTwo ℚ ∧
      (a 0 * a 2 + t 1 + t 0 * t 1 * a 1) / (a 0 * a 1) ∈
        frozenAPrinUpperAlgebra meeting firstTwo ℚ := by
  intro a t
  obtain ⟨φ, hφ, hmem⟩ := exists_pullback (K := ℚ) (η := meeting) (ex := firstTwo)
    (by intro i _ j; fin_cases i <;> fin_cases j <;> decide)
  have hA : ∀ i, a i ≠ 0 := fun i => coord_ne_zero _
  have hT : ∀ i, t i ≠ 0 := fun i => coord_ne_zero _
  have e0 : φ (coord ℚ 0) = t 0 * a 1 := by
    rw [hφ, Fin.prod_univ_three]
    simp [meeting, a, t]
  have e1 : φ (coord ℚ 1) = t 1 * ((a 0)⁻¹ * (a 2)⁻¹) := by
    rw [hφ, Fin.prod_univ_three]
    simp [meeting, a, t]
  have five : ∀ z ∈ fiveFunctions (φ (coord ℚ 0)) (φ (coord ℚ 1)),
      z ∈ frozenAPrinUpperAlgebra meeting firstTwo ℚ := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := exists_map_eq_of_mem_fiveFunctions φ hz
    exact (hmem f).2 (two_exchangeable_members.1 hf)
  simp only [e0, e1, fiveFunctions, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq] at five
  obtain ⟨f0, f1, f2, f3, f4⟩ := five
  have ht : ∀ i, t i ∈ frozenAPrinUpperAlgebra meeting firstTwo ℚ ∧
      (t i)⁻¹ ∈ frozenAPrinUpperAlgebra meeting firstTwo ℚ :=
    fun i => coefficient_mem meeting ℚ firstTwo i
  have h2 := frozen_variable_mem meeting ℚ (ex := firstTwo) (j := 2) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert mul_mem (mul_mem f1 (ht 1).1) h2.2 using 1
    change a 0 = _ * (a 2)⁻¹
    field_simp [hA 0, hA 2, hT 1]
  · convert mul_mem f0 (ht 0).2 using 1
    field_simp [hT 0]
  · convert mul_mem (mul_mem f4 (ht 1).2) h2.1 using 1
    change _ = _ * a 2
    field_simp [hA 0, hA 2, hT 1]
    ring
  · convert mul_mem (mul_mem f2 (ht 0).1) (ht 1).1 using 1
    field_simp [hA 0, hA 1, hA 2, hT 0, hT 1]
  · convert mul_mem (mul_mem f3 (ht 0).1) h2.1 using 1
    change _ = _ * a 2
    field_simp [hA 0, hA 1, hA 2, hT 0, hT 1]

/-- With the arrow from the frozen `1` to `0` the function `(1 + X 0) / (X 0 * X 1)` is regular:
along a run the matrix changes its sign at every step. -/
theorem reversed_mem_frozenX :
    (1 + coord ℚ (0 : Fin 2)) * ((coord ℚ (0 : Fin 2))⁻¹ * (coord ℚ (1 : Fin 2))⁻¹) ∈
      frozenXUpperAlgebra (-typeATwo) firstOnly ℚ := by
  set x := coord ℚ (σ := Fin 2)
  have h0 : x 0 ≠ 0 := coord_ne_zero 0
  have h1 : x 0 + 1 ≠ 0 := coord_add_one_ne_zero 0
  -- the seeds are the first one and the one after the mutation at `0`
  set w : Fin 2 → FractionRing (MvPolynomial (Fin 2) ℚ) :=
    ![(x 0)⁻¹, x 0 * x 1 / (x 0 + 1)] with hw
  have e1 : xMutationValue (-typeATwo) 0 x = w := by
    funext i
    fin_cases i <;> simp [xMutationValue, typeATwo, hw]
    field_simp
  have e2 : xMutationValue typeATwo 0 w = x := by
    funext i
    fin_cases i <;> simp [xMutationValue, typeATwo, hw]
    field_simp
  have main : ∀ ks : List firstOnly,
      (xMutationRun (-typeATwo) (ks.map Subtype.val) x = x ∨
        xMutationRun (-typeATwo) (ks.map Subtype.val) x = w) ∧
      (xMutationRun typeATwo (ks.map Subtype.val) w = x ∨
        xMutationRun typeATwo (ks.map Subtype.val) w = w) := by
    intro ks
    induction ks with
    | nil => exact ⟨Or.inl rfl, Or.inr rfl⟩
    | cons i ks ih =>
      rw [List.map_cons, Finset.mem_singleton.1 i.2, xMutationRun, xMutationRun,
        mutation_typeATwo.1, mutation_typeATwo.2, e1, e2]
      exact ⟨ih.2, ih.1⟩
  refine Algebra.mem_iInf.2 fun ks => ?_
  dsimp only
  have hy : ∀ (y : Fin 2 → FractionRing (MvPolynomial (Fin 2) ℚ)) i,
      y i ∈ Algebra.adjoin ℚ (Set.range y ∪ Set.range fun j => (y j)⁻¹) ∧
        (y i)⁻¹ ∈ Algebra.adjoin ℚ (Set.range y ∪ Set.range fun j => (y j)⁻¹) := fun y i =>
    ⟨Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  rcases (main ks).1 with e | e <;> rw [e]
  · exact mul_mem (add_mem (one_mem _) (hy x 0).1) (mul_mem (hy x 0).2 (hy x 1).2)
  · have ew : (1 + x 0) * ((x 0)⁻¹ * (x 1)⁻¹) = (w 1)⁻¹ := by
      simp [hw]
      field_simp
      ring
    exact ew ▸ (hy w 1).2

end GarsideBaxter.FrozenUpperAlgebrasSanity

end
