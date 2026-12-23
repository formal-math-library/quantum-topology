import Canon.KTheory.Shift
import Canon.Lemmas.KTheory.GradedVectorSpace
import Canon.Lemmas.KTheory.Shift

/-!
# Tests for the action of Laurent polynomials on a split Grothendieck group

General values: `T ^ n` sends `[X]` to `[X⟦n⟧]`, a sum of monomials sends `[X]` to the class
of the direct sum of the shifts, constants act as integer multiples, and the module structure
is the action. Example: for finitely generated projective graded modules
over a principal ideal domain with the trivial grading (graded vector spaces over a field,
graded free abelian groups of finite rank), a Laurent polynomial `p` sends the class of a
module of rank `r` placed in degree `d` to a class whose component of degree `n` has rank
`p.coeff (n - d) * r`; the group is a free module of rank one with basis the class of the
ring placed in degree `0`, and `T` does not act as the identity.
-/

namespace KTheory.SplitK0.Shift.Sanity

universe v u

open CategoryTheory CategoryTheory.Limits GradedModule GradedModuleCatB LaurentPolynomial

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The monomial `T ^ n` sends the class of `X` to the class of `X⟦n⟧`. -/
theorem laurentAction_T_of (n : ℤ) (X : C) :
    laurentAction C (T n) (of X) = of (X⟦n⟧) := by
  rw [laurentAction_T]
  exact map_of _ X

/-- A product of monomials acts by the iterated shift. -/
theorem laurentAction_T_mul_T_of (m n : ℤ) (X : C) :
    laurentAction C (T m * T n) (of X) = of ((X⟦n⟧)⟦m⟧) := by
  rw [map_mul]
  change laurentAction C (T m) (laurentAction C (T n) (of X)) = _
  rw [laurentAction_T_of, laurentAction_T_of]

/-- A sum of monomials `f = ∑ i, T ^ (d i)`, a Laurent polynomial with natural coefficients,
sends the class of `X` to the class of the direct sum of the shifts `X⟦d i⟧`. -/
theorem laurentAction_sum_T_of {ι : Type} [Fintype ι] (d : ι → ℤ) (X : C) :
    laurentAction C (∑ i, T (d i)) (of X) = of (⨁ fun i => X⟦d i⟧) := by
  rw [of_biproduct, map_sum]
  exact (AddMonoidHom.finsetSum_apply _ _ _).trans
    (Finset.sum_congr rfl fun i _ => laurentAction_T_of (d i) X)

/-- An integer constant acts as the integer multiple. -/
theorem laurentAction_C_apply (k : ℤ) (x : SplitK0 C) :
    laurentAction C (LaurentPolynomial.C k) x = k • x :=
  (smul_def _ x).symm.trans (C_smul k x)

/-- The scalar multiplication of the module structure is the action. -/
theorem smul_eq_laurentAction (p : LaurentPolynomial ℤ) (x : SplitK0 C) :
    p • x = laurentAction C p x :=
  rfl

end General

section PrincipalIdealDomain

/-- A finitely generated projective module over a ring `K`, placed in one degree, is a
finitely generated projective graded module over `K` with the trivial grading: an object of
the category of the example. -/
theorem isFGProjective_concentrated_of_finite (K : Type u) [Ring K] (V : Type u)
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Module.Projective K V] (d : ℤ) :
    isFGProjective (trivialGrading K) (concentrated (K := K) V d) :=
  isFGProjective_concentrated V d

variable (K : Type u) [CommRing K] [IsDomain K] [IsPrincipalIdealRing K]

/-- On finitely generated projective graded modules over a principal ideal domain `K` with
the trivial grading (a field, the integers), a Laurent polynomial `p` sends the class of a
module `V` placed in degree `d` to a class whose component of degree `n` has rank
`p.coeff (n - d) * rank V`. -/
theorem degRank_laurentAction_of_concentrated (p : LaurentPolynomial ℤ) (n d : ℤ) (V : Type u)
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Module.Projective K V] :
    degRank K n (laurentAction (isFGProjective (trivialGrading K)).FullSubcategory p
      (of ⟨concentrated (K := K) V d, isFGProjective_concentrated V d⟩)) =
        p.coeff (n - d) * (Module.finrank K V : ℤ) := by
  refine degRank_lift_apply K (shiftHom (isFGProjective (trivialGrading K)).FullSubcategory)
    (fun a P => map_of _ P) p n fun m => ?_
  rw [degRank_of]
  by_cases hm : m = d
  · subst hm
    rw [if_pos rfl]
    exact congrArg Nat.cast (degFinrank_concentrated_self V m)
  · rw [if_neg hm]
    exact congrArg Nat.cast (degFinrank_concentrated_of_ne V hm)

/-- The class of `K` placed in degree `0` generates a free module over the Laurent
polynomials: only the zero polynomial sends it to zero. -/
theorem eq_zero_of_laurentAction_of_concentrated_eq_zero (p : LaurentPolynomial ℤ)
    (hp : laurentAction (isFGProjective (trivialGrading K)).FullSubcategory p
      (of ⟨concentrated (K := K) K 0, isFGProjective_concentrated K 0⟩) = 0) : p = 0 := by
  refine LaurentPolynomial.ext fun n => ?_
  have h1 := degRank_laurentAction_of_concentrated K p n 0 K
  rw [hp, map_zero, sub_zero, Module.finrank_self, Nat.cast_one, mul_one] at h1
  exact h1.symm

/-- The split Grothendieck group of finitely generated projective graded modules over a
principal ideal domain `K` with the trivial grading is a free module of rank one over the
Laurent polynomials, with basis the class of `K` placed in degree `0`: every class is the
image of that class under exactly one Laurent polynomial. -/
theorem existsUnique_laurentAction_of_concentrated_eq
    (x : SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory) :
    ∃! p : LaurentPolynomial ℤ,
      laurentAction (isFGProjective (trivialGrading K)).FullSubcategory p
        (of ⟨concentrated (K := K) K 0, isFGProjective_concentrated K 0⟩) = x := by
  refine existsUnique_lift_apply_eq K (shiftHom (isFGProjective (trivialGrading K)).FullSubcategory)
    (fun a P => map_of _ P) (fun m => ?_) x
  rw [degRank_of]
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl]
    exact (congrArg Nat.cast (degFinrank_concentrated_self K 0)).trans (by
      rw [Module.finrank_self, Nat.cast_one])
  · rw [if_neg hm]
    exact congrArg Nat.cast (degFinrank_concentrated_of_ne K hm)

/-- The variable does not act as the identity: the class of `K` placed in degree `0` is
moved. -/
theorem laurentAction_T_one_of_concentrated_ne :
    laurentAction (isFGProjective (trivialGrading K)).FullSubcategory (T 1)
      (of ⟨concentrated (K := K) K 0, isFGProjective_concentrated K 0⟩) ≠
        of ⟨concentrated (K := K) K 0, isFGProjective_concentrated K 0⟩ := by
  intro heq
  have h1 := degRank_laurentAction_of_concentrated K (T 1) 1 0 K
  rw [heq, degRank_of, degFinrank_concentrated_of_ne K one_ne_zero] at h1
  simp at h1

end PrincipalIdealDomain

end KTheory.SplitK0.Shift.Sanity
