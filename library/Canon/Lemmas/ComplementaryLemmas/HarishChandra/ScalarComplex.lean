/-
An acyclic complex on which the scalars and a contraction act.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.TrivialExtension
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.Linear

/-!
# The alternating complex

The complex `⋯ → M → M → M → ⋯` whose differentials are in turn the identity and zero is acyclic:
the cochain of degree `-1` that is in turn the identity and zero has the identity as boundary, and
its square is zero. With the scalars it gives examples of complexes on which a Lie algebra acts
through contractions.

## Main definitions

All names are in `ComplementaryLemmas.ScalarComplex`.

* `alternating`, `contraction`: the complex, and the cochain of degree `-1`.
* `scalars`: the action of the scalars on a complex of vector spaces.
* `characterAct`, `characterContraction`: the action and the contractions that belong to a
  character of a Lie algebra.
* `centralOne`: the central element `(0, 1)` of a trivial central extension `𝔤 × k`.
-/

noncomputable section

open CategoryTheory CochainComplex.HomComplex

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.ScalarComplex

section Alternating

variable {A : Type*} [Category A] [Preadditive A] (M : A)

/-- The complex with `M` in all degrees whose differentials out of the odd degrees are the
identity and out of the even degrees zero. -/
def alternating : CochainComplex A ℤ where
  X _ := M
  d i j := if i + 1 = j ∧ Odd i then 𝟙 M else 0
  shape i j h := if_neg fun h' => h h'.1
  d_comp_d' i j l hij _ := by
    by_cases hi : Odd i
    · have hj : ¬ (j + 1 = l ∧ Odd j) := fun h => by
        have h2 := hi.add_one
        rw [show i + 1 = j from hij, ← Int.not_odd_iff_even] at h2
        exact h2 h.2
      exact (congrArg _ (if_neg hj)).trans Limits.comp_zero
    · exact (congrArg (· ≫ _) (if_neg fun h => hi h.2)).trans Limits.zero_comp

/-- The cochain of degree `-1` that is the identity on the even degrees and zero on the odd ones. -/
def contraction : Cochain (alternating M) (alternating M) (-1) :=
  Cochain.mk fun p _ _ => if Even p then 𝟙 M else 0

theorem contraction_v (p q : ℤ) (h : p + -1 = q) :
    (contraction M).v p q h = if Even p then 𝟙 M else 0 := rfl

/-- The boundary of the contraction is the identity. -/
theorem δ_contraction : δ (-1) 0 (contraction M) = Cochain.ofHom (𝟙 (alternating M)) := by
  ext p
  rw [δ_v (-1) 0 (by norm_num) _ p p (add_zero p) (p - 1) (p + 1) rfl rfl, Cochain.ofHom_v,
    contraction_v, contraction_v, Int.negOnePow_zero, one_smul]
  change (if Even p then 𝟙 M else 0) ≫ (if p - 1 + 1 = p ∧ Odd (p - 1) then 𝟙 M else 0) +
    (if p + 1 = p + 1 ∧ Odd p then 𝟙 M else 0) ≫ (if Even (p + 1) then 𝟙 M else 0) = 𝟙 M
  by_cases hp : Even p
  · rw [if_pos hp, if_pos ⟨sub_add_cancel p 1, hp.sub_odd odd_one⟩, Category.id_comp,
      if_neg fun h => Int.not_odd_iff_even.2 hp h.2, Limits.zero_comp, add_zero]
  · have hp' := Int.not_even_iff_odd.1 hp
    rw [if_neg hp, Limits.zero_comp, if_pos ⟨rfl, hp'⟩, if_pos hp'.add_one, Category.id_comp,
      zero_add]

/-- The square of the contraction is zero. -/
theorem contraction_comp_contraction : (contraction M).comp (contraction M)
    (show (-1 : ℤ) + -1 = -2 by norm_num) = 0 := by
  ext p q h
  rw [Cochain.comp_v _ _ _ p (p - 1) q rfl (by omega), contraction_v, contraction_v]
  change (if Even p then 𝟙 M else 0) ≫ (if Even (p - 1) then 𝟙 M else 0) = 0
  by_cases hp : Even p
  · rw [if_neg (Int.not_even_iff_odd.2 (hp.sub_odd odd_one)), Limits.comp_zero]
  · rw [if_neg hp, Limits.zero_comp]

end Alternating

section Scalars

universe u w

variable {k : Type u} [Field k]

/-- The action of the scalars on a complex of vector spaces. -/
abbrev scalars (X : CochainComplex (ModuleCat.{w} k) ℤ) : k →ₐ[k] End X := Algebra.ofId k (End X)

variable {X : CochainComplex (ModuleCat.{w} k) ℤ}

/-- Scalars commute. -/
theorem scalars_mul_scalars (c d : k) : scalars X c * scalars X d = scalars X d * scalars X c :=
  Algebra.commutes _ _

/-- The scalar `c` acts by `c` in each degree. -/
theorem scalars_f (c : k) (n : ℤ) : (scalars X c : X ⟶ X).f n = c • 𝟙 (X.X n) := by
  have h : scalars X c = c • 𝟙 X := Algebra.algebraMap_eq_smul_one c
  rw [h]
  rfl

/-- A cochain followed by the scalar `c`. -/
theorem comp_scalars (z : Cochain X X (-1)) (c : k) :
    z.comp (Cochain.ofHom (scalars X c)) (add_zero _) = c • z := by
  ext p q h : 3
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, scalars_f, Linear.comp_smul, Category.comp_id]
  rfl

/-- The scalar `c` followed by a cochain. -/
theorem scalars_comp (z : Cochain X X (-1)) (c : k) :
    (Cochain.ofHom (scalars X c)).comp z (zero_add _) = c • z := by
  ext p q h : 3
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, scalars_f, Linear.smul_comp, Category.id_comp]
  rfl

/-- Scalars commute with cochains of degree `-1`. -/
theorem comp_scalars_eq (z : Cochain X X (-1)) (c : k) :
    z.comp (Cochain.ofHom (scalars X c)) (add_zero _) =
      (Cochain.ofHom (scalars X c)).comp z (zero_add _) :=
  (comp_scalars z c).trans (scalars_comp z c).symm

end Scalars

section Character

universe u w

variable {k : Type u} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L] (χ : L →ₗ⁅k⁆ k)

/-- A Lie algebra acts on a complex of vector spaces through a character. -/
def characterAct (X : CochainComplex (ModuleCat.{w} k) ℤ) : L →ₗ⁅k⁆ End X :=
  (scalars X).toLieHom.comp χ

variable (M : ModuleCat.{w} k)

/-- The contractions that belong to a character: its multiples of the contraction. -/
def characterContraction : L →ₗ[k] Cochain (alternating M) (alternating M) (-1) :=
  (χ : L →ₗ[k] k).smulRight (contraction M)

/-- The boundary of the contraction by `ξ` is the action of `ξ`. -/
theorem δ_characterContraction (ξ : L) : δ (-1) 0 (characterContraction χ M ξ) =
    Cochain.ofHom (characterAct χ (alternating M) ξ) := by
  change δ (-1) 0 (χ ξ • contraction M) = Cochain.ofHom (scalars (alternating M) (χ ξ))
  rw [δ_smul, δ_contraction]
  ext p : 1
  exact (scalars_f _ p).symm

/-- The contractions anticommute. -/
theorem characterContraction_comm (ξ η : L) :
    (characterContraction χ M ξ).comp (characterContraction χ M η)
        (show (-1 : ℤ) + -1 = -2 by norm_num) +
      (characterContraction χ M η).comp (characterContraction χ M ξ)
        (show (-1 : ℤ) + -1 = -2 by norm_num) = 0 := by
  change (χ ξ • contraction M).comp (χ η • contraction M) _ +
    (χ η • contraction M).comp (χ ξ • contraction M) _ = 0
  simp only [Cochain.smul_comp, Cochain.comp_smul, contraction_comp_contraction, smul_zero,
    add_zero]

/-- The contraction by a commutator is zero. -/
theorem characterContraction_lie (ξ η : L) : characterContraction χ M ⁅ξ, η⁆ = 0 := by
  change χ ⁅ξ, η⁆ • contraction M = 0
  rw [LieHom.map_lie, Ring.lie_def, mul_comm, sub_self, zero_smul]

end Character

/-- The central element `(0, 1)` of the trivial central extension `𝔤 × k`. -/
def centralOne (k g : Type*) [Field k] [LieRing g] [LieAlgebra k g] : LieAlgebra.center k (g × k) :=
  ⟨(0, 1), (LieModule.mem_maxTrivSubmodule _ _ _ _).2 fun x ↦
    Prod.ext (lie_zero _) ((Ring.lie_def x.2 1).trans (by rw [mul_comm, sub_self]; rfl))⟩

end ComplementaryLemmas.ScalarComplex
