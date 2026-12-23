/-
The decomposition of a module into ℓ-weight spaces, for all families of eigenvalues.
-/
import Canon.Lemmas.QuantumAffine.CategoryO.RestrictCharacter
import Canon.Lemmas.QuantumAffine.LWeightSpace

/-!
# ℓ-weight spaces for all families of numbers

In the sources the ℓ-weight spaces `V_γ` of a module belong to families `γ = (γ^±_{i,±n})` of
complex numbers, and a theorem says that a family with `V_γ ≠ 0` consists of the eigenvalues of a
monomial `m_γ`. The library has the spaces of monomials only.

## Main definitions

* `Checks.QuantumAffine.familySpace`: the space `V_γ` of a family of numbers.

## Main results

* `Checks.QuantumAffine.lWeightSpace_eq_familySpace`: the spaces of the library.
* `Checks.QuantumAffine.existsUnique_monomial`: a family with `V_γ ≠ 0` belongs to one monomial.
* `Checks.QuantumAffine.isInternal_lWeightSpace`: the module is the direct sum of its ℓ-weight
  spaces.
* `Checks.QuantumAffine.qCharacter_eq_finsum`: the q-character is the sum of the `dim V_γ · m_γ`
  over all families.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine

namespace Checks.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

variable (C q V) in
/-- The space `V_γ` of a family `γ` of numbers: the vectors killed by one power of all the
`φ^±_{i,±n} - γ^±_{i,±n}`. -/
def familySpace (γ : ℤˣ → I → ℕ → ℂ) : Submodule ℂ V where
  carrier := {v | ∃ p : ℕ, ∀ (s : ℤˣ) (i : I) (n : ℕ),
    ((Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n)) - γ s i n • 1) ^ p) v = 0}
  zero_mem' := ⟨0, fun s i n => by simp⟩
  add_mem' := by
    rintro v w ⟨p, hp⟩ ⟨p', hp'⟩
    refine ⟨max p p', fun s i n => ?_⟩
    rw [map_add, End.pow_map_zero_of_le (le_max_left p p') (hp s i n),
      End.pow_map_zero_of_le (le_max_right p p') (hp' s i n), add_zero]
  smul_mem' := by
    rintro a v ⟨p, hp⟩
    exact ⟨p, fun s i n => by rw [map_smul, hp, smul_zero]⟩

/-- The ℓ-weight space of a monomial is the space of its eigenvalues. -/
theorem lWeightSpace_eq_familySpace (m : I × ℂˣ →₀ ℤ) :
    lWeightSpace C q V m = familySpace C q V (lWeightEigenvalue C q m) := by
  ext v
  exact mem_lWeightSpace (C := C) (q := q) (V := V)

open _root_.QuantumAffine in
/-- The eigenvalues of a monomial, indexed by the sign, are those of the action. -/
theorem monomialEigen_eq (m : I × ℂˣ →₀ ℤ) : monomialEigen C.d q m =
    Sum.elim (fun x => lWeightEigenvalue C q m 1 x.1 x.2)
      fun x => lWeightEigenvalue C q m (-1) x.1 x.2 := by
  ext (⟨i, n⟩ | ⟨i, n⟩) <;> simp [monomialEigen, lWeightEigenvalue] <;> rfl

open _root_.QuantumAffine in
/-- Distinct monomials have distinct eigenvalues. -/
theorem lWeightEigenvalue_injective (hq : ¬ IsOfFinOrder q) :
    Function.Injective (lWeightEigenvalue C q : (I × ℂˣ →₀ ℤ) → ℤˣ → I → ℕ → ℂ) := fun m m' h =>
  monomialEigen_injective C.d_pos hq (by rw [monomialEigen_eq, monomialEigen_eq, h])

variable [FiniteDimensional ℂ V] (hq : ¬ IsOfFinOrder q) (h1 : IsTypeOne C q V)
include hq h1

/-- The space of a family is the joint generalised eigenspace of the action. -/
theorem familySpace_eq_lSpace (γ : ℤˣ → I → ℕ → ℂ) : familySpace C q V γ =
    (loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).lSpace
      (Sum.elim (fun x => γ 1 x.1 x.2) fun x => γ (-1) x.1 x.2) := by
  ext v
  refine Iff.trans ⟨?_, fun h => ?_⟩ (Submodule.mem_iInf _).symm
  · rintro ⟨p, hp⟩ (⟨i, n⟩ | ⟨i, n⟩)
    exacts [(End.mem_maxGenEigenspace ..).2 ⟨p, hp 1 i n⟩,
      (End.mem_maxGenEigenspace ..).2 ⟨p, hp (-1) i n⟩]
  · refine ⟨finrank ℂ V, fun s i n => ?_⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · have := h (.inl (i, n))
      rw [End.maxGenEigenspace_eq_genEigenspace_finrank] at this
      exact End.mem_genEigenspace_nat.1 this
    · have := h (.inr (i, n))
      rw [End.maxGenEigenspace_eq_genEigenspace_finrank] at this
      exact End.mem_genEigenspace_nat.1 this

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
include hC

open _root_.QuantumAffine in
/-- **A family with `V_γ ≠ 0` belongs to one monomial**, on a finite-dimensional module of
type 1. -/
theorem existsUnique_monomial {γ : ℤˣ → I → ℕ → ℂ} (hγ : familySpace C q V γ ≠ ⊥) :
    ∃! m, lWeightEigenvalue C q m = γ := by
  refine existsUnique_of_exists_of_unique ?_ fun m m' h h' =>
    lWeightEigenvalue_injective hq (h.trans h'.symm)
  rw [familySpace_eq_lSpace hq h1] at hγ
  obtain ⟨m, hm⟩ := exists_monomial hC hC.shortStrings h1 hq hγ
  rw [monomialEigen_eq] at hm
  refine ⟨m, ?_⟩
  ext s i n
  rcases Int.units_eq_one_or s with rfl | rfl
  exacts [(congrFun hm (.inl (i, n))).symm, (congrFun hm (.inr (i, n))).symm]

open _root_.QuantumAffine in
/-- **The decomposition**: a finite-dimensional module of type 1 is the direct sum of its ℓ-weight
spaces. -/
theorem isInternal_lWeightSpace : DirectSum.IsInternal (lWeightSpace C q V) := by
  set A := loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)
  have h : lWeightSpace C q V = A.lSpace ∘ monomialEigen C.d q :=
    funext fun m => lWeightSpace_eq_lSpace h1.1 (qPow_sub_inv_ne_zero hq) m
  refine h ▸ DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (A.iSupIndep_lSpace.comp (monomialEigen_injective C.d_pos hq)) ?_
  refine eq_top_iff.2 (A.iSup_lSpace.ge.trans (iSup_le fun p => ?_))
  by_cases hp : A.lSpace p = ⊥
  · exact hp.le.trans bot_le
  · obtain ⟨m, rfl⟩ := exists_monomial hC hC.shortStrings h1 hq hp
    exact le_iSup (A.lSpace ∘ monomialEigen C.d q) m

/-- **The q-character** is the sum of the `dim V_γ · m_γ` over all families `γ`, where `m_γ` is the
monomial of the family. -/
theorem qCharacter_eq_finsum {mon : (ℤˣ → I → ℕ → ℂ) → I × ℂˣ →₀ ℤ}
    (hmon : ∀ m, mon (lWeightEigenvalue C q m) = m) : qCharacter C q V =
      ∑ᶠ γ, AddMonoidAlgebra.single (mon γ) (finrank ℂ (familySpace C q V γ) : ℤ) := by
  set f : (ℤˣ → I → ℕ → ℂ) → QCharacterRing I := fun γ =>
    AddMonoidAlgebra.single (mon γ) (finrank ℂ (familySpace C q V γ) : ℤ)
  have h : ∑ᶠ γ, f γ = ∑ᶠ m, f (lWeightEigenvalue C q m) := by
    rw [← finsum_mem_univ f, ← finsum_mem_range (lWeightEigenvalue_injective hq)]
    refine finsum_mem_inter_support_eq' f _ _ fun γ hγ => (iff_true_left trivial).2 ?_
    by_contra hm
    refine hγ ?_
    have : familySpace C q V γ = ⊥ :=
      by_contra fun h => hm (existsUnique_monomial hq h1 hC h).exists
    simp [f, this]
  rw [h, qCharacter]
  exact finsum_congr fun m => by simp only [f]; rw [hmon, lWeightSpace_eq_familySpace]

end Checks.QuantumAffine
