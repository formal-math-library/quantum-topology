import Canon.Lemmas.Bimod.BosonGrading
import Canon.Lemmas.Bimod.ExactModule
import Canon.Lemmas.Bimod.SolvableGrading
import Canon.Lemmas.Bimod.Transitivity
import Canon.Lemmas.Bimod.Trivial
import Canon.Lemmas.DrinfeldCenter.Boson
import Canon.Lemmas.DrinfeldCenter.GradingOfCharacter
import Canon.Lemmas.NumberTheory.PrimePowMul
import Canon.Lemmas.TensorCat.CyclicallyNilpotentEquivalence
import Canon.Lemmas.TensorCat.FPdimCatIntegral
import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.PrimeCyclicChain
import Canon.Lemmas.TensorCat.SmallModel
import Canon.Lemmas.TensorCat.SmallModuleCategory
import Canon.Lemmas.TensorCat.WeaklyIntegralGrading
import Canon.TensorCat.Solvable

/-!
# Fusion categories of dimension `p ^ r * q ^ s` have a solvable algebra

A fusion category `C` has a solvable algebra (`TensorCat.HasSolvableAlgebra`) when the
bimodules over some special Frobenius algebra of `C` form a cyclically nilpotent fusion
category.  This file proves, by induction on `r + s`, that every fusion category of
Frobenius–Perron dimension `p ^ r * q ^ s` over an algebraically closed field of characteristic
zero has one, and that a fusion category with a solvable algebra is solvable.

* `TensorCat.hasSolvableAlgebra_of_grading_of_forall`: the inductive step for a category with
  a faithful grading by a group of prime order.
* `TensorCat.hasSolvableAlgebra_of_FPdimCat_eq`: the induction.  A category that is not
  integral is graded by a group with two elements.  The Drinfeld centre of an integral one has
  an invertible object of prime order with trivial self-braiding; if it lies over the unit
  object the category is graded, and otherwise the bimodules over the sum of the powers of the
  object under it are graded and have the dimension of the category.
* `TensorCat.isSolvable_of_hasSolvableAlgebra`: the bimodules over a separable algebra are the
  dual category with respect to its right modules, and small models bring the universes of
  the definition of solvability.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- The inductive step: a fusion category with a faithful grading by a group of prime order
`l`, whose component of degree `1` has dimension `p ^ r * q ^ s / l`, has a solvable algebra
if all fusion categories of dimension a product of `n` primes among `p`, `q` have one. -/
theorem hasSolvableAlgebra_of_grading_of_forall (n : ℕ)
    (ih : ∀ (C : Type (max u v)) [Category.{v} C] [Preadditive C] [Linear k C]
      [MonoidalCategory C] [IsFusion k C] (p q r s : ℕ), p.Prime → q.Prime → r + s = n →
      FPdimCat k C = (p : ℝ) ^ r * (q : ℝ) ^ s → HasSolvableAlgebra k C)
    (E : Type (max u v)) [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [IsFusion k E] {G : Type} [Group G] [Finite G] (γ : Grading G E) (hγ : γ.IsFaithful)
    {l : ℕ} (hl : l.Prime) (hG : Nat.card G = l)
    [IsFusion k (γ.component 1).FullSubcategory] (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hn : r + s = n + 1)
    (hdim : (l : ℝ) * FPdimCat k (γ.component 1).FullSubcategory = (p : ℝ) ^ r * (q : ℝ) ^ s) :
    HasSolvableAlgebra k E := by
  obtain ⟨r', s', hrs, hN⟩ :=
    exists_prime_pow_mul_prime_pow_of_prime_mul_eq (isIntegral_FPdimCat k) hl hp hq hdim
  have : Fact l.Prime := ⟨hl⟩
  have : IsCyclic G := isCyclic_of_prime_card hG
  exact HasSolvableAlgebra.of_grading k γ hγ
    (ih (γ.component 1).FullSubcategory p q r' s' hp hq (by omega) hN)

/-- Every fusion category of Frobenius–Perron dimension `p ^ r * q ^ s`, for primes `p` and
`q`, over an algebraically closed field of characteristic zero has a solvable algebra. -/
theorem hasSolvableAlgebra_of_FPdimCat_eq (n : ℕ) :
    ∀ (C : Type (max u v)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [IsFusion k C] (p q r s : ℕ), p.Prime → q.Prime → r + s = n →
      FPdimCat k C = (p : ℝ) ^ r * (q : ℝ) ^ s → HasSolvableAlgebra k C := by
  induction n with
  | zero =>
    intro C _ _ _ _ _ p q r s hp hq hn h
    obtain rfl : r = 0 := by omega
    obtain rfl : s = 0 := by omega
    have h1 : FPdimCat k C = 1 := by simpa using h
    have hadd := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    have hlin := IsMultitensor.monoidalLinear (k := k) (C := C)
    have hco := IsMultitensor.hasCoequalizers k C
    have hL := IsMultitensor.preservesColimits_tensorLeft k (C := C)
    have hR := IsMultitensor.preservesColimits_tensorRight k (C := C)
    have hfrob : IsSpecialFrobenius (Mon.trivial C).X :=
      isSpecialFrobenius_of_isSeparableAlgebra k _ isSeparableAlgebra_trivial
        (finrank_unit_hom_trivial k)
    exact ⟨hadd, hlin, hco, hL, hR, Mon.trivial C, hfrob,
      BimodCatB.isFusion k _ hfrob
        (BimodCatB.bijective_algebraMap_end_unit k _ (finrank_unit_hom_trivial k)),
      IsCyclicallyNilpotent.vec _ ((BimodCatB.isTensorEquivalent_trivial k).trans
        (isTensorEquivalent_fgModuleCat_of_FPdimCat_eq_one k h1))⟩
  | succ n ih =>
    intro C _ _ _ _ _ p q r s hp hq hn h
    have hadd := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    have hlin := IsMultitensor.monoidalLinear (k := k) (C := C)
    have hco := IsMultitensor.hasCoequalizers k C
    have hL := IsMultitensor.preservesColimits_tensorLeft k (C := C)
    have hR := IsMultitensor.preservesColimits_tensorRight k (C := C)
    by_cases hint : IsIntegral k C
    · obtain ⟨g, l, hl, hg, hg1, hgl, hβ⟩ :=
        DrinfeldCenter.exists_isInvertible_prime_order_braiding_eq_id k hint p q r s hp hq
          (by omega) h
      by_cases hF : Nonempty ((DrinfeldCenter.forget C).obj g ≅ 𝟙_ C)
      · -- the object lies over the unit object: the category is graded
        obtain ⟨G, _, _, γ, hγ, hG⟩ := exists_grading_of_forget_iso_unit k g l hl hg hg1 hgl hF
        have : IsFusion k (γ.component 1).FullSubcategory :=
          IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
        have hdim := Grading.card_mul_FPdimCat_component_one k γ hγ
        rw [hG, h] at hdim
        exact hasSolvableAlgebra_of_grading_of_forall k n ih C γ hγ hl hG p q r s hp hq hn hdim
      · -- otherwise the bimodules over the sum of the powers of the object are graded
        obtain ⟨A, hsep, hconn, hfus, l', hl', G, _, _, γ, hγ, hG, hFP⟩ :=
          BimodCatB.exists_grading_of_boson k g l hl hg hgl hβ (not_nonempty_iff.1 hF)
        have hfrob : IsSpecialFrobenius A.X :=
          isSpecialFrobenius_of_isSeparableAlgebra k A hsep hconn
        have : IsFusion k (γ.component 1).FullSubcategory :=
          IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
        have hdim := Grading.card_mul_FPdimCat_component_one k γ hγ
        rw [hG, hFP, h] at hdim
        exact HasSolvableAlgebra.of_bimodCat k A hfrob hfus
          (hasSolvableAlgebra_of_grading_of_forall k n ih (BimodCatB A) γ hγ hl' hG p q r s hp hq
            hn hdim)
    · -- a category that is not integral is graded by a group with two elements
      obtain ⟨G, _, _, γ, hγ, hG⟩ := exists_grading_card_two_of_not_isIntegral k
        ⟨p ^ r * q ^ s, by rw [h]; push_cast; rfl⟩ hint
      have : IsFusion k (γ.component 1).FullSubcategory :=
        IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
      have hdim := Grading.card_mul_FPdimCat_component_one k γ hγ
      rw [hG, h] at hdim
      exact hasSolvableAlgebra_of_grading_of_forall k n ih C γ hγ Nat.prime_two hG p q r s hp hq
        hn hdim

omit [IsAlgClosed k] [CharZero k] in
/-- A fusion category `C₀` with a tensor equivalent model `C`, in the universes of bimodules,
that has a solvable algebra is solvable: the bimodules over the algebra are the dual category
of `C` with respect to the right modules, and both have small models. -/
theorem isSolvable_of_hasSolvableAlgebra (C₀ : Type u) [Category.{v} C₀] [Preadditive C₀]
    [Linear k C₀] [MonoidalCategory C₀] [IsFusion k C₀] (C : Type (max u v)) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    (e : IsTensorEquivalent k C₀ C) (h : HasSolvableAlgebra k C) : IsSolvable k C₀ := by
  obtain ⟨hadd, hlin, hco, hL, hR, B, hfrob, hfus, hcyc⟩ := h
  obtain ⟨M, _, _, _, _, _, hM, hss, hfin⟩ :=
    BimodCatB.exists_isExactModuleCategory k B hfrob.isSeparableAlgebra
  obtain ⟨M₀, _, _, _, _, _, hM₀⟩ := exists_small_isExactModuleCategory k e M hss hfin
  obtain ⟨D₀, _, _, _, _, hD₀, hD₀e⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, u} k (BimodCatB B)
  exact ⟨inferInstance, D₀, inferInstance, inferInstance, inferInstance, inferInstance, hD₀,
    IsCyclicallyNilpotent.of_isTensorEquivalent k hcyc hD₀e.symm,
    ⟨inferInstance, inferInstance⟩, inferInstance,
    M₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (hD₀e.trans hM).trans hM₀⟩

end TensorCat
