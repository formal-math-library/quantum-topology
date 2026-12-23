import Canon.Lemmas.ComplementaryLemmas.GmWeights.Basic
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Gradings by the weights of blocks

Let `e i`, for `i` in a finite set, be orthogonal idempotents of a ring with sum one, and let `w i`
be integers. The elements `r` whose blocks `e i * r * e j` vanish unless `w i - w j = n` are the part
of degree `n` of a grading of the ring. The endomorphisms of a sum of `𝔾ₘ`-equivariant sheaves `E i`
are graded in this way if every morphism from `E i` to `E j` has weight `w j - w i`.

## Main definitions

* `ComplementaryLemmas.blockWeight`: the elements of a given degree.
* `ComplementaryLemmas.blockGradedRing`: the grading.
* `ComplementaryLemmas.SheafEquivariance.gradedRingOfWeights`: sums of equivariant sheaves.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

noncomputable section

namespace ComplementaryLemmas

section Idempotents

variable {R : Type*} [Ring R] {κ : Type*} (e : κ → R) (w : κ → ℤ)

/-- The elements of degree `n`: their blocks `e i * r * e j` vanish unless `w i - w j = n`. -/
def blockWeight (n : ℤ) : AddSubgroup R where
  carrier := {r | ∀ i j, w i - w j ≠ n → e i * r * e j = 0}
  add_mem' {a b} ha hb i j h := by rw [mul_add, add_mul, ha i j h, hb i j h, add_zero]
  zero_mem' i j _ := by rw [mul_zero, zero_mul]
  neg_mem' {a} ha i j h := by rw [mul_neg, neg_mul, ha i j h, neg_zero]

variable [DecidableEq κ] {e} (he : ∀ i j, e i * e j = if i = j then e i else 0)
include he

/-- The blocks are homogeneous. -/
theorem block_mem_blockWeight (r : R) (i j : κ) :
    e i * r * e j ∈ blockWeight e w (w i - w j) := fun k l h => by
  have h₁ : e k * (e i * r * e j) * e l = (e k * e i) * r * (e j * e l) := by noncomm_ring
  rw [h₁, he k i, he j l]
  by_cases hki : k = i
  · by_cases hjl : j = l
    · subst hki hjl
      exact absurd rfl h
    · rw [if_neg hjl, mul_zero]
  · rw [if_neg hki, zero_mul, zero_mul]

variable [Fintype κ] (hsum : ∑ i, e i = 1)
include hsum

omit [DecidableEq κ] he in
/-- An element is the sum of its blocks. -/
theorem sum_blocks (r : R) : ∑ i, ∑ j, e i * r * e j = r := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]

/-- The degrees add up under multiplication. -/
theorem mul_mem_blockWeight {m n : ℤ} {a b : R} (ha : a ∈ blockWeight e w m)
    (hb : b ∈ blockWeight e w n) : a * b ∈ blockWeight e w (m + n) := fun i j h => by
  have key : e i * (a * b) * e j = ∑ k, (e i * a * e k) * (e k * b * e j) := by
    have h₁ (k : κ) : (e i * a * e k) * (e k * b * e j) = e i * a * e k * b * e j := by
      rw [show e i * a * e k * (e k * b * e j) = e i * a * (e k * e k) * b * e j by noncomm_ring,
        he k k, if_pos rfl]
    simp_rw [h₁, ← Finset.sum_mul, ← Finset.mul_sum, hsum]
    noncomm_ring
  rw [key]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : w i - w k = m
  · have h₂ : w k - w j ≠ n := fun h' => h (by omega)
    rw [hb k j h₂, mul_zero]
  · rw [ha i k hk, zero_mul]

/-- The grading of a ring by the weights of the blocks of orthogonal idempotents with sum one. -/
abbrev blockGradedRing : GradedRing (blockWeight e w) where
  one_mem i j h := by
    rw [mul_one, he i j]
    by_cases hij : i = j
    · subst hij
      exact absurd (sub_self _) h
    · rw [if_neg hij]
  mul_mem _ _ _ _ ha hb := mul_mem_blockWeight w he hsum ha hb
  decompose' r := ∑ p : κ × κ, DirectSum.of (fun n => blockWeight e w n) (w p.1 - w p.2)
    ⟨e p.1 * r * e p.2, block_mem_blockWeight w he r p.1 p.2⟩
  left_inv r := by
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    rw [Fintype.sum_prod_type]
    exact sum_blocks hsum r
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      simp only [map_zero, mul_zero, zero_mul]
      exact Finset.sum_eq_zero fun _ _ => by
        rw [show (⟨0, _⟩ : blockWeight e w _) = 0 from rfl, map_zero]
    | of n y =>
      ext m
      beta_reduce
      rw [DirectSum.coeAddMonoidHom_of, DirectSum.sum_apply, AddSubgroup.val_finsetSum,
        DirectSum.coe_of_apply]
      simp_rw [DirectSum.coe_of_apply]
      by_cases hnm : n = m
      · subst hnm
        rw [if_pos rfl, Fintype.sum_prod_type]
        conv_rhs => rw [← sum_blocks hsum (y : R)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · rfl
        · exact (y.2 i j hij).symm
      · rw [if_neg hnm]
        refine Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hp
        · exact y.2 p.1 p.2 (fun h => hnm (h.symm.trans hp))
        · rfl
    | add x y hx hy =>
      beta_reduce at hx hy ⊢
      conv_rhs => rw [← hx, ← hy]
      rw [← Finset.sum_add_distrib, map_add]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← map_add (DirectSum.of (fun n => blockWeight e w n) (w p.1 - w p.2))]
      congr 1
      apply Subtype.ext
      show e p.1 * ((_ : R) + _) * e p.2 = e p.1 * _ * e p.2 + e p.1 * _ * e p.2
      rw [mul_add, add_mul]

end Idempotents

section Sum

variable {C : Type*} [Category* C] [Preadditive C] {I : Type*} [DecidableEq I] (E : I → C)
  [HasCoproduct E]

/-- The projection of a sum to a summand. -/
def sumProj (i : I) : ∐ E ⟶ E i :=
  Sigma.desc (Pi.single i (𝟙 (E i)))

/-- The inclusion of a summand followed by its projection is the identity. -/
theorem ι_sumProj_self (i : I) : Sigma.ι E i ≫ sumProj E i = 𝟙 (E i) := by
  rw [sumProj, Sigma.ι_desc, Pi.single_eq_same]

/-- The inclusion of a summand followed by the projection to another one is zero. -/
theorem ι_sumProj_ne {i j : I} (h : i ≠ j) : Sigma.ι E i ≫ sumProj E j = 0 := by
  rw [sumProj, Sigma.ι_desc, Pi.single_eq_of_ne h]

/-- The idempotent of the endomorphism ring of a sum that projects to a summand. -/
def sumIdem (i : I) : End (∐ E) :=
  sumProj E i ≫ Sigma.ι E i

/-- The idempotents of the summands are orthogonal. -/
theorem sumIdem_mul (i j : I) : sumIdem E i * sumIdem E j = if i = j then sumIdem E i else 0 := by
  change (sumProj E j ≫ Sigma.ι E j) ≫ sumProj E i ≫ Sigma.ι E i = _
  split_ifs with h
  · subst h
    rw [Category.assoc, reassoc_of% ι_sumProj_self E i]
    rfl
  · rw [Category.assoc, ← Category.assoc (Sigma.ι E j), ι_sumProj_ne E (Ne.symm h), zero_comp,
      comp_zero]

/-- The idempotents of the summands of a finite sum have sum one. -/
theorem sum_sumIdem [Fintype I] : ∑ i, sumIdem E i = 1 := by
  change _ = 𝟙 (∐ E)
  refine Sigma.hom_ext _ _ fun a => ?_
  rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single a]
  · rw [sumIdem, ← Category.assoc, ι_sumProj_self, Category.id_comp]
  · intro b _ hb
    rw [sumIdem, ← Category.assoc, ι_sumProj_ne E (Ne.symm hb), zero_comp]
  · exact fun h => absurd (Finset.mem_univ a) h

/-- A block of an endomorphism of a sum vanishes with the morphism of summands. -/
theorem sumIdem_mul_mul_eq_zero_iff (f : End (∐ E)) (i j : I) :
    sumIdem E i * f * sumIdem E j = 0 ↔ Sigma.ι E j ≫ f ≫ sumProj E i = 0 := by
  change (sumProj E j ≫ Sigma.ι E j) ≫ f ≫ sumProj E i ≫ Sigma.ι E i = 0 ↔ _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ := congrArg (fun g => Sigma.ι E j ≫ g ≫ sumProj E i) h
    simpa only [Category.assoc, reassoc_of% ι_sumProj_self E j, ι_sumProj_self E i,
      Category.comp_id, zero_comp, comp_zero] using h₁
  · have h₁ : (sumProj E j ≫ Sigma.ι E j) ≫ f ≫ sumProj E i ≫ Sigma.ι E i =
        sumProj E j ≫ (Sigma.ι E j ≫ f ≫ sumProj E i) ≫ Sigma.ι E i := by
      simp only [Category.assoc]
    rw [h₁, h, zero_comp, comp_zero]

end Sum

section Sheaves

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  [ModObj (multiplicativeGroup k) X] {I : Type u} [DecidableEq I] [Fintype I]
  {E : I → X.left.Modules}

/-- The endomorphisms of a finite sum of `𝔾ₘ`-equivariant sheaves are graded if every morphism
from `E i` to `E j` has weight `w j - w i` and no other. -/
abbrev SheafEquivariance.gradedRingOfWeights
    (φ : ∀ i, SheafEquivariance (multiplicativeGroup k) X (E i)) (w : I → ℤ)
    (hw : ∀ (i j : I) (n : ℤ) (f : E i ⟶ E j),
      f ∈ (φ i).weight (φ j) n ↔ (w j - w i ≠ n → f = 0)) :
    GradedRing (SheafEquivariance.endWeight φ) :=
  have h : blockWeight (sumIdem E) w = SheafEquivariance.endWeight φ := funext fun n =>
    AddSubgroup.ext fun f => by
      refine ⟨fun hf i j => (hw i j n _).2 fun hij => ?_, fun hf i j hij => ?_⟩
      · exact (sumIdem_mul_mul_eq_zero_iff E f j i).1 (hf j i hij)
      · exact (sumIdem_mul_mul_eq_zero_iff E f i j).2 ((hw j i n _).1 (hf j i) hij)
  h ▸ blockGradedRing w (sumIdem_mul E) (sum_sumIdem E)

end Sheaves

end ComplementaryLemmas
