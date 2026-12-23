import Canon.Lemmas.AndersonMooreVafa.DetDecomposition
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Hom spaces into a finite direct sum, and determinants of post-composition

In a `k`-linear category, an object `B` is presented as a finite direct sum of objects `S a` by
morphisms `ι a : S a ⟶ B` and `π a : B ⟶ S a` with `ι a ≫ π a = 𝟙`, `ι a ≫ π b = 0` for `a ≠ b`
and `∑ a, π a ≫ ι a = 𝟙`.  For such a presentation this file computes the dimension of
`R ⟶ B` and the determinant of post-composition with an endomorphism `w` of `B` that acts on each
summand of `R ⟶ B` by a scalar; and, when the summands are taken from a family `X : I → C` of
pairwise orthogonal objects with one-dimensional endomorphism spaces, it regroups the resulting
sums and products by the index `p : I`, with multiplicity `dim (X p ⟶ B)`.
-/

namespace AndersonMooreVafa

open CategoryTheory Module

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Hom

variable {R B : C} {J : Type*} [Fintype J] {S : J → C}

/-- For a direct sum presentation `(ι, π)` of `B` with summands `S a`,
`dim (R ⟶ B) = ∑ a, dim (R ⟶ S a)`. -/
theorem finrank_hom_eq_sum [∀ a, Module.Finite k (R ⟶ S a)]
    (ι : ∀ a, S a ⟶ B) (π : ∀ a, B ⟶ S a)
    (hιπ : ∀ a, ι a ≫ π a = 𝟙 (S a)) (hιπ' : ∀ a b, a ≠ b → ι a ≫ π b = 0)
    (hπι : ∑ a, π a ≫ ι a = 𝟙 B) :
    finrank k (R ⟶ B) = ∑ a, finrank k (R ⟶ S a) := by
  refine finrank_eq_sum_of_decomposition (fun a => Linear.rightComp k R (π a))
    (fun a => Linear.rightComp k R (ι a)) ?_ ?_ ?_
  · intro a
    ext g
    simp [hιπ a]
  · intro a b hab
    ext g
    simp [hιπ' a b hab]
  · ext g
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      Linear.rightComp_apply, Category.assoc, LinearMap.id_coe, id_eq]
    rw [← Preadditive.comp_sum, hπι, Category.comp_id]

/-- For a direct sum presentation `(ι, π)` of `B` with summands `S a`, if post-composition with
`w : B ⟶ B` multiplies every morphism `R ⟶ B` that factors through `ι a` by the scalar `c a`,
then the determinant of post-composition with `w` on `R ⟶ B` is `∏ a, c a ^ dim (R ⟶ S a)`. -/
theorem det_rightComp_eq_prod_pow [∀ a, Module.Finite k (R ⟶ S a)]
    (ι : ∀ a, S a ⟶ B) (π : ∀ a, B ⟶ S a)
    (hιπ : ∀ a, ι a ≫ π a = 𝟙 (S a)) (hιπ' : ∀ a b, a ≠ b → ι a ≫ π b = 0)
    (hπι : ∑ a, π a ≫ ι a = 𝟙 B) (w : B ⟶ B) (c : J → k)
    (hw : ∀ a (g : R ⟶ S a), g ≫ ι a ≫ w = c a • (g ≫ ι a)) :
    LinearMap.det (Linear.rightComp k R w) = ∏ a, c a ^ finrank k (R ⟶ S a) := by
  refine det_eq_prod_pow_of_decomposition (fun a => Linear.rightComp k R (π a))
    (fun a => Linear.rightComp k R (ι a)) ?_ ?_ ?_ _ c ?_
  · intro a
    ext g
    simp [hιπ a]
  · intro a b hab
    ext g
    simp [hιπ' a b hab]
  · ext g
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      Linear.rightComp_apply, Category.assoc, LinearMap.id_coe, id_eq]
    rw [← Preadditive.comp_sum, hπι, Category.comp_id]
  · intro a
    ext g
    simpa using hw a g

/-- Post-composition with a composite is the composite of the post-compositions, so its
determinant is the product of the two determinants. -/
theorem det_rightComp_comp {B : C} (R : C) (u v : B ⟶ B) :
    LinearMap.det (Linear.rightComp k R (u ≫ v))
      = LinearMap.det (Linear.rightComp k R u) * LinearMap.det (Linear.rightComp k R v) := by
  have h : Linear.rightComp k R (u ≫ v) = Linear.rightComp k R v ∘ₗ Linear.rightComp k R u := by
    ext g
    simp
  rw [h, LinearMap.det_comp, mul_comm]

/-- Conjugating an endomorphism by an isomorphism does not change the determinant of
post-composition with it. -/
theorem det_rightComp_conj {B B' : C} (R : C) (φ : B ≅ B') (w : B ⟶ B) :
    LinearMap.det (Linear.rightComp k R (φ.inv ≫ w ≫ φ.hom))
      = LinearMap.det (Linear.rightComp k R w) := by
  rw [← LinearMap.det_conj (Linear.rightComp k R w) (Linear.homCongr k (Iso.refl R) φ)]
  congr 1
  ext g
  simp [Linear.homCongr]

/-- Isomorphic targets give Hom spaces of the same dimension. -/
theorem finrank_hom_congr_right {B B' : C} (R : C) (φ : B ≅ B') :
    finrank k (R ⟶ B) = finrank k (R ⟶ B') :=
  (Linear.homCongr k (Iso.refl R) φ).finrank_eq

end Hom

section Labels

variable {I : Type*} (X : I → C) {A : C} {J : Type*} [Fintype J]

/-- Let `X : I → C` be a family of pairwise orthogonal objects with one-dimensional endomorphism
spaces and let `A` be a direct sum of the objects `X (s a)`.  Then the number of summands with
label `p` is `dim (X p ⟶ A)`. -/
theorem card_filter_eq_finrank [DecidableEq I] [∀ p q, Module.Finite k (X p ⟶ X q)]
    (hS0 : ∀ p q, p ≠ q → finrank k (X p ⟶ X q) = 0) (hS1 : ∀ p, finrank k (X p ⟶ X p) = 1)
    (s : J → I) (ι : ∀ a, X (s a) ⟶ A) (π : ∀ a, A ⟶ X (s a))
    (hιπ : ∀ a, ι a ≫ π a = 𝟙 (X (s a))) (hιπ' : ∀ a b, a ≠ b → ι a ≫ π b = 0)
    (hπι : ∑ a, π a ≫ ι a = 𝟙 A) (p : I) :
    (Finset.univ.filter fun a => s a = p).card = finrank k (X p ⟶ A) := by
  rw [finrank_hom_eq_sum (k := k) (R := X p) ι π hιπ hιπ' hπι, Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : s a = p
  · rw [if_pos h, h, hS1]
  · rw [if_neg h, hS0 p (s a) (Ne.symm h)]

/-- Regrouping a product over the summands of a direct sum `A` of objects `X (s a)` by labels:
`∏ a, f (s a) = ∏ p, f p ^ dim (X p ⟶ A)`. -/
theorem prod_comp_eq_prod_pow_finrank [Fintype I] [∀ p q, Module.Finite k (X p ⟶ X q)]
    (hS0 : ∀ p q, p ≠ q → finrank k (X p ⟶ X q) = 0) (hS1 : ∀ p, finrank k (X p ⟶ X p) = 1)
    (s : J → I) (ι : ∀ a, X (s a) ⟶ A) (π : ∀ a, A ⟶ X (s a))
    (hιπ : ∀ a, ι a ≫ π a = 𝟙 (X (s a))) (hιπ' : ∀ a b, a ≠ b → ι a ≫ π b = 0)
    (hπι : ∑ a, π a ≫ ι a = 𝟙 A) {M : Type*} [CommMonoid M] (f : I → M) :
    ∏ a, f (s a) = ∏ p, f p ^ finrank k (X p ⟶ A) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := s) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← card_filter_eq_finrank X hS0 hS1 s ι π hιπ hιπ' hπι p, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.mp ha).2]

/-- Regrouping a sum over the summands of a direct sum `A` of objects `X (s a)` by labels:
`∑ a, f (s a) = ∑ p, dim (X p ⟶ A) * f p`. -/
theorem sum_comp_eq_sum_finrank_mul [Fintype I] [∀ p q, Module.Finite k (X p ⟶ X q)]
    (hS0 : ∀ p q, p ≠ q → finrank k (X p ⟶ X q) = 0) (hS1 : ∀ p, finrank k (X p ⟶ X p) = 1)
    (s : J → I) (ι : ∀ a, X (s a) ⟶ A) (π : ∀ a, A ⟶ X (s a))
    (hιπ : ∀ a, ι a ≫ π a = 𝟙 (X (s a))) (hιπ' : ∀ a b, a ≠ b → ι a ≫ π b = 0)
    (hπι : ∑ a, π a ≫ ι a = 𝟙 A) (f : I → ℕ) :
    ∑ a, f (s a) = ∑ p, finrank k (X p ⟶ A) * f p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← card_filter_eq_finrank X hS0 hS1 s ι π hιπ hιπ' hπι p, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.mp ha).2]

end Labels

end AndersonMooreVafa
