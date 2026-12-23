import Canon.Lemmas.Algebra.Homology.MapTotal
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Total complexes with finitely many summands in each degree

When each total degree of a bicomplex has finitely many non-zero summands, its total complex is
degreewise a finite biproduct. So every additive functor commutes with it, and it has its terms in
every class closed under finite products that contains the entries.

## Main results

* `HomologicalComplex₂.isIso_totalMapComparison_of_finite`
* `HomologicalComplex₂.total_X_mem_of_finite`
-/

noncomputable section

open CategoryTheory Limits ComplexShape

universe v u v' u'

namespace HomologicalComplex₂

variable {B : Type u} [Category.{v} B] [Preadditive B]
  (K : HomologicalComplex₂ B (up ℤ) (up ℤ)) [K.HasTotal (up ℤ)]

/-- The projection of degree `n` of the total complex to its summand in first degree `p`. -/
def totalProjection (n p : ℤ) : (K.total (up ℤ)).X n ⟶ (K.X p).X (n - p) :=
  K.totalDesc fun i j h =>
    if hi : i = p then
      eqToHom (by
        subst hi
        obtain rfl : j = n - i := by change i + j = n at h; omega
        rfl)
    else 0

@[reassoc]
lemma ιTotal_totalProjection (n p i j : ℤ) (h : i + j = n) :
    K.ιTotal (up ℤ) i j n h ≫ totalProjection K n p =
      if hi : i = p then eqToHom (by subst hi; rw [show j = n - i by omega]) else 0 :=
  K.ι_totalDesc _ i j h

@[reassoc (attr := simp)]
lemma ιTotal_totalProjection_self (n p : ℤ) :
    K.ιTotal (up ℤ) p (n - p) n (add_sub_cancel p n) ≫ totalProjection K n p = 𝟙 _ := by
  simp [ιTotal_totalProjection]

lemma ιTotal_totalProjection_of_ne (n p i j : ℤ) (h : i + j = n) (hi : i ≠ p) :
    K.ιTotal (up ℤ) i j n h ≫ totalProjection K n p = 0 := by
  simp [ιTotal_totalProjection, hi]

/-- If outside `s` the summands of degree `n` vanish, those in `s` span it. -/
lemma sum_totalProjection_ιTotal {n : ℤ} {s : Finset ℤ}
    (hs : ∀ p ∉ s, IsZero ((K.X p).X (n - p))) :
    ∑ p ∈ s, totalProjection K n p ≫ K.ιTotal (up ℤ) p (n - p) n (add_sub_cancel p n) = 𝟙 _ := by
  refine total.hom_ext _ fun i j h => ?_
  change i + j = n at h
  obtain rfl : j = n - i := by omega
  rw [Preadditive.comp_sum, Category.comp_id]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi, ιTotal_totalProjection_self_assoc]
    intro p _ hp
    rw [← Category.assoc, ιTotal_totalProjection_of_ne K n p i _ _ hp.symm, zero_comp]
  · exact (hs i hi).eq_of_src _ _

section Map

variable {B' : Type u'} [Category.{v'} B'] [Preadditive B'] (G : B ⥤ B') [G.Additive]
  [(mapEntries G K).HasTotal (up ℤ)]

/-- Every additive functor commutes with a total complex with finitely many non-zero summands in
each degree. -/
theorem isIso_totalMapComparison_of_finite
    (h : ∀ n, ∃ s : Finset ℤ, ∀ p ∉ s, IsZero ((K.X p).X (n - p))) :
    IsIso (totalMapComparison G K) := by
  have : ∀ n, IsIso ((totalMapComparison G K).f n) := fun n => by
    obtain ⟨s, hs⟩ := h n
    refine ⟨⟨∑ p ∈ s, G.map (totalProjection K n p) ≫
      (mapEntries G K).ιTotal (up ℤ) p (n - p) n (add_sub_cancel p n), ?_, ?_⟩⟩
    · refine total.hom_ext _ fun i j hij => ?_
      change i + j = n at hij
      obtain rfl : j = n - i := by omega
      rw [ι_totalMapComparison_f_assoc]
      erw [Preadditive.comp_sum, Category.comp_id]
      by_cases hi : i ∈ s
      · rw [Finset.sum_eq_single_of_mem i hi]
        · erw [← G.map_comp_assoc, ιTotal_totalProjection_self, G.map_id]
          exact Category.id_comp _
        · intro p _ hp
          erw [← G.map_comp_assoc, ιTotal_totalProjection_of_ne K n p i _ _ hp.symm, G.map_zero,
            zero_comp]
          rfl
      · exact (G.map_isZero (hs i hi)).eq_of_src _ _
    · refine (Preadditive.sum_comp _ _ _).trans ((Finset.sum_congr rfl fun p _ =>
        (Category.assoc _ _ _).trans ((congrArg (G.map (totalProjection K n p) ≫ ·)
          (ι_totalMapComparison_f G K p (n - p) n (add_sub_cancel p n))).trans
            (G.map_comp _ _).symm)).trans ?_)
      exact (G.map_sum _ _).symm.trans
        ((congrArg G.map (sum_totalProjection_ιTotal K hs)).trans (G.map_id _))
  exact HomologicalComplex.Hom.isIso_of_components _

end Map

/-- The terms of a total complex with finitely many non-zero summands in each degree are in every
class closed under finite products that contains the entries. -/
theorem total_X_mem_of_finite {P : ObjectProperty B} [P.IsClosedUnderFiniteProducts]
    (h : ∀ n, ∃ s : Finset ℤ, ∀ p ∉ s, IsZero ((K.X p).X (n - p)))
    (hP : ∀ p q, P ((K.X p).X q)) (n : ℤ) : P ((K.total (up ℤ)).X n) := by
  obtain ⟨s, hs⟩ := h n
  let b : Bicone (fun p : s => (K.X p.1).X (n - p.1)) :=
    { pt := (K.total (up ℤ)).X n
      π := fun p => totalProjection K n p.1
      ι := fun p => K.ιTotal (up ℤ) p.1 (n - p.1) n (add_sub_cancel p.1 n)
      ι_π := fun p q => by
        by_cases hpq : p = q
        · subst hpq
          simp
        · rw [dif_neg hpq]
          exact ιTotal_totalProjection_of_ne K n _ _ _ _ fun e => hpq (Subtype.ext e) }
  refine P.prop_of_isLimit_fan (isBilimitOfTotal b ?_).isLimit fun p => hP _ _
  exact ((Finset.sum_coe_sort s fun p =>
    totalProjection K n p ≫ K.ιTotal (up ℤ) p (n - p) n (add_sub_cancel p n))).trans
      (sum_totalProjection_ιTotal K hs)

end HomologicalComplex₂
