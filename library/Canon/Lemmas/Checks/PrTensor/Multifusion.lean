/-
In a multifusion category in the presentable setting every compact object is projective.
-/
import Canon.Lemmas.PrTensor.CompactProjectiveAbelian
import Canon.Lemmas.PrTensor.RightExact
import Canon.PrTensor.Fusion
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Rigidity of multifusion categories in the presentable setting

In a category with enough compact projectives in which every object is a direct sum of simple
objects, every object is projective. So the compact objects are the compact projective ones, and
asking for duals of compact projective objects is the same as asking for duals of all compact
objects: for a semisimple tensor category the two notions of rigidity agree.

* `Checks.projective_of_isDirectSumOfSimples`: every object is projective.
* `Checks.isCompactProjective_iff_isFinitelyPresentable`: the compact objects are the compact
  projective ones.
* `Checks.isPrMultifusion_iff_of_isFinitelyPresentable`: multifusion categories, with duals of all
  compact objects.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Remark 2.28.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

universe u

namespace Checks

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]

/-- In a category with enough compact projectives in which every object is a direct sum of simple
objects, every object is projective. -/
theorem projective_of_isDirectSumOfSimples (h : HasEnoughCompactProjectives k A)
    (hs : ∀ X : A, IsDirectSumOfSimples X) (X : A) : Projective X := by
  obtain ⟨hcolim, ι, G, hG, hclosure⟩ := h
  have hgen : PrTensorLemmas.CompactGenerators.IsGenerating k G := ⟨hG, hclosure⟩
  have : HasKernels A := ⟨fun f => PrTensorLemmas.CompactGenerators.hasKernel hgen f⟩
  have key (S : A) (_ : Simple S) : Projective S := by
    obtain ⟨i, g, hg⟩ : ∃ (i : ι) (g : G i ⟶ S), g ≠ 0 := by
      by_contra! h0
      exact id_nonzero S (PrTensorLemmas.CompactGenerators.hom_ext hgen fun i g => by
        rw [h0 i g, zero_comp, zero_comp])
    obtain ⟨J, T, c, hT, ⟨hc⟩, ⟨e⟩⟩ := hs (G i)
    obtain ⟨j, hj⟩ : ∃ j, c.ι.app ⟨j⟩ ≫ e.inv ≫ g ≠ 0 := by
      by_contra! h0
      refine hg ?_
      rw [← cancel_epi e.inv, comp_zero]
      exact hc.hom_ext fun j => by rw [comp_zero]; exact h0 j.as
    have : Simple ((Discrete.functor T).obj ⟨j⟩) := hT j
    have := isIso_of_hom_simple hj
    have := PrTensorLemmas.projective_of_preservesColimits_linearCoyoneda k (G i) (hG i)
    exact Retract.projective (Y := G i)
      { i := inv (c.ι.app ⟨j⟩ ≫ e.inv ≫ g) ≫ c.ι.app ⟨j⟩ ≫ e.inv
        r := g }
  obtain ⟨J, T, c, hT, ⟨hc⟩, ⟨e⟩⟩ := hs X
  have := fun j => key (T j) (hT j)
  exact Projective.of_iso ((coproductIsCoproduct T).coconePointUniqueUpToIso hc ≪≫ e.symm)
    (inferInstanceAs (Projective (∐ T)))

/-- In a category with enough compact projectives in which every object is a direct sum of simple
objects, the compact projective objects are the compact objects. -/
theorem isCompactProjective_iff_isFinitelyPresentable (h : HasEnoughCompactProjectives k A)
    (hs : ∀ X : A, IsDirectSumOfSimples X) (x : A) :
    IsCompactProjective k x ↔ IsFinitelyPresentable.{u} x := by
  refine ⟨PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k x,
    fun hx => ?_⟩
  have := projective_of_isDirectSumOfSimples h hs x
  obtain ⟨hcolim, ι, G, hG, hclosure⟩ := h
  let _ : Abelian A := PrTensorLemmas.CompactGenerators.abelian (k := k) (G := G) ⟨hG, hclosure⟩
  exact PrTensorLemmas.preservesColimits_linearCoyoneda_of_preservesFiniteColimits k x hx
    (PrTensorLemmas.preservesFiniteColimits_linearCoyoneda_of_projective k x)

variable (k A) in
/-- A tensor category in the presentable setting with enough compact projectives is multifusion
exactly when every compact object has both duals, every object is a direct sum of simple objects,
there are finitely many simple objects up to isomorphism and the endomorphisms of the unit object
form a finite-dimensional vector space. -/
theorem isPrMultifusion_iff_of_isFinitelyPresentable [MonoidalCategory A] [IsPrTensor k A]
    (h : HasEnoughCompactProjectives k A) :
    IsPrMultifusion k A ↔
      (∀ x : A, IsFinitelyPresentable.{u} x →
          Nonempty (HasRightDual x) ∧ Nonempty (HasLeftDual x)) ∧
        (∀ X : A, IsDirectSumOfSimples X) ∧
        (∃ (n : ℕ) (S : Fin n → A),
          (∀ i, Simple (S i)) ∧ ∀ X : A, Simple X → ∃ i, Nonempty (X ≅ S i)) ∧
        Module.Finite k (End (𝟙_ A)) := by
  refine ⟨fun hA => ⟨fun x hx => ?_, hA.2⟩, fun hA => ⟨?_, hA.2⟩⟩
  · have hx' := (isCompactProjective_iff_isFinitelyPresentable h hA.2.1 x).2 hx
    exact ⟨hA.1.hasRightDual_of_isCompactProjective x hx',
      hA.1.hasLeftDual_of_isCompactProjective x hx'⟩
  · exact
      { hasEnoughCompactProjectives := h
        hasRightDual_of_isCompactProjective := fun x hx => (hA.1 x
          ((isCompactProjective_iff_isFinitelyPresentable h hA.2.1 x).1 hx)).1
        hasLeftDual_of_isCompactProjective := fun x hx => (hA.1 x
          ((isCompactProjective_iff_isFinitelyPresentable h hA.2.1 x).1 hx)).2 }

end Checks
