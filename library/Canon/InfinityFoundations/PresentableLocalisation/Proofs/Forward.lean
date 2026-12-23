import Canon.Bridge.Proofs.InfinityCat.Equivalence.SmallObjects
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Presentation
import Canon.InfinityFoundations.AccessibleCategory
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Presentable infinity-categories as reflective subcategories of presheaves

A presentable infinity-category is equivalent, across universes, to the Ind-category of a small
infinity-category, and this is an accessible reflective subcategory of presheaves.

## Main results

* `InfinityFoundations.exists_isEquivalentTo_indCategory`: the presentation.
-/

universe w u

open CategoryTheory Simplicial Opposite

namespace InfinityFoundations

/-- A presentable infinity-category is equivalent to the Ind-category of a small one, which is an
accessible reflective subcategory of its presheaves. -/
theorem exists_isEquivalentTo_indCategory {C : SSet.{max u (w + 1)}} [C.Quasicategory]
    (hC : InfinityCat.IsPresentable.{w} C) :
    ∃ (κ : Cardinal.{w}) (hκ : κ.IsRegular) (D : SSet.{w + 1}) (_ : D.Quasicategory)
      (_ : ∀ n, Small.{w} (D.obj n)) (P : Set ((SSet.presheaves.{w} D) _⦋0⦌)),
      SSet.indCategory D κ hκ = InfinityCat.fullSubcomplex (SSet.presheaves.{w} D) P ∧
      InfinityCat.IsAccessibleFunctor.{w}
        (InfinityCat.fullSubcomplex (SSet.presheaves.{w} D) P).ι ∧
      (∃ L, InfinityCat.IsLeftAdjoint L
        (InfinityCat.fullSubcomplex (SSet.presheaves.{w} D) P).ι) ∧
      InfinityCat.IsEquivalentTo C
        (InfinityCat.fullSubcomplex (SSet.presheaves.{w} D) P : SSet.{w + 1}) := by
  obtain ⟨C', hQ, i, hi, hC'⟩ := hC.exists_equivalent_succ
  obtain ⟨κ, hκ, D, hD, hDs, P, hP, hacc, hL, E, hE⟩ := hC'.exists_isEquivalence_indCategory
  refine ⟨κ, hκ, D, hD, hDs, P, hP, hacc, hL, ?_⟩
  obtain ⟨-, hY, r, hr₁, hr₂⟩ := id hi
  have hr : InfinityCat.IsEquivalence r := ⟨hY, hi.1, i, hr₂.symm, hr₁.symm⟩
  obtain ⟨hQP, -, G, hG₁, hG₂⟩ := id hE
  have hG : InfinityCat.IsEquivalence G := ⟨hQ, hQP, E, hG₂.symm, hG₁.symm⟩
  let Z : SSet.{w + 1} := (InfinityCat.fullSubcomplex (SSet.presheaves.{w} D) P : SSet.{w + 1})
  let a : SSet.uliftFunctor.{w + 1, max u (w + 1)}.obj C ≅ C :=
    NatIso.ofComponents (fun _ => Equiv.ulift.toIso) fun _ => rfl
  let b : SSet.uliftFunctor.{u, w + 1}.obj Z ≅ SSet.uliftFunctor.{max u (w + 1), w + 1}.obj Z :=
    NatIso.ofComponents (fun _ => (Equiv.ulift.trans Equiv.ulift.symm).toIso) fun _ => rfl
  have := InfinityCat.quasicategory_fullSubcomplex (X := SSet.presheaves.{w} D) P
  exact ⟨a.hom ≫ r ≫ SSet.uliftFunctor.{u, w + 1}.map G ≫ b.hom,
    (InfinityCat.isEquivalence_of_isIso a.hom).comp (hr.comp
      ((InfinityCat.CatTransfer.isEquivalence_uliftMap hG).comp (InfinityCat.isEquivalence_of_isIso b.hom)))⟩

end InfinityFoundations
