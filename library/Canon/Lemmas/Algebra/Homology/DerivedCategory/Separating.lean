import Canon.Lemmas.Algebra.Homology.DerivedCategory.TopTriangle
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Generator.Preadditive

/-!
# Separating families and the derived category

Let `P` be a separating family of objects of an abelian category. We show that the objects of `P`,
placed in all degrees, detect the zero objects and the isomorphisms of the derived category.

## Main results

* `DerivedCategory.isZero_of_isSeparating`
* `DerivedCategory.isIso_of_isSeparating`
-/

open CategoryTheory Limits HomologicalComplex Pretriangulated

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] {P : ObjectProperty C}
  (hP : P.IsSeparating)

include hP

/-- If a separating family has no morphism to a complex in the derived category, then the complex
has no cohomology. -/
theorem isZero_homology_of_isSeparating (L : CochainComplex C ℤ) (n : ℤ)
    (h : ∀ G, P G → ∀ f : (singleFunctor C n).obj G ⟶ Q.obj L, f = 0) : IsZero (L.homology n) := by
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (L.homologyπ n), Category.comp_id, comp_zero]
  refine (Preadditive.isSeparating_iff _).1 hP _ fun G hG z ↦ ?_
  let φ : (single C (.up ℤ) n).obj G ⟶ L := mkHomFromSingle (z ≫ L.iCycles n) (by simp)
  have h₀ : Q.map φ = 0 := h G hG (Q.map φ)
  have h₁ : homologyMap φ n = 0 := by
    have := homologyFunctorFactors_hom_naturality φ n
    rw [h₀, Functor.map_zero, zero_comp] at this
    exact (cancel_epi ((homologyFunctorFactors C n).hom.app _)).1 (this.symm.trans comp_zero.symm)
  have h₂ : (singleObjCyclesSelfIso (.up ℤ) n G).inv ≫ cyclesMap φ n = z := by
    rw [← cancel_mono (L.iCycles n), Category.assoc, cyclesMap_i,
      singleObjCyclesSelfIso_inv_iCycles_assoc]
    simp [φ]
  rw [← h₂, Category.assoc, ← homologyπ_naturality, h₁, comp_zero, comp_zero]

/-- An object of the derived category without morphisms from a separating family is zero. -/
theorem isZero_of_isSeparating {K : DerivedCategory C}
    (h : ∀ G, P G → ∀ n, ∀ f : (singleFunctor C n).obj G ⟶ K, f = 0) : IsZero K := by
  refine (isZero_iff_homology K).2 fun n ↦ ?_
  let e := Q.objObjPreimageIso K
  exact (isZero_homology_of_isSeparating hP (Q.objPreimage K) n fun G hG f ↦
    (cancel_mono e.hom).1 ((h G hG n _).trans zero_comp.symm)).of_iso
      ((homologyFunctor C n).mapIso e.symm ≪≫ (homologyFunctorFactors C n).app _)

/-- A morphism of the derived category that induces bijections on the morphisms from a separating
family is an isomorphism. -/
theorem isIso_of_isSeparating {K L : DerivedCategory C} (ψ : K ⟶ L) (h : ∀ G, P G → ∀ n,
    Function.Bijective fun f : (singleFunctor C n).obj G ⟶ K ↦ f ≫ ψ) : IsIso ψ := by
  obtain ⟨Z, g, d, hT⟩ := distinguished_cocone_triangle ψ
  have h₁ : ψ ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h₃ : d ≫ ψ⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_isSeparating hP (K := Z) fun G hG n f ↦ ?_)
  let e := ((singleFunctors C).shiftIso 1 n (n + 1) (add_comm 1 n)).app G
  have hd : f ≫ d = 0 := by
    obtain ⟨t, ht⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective (e.hom ≫ f ≫ d)
    have : t = 0 := (h G hG (n + 1)).1 ((shiftFunctor _ (1 : ℤ)).map_injective (by
      dsimp only
      rw [Functor.map_comp, ht, zero_comp, Functor.map_zero, Category.assoc, Category.assoc, h₃,
        comp_zero, comp_zero]))
    rw [← cancel_epi e.hom, ← ht, this, Functor.map_zero, comp_zero]
  obtain ⟨s, hs : f = s ≫ g⟩ := Triangle.coyoneda_exact₃ _ hT f hd
  obtain ⟨t, ht : t ≫ ψ = s⟩ := (h G hG n).2 s
  rw [hs, ← ht]
  exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) h₁).trans comp_zero)

end DerivedCategory
