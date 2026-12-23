import Canon.Lemmas.CategoryTheory.Abelian.NoetherianSerre
import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Complexes with torsion cohomology

A bounded complex whose cohomology objects are noetherian and killed by powers of a scalar `a` is
built from noetherian objects that `a` itself kills.

## Main results

* `DerivedCategory.prop_of_smul_homology`: a triangulated property holds for these complexes if it
  holds for the noetherian objects that `a` kills.
-/

open CategoryTheory Limits Pretriangulated

namespace DerivedCategory

variable {R B : Type*} [CommRing R] [Category* B] [Abelian B] [Linear R B] [HasDerivedCategory B]
  {a : R} {P : ObjectProperty (DerivedCategory B)} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- A triangulated property holds for the noetherian objects that a power of `a` kills, if it holds
for those that `a` kills. -/
theorem prop_of_pow_smul
    (h : ∀ V : B, IsNoetherianObject V → a • 𝟙 V = 0 → P ((singleFunctor B 0).obj V)) {V : B}
    [IsNoetherianObject V] {e : ℕ} (he : a ^ e • 𝟙 V = 0) : P ((singleFunctor B 0).obj V) := by
  induction e generalizing V with
  | zero => exact h V ‹_› (by rw [← one_smul R (𝟙 V), ← pow_zero a, he, smul_zero])
  | succ e ih =>
    let f : V ⟶ V := a • 𝟙 V
    have hf : Abelian.factorThruImage f ≫ kernel.ι (cokernel.π f) = f := Abelian.image.fac f
    have hS : (ShortComplex.mk (kernel.ι (cokernel.π f)) (cokernel.π f)
        (kernel.condition _)).ShortExact := { exact := ShortComplex.exact_kernel _ }
    have hV := isNoetherianObject.prop_of_is V
    have : IsNoetherianObject (kernel (cokernel.π f)) :=
      ⟨isNoetherianObject.prop_of_mono (kernel.ι (cokernel.π f)) hV⟩
    refine P.ext_of_isTriangulatedClosed₂ _ hS.singleTriangle_distinguished (ih ?_)
      (h (cokernel f) ⟨isNoetherianObject.prop_of_epi (cokernel.π f) hV⟩ ?_)
    · refine (cancel_epi (Abelian.factorThruImage f)).1
        ((cancel_mono (kernel.ι (cokernel.π f))).1 ?_)
      rw [Linear.comp_smul, Category.comp_id, Linear.smul_comp, hf, comp_zero, zero_comp, ← he,
        pow_succ, mul_smul]
    · refine (cancel_epi (cokernel.π f)).1 ?_
      rw [Linear.comp_smul, Category.comp_id, comp_zero, ← cokernel.condition f, Linear.smul_comp,
        Category.id_comp]

/-- A triangulated property holds for the bounded complexes whose cohomology objects are noetherian
and killed by powers of `a`, if it holds for the noetherian objects that `a` kills. -/
theorem prop_of_smul_homology
    (h : ∀ V : B, IsNoetherianObject V → a • 𝟙 V = 0 → P ((singleFunctor B 0).obj V))
    {K : DerivedCategory B} (m n : ℤ) [K.IsGE m] [K.IsLE n]
    (hK : ∀ i, IsNoetherianObject ((homologyFunctor B i).obj K) ∧
      ∃ e : ℕ, a ^ e • 𝟙 ((homologyFunctor B i).obj K) = 0) : P K := by
  let S : ObjectProperty B := fun V ↦ IsNoetherianObject V ∧ ∃ e : ℕ, a ^ e • 𝟙 V = 0
  have : S.IsClosedUnderIsomorphisms := ⟨fun i ⟨hV, e, he⟩ ↦
    ⟨⟨isNoetherianObject.prop_of_iso i hV.prop⟩, e, (cancel_epi i.hom).1 (by
      rw [Linear.comp_smul, Category.comp_id, comp_zero, ← zero_comp (f := i.hom), ← he,
        Linear.smul_comp, Category.id_comp])⟩⟩
  refine prop_of_homology_mem P S (fun i V ⟨hV, e, he⟩ ↦ ?_) K m n fun i _ _ ↦ hK i
  exact P.prop_of_iso (((singleFunctors B).shiftIso (-i) i 0 (by lia)).app V)
    (P.le_shift (-i) _ (prop_of_pow_smul h he))

end DerivedCategory
