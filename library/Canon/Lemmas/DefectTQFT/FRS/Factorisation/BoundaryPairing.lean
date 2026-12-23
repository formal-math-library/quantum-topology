/-
The pairing of boundary fields by composing their bends.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Boundary
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Idempotent
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The pairing of boundary fields by composing their bends

A bent field `M ⊗ U ⟶ N` after a bent field `N ⊗ U' ⟶ M`, with an isomorphism `Uᘁ ≅ U'`, is an
endomorphism of `U'`. For simple `U'` its scalar is a perfect pairing of the two spaces of boundary
fields, and the bends of dual bases, summed over all types, give the edge between the two lines.

## Main results

* `DefectTQFT.FrobeniusNetwork.isPerfPair_of_bends`: the pairing is perfect.
* `DefectTQFT.FrobeniusNetwork.sum_bends_eq_cutProjection`: dual bases give the edge.
-/

universe w v u w'

open CategoryTheory MonoidalCategory MonObj ComonObj CategoryTheory.Semisimple

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A : C} [FrobeniusObj A]
  (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {M N : Mod C A}
  {I : Type w'} {X : I → C} (D : Decomposition X ((N.Xᘁ : C) ⊗ M.X)) (o : HomOrthogonal X)

include hA hμΔ D o

/-- **The pairing by composing bends is perfect.** -/
theorem isPerfPair_of_bends (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hid : 𝟙 (X i) ≠ 0) {U : C} (κ : (Uᘁ : C) ≅ X i)
    [FiniteDimensional k (boundaryFields k M N U)]
    (P : boundaryFields k M N U →ₗ[k] boundaryFields k N M (X i) →ₗ[k] k) {c : k}
    (hP : ∀ ψ ψ', lowerBend k θ M.X N.X (X i) ψ'.1 ≫ upperBend k M.X N.X U ψ.1 ≫ κ.hom =
      (c * P ψ ψ') • 𝟙 (X i)) :
    P.IsPerfPair := by
  let F : boundaryFields k M N U →ₗ[k] ((N.Xᘁ : C) ⊗ M.X ⟶ X i) :=
    (Linear.rightComp k _ κ.hom).comp
      ((upperBend k M.X N.X U).toLinearMap.comp (Submodule.subtype _))
  let G : boundaryFields k N M (X i) →ₗ[k] (X i ⟶ (N.Xᘁ : C) ⊗ M.X) :=
    (lowerBend k θ M.X N.X (X i)).toLinearMap.comp (Submodule.subtype _)
  have h := D.injective_pairing_of_fixed o hs (cutProjection_idem A hμΔ) hid F G
    (fun ψ ψ' e => Subtype.ext ((upperBend k M.X N.X U).injective ((cancel_mono κ.hom).1 e)))
    (fun ψ ψ' e => Subtype.ext ((lowerBend k θ M.X N.X (X i)).injective e))
    (fun ψ => (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ κ.hom) ((mem_boundaryFields_iff_upperBend hμΔ).1 ψ.2)))
    (fun ψ' => (mem_boundaryFields_iff_lowerBend hA hμΔ).1 ψ'.2)
    (fun x hx => ⟨⟨(upperBend k M.X N.X U).symm (x ≫ κ.inv),
        (mem_boundaryFields_iff_upperBend hμΔ).2 (by
          rw [LinearEquiv.apply_symm_apply, ← Category.assoc, hx])⟩, by simp [F]⟩)
    (fun y hy => ⟨⟨(lowerBend k θ M.X N.X (X i)).symm y,
        (mem_boundaryFields_iff_lowerBend hA hμΔ).2 (by
          rw [LinearEquiv.apply_symm_apply, hy])⟩, by simp [G]⟩)
    P (c := c) hP
  exact LinearMap.IsPerfPair.of_injective h.1 h.2

/-- **The bends of dual bases of boundary fields give the edge.** -/
theorem sum_bends_eq_cutProjection [Fintype I] (U : I → C) (κ : ∀ i, ((U i)ᘁ : C) ≅ X i)
    (P : ∀ i, boundaryFields k M N (U i) →ₗ[k] boundaryFields k N M (X i) →ₗ[k] k)
    (c : I → k) (hc : ∀ i, c i ≠ 0)
    (hP : ∀ i ψ ψ', lowerBend k θ M.X N.X (X i) ψ'.1 ≫
      upperBend k M.X N.X (U i) ψ.1 ≫ (κ i).hom = (c i * P i ψ ψ') • 𝟙 (X i))
    (n : I → ℕ) (b : ∀ i, Module.Basis (Fin (n i)) k (boundaryFields k M N (U i)))
    (b' : ∀ i, Fin (n i) → boundaryFields k N M (X i))
    (hb : ∀ i a a', P i (b i a) (b' i a') = (Pi.single a 1 : _ → k) a') :
    ∑ i, (c i)⁻¹ • ∑ a, upperBend k M.X N.X (U i) (b i a).1 ≫ (κ i).hom ≫
      lowerBend k θ M.X N.X (X i) (b' i a).1 = cutProjection A M.X N.X := by
  classical
  rw [← D.sum_comp_eq_idempotent (k := k) o (cutProjection_idem A hμΔ)
    (fun i a => upperBend k M.X N.X (U i) (b i a).1 ≫ (κ i).hom)
    (fun i a => (c i)⁻¹ • lowerBend k θ M.X N.X (X i) (b' i a).1)]
  · simp only [Finset.smul_sum, Linear.comp_smul, Category.assoc]
  · intro i a
    rw [Linear.smul_comp, (mem_boundaryFields_iff_lowerBend hA hμΔ).1 (b' i a).2]
  · intro i x hx
    have hmem : (upperBend k M.X N.X (U i)).symm (x ≫ (κ i).inv) ∈
        boundaryFields k M N (U i) := (mem_boundaryFields_iff_upperBend hμΔ).2 (by
      rw [LinearEquiv.apply_symm_apply, ← Category.assoc, hx])
    let F : boundaryFields k M N (U i) →ₗ[k] ((N.Xᘁ : C) ⊗ M.X ⟶ X i) :=
      (Linear.rightComp k _ (κ i).hom).comp
        ((upperBend k M.X N.X (U i)).toLinearMap.comp (Submodule.subtype _))
    have h : F ⟨_, hmem⟩ ∈ (Submodule.span k (Set.range (b i))).map F :=
      Submodule.mem_map_of_mem (by rw [(b i).span_eq]; trivial)
    rw [Submodule.map_span, ← Set.range_comp] at h
    simpa [F, Function.comp_def] using h
  · intro i a a'
    rw [Linear.smul_comp, hP, hb, smul_smul, inv_mul_cancel_left₀ (hc i),
      Pi.single_apply]
    rcases eq_or_ne a' a with rfl | hne
    · simp
    · simp [hne, Ne.symm hne]

end DefectTQFT.FrobeniusNetwork

end
