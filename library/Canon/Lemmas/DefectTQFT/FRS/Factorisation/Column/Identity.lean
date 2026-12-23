/-
The identity between the handles and the edge in the column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BoundaryPairing
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.EdgeValue
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.TwoPointValue

/-!
# The identity in the column

For representatives of the simple classes and bases of boundary fields dual for the loop of the
two fields, the weighted sum of the values of the handles is the value of the edge.

## Main results

* `DefectTQFT.FRS.sum_presentedVal_handleDrawing`: the identity.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj CategoryTheory.Semisimple RibbonGraphB
open DefectTQFT.FrobeniusNetwork (coaction pairing cutProjection discComposite upperBend lowerBend
  sum_bends_eq_cutProjection)

universe w v u w'

noncomputable section

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RightRigidCategory C] [TensorCat.IsLocallyFinite k C]
  [TensorCat.IsSemisimple C] {θ : 𝟭 C ≅ 𝟭 C} {A : C} [FrobeniusObj A]

/-- **The handles sum to the edge.** -/
theorem sum_presentedVal_handleDrawing (hθ : TensorCat.IsRibbon θ)
    (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {I : Type w'} [Fintype I] (U : I → C) (bar : I → I) (e : ∀ i, U i ≅ ((U (bar i))ᘁ : C))
    (hU : ∀ i, Simple (U i)) (huniq : ∀ S : C, Simple S → ∃! i, Nonempty (S ≅ U i))
    (c : I → k) (hc : ∀ i, c i ≠ 0) (M N : Mod C A)
    (P : ∀ i, boundaryFields k M N (U i) →ₗ[k] boundaryFields k N M (U (bar i)) →ₗ[k] k)
    (hP : ∀ i ψ ψ', discComposite k θ M.X N.X (U i) (U (bar i)) ψ.1 ψ'.1 =
      P i ψ ψ' • (e i).hom)
    (n : I → ℕ) (b : ∀ i, Fin (n i) → boundaryFields k M N (U i))
    (b' : ∀ i, Module.Basis (Fin (n i)) k (boundaryFields k N M (U (bar i))))
    (hb : ∀ i a a', P i (b i a) (b' i a') = (Pi.single a 1 : _ → k) a') :
    ∑ i, c i • ∑ a, (handleDrawing (b' i a).1 ((c i)⁻¹ • (e i).inv) (b i a).1).presentedVal hθ
        (isCentred_stripEnds M.X N.X) (isCentred_stripEnds M.X N.X) =
      (edgeDrawing (coaction A M.X) (coaction A N.X) (pairing A)).presentedVal hθ
        (isCentred_stripEnds M.X N.X) (isCentred_stripEnds M.X N.X) := by
  obtain ⟨D⟩ := FSymbol.nonempty_decomposition_of_simple (k := k) U
    (fun S hS => (huniq S hS).exists) ((M.Xᘁ : C) ⊗ N.X)
  have o : HomOrthogonal U := FSymbol.homOrthogonal_of_simple (k := k) U hU fun s t h =>
    (huniq (U s) (hU s)).unique ⟨Iso.refl _⟩ h
  have key := sum_bends_eq_cutProjection (M := N) (N := M) (θ := θ) hA hμΔ D o
    (fun i => U (bar i)) (fun i => (e i).symm) (fun i => (P i).flip) (fun _ => 1)
    (fun _ => one_ne_zero)
    (fun i ψ' ψ => by
      rw [_root_.one_mul, LinearMap.flip_apply, Iso.symm_hom, ← Category.assoc,
        ← FrobeniusNetwork.discComposite_apply, hP, Linear.smul_comp, Iso.hom_inv_id])
    n b' b (fun i a a' => by
      rw [LinearMap.flip_apply, hb, Pi.single_apply, Pi.single_apply]
      simp only [eq_comm])
  rw [presentedVal_edgeDrawing hθ hA.symmetric, ← key]
  simp only [presentedVal_handleDrawing _ _ _ k, Finset.smul_sum, inv_one, one_smul,
    Preadditive.sum_comp, Preadditive.comp_sum, Iso.symm_hom]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ (hc i), one_smul]

end DefectTQFT.FRS

end
