/-
The ring of matrix coefficients of the quantum group of `sl₂` is the quantum coordinate ring of
`SL₂`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.ModuleCoeff
import Canon.Lemmas.Hopf.MatrixCoefficient
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# The ring of matrix coefficients of `U_q(sl₂)`

Let `H` be a Hopf algebra with the algebra of `U_q(sl₂)` and Kashiwara's coproduct, where `q` is not
a root of unity. The matrix coefficients of the finite-dimensional modules of type 1, those that are
spanned by weight vectors, are the linear forms on `H` that come from `O_{q⁻¹}(SL₂)`.

## Main results

* `range_eq_coeffSubalgebra`: the two algebras of linear forms are equal.
* `exists_algEquiv_coeffSubalgebra`: the isomorphism of `O_{q⁻¹}(SL₂)` with the ring of matrix
  coefficients, if different elements of `O_{q⁻¹}(SL₂)` have different linear forms.
-/

open scoped TensorProduct

open QuantumGroup QuantumSlTwo WithConv CategoryTheory Matrix

namespace ComparisonTheorems.KashiwaraBasis

universe u v

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] {q : kˣ}
  (ι : QuantumSlTwo q ≃ₐ[k] H)
  {D : QuantumSlTwo q →ₐ[k] QuantumSlTwo q ⊗[k] QuantumSlTwo q}
  {ρ : QuantumSlTwo q →ₐ[k] Matrix (Fin 2) (Fin 2) k}
  {Θ : OqSL2 k q⁻¹ →ₐ[k] WithConv (H →ₗ[k] k)}

/-- The two-dimensional module, as a representation of the Hopf algebra. -/
noncomputable def planeRep (ρ : QuantumSlTwo q →ₐ[k] Matrix (Fin 2) (Fin 2) k) :
    Hopf.FDRep k H where
  V := Fin 2 → k
  ρ := (Matrix.toLinAlgEquiv' (R := k) (n := Fin 2)).toAlgHom.comp (ρ.comp ι.symm.toAlgHom)

/-- The two-dimensional module is spanned by weight vectors. -/
theorem span_weight_planeRep (hρK : ρ (K q) = !![(q : k), 0; 0, (q : k)⁻¹]) :
    Submodule.span k {w : (planeRep ι ρ).V | ∃ m : ℤ, (planeRep ι ρ).ρ (ι (K q)) w =
      ((q ^ m : kˣ) : k) • w} = ⊤ := by
  have h (w : Fin 2 → k) : (planeRep ι ρ).ρ (ι (K q)) w = ρ (K q) *ᵥ w := by
    change ρ (ι.symm (ι (K q))) *ᵥ w = _
    rw [AlgEquiv.symm_apply_apply]
  have h1 : Submodule.span k {w : Fin 2 → k | ∃ m : ℤ, ρ (K q) *ᵥ w = ((q ^ m : kˣ) : k) • w} =
      ⊤ := by
    refine eq_top_iff.2 ((Pi.basisFun k (Fin 2)).span_eq.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨1 - 2 * i, ?_⟩
    rw [hρK]
    fin_cases i <;> ext j <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct]
  exact Eq.trans (congrArg (Submodule.span k) (Set.ext fun w => exists_congr fun m =>
    ⟨(h w).symm.trans, (h w).trans⟩)) h1

/-- The matrix coefficients of the two-dimensional module are its matrix entries. -/
theorem coeff_planeRep (i j : Fin 2) (u : QuantumSlTwo q) :
    (planeRep ι ρ).coeff (Pi.single j 1 : Fin 2 → k) (LinearMap.proj i) (ι u) = ρ u i j := by
  change (ρ (ι.symm (ι u)) *ᵥ Pi.single j 1) i = _
  rw [AlgEquiv.symm_apply_apply, Matrix.mulVec_single_one, Matrix.col_apply]

/-- **The ring of matrix coefficients.**  Let `H` be a Hopf algebra with the algebra of `U_q(sl₂)`
and Kashiwara's coproduct, at a parameter `q` that is not a root of unity. The matrix coefficients
of the finite-dimensional modules that are spanned by weight vectors are the linear forms that come
from `O_{q⁻¹}(SL₂)`. -/
theorem range_eq_coeffSubalgebra (hq : ∀ m : ℤ, q ^ m = 1 → m = 0)
    (hΘ : IsPairing D ρ (ι.toLinearMap.dualMap ∘ₗ
      (WithConv.linearEquiv k (H →ₗ[k] k)).toLinearMap ∘ₗ Θ.toLinearMap))
    (P : ObjectProperty (Hopf.FDRep k H)) [P.IsMonoidal]
    (hP : ∀ M, P M ↔ Submodule.span k {w : M.V | ∃ m : ℤ, M.ρ (ι (K q)) w =
      ((q ^ m : kˣ) : k) • w} = ⊤) :
    Θ.range = Hopf.FDRep.coeffSubalgebra P := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hgen {x : OqSL2 k q⁻¹} {i j : Fin 2} (hx : ∀ u, Θ x (ι u) = ρ u i j) :
        Θ x ∈ Hopf.FDRep.coeffSubalgebra P := by
      have h : Θ x = toConv ((planeRep ι ρ).coeff (Pi.single j 1 : Fin 2 → k)
          (LinearMap.proj i)) := by
        refine WithConv.ext (LinearMap.ext fun y => ?_)
        obtain ⟨u, rfl⟩ := ι.surjective y
        exact (hx u).trans (coeff_planeRep ι i j u).symm
      rw [h]
      exact Hopf.FDRep.toConv_coeff_mem_coeffSpan
        ((hP _).2 (span_weight_planeRep ι hΘ.ρ_K)) _ _
    change Θ x ∈ _
    induction x using OqSL2.induction_on with
    | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | a => exact hgen hΘ.apply_a
    | b => exact hgen hΘ.apply_b
    | c => exact hgen hΘ.apply_c
    | d => exact hgen hΘ.apply_d
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  · have h : Hopf.FDRep.coeffSpan P ≤ Subalgebra.toSubmodule Θ.range := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨M, hM, v, φ, rfl⟩
      obtain ⟨x, hx⟩ := hΘ.coeff_mem_range (M.ρ.comp ι.toAlgHom) hq ((hP M).1 hM) φ v
      refine ⟨x, WithConv.ext (LinearMap.ext fun y => ?_)⟩
      obtain ⟨u, rfl⟩ := ι.surjective y
      exact LinearMap.congr_fun hx u
    exact h

/-- **Kashiwara's coordinate ring is the quantum coordinate ring.**  If different elements of
`O_{q⁻¹}(SL₂)` have different linear forms, then `O_{q⁻¹}(SL₂)` is isomorphic to the ring of matrix
coefficients of the finite-dimensional modules that are spanned by weight vectors. -/
theorem exists_algEquiv_coeffSubalgebra (hq : ∀ m : ℤ, q ^ m = 1 → m = 0)
    (hΘ : IsPairing D ρ (ι.toLinearMap.dualMap ∘ₗ
      (WithConv.linearEquiv k (H →ₗ[k] k)).toLinearMap ∘ₗ Θ.toLinearMap))
    (hinj : Function.Injective Θ) (P : ObjectProperty (Hopf.FDRep k H))
    [P.IsMonoidal] (hP : ∀ M, P M ↔ Submodule.span k {w : M.V | ∃ m : ℤ, M.ρ (ι (K q)) w =
      ((q ^ m : kˣ) : k) • w} = ⊤) :
    ∃ e : OqSL2 k q⁻¹ ≃ₐ[k] Hopf.FDRep.coeffSubalgebra P,
      ∀ x, (e x : WithConv (H →ₗ[k] k)) = Θ x :=
  ⟨(AlgEquiv.ofInjective Θ hinj).trans
    (Subalgebra.equivOfEq _ _ (range_eq_coeffSubalgebra ι hq hΘ P hP)), fun _ => rfl⟩

end ComparisonTheorems.KashiwaraBasis
