import Canon.Hadic.Core
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.Hadic.RibbonLaws

/-!
# Quantum traces do not see the adjoint action

Let `A` be a topological Hopf algebra over `k⟦X⟧` with antipode `S`, let `g` be an element with
`g x = S²(x) g` for all `x`, such as the balancing element of a ribbon Hopf algebra, and let `A` act
on a module `V`, free of finite rank, through `ρ`.  The quantum trace `χ(x) = Tr (ρ (g x))` is
invariant under the adjoint action of `A` on itself: `χ (x ▷ y) = ε(x) χ(y)`, where
`x ▷ y = ∑ x₁ y S(x₂)`.
-/

open PowerSeries TensorProduct Hadic

namespace ComplementaryLemmas.QuantumLink

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- The quantum trace of a module is invariant under the adjoint action. -/
theorem quantumCharacter_adjoint (hS : IsAntipode k Δ ε S) {g : A}
    (hg : ∀ x, g * x = S (S x) * g) {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    [Module.Free k⟦X⟧ V] [Module.Finite k⟦X⟧ V] (ρ : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) (x y : A) :
    Hopf.quantumCharacter ρ g (adjoint k Δ S x y) = ε x * Hopf.quantumCharacter ρ g y := by
  have hcyc : ∀ a b : A, LinearMap.trace k⟦X⟧ V (ρ (a * b)) = LinearMap.trace k⟦X⟧ V (ρ (b * a)) :=
    fun a b => by rw [map_mul ρ, map_mul ρ, LinearMap.trace_mul_comm]
  have hq : ∀ a : A, Hopf.quantumCharacter ρ g a = LinearMap.trace k⟦X⟧ V (ρ (g * a)) :=
    fun _ => rfl
  -- the linear forms `a ⊗ b ↦ χ(a y S(b))` and `a ⊗ b ↦ Tr (ρ (S(S(a) b) g y))` agree
  have key : Hopf.quantumCharacter ρ g ∘ₗ completionLinearLift k
      (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ y) S)) =
      LinearMap.trace k⟦X⟧ V ∘ₗ ρ.toLinearMap ∘ₗ LinearMap.mulRight k⟦X⟧ (g * y) ∘ₗ S ∘ₗ
        mulMap k S LinearMap.id :=
    completedTensor_linearMap_ext k fun a b => by
      simp only [LinearMap.comp_apply]
      rw [completionLinearLift_lift_tmul, mulMap_tmul, hq, hS.map_mul, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', LinearMap.mulRight_apply, LinearMap.mulRight_apply,
        AlgHom.toLinearMap_apply, LinearMap.id_apply, ← mul_assoc g, hcyc, ← mul_assoc g a, hg,
        mul_assoc (S b), mul_assoc (S (S a))]
  refine (LinearMap.congr_fun key (Δ x)).trans ?_
  simp only [LinearMap.comp_apply]
  rw [(hS.mul_comul x).1, Algebra.algebraMap_eq_smul_one, map_smul, hS.map_one, map_smul, map_smul,
    map_smul, LinearMap.mulRight_apply, one_mul, smul_eq_mul, hq, AlgHom.toLinearMap_apply]

end ComplementaryLemmas.QuantumLink
