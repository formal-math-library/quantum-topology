/-
The adjoint action of a topological Hopf algebra.
-/
import Canon.Hadic.Core
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.Hadic.RibbonLaws
import Canon.Lemmas.Hopf.Adjoint
import Mathlib.LinearAlgebra.Trace

/-!
# The adjoint action of a topological Hopf algebra

Let `A` be a topological Hopf algebra over `k⟦X⟧`, whose coproduct has values in the completed
tensor square. The map `Hadic.adjoint`, `x ▷ y = ∑ x₁ y S(x₂)`, is an action of `A` on itself, its
invariant elements are the central ones, and the quantum trace of a representation on a finite free
module is invariant under it. So `A` is not assumed to be a Hopf algebra in the algebraic sense.

## Main results

* `Checks.HadicAdjoint.adjoint_mul`, `Checks.HadicAdjoint.adjoint_one`: the adjoint action is an
  action.
* `Checks.HadicAdjoint.forall_adjoint_eq_iff`: the invariant elements are the central ones.
* `Checks.HadicAdjoint.trace_mul_adjoint`: quantum traces are invariant.
-/

open PowerSeries TensorProduct Hadic

namespace Checks.HadicAdjoint

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- Modulo every power of `h` the adjoint action is that of the Hopf algebra `A / hⁿ A`. -/
theorem mk_adjoint (h : IsAntipode k Δ ε S) (n : ℕ) (x y : A) :
    letI := Truncation.hopfAlgebra k n h
    Truncation.mk k A n (adjoint k Δ S x y) =
      Hopf.adjoint (TruncatedSeries k n) (Truncation.mk k A n x) (Truncation.mk k A n y) :=
  letI := Truncation.hopfAlgebra k n h
  Truncation.mk_completionLinearLift k n _
    (Hopf.adjointAux (TruncatedSeries k n) (Truncation.mk k A n y))
    (fun a b => by
      rw [Hopf.adjointAux_tmul]
      exact (map_mul (Truncation.mk k A n) (a * y) (S b)).trans
        (congrArg (· * _) (map_mul (Truncation.mk k A n) a y))) (Δ x)

/-- **The adjoint action is an action**: `(x x') ▷ y = x ▷ (x' ▷ y)`. -/
theorem adjoint_mul (h : IsAntipode k Δ ε S) (x x' y : A) :
    adjoint k Δ S (x * x') y = adjoint k Δ S x (adjoint k Δ S x' y) :=
  Truncation.eq_of_forall_mk_eq k fun n => by
    let _ := Truncation.hopfAlgebra k n h
    rw [mk_adjoint h, mk_adjoint h, mk_adjoint h, map_mul, Hopf.adjoint_mul_left]

/-- The unit acts as the identity. -/
theorem adjoint_one (h : IsAntipode k Δ ε S) (y : A) : adjoint k Δ S 1 y = y :=
  Truncation.eq_of_forall_mk_eq k fun n => by
    let _ := Truncation.hopfAlgebra k n h
    rw [mk_adjoint h, map_one, Hopf.adjoint_one_left]

/-- Modulo every power of `h` the scalar `ε(x)` acts by the counit of the truncation. -/
theorem mk_counit_smul (h : IsAntipode k Δ ε S) (n : ℕ) (x y : A) :
    letI := Truncation.hopfAlgebra k n h
    Truncation.mk k A n (ε x • y) =
      Coalgebra.counit (R := TruncatedSeries k n) (Truncation.mk k A n x) •
        Truncation.mk k A n y :=
  letI := Truncation.hopfAlgebra k n h
  (map_smul (Truncation.mk k A n) (ε x) y).trans
    (algebraMap_smul (TruncatedSeries k n) (ε x) (Truncation.mk k A n y)).symm

/-- **The invariant elements of the adjoint action are the central ones.** -/
theorem forall_adjoint_eq_iff (h : IsAntipode k Δ ε S) (y : A) :
    (∀ x, adjoint k Δ S x y = ε x • y) ↔ ∀ x, x * y = y * x := by
  have key : ∀ n, (∀ x, Truncation.mk k A n (adjoint k Δ S x y) = Truncation.mk k A n (ε x • y)) ↔
      ∀ x, Truncation.mk k A n (x * y) = Truncation.mk k A n (y * x) := fun n => by
    let _ := Truncation.hopfAlgebra k n h
    simp only [mk_adjoint h, mk_counit_smul h, map_mul,
      ← (Truncation.mk_surjective k A n).forall (p := fun x => Hopf.adjoint (TruncatedSeries k n) x
        (Truncation.mk k A n y) = Coalgebra.counit (R := TruncatedSeries k n) x •
          Truncation.mk k A n y),
      ← (Truncation.mk_surjective k A n).forall (p := fun x => x * Truncation.mk k A n y =
        Truncation.mk k A n y * x)]
    exact Hopf.adjoint_eq_counit_smul_iff_central _
  exact ⟨fun hy x => Truncation.eq_of_forall_mk_eq k fun n => (key n).1 (fun x => by rw [hy]) x,
    fun hy x => Truncation.eq_of_forall_mk_eq k fun n => (key n).2 (fun x => by rw [hy]) x⟩

/-- **Quantum traces are invariant under the adjoint action**: for a representation `ρ` of `A` on a
finite free module and a balanced element `g`, with `g x = S²(x) g`, the form
`tr_q(y) = tr(ρ(g y))` satisfies `tr_q(x ▷ y) = ε(x) tr_q(y)`. -/
theorem trace_mul_adjoint (h : IsAntipode k Δ ε S) {g : A} (hg : ∀ x, g * x = S (S x) * g)
    {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] (ρ : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) (x y : A) :
    LinearMap.trace k⟦X⟧ V (ρ (g * adjoint k Δ S x y)) =
      ε x * LinearMap.trace k⟦X⟧ V (ρ (g * y)) := by
  let T := (LinearEquiv.ofBijective S h.bijective).symm
  have hT : ∀ b, S (T b) = b := (LinearEquiv.ofBijective S h.bijective).apply_symm_apply
  let M : completedTensor k A A →ₗ[k⟦X⟧] A := completionLinearLift k
    (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id T.toLinearMap))
  have hM : ∀ a b, M (tmul k a b) = T b * a := fun a b => completionLinearLift_lift_tmul k _ a b
  have h1 : S ∘ₗ M = mulMap k S LinearMap.id := completedTensor_linearMap_ext k fun a b => by
    rw [LinearMap.comp_apply, hM, h.map_mul, hT, mulMap_tmul, LinearMap.id_apply]
  have h2 : M (Δ x) = algebraMap k⟦X⟧ A (ε x) := h.bijective.injective (by
    rw [← LinearMap.comp_apply, h1, (h.mul_comul x).1, Algebra.algebraMap_eq_smul_one, map_smul,
      h.map_one])
  let τ := LinearMap.trace k⟦X⟧ V ∘ₗ ρ.toLinearMap ∘ₗ LinearMap.mulLeft k⟦X⟧ g
  let L : completedTensor k A A →ₗ[k⟦X⟧] A := completionLinearLift k
    (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ y) S))
  have hL : ∀ a b, L (tmul k a b) = a * y * S b := fun a b =>
    completionLinearLift_lift_tmul k _ a b
  have h3 : τ ∘ₗ L = τ ∘ₗ LinearMap.mulRight k⟦X⟧ y ∘ₗ M :=
    completedTensor_linearMap_ext k fun a b => by
      change LinearMap.trace k⟦X⟧ V (ρ (g * L (tmul k a b))) =
        LinearMap.trace k⟦X⟧ V (ρ (g * (M (tmul k a b) * y)))
      rw [hL, hM, ← mul_assoc, map_mul, LinearMap.trace_mul_comm, ← map_mul]
      refine congrArg (fun z => LinearMap.trace k⟦X⟧ V (ρ z)) ?_
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hg (T b), hT, mul_assoc (S b) g a]
  have h4 := LinearMap.congr_fun h3 (Δ x)
  change LinearMap.trace k⟦X⟧ V (ρ (g * L (Δ x))) =
    LinearMap.trace k⟦X⟧ V (ρ (g * (M (Δ x) * y))) at h4
  change LinearMap.trace k⟦X⟧ V (ρ (g * L (Δ x))) = _
  rw [h4, h2, ← Algebra.smul_def, mul_smul_comm, map_smul, map_smul, smul_eq_mul]

end Checks.HadicAdjoint
