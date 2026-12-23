import Canon.AlgebraicTopology.TQFT.TwoDim.Frobenius
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Canon.QT.Bordism.Combinatorial.Connected

section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

theorem IsFusionCharacter.iff_of_unit {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (c : ι → ι → ι → K) (e : ι) (he : ∀ j k, c e j k = if j = k then 1 else 0)
    (χ : ι → K) :
    IsFusionCharacter c χ ↔ χ e = 1 ∧ ∀ i j, χ i * χ j = ∑ k, c i j k * χ k := by
  constructor
  · rintro ⟨h0, hχ⟩
    refine ⟨?_, hχ⟩
    obtain ⟨j, hj⟩ : ∃ j, χ j ≠ 0 := by
      by_contra h
      push_neg at h
      exact h0 (funext h)
    have hej : χ e * χ j = χ j := by
      rw [hχ e j]
      simp [he]
    exact mul_right_cancel₀ hj (by rw [hej, one_mul])
  · rintro ⟨h1, hχ⟩
    refine ⟨fun h => ?_, hχ⟩
    have h' := congrFun h e
    simp [h1] at h'

theorem Module.Basis.bijOn_algHom_isFusionCharacter {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] {A : Type*} [Ring A] [Algebra K A] (b : Module.Basis ι K A) :
    Set.BijOn (fun (φ : A →ₐ[K] K) (i : ι) => φ (b i)) Set.univ
      {χ | IsFusionCharacter (b.fusionCoeff (LinearMap.mul K A)) χ} := by
  refine ⟨fun φ _ => ⟨fun h => ?_, fun i j => ?_⟩, fun φ _ ψ _ h => ?_, fun χ hχ => ?_⟩
  · have h0 : φ.toLinearMap = 0 := b.ext fun i => congrFun h i
    have h1 := congrArg (fun f : A →ₗ[K] K => f 1) h0
    simp at h1
  · rw [← map_mul]
    conv_lhs => rw [← b.sum_repr (b i * b j)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.fusionCoeff, LinearMap.mul_apply']
  · exact AlgHom.toLinearMap_injective (b.ext fun i => congrFun h i)
  · obtain ⟨h0, hmulχ⟩ := hχ
    have key : (LinearMap.mul K A).compr₂ (b.constr K χ) =
        (LinearMap.mul K K).compl₁₂ (b.constr K χ) (b.constr K χ) := by
      refine b.ext fun i => b.ext fun j => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        b.constr_basis]
      rw [hmulχ i j]
      conv_lhs => rw [← b.sum_repr (b i * b j)]
      simp [Module.Basis.fusionCoeff]
    have hmul : ∀ x y, b.constr K χ (x * y) = b.constr K χ x * b.constr K χ y :=
      fun x y => LinearMap.congr_fun₂ key x y
    obtain ⟨j, hj⟩ : ∃ j, χ j ≠ 0 := by
      by_contra h
      push_neg at h
      exact h0 (funext h)
    have hone : b.constr K χ 1 = 1 := by
      have h := hmul 1 (b j)
      rw [one_mul, b.constr_basis] at h
      exact mul_right_cancel₀ hj (by rw [← h, one_mul])
    refine ⟨AlgHom.ofLinearMap (b.constr K χ) hone hmul, Set.mem_univ _, ?_⟩
    funext i
    simp [b.constr_basis]

namespace Bordism.Combinatorial.TwoCobSkel

theorem eq_connected_zero_of_isConnectedBordism {m n : TwoCobSkel} (W : m ⟶ n)
    (hW : TwoCobSkel.IsConnectedBordism W) (hne : Nonempty (Fin m.circles ⊕ Fin n.circles))
    (hg : ∀ x, (NormalForm.part (A := Fin m.circles) (B := Fin n.circles) W).genus x = 0) :
    W = (NormalForm.connected 0 : NormalForm (Fin m.circles) (Fin n.circles)) := by
  rcases hW with ⟨hc, -, hr⟩ | ⟨he, -⟩
  · refine NormalForm.ext' (Components.ext' ?_ ?_) hc
    · funext x y
      exact hr x y
    · funext x
      exact hg x
  · exact absurd he (not_isEmpty_of_nonempty _)

end Bordism.Combinatorial.TwoCobSkel

end
