import Canon.Other.Proofs.Subfactor.StandardInvariant
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Bridge: conjugacy in the two parts of the library

Conjugate models give conjugate inclusions of von Neumann algebras, and the subfactor of a model
is a copy of the smaller von Neumann algebra.
-/

universe u v

namespace Subfactor

/-- Conjugate models of two inclusions of von Neumann algebras make the inclusions conjugate. -/
theorem exists_starAlgEquiv_of_areConjugate {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N M : VonNeumannAlgebra H) (P Q : VonNeumannAlgebra K)
    {M' : Type u} [CStarAlgebra M'] [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M']
    (α : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (N' : Canon.Subfactor M')
    (hN : ∀ x, (α x : H →L[ℂ] H) ∈ N ↔ x ∈ N')
    {Q' : Type v} [CStarAlgebra Q'] [Canon.FiniteVonNeumannAlgebra Q'] [Canon.IIOneFactor Q']
    (β : Q' ≃⋆ₐ[ℂ] Q.toStarSubalgebra) (P' : Canon.Subfactor Q')
    (hP : ∀ x, (β x : K →L[ℂ] K) ∈ P ↔ x ∈ P')
    (h : N'.AreConjugate P') :
    ∃ θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra,
        ∀ x : M.toStarSubalgebra, (θ x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨(α.symm.trans θ).trans β, fun x => ?_⟩
  rw [StarAlgEquiv.trans_apply, StarAlgEquiv.trans_apply, hP,
    show θ (α.symm x) ∈ P' ↔ α.symm x ∈ N' from ?_, ← hN, α.apply_symm_apply]
  rw [← SetLike.mem_coe, ← hθ]
  exact θ.injective.mem_set_image

/-- The subfactor of a model is a trace-preserving copy of the smaller von Neumann algebra. -/
theorem exists_starAlgEquiv_subfactor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hle : N ≤ M)
    {M' : Type v} [CStarAlgebra M'] [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M']
    (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (P : Canon.Subfactor M')
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) :
    ∃ α : P ≃⋆ₐ[ℂ] N.toStarSubalgebra, ∀ x : P, (α x : H →L[ℂ] H) = θ x := by
  let f : P →⋆ₐ[ℂ] N.toStarSubalgebra :=
    (M.toStarSubalgebra.subtype.comp (θ.toStarAlgHom.comp P.toStarSubalgebra.subtype)).codRestrict
      N.toStarSubalgebra fun x => (hP _).2 x.2
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => Subtype.ext (θ.injective (Subtype.ext (congrArg Subtype.val hxy :))),
      fun y => ?_⟩
    have hy : θ.symm ⟨y, hle y.2⟩ ∈ P := (hP _).1 (by rw [θ.apply_symm_apply]; exact y.2)
    refine ⟨⟨θ.symm ⟨y, hle y.2⟩, hy⟩, Subtype.ext ?_⟩
    show ((θ (θ.symm ⟨y, hle y.2⟩) : M.toStarSubalgebra) : H →L[ℂ] H) = y
    rw [θ.apply_symm_apply]
  exact ⟨StarAlgEquiv.ofBijective f hf, fun _ => rfl⟩

end Subfactor
