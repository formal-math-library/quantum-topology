import Canon.Bridge.Proofs.Stendhal.Equiv
import Canon.Lemmas.KLR.Positivity.Frame

/-!
# Positive frames through the isomorphism of the two tensor product algebras

For a datum with all `d i = 1` a positive frame of this library's tensor product algebra is one of
the other part of the library's (`KLR.TensorProductAlgebra.hasPositiveFrame_degreePiece`).
-/

universe u v

namespace KLR.TensorProductAlgebra

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  {lam : Fin l → I → ℕ} {ν : Multiset I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

include hν in
/-- A positive frame of the grading of this library gives one of the other part of the library's pieces. -/
theorem hasPositiveFrame_degreePiece (hd : ∀ i, C.d i = 1)
    (h : Submodule.HasPositiveFrame (grading C.pairing 1 Q lam ν)) :
    Submodule.HasPositiveFrame (Canon.TensorProductAlgebra.degreePiece hQ.toOther lam μ) := by
  have hd' : (fun i => (C.d i : ℤ)) = 1 := funext fun i => by simp [hd i]
  refine h.map (otherEquiv hQ lam hν).toAlgHom fun n => le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact otherEquiv_mem_degreePiece hQ hν (hd'.symm ▸ hz)
  · exact ⟨_, hd' ▸ otherEquiv_symm_mem_grading hQ hν hz,
      (otherEquiv hQ lam hν).apply_symm_apply z⟩

end KLR.TensorProductAlgebra
