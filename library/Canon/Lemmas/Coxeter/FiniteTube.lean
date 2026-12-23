/-
The complement in the tube over the Tits cone of a finite Coxeter group.
-/
import Canon.Lemmas.Coxeter.ArtinKPiOne.TitsInterior
import Canon.Lemmas.Coxeter.Deligne.Cover

/-!
# The complement in the tube for a finite Coxeter group

The Tits cone of a finite Coxeter group is the whole dual space, and the canonical bilinear form
identifies this space with `V`.  So the complement of the reflection arrangement in the tube over
the Tits cone is then the complement in the complexification of `V`, and both have the same orbit
space.

## Main results

* `CoxeterMatrix.exists_equiv_mem_tubeArrangementComplement_iff`
* `CoxeterMatrix.nonempty_homeomorph_tubeOrbitSpace`
-/

namespace CoxeterMatrix

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Finite M.Group]

/-- **For a finite Coxeter group the complement in the tube is the complement in `V_ℂ`**: the
canonical bilinear form gives an equivariant isomorphism of `V` with the dual space, which carries
the one onto the other. -/
theorem exists_equiv_mem_tubeArrangementComplement_iff :
    ∃ Θ : (B → ℝ) ≃L[ℝ] (B → ℝ), (∀ v s, Θ v s = ∑ r, v r * M.geometricCartanMatrix r s) ∧
      (∀ w v, Θ (M.titsRepresentation w v) = M.dualTitsRepresentation w (Θ v)) ∧
        ∀ p, p ∈ M.complexArrangementComplement ↔ (Θ p.1, Θ p.2) ∈ M.tubeArrangementComplement := by
  refine ⟨M.dualCoordsEquiv, M.toDualCoords_apply, M.dualCoordsEquiv_titsRepresentation,
    fun p => ?_⟩
  rw [M.mem_complexArrangementComplement_iff, M.tubeArrangementComplement_eq]
  refine ⟨fun h => ⟨M.mem_interior_titsCone_iff.2 ?_, h⟩, fun h => h.2⟩
  obtain ⟨w, hw⟩ := M.exists_nonneg_of_finite (M.dualCoordsEquiv p.1)
  exact ⟨w, hw, inferInstance⟩

/-- For a finite Coxeter group the orbit space over the Tits cone is the orbit space of the
complement in `V_ℂ`. -/
theorem nonempty_homeomorph_tubeOrbitSpace :
    Nonempty (M.titsRepresentation.DiagonalOrbitSpace M.complexArrangementComplement ≃ₜ
      M.dualTitsRepresentation.DiagonalOrbitSpace M.tubeArrangementComplement) := by
  obtain ⟨Θ, -, hΘ, h⟩ := M.exists_equiv_mem_tubeArrangementComplement_iff
  let e : M.complexArrangementComplement ≃ₜ M.tubeArrangementComplement :=
    (Θ.toHomeomorph.prodCongr Θ.toHomeomorph).subtype h
  have he (p q : M.complexArrangementComplement) :
      (M.titsRepresentation.diagonalOrbitSetoid _).r p q ↔
        (M.dualTitsRepresentation.diagonalOrbitSetoid _).r (e p) (e q) := by
    refine exists_congr fun w => ?_
    simp only [Prod.ext_iff]
    exact and_congr (by rw [← Θ.injective.eq_iff, hΘ]; rfl) (by rw [← Θ.injective.eq_iff, hΘ]; rfl)
  exact ⟨{
    toEquiv := Quotient.congr e.toEquiv he
    continuous_toFun := e.continuous.quotient_map' fun p q => (he p q).1
    continuous_invFun := e.symm.continuous.quotient_map' fun p q h => by
      rw [he]
      simpa using h }⟩

end CoxeterMatrix
