import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.LineSymbol
import Canon.Lemmas.DerivedGeometry.SingularSupport.AnnihilatesImageSmooth

/-!
# Covectors on the product with a line with values in fields

## Main results

* `DifferentialFrame.exists_comap_eval₂Hom_snoc_eq`: covectors on the product with a line that are
  constant along the line and lie over a covector of the base.
-/

noncomputable section

universe u

open MvPolynomial

namespace DifferentialFrame

variable {B K : Type u} [CommRing B] [Field K] {n : ℕ}

/-- **Covectors that are constant along the line** over a given one with values in a field are
given by values in larger fields. -/
theorem exists_comap_eval₂Hom_snoc_eq {q : B →+* K} {η : Fin n → K}
    {P : PrimeSpectrum (MvPolynomial (Fin (n + 1)) (Polynomial B))}
    (hX : X (Fin.last n) ∈ P.asIdeal)
    (hP : P.comap (lineSymbol B n) = PrimeSpectrum.comap (eval₂Hom q η) ⊥) :
    ∃ (L : Type u) (_ : Field L) (τ : K →+* L) (q' : Polynomial B →+* L),
      q'.comp Polynomial.C = τ.comp q ∧
        PrimeSpectrum.comap (eval₂Hom q' (Fin.snoc (τ ∘ η) 0)) ⊥ = P := by
  let f := algebraMap (MvPolynomial (Fin (n + 1)) (Polynomial B)) P.asIdeal.ResidueField
  have hf : RingHom.ker f = P.asIdeal := Ideal.ker_algebraMap_residueField P.asIdeal
  obtain ⟨L, _, τ, τ', h⟩ := RingHom.exists_field_comp_eq_comp (eval₂Hom q η)
    (f.comp (lineSymbol B n)) (by
      rw [← RingHom.comap_ker, hf]
      exact congrArg PrimeSpectrum.asIdeal hP.symm)
  have h1 : eval₂Hom ((τ'.comp f).comp C) (Fin.snoc (τ ∘ η) 0) = τ'.comp f := by
    refine MvPolynomial.ringHom_ext (by simp) fun i => ?_
    rw [eval₂Hom_X']
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      exact ((congrArg τ' (hf.ge hX : f _ = 0)).trans (map_zero τ')).symm
    · rw [Fin.snoc_castSucc]
      simpa [lineSymbol] using DFunLike.congr_fun h (X i)
  refine ⟨L, inferInstance, τ, (τ'.comp f).comp C, ?_, ?_⟩
  · ext b
    simpa [lineSymbol] using (DFunLike.congr_fun h (C b)).symm
  · rw [h1]
    exact PrimeSpectrum.ext ((RingHom.ker_comp_of_injective f τ'.injective).trans hf)

/-- Covectors with values in larger fields are constant along the line if their last value is
zero. -/
theorem comap_comap_eval₂Hom_snoc {L : Type u} [Field L] {q : B →+* K} {η : Fin n → K}
    {τ : K →+* L} {q' : Polynomial B →+* L} (h : q'.comp Polynomial.C = τ.comp q) :
    X (Fin.last n) ∈ (PrimeSpectrum.comap (eval₂Hom q' (Fin.snoc (τ ∘ η) 0)) ⊥).asIdeal ∧
      PrimeSpectrum.comap (lineSymbol B n)
        (PrimeSpectrum.comap (eval₂Hom q' (Fin.snoc (τ ∘ η) 0)) ⊥) =
          PrimeSpectrum.comap (eval₂Hom q η) ⊥ := by
  constructor
  · change eval₂Hom q' (Fin.snoc (τ ∘ η) 0) (X (Fin.last n)) = 0
    simp
  · have h1 : (eval₂Hom q' (Fin.snoc (τ ∘ η) 0)).comp (lineSymbol B n) =
        τ.comp (eval₂Hom q η) := by
      refine MvPolynomial.ringHom_ext (fun b => ?_) fun i => by simp [lineSymbol]
      simpa [lineSymbol] using DFunLike.congr_fun h b
    rw [← PrimeSpectrum.comap_comp_apply, h1]
    exact PrimeSpectrum.ext (RingHom.ker_comp_of_injective _ τ.injective)

end DifferentialFrame
