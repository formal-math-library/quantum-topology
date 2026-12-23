import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicCriterion

/-!
# Differential frames over isomorphic rings of functions

## Main definitions and results

* `DifferentialFrame.mapFunctions`: a frame moved along an isomorphism of the rings of functions.
* `DifferentialFrame.mem_characteristicPrimes_mapFunctions_iff`: the characteristic varieties.
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable {R S D : Type*} [CommRing R] [CommRing S] [Ring D] {n : ℕ}
  (Φ : DifferentialFrame R D n) (σ : R ≃+* S)

private theorem normalFormHom_comp (p : MvPolynomial (Fin n) S) :
    normalFormHom (Φ.coeff.comp σ.symm.toRingHom) Φ.op Φ.op_commute p =
      Φ.nf (map σ.symm.toRingHom p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α s =>
    rw [map_monomial, nf_monomial, normalFormHom]
    exact AddMonoidAlgebra.liftNC_single _ _ _ _
  | add p q hp hq => simp only [map_add, hp, hq]

/-- A frame moved along an isomorphism of the rings of functions. -/
def mapFunctions : DifferentialFrame S D n where
  coeff := Φ.coeff.comp σ.symm.toRingHom
  der i := .mk' ((σ : R →+ S).toIntLinearMap ∘ₗ (Φ.der i : R →ₗ[ℤ] R) ∘ₗ
    (σ.symm : S →+ R).toIntLinearMap) fun a b => by simp
  op := Φ.op
  op_commute := Φ.op_commute
  op_coeff i f := by
    refine (Φ.op_coeff i (σ.symm f)).trans (congrArg _ (congrArg Φ.coeff ?_))
    exact (σ.symm_apply_apply _).symm
  normalForm_bijective := by
    convert Φ.nf.bijective.comp (mapEquiv (Fin n) σ.symm).bijective using 1
    exact funext (normalFormHom_comp Φ σ)

variable {M : Type*} [AddCommGroup M] [Module D M]

theorem mapFunctions_nf_symm (P : D) :
    (Φ.mapFunctions σ).nf.symm P = map σ.toRingHom (Φ.nf.symm P) := by
  rw [AddEquiv.symm_apply_eq]
  refine Eq.trans ?_ (normalFormHom_comp Φ σ _).symm
  rw [map_map, show σ.symm.toRingHom.comp σ.toRingHom = .id R by ext; simp, map_id,
    AddEquiv.apply_symm_apply]

/-- **The characteristic variety** over an isomorphic ring of functions. -/
theorem mem_characteristicPrimes_mapFunctions_iff {θ : PrimeSpectrum (MvPolynomial (Fin n) S)} :
    θ ∈ (Φ.mapFunctions σ).characteristicPrimes M ↔
      θ.comap (map σ.toRingHom) ∈ Φ.characteristicPrimes M := by
  have h1 (a : ℕ) (P : D) : P ∈ (Φ.mapFunctions σ).orderLT a ↔ P ∈ Φ.orderLT a := by
    rw [mem_orderLT, mem_orderLT, mem_polyLT, mem_polyLT, mapFunctions_nf_symm]
    refine forall_congr' fun α => imp_congr_left (not_congr ?_)
    rw [coeff_map]
    exact map_eq_zero_iff σ σ.injective
  have h2 (a : ℕ) (P : D) : (Φ.mapFunctions σ).symbol a P = map σ.toRingHom (Φ.symbol a P) := by
    ext α
    rw [symbol_apply, symbol_apply, mapFunctions_nf_symm, coeff_homogeneousComponent, coeff_map,
      coeff_map, coeff_homogeneousComponent]
    split_ifs
    · rfl
    · exact (map_zero σ).symm
  rw [← not_iff_not, notMem_characteristicPrimes_iff, notMem_characteristicPrimes_iff]
  simp only [h1, h2]
  rfl

end DifferentialFrame
