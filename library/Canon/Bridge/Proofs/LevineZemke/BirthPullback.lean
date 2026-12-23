/-
Pulling polynomials back through the birth of a component.
-/
import Canon.Bridge.Proofs.LevineZemke.PointCalculus
import Canon.Lemmas.Combinatorics.SaddleGraphPullback

/-!
# Pulling polynomials back through the birth of a component

A map that takes each old variable to itself, and that its partner undoes once the new variable
stands between them and kills without it, pulls a polynomial back to its coefficient of the new
variable.

## Main results

* `Canon.LinkHomology.eqOnHomology_pullback_birth`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology

variable {R : Type*} [CommRing R] {Z W : DrawnDiagram}

/-- A map that takes each variable to another one takes polynomials to the renamed ones. -/
theorem eqOnHomology_componentAction_rename_source
    (t : Fin Z.link.numComponents → Fin W.link.numComponents)
    {F : Chains R Z.diagram →ₗ[R] Chains R W.diagram}
    (h : ∀ i, EqOnHomology R (componentAction R W (X (t i)) ∘ₗ F)
      (F ∘ₗ componentAction R Z (X i)))
    (q : MvPolynomial (Fin Z.link.numComponents) ℤ) :
    EqOnHomology R (componentAction R W (rename t q) ∘ₗ F) (F ∘ₗ componentAction R Z q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine EqOnHomology.of_eq (LinearMap.ext fun v => ?_)
    simp [← algebraMap_eq, -zsmul_eq_mul]
  | add p q hp hq =>
    simpa only [map_add, LinearMap.add_comp, LinearMap.comp_add] using hp.add hq
  | mul_X p j hp =>
    rw [map_mul (rename t), rename_X, map_mul (componentAction R W), map_mul (componentAction R Z),
      Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc]
    refine ((h j).comp_left (khovanovDifferential_comp_componentAction R W _)).trans ?_
    rw [← LinearMap.comp_assoc]
    exact hp.comp_right (khovanovDifferential_comp_componentAction R Z _)

/-- Where the square of a variable vanishes a polynomial in it acts through its first two
coefficients. -/
theorem eqOnHomology_componentAction_one_variable (j : Fin W.link.numComponents)
    (h : EqOnHomology R (componentAction R W (X j) ∘ₗ componentAction R W (X j)) 0)
    (b : MvPolynomial Unit ℤ) :
    EqOnHomology R (componentAction R W (rename (fun _ => j) b))
      ((coeff 0 b) • LinearMap.id +
        (coeff (Finsupp.equivFunOnFinite.symm 1) b) • componentAction R W (X j)) := by
  classical
  have hone : (Finsupp.equivFunOnFinite.symm 1 : Unit →₀ ℕ) = Finsupp.single () 1 := by
    ext; simp
  induction b using MvPolynomial.induction_on with
  | C a =>
    refine EqOnHomology.of_eq ?_
    rw [rename_C, hone, ← algebraMap_eq, AlgHom.commutes, coeff_C, coeff_C,
      if_pos rfl, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, zero_smul, add_zero,
      Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id]
  | add p q hp hq =>
    refine EqOnHomology.trans ?_ ((hp.add hq).trans (EqOnHomology.of_eq ?_))
    · exact EqOnHomology.of_eq (by rw [map_add, map_add])
    · rw [coeff_add, coeff_add, add_smul, add_smul]; abel
  | mul_X p i hp =>
    have hD := khovanovDifferential_comp_componentAction R W (X j)
    rw [map_mul, rename_X, map_mul, Module.End.mul_eq_comp]
    refine (hp.comp_right hD).trans ?_
    rw [coeff_mul_X', coeff_mul_X', hone, if_neg (by simp), if_pos (by simp)]
    rw [show Finsupp.single () 1 - Finsupp.single i (1 : ℕ) = 0 by ext; simp, zero_smul, zero_add,
      LinearMap.add_comp, LinearMap.smul_comp, LinearMap.smul_comp, LinearMap.id_comp]
    have e := h.zsmul (coeff (Finsupp.single () 1) p)
    rw [smul_zero] at e
    simpa using (EqOnHomology.refl (coeff 0 p • componentAction R W (X j))).add e

/-- **Pulling back through the birth of a component.** -/
theorem eqOnHomology_pullback_birth
    (e : Fin W.link.numComponents ≃ Fin Z.link.numComponents ⊕ Unit)
    {ψ : Chains R Z.diagram →ₗ[R] Chains R W.diagram}
    {ψ' : Chains R W.diagram →ₗ[R] Chains R Z.diagram}
    (hψ : khovanovDifferential R W.diagram ∘ₗ ψ = ψ ∘ₗ khovanovDifferential R Z.diagram)
    (hψ' : khovanovDifferential R Z.diagram ∘ₗ ψ' = ψ' ∘ₗ khovanovDifferential R W.diagram)
    (hold : ∀ i, EqOnHomology R (componentAction R W (X (e.symm (.inl i))) ∘ₗ ψ)
      (ψ ∘ₗ componentAction R Z (X i)))
    (hzero : EqOnHomology R (ψ' ∘ₗ ψ) 0) {σ : R}
    (hone : EqOnHomology R (σ • (ψ' ∘ₗ componentAction R W (X (e.symm (.inr ()))) ∘ₗ ψ))
      LinearMap.id)
    (hsq : EqOnHomology R (componentAction R W (X (e.symm (.inr ()))) ∘ₗ
      componentAction R W (X (e.symm (.inr ())))) 0)
    (q : MvPolynomial (Fin W.link.numComponents) ℤ) :
    EqOnHomology R (σ • (ψ' ∘ₗ componentAction R W q ∘ₗ ψ))
      (componentAction R Z (SaddleGraph.bornCoeff _ Unit (rename e q))) := by
  obtain ⟨P, rfl⟩ : ∃ P, rename e.symm P = q := ⟨rename e q, by simp [rename_rename]⟩
  rw [show rename e (rename e.symm P) = P by simp [rename_rename]]
  induction P using SaddleGraph.induction_on_mul with
  | hadd p q hp hq =>
    simpa only [map_add, SaddleGraph.bornCoeff_add, LinearMap.add_comp, LinearMap.comp_add,
      smul_add] using hp.add hq
  | hmul a b =>
    have hmid : EqOnHomology R (σ • (ψ' ∘ₗ componentAction R W
        (rename (fun _ => e.symm (.inr ())) b) ∘ₗ ψ))
        (coeff (Finsupp.equivFunOnFinite.symm 1) b •
          (LinearMap.id : Chains R Z.diagram →ₗ[R] _)) := by
      refine ((((eqOnHomology_componentAction_one_variable _ hsq b).comp_right hψ).comp_left
        hψ').smul σ).trans ?_
      simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
        LinearMap.id_comp, smul_add]
      rw [smul_comm σ (coeff 0 b), smul_comm σ (coeff (Finsupp.equivFunOnFinite.symm 1) b)]
      have e0 := (hzero.smul σ).zsmul (coeff 0 b)
      rw [smul_zero, smul_zero] at e0
      simpa using e0.add (hone.zsmul (coeff (Finsupp.equivFunOnFinite.symm 1) b))
    rw [SaddleGraph.bornCoeff_rename_mul, map_mul, rename_rename, rename_rename,
      map_mul (componentAction R W), map_mul (componentAction R Z),
      show C (coeff (Finsupp.equivFunOnFinite.symm 1) b) =
        algebraMap ℤ (MvPolynomial (Fin Z.link.numComponents) ℤ) _ from rfl, AlgHom.commutes,
      show componentAction R W (rename (e.symm ∘ Sum.inl) a) *
          componentAction R W (rename (e.symm ∘ Sum.inr) b) =
        componentAction R W (rename (e.symm ∘ Sum.inr) b) *
          componentAction R W (rename (e.symm ∘ Sum.inl) a) by
        rw [← map_mul, ← map_mul, mul_comm],
      ← Algebra.commutes, ← Algebra.smul_def, Module.End.mul_eq_comp, LinearMap.comp_assoc]
    refine ((((eqOnHomology_componentAction_rename_source (e.symm ∘ Sum.inl) hold a).comp_left
      (khovanovDifferential_comp_componentAction R W _)).comp_left hψ').smul σ).trans ?_
    refine EqOnHomology.trans (EqOnHomology.of_eq ?_)
      ((hmid.comp_right (khovanovDifferential_comp_componentAction R Z a)).trans
        (EqOnHomology.of_eq ?_))
    · rw [LinearMap.smul_comp]; rfl
    · rw [LinearMap.smul_comp, LinearMap.id_comp]

end Canon.LinkHomology

end
