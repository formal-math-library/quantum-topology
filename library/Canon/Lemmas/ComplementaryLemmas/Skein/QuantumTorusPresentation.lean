import Canon.Lemmas.Skein.QuantumTorusRankTwo
import Canon.RingTheory.NoncommutativeTorus.Basic

/-!
# The quantum torus of rank two by two units and one relation

The quantum torus presented by units `l`, `m` with `l * m = t ^ 2 • (m * l)` is the twisted group
algebra of `ℤ × ℤ` for the determinant.
-/

open Skein.QuantumTorus

noncomputable section

namespace ComplementaryLemmas.QuantumTorusPresentation

variable {k : Type*} [CommRing k] (t : kˣ)

/-- The relation of the two units. -/
theorem l_mul_m : (QuantumTorus.l t * QuantumTorus.m t : QuantumTorus k t) =
    ((t ^ (2 : ℤ) : kˣ) : k) • (QuantumTorus.m t * QuantumTorus.l t : QuantumTorus k t) := by
  have h := RingQuot.mkAlgHom_rel k (s := QuantumTorus.rel k t) ⟨rfl, rfl⟩
  rw [← mul_one (QuantumTorus.commScalar t : k), ← MonoidAlgebra.smul_single', map_smul] at h
  simpa [QuantumTorus.l, QuantumTorus.m, QuantumTorus.unitOf, ← map_mul,
    MonoidAlgebra.single_mul_single, QuantumTorus.commScalar] using! h

/-- The relation of the same units in the twisted group algebra. -/
theorem eUnit_mul_eUnit : (eUnit t Skein.detForm (1, 0) * eUnit t Skein.detForm (0, 1) :
      Skein.QuantumTorus k t Skein.detForm) =
    (QuantumTorus.commScalar t : k) • (eUnit t Skein.detForm (0, 1) * eUnit t Skein.detForm (1, 0)) :=
  Skein.QuantumTorus.l_mul_m

/-- Algebra maps that agree on `l` and `m` are equal. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra k A] {f g : QuantumTorus k t →ₐ[k] A}
    (hl : f (QuantumTorus.l t) = g (QuantumTorus.l t))
    (hm : f (QuantumTorus.m t) = g (QuantumTorus.m t)) : f = g :=
  RingQuot.ringQuot_ext' k f g (MonoidAlgebra.algHom_ext'
    (FreeGroup.ext_hom _ _ (Fin.forall_fin_two.2 ⟨hl, hm⟩)) (Subsingleton.elim _ _))

/-- **The presented quantum torus is the twisted group algebra.** -/
def equiv : QuantumTorus k t ≃ₐ[k] Skein.QuantumTorus k t Skein.detForm :=
  have hL : QuantumTorus.lift t _ _ (eUnit_mul_eUnit t) (QuantumTorus.l t) =
      e t Skein.detForm (1, 0) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp [coe_eUnit])
  have hM : QuantumTorus.lift t _ _ (eUnit_mul_eUnit t) (QuantumTorus.m t) =
      e t Skein.detForm (0, 1) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp [coe_eUnit])
  AlgEquiv.ofAlgHom (QuantumTorus.lift t _ _ (eUnit_mul_eUnit t)) (liftLM _ _ (l_mul_m t))
    (algHom_ext_lm (by simp [liftLM_l, hL]) (by simp [liftLM_m, hM]))
    (algHom_ext t (by simp [liftLM_l, hL]) (by simp [liftLM_m, hM]))

/-- The normalised monomials correspond to the generators. -/
theorem equiv_rieffelGen (p r : ℤ) :
    equiv t (QuantumTorus.rieffelGen t p r) = e t Skein.detForm (p, r) :=
  (equiv t).eq_symm_apply.1 (liftLM_e _ _ (l_mul_m t) (p, r)).symm

end ComplementaryLemmas.QuantumTorusPresentation
