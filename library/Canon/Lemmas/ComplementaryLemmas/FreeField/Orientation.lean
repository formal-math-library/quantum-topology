import Canon.Lemmas.ComplementaryLemmas.FreeField.Field
import Canon.Lemmas.Minkowski.TimelikeCone

/-!
# The forward cone as a time orientation

The forward cone is a component of the timelike vectors, so it is a time orientation. The Lorentz
matrices that preserve it are the orthochronous Lorentz transformations. The translations and these
matrices act on the states of the free scalar field by unitary operators, and the energy is
positive.
-/

noncomputable section

namespace ComplementaryLemmas.FreeField

open Minkowski
open FockSpace (Fock)

variable {k : ℕ} {m : ℝ}

/-- The forward cone as a time orientation. -/
def forward (k : ℕ) : TimeOrientation (k + 1) :=
  ⟨Lorentz.futureCone (k + 1), timeVector k, by
    rw [timelike, Set.mem_ofPred_eq, form, LinearMap.BilinMap.toQuadraticMap_apply, pairing_self]
    exact timeVector_mem.1, by
    have h (v : Space (k + 1)) : MinkowskiSpace.form (k + 1) v v = form (k + 1) v := by
      rw [MinkowskiSpace.form_eq_sum, form, LinearMap.BilinMap.toQuadraticMap_apply, pairing_apply]
    have h₁ : Lorentz.futureCone (k + 1) = MinkowskiSpace.futureCone k := by
      ext v
      have h₂ : Lorentz.minkowskiForm (k + 1) v = MinkowskiSpace.form (k + 1) v v := by
        rw [h, form, LinearMap.BilinMap.toQuadraticMap_apply, pairing_self]
      exact ⟨fun hv => ⟨hv.2 0 rfl, h₂ ▸ hv.1⟩,
        fun hv => ⟨h₂ ▸ hv.2, fun i hi => (Fin.ext hi : i = 0) ▸ hv.1⟩⟩
    rw [h₁, ← MinkowskiSpace.connectedComponentIn_of_mem_futureCone (h₁ ▸ timeVector_mem)]
    simp only [h]
    rfl⟩

/-- The Lorentz matrices that preserve the forward cone, as orthochronous Lorentz
transformations. -/
def toLorentz (k : ℕ) : orthochronousGroup (forward k) →* Lorentz.orthochronousGroup (k + 1) :=
  (((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Space (k + 1))).toMonoidHom.comp
    Matrix.GeneralLinearGroup.toLin.toMonoidHom).comp
      ((lorentzGroup (k + 1)).subtype.comp (orthochronousGroup (forward k)).subtype)).codRestrict _
    fun A => ⟨fun v => by
      have h := A.1.2 v
      simp only [form, LinearMap.BilinMap.toQuadraticMap_apply, pairing_self] at h
      exact h, A.2⟩

/-- The transformation of a Lorentz matrix is its action on vectors. -/
theorem toLorentz_apply (A : orthochronousGroup (forward k)) (v : Space (k + 1)) :
    (toLorentz k A).1 v = (A : lorentzGroup (k + 1)) • v := rfl

/-- The translations as unitary operators on the states of the free scalar field. -/
def translationUnitary (k : ℕ) (m : ℝ) : Multiplicative (Space (k + 1)) →*
    unitary (Fock (OneParticle (k + 1) m) →L[ℂ] Fock (OneParticle (k + 1) m)) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp (translationRep (k + 1) m)

/-- The Lorentz transformations as unitary operators on the states of the free scalar field. -/
def lorentzUnitary (k : ℕ) (m : ℝ) : orthochronousGroup (forward k) →*
    unitary (Fock (OneParticle (k + 1) m) →L[ℂ] Fock (OneParticle (k + 1) m)) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp ((lorentzRep (k + 1) m).comp (toLorentz k))

/-- The free scalar field has positive energy. -/
theorem isPositiveEnergy_translationUnitary (hm : 0 < m) :
    IsPositiveEnergy (forward k) (translationUnitary k m) := fun ψ =>
  exists_measure_inner_translationRep hm ψ

end ComplementaryLemmas.FreeField
