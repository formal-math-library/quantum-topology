import Canon.Lemmas.ClassicalLanglands.LocalFrame.RelativeCoordinates
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.Basic

/-!
# Coordinates of polynomial rings

## Main results

* `DerivedGeometry.CoordinateSystem.apply_algebraMap`: derivations of an extension.
* `DerivedGeometry.CoordinateSystem.exists_mvPolynomial`: coordinates of a polynomial ring.
-/

noncomputable section

open KaehlerDifferential TensorProduct

namespace DerivedGeometry.CoordinateSystem

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Derivations of an algebra and of an extension are compatible if they are so on coordinates. -/
theorem apply_algebraMap {B ι : Type*} [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (c : CoordinateSystem k A ι) {D : Derivation k A A}
    {D' : Derivation k B B} (h : ∀ i, D' (algebraMap A B (c.coord i)) =
      algebraMap A B (D (c.coord i))) (a : A) : D' (algebraMap A B a) = algebraMap A B (D a) :=
  Derivation.congr_fun (c.derivation_ext (d := D'.compAlgebraMap A)
    (e := (Algebra.linearMap A B).compDer D) h) a

/-- **Coordinates of an algebra and the variables are coordinates of a polynomial ring.** -/
theorem exists_mvPolynomial {m : ℕ} (c : CoordinateSystem k A (Fin m)) (r : ℕ) :
    ∃ c' : CoordinateSystem k (MvPolynomial (Fin r) A) (Fin (m + r)),
      (∀ i, c'.coord (Fin.castAdd r i) = .C (c.coord i)) ∧
        ∀ j, c'.coord (Fin.natAdd m j) = .X j := by
  let B := MvPolynomial (Fin r) A
  let β : Module.Basis (Fin r) B Ω[B⁄A] := KaehlerDifferential.mvPolynomialBasis A (Fin r)
  let g : Ω[B⁄A] →ₗ[B] Ω[B⁄k] := β.constr ℕ fun j => D k B (.X j)
  have hg : KaehlerDifferential.map k A B B ∘ₗ g = LinearMap.id := β.ext fun j => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.id_apply, map_D]
    exact (KaehlerDifferential.mvPolynomialBasis_apply A (Fin r) j).symm
  have hinj : Function.Injective (mapBaseChange k A B) := by
    have : Subsingleton (Algebra.H1Cotangent A B) := inferInstance
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A B x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  let E := ((exact_mapBaseChange_map k A B).splitSurjectiveEquiv hinj ⟨g, hg⟩).1.symm
  let b := (((c.basis.baseChange B).prod β).map E).reindex finSumFinEquiv
  refine ⟨⟨Fin.append (fun i => algebraMap A B (c.coord i)) .X, b, fun i => ?_⟩,
    fun i => by simp [B], fun j => by simp⟩
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · refine Eq.trans (b := E (c.basis.baseChange B i, 0)) (by simp [b]) ?_
    change (mapBaseChange k A B ∘ₗ LinearMap.fst B (B ⊗[A] Ω[A⁄k]) Ω[B⁄A] +
      g ∘ₗ LinearMap.snd B (B ⊗[A] Ω[A⁄k]) Ω[B⁄A])
      (c.basis.baseChange B i, 0) = _
    simp [c.basis_apply]
    rfl
  · refine Eq.trans (b := E (0, β j)) (by simp [b]) ?_
    change (mapBaseChange k A B ∘ₗ LinearMap.fst B (B ⊗[A] Ω[A⁄k]) Ω[B⁄A] +
      g ∘ₗ LinearMap.snd B (B ⊗[A] Ω[A⁄k]) Ω[B⁄A])
      (0, β j) = _
    simp [g]
    rfl

end DerivedGeometry.CoordinateSystem
