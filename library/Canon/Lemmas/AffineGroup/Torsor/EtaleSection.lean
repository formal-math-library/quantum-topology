import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.RingTheory.SmoothEtaleSection
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Points of a smooth torsor after an etale covering

Over an infinite field a torsor under a smooth affine group has points etale locally on its base.

## Main results

* `RightComodule.IsAlgebraCoaction.IsTorsor.exists_etale_point`: the points.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace RightComodule.IsAlgebraCoaction.IsTorsor

variable {k H R A : Type u} [Field k] [Infinite k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] [Algebra R A]
  [IsScalarTower k R A] {P : RightComodule k H A} {hP : P.IsAlgebraCoaction}

/-- A point of the base of a smooth torsor lifts to the torsor after an etale covering. -/
theorem exists_etale_point (h : hP.IsTorsor R) {T : CommAlgCat.{u} k} (y : R →ₐ[k] T) :
    ∃ (T' : CommAlgCat.{u} k) (f : T ⟶ T') (x : A →ₐ[k] T'),
      f.hom.toRingHom.Etale ∧ f.hom.toRingHom.FaithfullyFlat ∧
        ∀ r, x (algebraMap R A r) = f.hom (y r) := by
  let _ : Algebra R T := y.toRingHom.toAlgebra
  have : IsScalarTower k R T := .of_algebraMap_eq fun c ↦ (y.commutes c).symm
  have := h.faithfullyFlat
  have := h.smooth
  obtain ⟨S, _, _, hS, hS', ⟨φ⟩⟩ := Algebra.Smooth.exists_etale_faithfullyFlat_algHom k
    (R := T) (A := TensorProduct R T A) PrimeSpectrum.comap_surjective_of_faithfullyFlat
  let _ : Algebra k S := ((algebraMap T S).comp (algebraMap k T)).toAlgebra
  have : IsScalarTower k T S := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨CommAlgCat.of k S, CommAlgCat.ofHom (IsScalarTower.toAlgHom k T S),
    (φ.restrictScalars k).comp ((Algebra.TensorProduct.includeRight :
      A →ₐ[R] TensorProduct R T A).restrictScalars k),
    RingHom.etale_algebraMap.2 hS, RingHom.faithfullyFlat_algebraMap_iff.2 hS', fun r ↦ ?_⟩
  show φ (1 ⊗ₜ[R] algebraMap R A r) = algebraMap T S (y r)
  rw [← φ.commutes (y r), Algebra.TensorProduct.algebraMap_apply]
  refine congrArg φ ?_
  rw [Algebra.algebraMap_eq_smul_one (A := A), ← TensorProduct.smul_tmul]
  simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

end RightComodule.IsAlgebraCoaction.IsTorsor
