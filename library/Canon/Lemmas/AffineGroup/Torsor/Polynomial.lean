/-
A constant family of torsors over the affine line comes from the base.
-/
import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Constant families over the affine line

Let `A` be a torsor algebra over `R[X]` and `ι : V → A` an equivariant map of comodule algebras
over `R` for which the evaluation `V[X] → A` at the coordinate is bijective. Then `V` is a torsor
algebra over `R` (`RightComodule.IsAlgebraCoaction.IsTorsor.of_polynomial`). With
`Canon.Lemmas.ClassicalLanglands.Bundle.Pencil.Algebra`, a torsor with connection on the
projective line over a `ℚ`-algebra thus comes from the base.
-/

noncomputable section

open TensorProduct Polynomial

namespace RightComodule.IsAlgebraCoaction.IsTorsor

variable {k H R A V : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [Algebra R[X] A] [IsScalarTower k R[X] A] [IsScalarTower R R[X] A]
  [CommRing V] [Algebra k V] [Algebra R V] [IsScalarTower k R V]
  {P : RightComodule k H A} {hP : P.IsAlgebraCoaction} {Q : RightComodule k H V}

/-- **A constant family of torsors comes from the base.** -/
theorem of_polynomial (h : hP.IsTorsor R[X]) (hQ : Q.IsAlgebraCoaction) (ι : V →ₐ[R] A)
    (hι : Q.IsEquivariant P (ι.restrictScalars k).toLinearMap)
    (hbij : Function.Bijective (eval₂RingHom (ι : V →+* A) (algebraMap R[X] A X))) :
    hQ.IsTorsor R := by
  let Φ : V[X] ≃+* A := RingEquiv.ofBijective _ hbij
  have hΦC : ∀ v, Φ (C v) = ι v := fun v ↦ eval₂_C (ι : V →+* A) _
  have hΦX : Φ X = algebraMap R[X] A X := eval₂_X (ι : V →+* A) _
  have hfι : ∀ v, constantCoeff (Φ.symm (ι v)) = v := fun v ↦ by
    rw [← hΦC, RingEquiv.symm_apply_apply, constantCoeff_apply, coeff_C_zero]
  let f : A →ₐ[R] V :=
    { (constantCoeff : V[X] →+* V).comp (Φ.symm : A →+* V[X]) with
      commutes' := fun r ↦ by
        show constantCoeff (Φ.symm (algebraMap R A r)) = _
        rw [← ι.commutes r, hfι] }
  have hfX : f (algebraMap R[X] A X) = 0 := by
    show constantCoeff (Φ.symm _) = 0
    rw [← hΦX, RingEquiv.symm_apply_apply, constantCoeff_apply, coeff_X_zero]
  have hsurj : ∀ v, f (ι v) = v := hfι
  -- the specialisation at zero is equivariant
  have hf : P.IsEquivariant Q (f.restrictScalars k).toLinearMap := by
    let ρf : A →+* V ⊗[k] H :=
      ((Algebra.TensorProduct.map (f.restrictScalars k) (AlgHom.id k H)).comp hP.algHom).toRingHom
    let fρ : A →+* V ⊗[k] H := (hQ.algHom.comp (f.restrictScalars k)).toRingHom
    have key : ρf.comp (Φ : V[X] →+* A) = fρ.comp (Φ : V[X] →+* A) := by
      refine Polynomial.ringHom_ext (fun v ↦ ?_) ?_
      · have h1 := LinearMap.congr_fun hι v
        simp only [LinearMap.comp_apply, AlgHom.coe_toLinearMap,
          AlgHom.restrictScalars_apply] at h1
        simp only [RingHom.comp_apply, hΦC, ρf, fρ,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, algHom_apply,
          AlgHom.restrictScalars_apply, hsurj, ← h1]
        induction Q.coact v using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [hsurj]
        | add a b ha hb => simp only [map_add, ha, hb]
      · have hX := mem_invariants.mp (h.isInvariantOver X)
        simp [ρf, fρ, hΦX, hX, hfX]
    refine LinearMap.ext fun a ↦ ?_
    obtain ⟨p, rfl⟩ := Φ.surjective a
    have := RingHom.congr_fun key p
    simp only [RingHom.comp_apply, ρf, fρ, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.comp_apply, algHom_apply] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rw [AlgHom.coe_toLinearMap, ← this]
    rfl
  have hinv : Q.IsInvariantOver R := fun r ↦ by
    have := hf.map_mem_invariants (h.isInvariantOver (C r))
    rwa [AlgHom.coe_toLinearMap, AlgHom.restrictScalars_apply, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
  refine ⟨hinv, ?_, h.bijective_relShear_of_isEquivariant hQ hinv (f.restrictScalars k) hf
    (fun p ↦ ⟨p.coeff 0, ?_⟩) fun x y _ hxy ↦ AlgHom.ext fun v ↦ ?_⟩
  · have := h.faithfullyFlat
    have : Module.FaithfullyFlat R R[X] :=
      Module.FaithfullyFlat.of_linearEquiv R (ℕ →₀ R) (Polynomial.basisMonomials R).repr
    have hA : Module.FaithfullyFlat R A := Module.FaithfullyFlat.trans R R[X] A
    have : Module.Flat R V := Module.Flat.of_retract ι.toLinearMap f.toLinearMap
      (LinearMap.ext hsurj)
    refine ⟨fun {m} hm htop ↦ ?_⟩
    have h1 : algebraMap R A 1 ∈ (m • ⊤ : Submodule R A) := by
      have hmap : Submodule.map ι.toLinearMap (m • (⊤ : Submodule R V)) ≤ m • ⊤ := by
        rw [Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top
      have := hmap (Submodule.mem_map_of_mem (f := ι.toLinearMap) (htop ▸ Submodule.mem_top (x := 1)))
      simpa using this
    refine Module.FaithfullyFlat.submodule_ne_top (R := R) (M := A) hm (eq_top_iff.2 fun a _ ↦ ?_)
    rw [map_one] at h1
    have hmul := Submodule.mem_map_of_mem (f := LinearMap.mulLeft R a) h1
    rw [LinearMap.mulLeft_apply, mul_one, Submodule.map_smul''] at hmul
    exact Submodule.smul_mono le_rfl le_top hmul
  · induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [coeff_add, map_add, hp, hq, map_add, map_add]
    | monomial i a =>
      rw [AlgHom.restrictScalars_apply, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow,
        map_pow, hfX, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, f.commutes]
      rcases i with _ | i <;> simp
  · have := DFunLike.congr_fun hxy (ι v)
    simpa [hsurj] using this

end RightComodule.IsAlgebraCoaction.IsTorsor
