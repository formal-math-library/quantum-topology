import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LocusCharts
import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition
import Canon.Lemmas.DerivedGeometry.PointZeroRing
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AlgebraPoint

/-!
# Affine space over an affine

Adjoining finitely many variables to a dg algebra is smooth on `H₀`; with a variable adjoined `H₀` is
ramified over the ground ring, which is quasi-smooth and of finite type over itself.

## Main results

* `CommDGAlgCat.smooth_zeroHomologyMap_toAdjoinVariables`
* `CommDGAlgCat.not_formallyUnramified_adjoinVariables`
* `DerivedGeometry.isQuasiSmoothAlgebra_groundSemifree`
-/

universe u

open CategoryTheory

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] (A : CommDGAlgCat.{u} k)

/-- The map on `H₀` of adjoining variables is the inclusion of the constants. -/
theorem homologyZeroMap_toAdjoinVariables (σ : Type) : homologyZeroMap (toAdjoinVariables A σ) =
    (polynomialPresentation (𝟙 (adjoinVariables A σ))).comp MvPolynomial.C :=
  RingHom.ext fun c => by
    obtain ⟨c, rfl⟩ := zeroCycleClass_surjective c
    exact (MvPolynomial.eval₂Hom_C _ _ _).symm

/-- Adjoining finitely many variables is smooth on `H₀`. -/
theorem smooth_zeroHomologyMap_toAdjoinVariables (d : ℕ) :
    (zeroHomologyMap (toAdjoinVariables A (Fin d))).toRingHom.Smooth := by
  have : Algebra.Smooth A.homologyZero (MvPolynomial (Fin d) A.homologyZero) := {}
  rw [← DerivedGeometry.mapZeroHomology_eq_zeroHomologyMap, ← smooth_homologyZeroMap_iff,
    homologyZeroMap_toAdjoinVariables]
  exact (RingHom.smooth_algebraMap.2 this).comp
    (RingHom.Smooth.of_bijective (variablesPresentation_bijective A (Fin d)))

/-- With a variable adjoined `H₀` is ramified over the ground ring. -/
theorem not_formallyUnramified_adjoinVariables [Nontrivial A.zeroHomology] :
    ¬ Algebra.FormallyUnramified k (adjoinVariables A (Fin 1)).zeroHomology := by
  intro h
  obtain ⟨eA, heA⟩ := exists_zeroHomologyEquiv A
  obtain ⟨eB, heB⟩ := exists_zeroHomologyEquiv (adjoinVariables A (Fin 1))
  let E := RingEquiv.ofBijective _ (variablesPresentation_bijective A (Fin 1))
  let _ : Algebra k A.homologyZero := (eA.toRingHom.comp (algebraMap k A.zeroHomology)).toAlgebra
  let e : (adjoinVariables A (Fin 1)).zeroHomology ≃ₐ[k] MvPolynomial (Fin 1) A.homologyZero :=
    AlgEquiv.ofRingEquiv (f := eB.trans E.symm) fun c => by
      refine E.injective ((E.apply_symm_apply _).trans ((heB (algebraMap k _ c)).trans
        (Eq.trans ?_ (RingHom.congr_fun (homologyZeroMap_toAdjoinVariables A (Fin 1)) _))))
      have hc : zeroCyclesMap (toAdjoinVariables A (Fin 1)) (algebraMap k _ c) =
          algebraMap k _ c := Subtype.ext ((toAdjoinVariables A (Fin 1)).hom.toAlgHom.commutes c)
      exact (congrArg (zeroCycleClass (adjoinVariables A (Fin 1))) hc.symm).trans
        ((homologyZeroMap_zeroCycleClass _ _).symm.trans
          (congrArg (homologyZeroMap (toAdjoinVariables A (Fin 1))) (heA (algebraMap k _ c)).symm))
  have := eA.injective.nontrivial
  have : Algebra.FormallyUnramified k (MvPolynomial (Fin 1) A.homologyZero) := .of_equiv e
  have := Algebra.FormallyUnramified.of_restrictScalars k A.homologyZero
    (MvPolynomial (Fin 1) A.homologyZero)
  exact (KaehlerDifferential.mvPolynomialBasis A.homologyZero (Fin 1)).ne_zero 0
    (Subsingleton.elim _ _)

end CommDGAlgCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- `H₀` of the ground algebra is of finite type. -/
theorem finiteType_zeroHomology_groundAlgebra :
    Algebra.FiniteType k (groundAlgebra k).zeroHomology :=
  .of_surjective (Algebra.ofId k _) Prestack.bijective_algebraMap_zeroHomology_groundAlgebra.2

/-- The ground algebra is quasi-smooth. -/
theorem isQuasiSmoothAlgebra_groundSemifree [Algebra ℚ k] [IsNoetherianRing k] :
    DG.IsQuasiSmoothAlgebra (groundSemifree k) := by
  have : Algebra.Smooth k (groundAlgebra k).zeroHomology := RingHom.smooth_algebraMap.1
    (RingHom.Smooth.of_bijective Prestack.bijective_algebraMap_zeroHomology_groundAlgebra)
  exact isQuasiSmoothAlgebra_of_smooth_zeroHomology (isSemifree_groundAlgebra k)
    fun q hq z hz _ => ⟨0, zero_mem _, (map_zero _).trans
      (eq_zero_of_mem_groundDeg k (by omega) hz).symm⟩

end DerivedGeometry

end
