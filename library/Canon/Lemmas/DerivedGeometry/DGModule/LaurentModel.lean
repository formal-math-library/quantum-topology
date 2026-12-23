import Canon.Lemmas.DerivedGeometry.DGModule.TensorPolynomial
import Canon.Lemmas.DerivedGeometry.FlatDescent.LocalisationFlat
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.Local
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.ZeroHomology

/-!
# A semifree model of the Laurent polynomials

Inverting the coordinate in the semifree polynomial algebra of a line gives a semifree algebra
with two maps from it, sending the coordinate to itself and to its inverse.  Both are flat
localisations at the coordinate: they are the two charts of a projective line restricted to their
intersection.

## Main results

* `DerivedGeometry.subsingleton_homologyModule_of_isFlatMap`: flat maps keep homology in degree
  zero only.
* `DerivedGeometry.exists_laurent_model`.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The target of a flat map has no homology in a degree where the source has none. -/
theorem subsingleton_homologyModule_of_isFlatMap {A B : CommDGAlgCat.{u} k} {f : A ⟶ B}
    (hf : IsFlatMap f) {n : ℤ} [Subsingleton (A.homologyModule n)] :
    Subsingleton (B.homologyModule n) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  let := (homologyZeroMap f).toAlgebra
  obtain ⟨z, rfl⟩ := ((LinearMap.isSemilinearBaseChange_iff _).1 (hf.2 n)).2 y
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul s m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero, map_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]

/-- A cycle of degree zero is the image of the coordinate under a map from the line. -/
theorem exists_map_of_cycle {B : CommDGAlgCat.{u} k} (b : B.zeroCycles) :
    ∃ ψ : (polynomialDGAlgebra k 1).1 ⟶ B, ψ.hom.toAlgHom (MvPolynomial.X 0) = b.1 := by
  let g : MvPolynomial (Fin 1) k →ₐ[k] B.obj.carrier :=
    B.zeroCycles.val.comp (MvPolynomial.aeval fun _ => b)
  refine ⟨ObjectProperty.homMk
    { toAlgHom := g
      map_mem := fun {n x} hx => ?_
      map_d := fun x => ?_ }, congrArg Subtype.val (MvPolynomial.aeval_X _ _)⟩
  · by_cases hn : n = 0
    · subst hn
      exact (MvPolynomial.aeval (fun _ => b) x).2.1
    · rw [eq_zero_of_mem_degreeZeroDeg hn hx, map_zero]
      exact zero_mem _
  · exact (map_zero g).trans (MvPolynomial.aeval (fun _ => b) x).2.2.symm

variable [Algebra ℚ k]

/-- **The model**: two flat localisations at the coordinate, inverse to one another. -/
theorem exists_laurent_model :
    ∃ (B : {R : CommDGAlgCat.{u} k // IsSemifree R}) (ψ₀ ψ₁ : (polynomialDGAlgebra k 1).1 ⟶ B.1)
      (t : zeroCycles (polynomialDGAlgebra k 1).1), t.1 = MvPolynomial.X 0 ∧
      IsFlatMap ψ₀ ∧ IsFlatMap ψ₁ ∧
      (letI := (zeroHomologyMap ψ₀).toRingHom.toAlgebra
       IsLocalization.Away (CommDGAlgCat.toZeroHomology _ t) B.1.zeroHomology) ∧
      (letI := (zeroHomologyMap ψ₁).toRingHom.toAlgebra
       IsLocalization.Away (CommDGAlgCat.toZeroHomology _ t) B.1.zeroHomology) ∧
      zeroHomologyMap ψ₀ (CommDGAlgCat.toZeroHomology _ t) *
        zeroHomologyMap ψ₁ (CommDGAlgCat.toZeroHomology _ t) = 1 := by
  let P := polynomialDGAlgebra k 1
  obtain ⟨η, t, ht, hη, hS⟩ := exists_polynomialDGAlgebra_coordinate (k := k)
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree P.2
  let B : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    ⟨Localisation.algebra t, Localisation.isSemifree_algebra t P.2⟩
  obtain ⟨ψ₁, hψ₁⟩ := exists_map_of_cycle (Localisation.inverse t)
  let ψ₀ : P.1 ⟶ B.1 := Localisation.incl t
  let c := CommDGAlgCat.toZeroHomology P.1 t
  let u₀ := zeroHomologyMap ψ₀ c
  let u₁ := zeroHomologyMap ψ₁ c
  have hl₀ : letI := (zeroHomologyMap ψ₀).toRingHom.toAlgebra
      IsLocalization.Away c B.1.zeroHomology :=
    Localisation.isLocalization_zeroMap t G
  have hu₁ : u₁ = CommDGAlgCat.toZeroHomology B.1 (Localisation.inverse t) := by
    refine congrArg (CommDGAlgCat.toZeroHomology B.1) (Subtype.ext ?_)
    exact (congrArg ψ₁.hom.toAlgHom ht).trans hψ₁
  have hmul : u₀ * u₁ = 1 := hu₁ ▸ Localisation.mapZeroHomology_mul_inverse t G
  have hext : ∀ {T : Type u} [CommRing T] [Algebra k T] (f g : P.1.zeroHomology →ₐ[k] T),
      f c = g c → f = g := fun f g h => AlgHom.ext fun x => by
    obtain ⟨p, rfl⟩ := hS.2 x
    have hcoef : ∀ r, f (zeroHomologyMap η r) = g (zeroHomologyMap η r) := fun r => by
      obtain ⟨r, rfl⟩ := bijective_algebraMap_zeroHomology_scalars.2 r
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, map_add, map_add, hp, hq]
    | monomial i r =>
      rw [Polynomial.eval₂_monomial, map_mul, map_mul, map_pow, map_pow, h]
      exact congrArg (· * _) (hcoef r)
  -- the inversion of the coordinate
  let := (zeroHomologyMap ψ₀).toRingHom.toAlgebra
  have := hl₀
  have hunit : IsUnit ((zeroHomologyMap ψ₁).toRingHom c) :=
    IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hmul)
  let σr : B.1.zeroHomology →+* B.1.zeroHomology := IsLocalization.Away.lift c hunit
  have hσ : ∀ x, σr (zeroHomologyMap ψ₀ x) = zeroHomologyMap ψ₁ x :=
    IsLocalization.Away.lift_eq c hunit
  let σ : B.1.zeroHomology →ₐ[k] B.1.zeroHomology :=
    { toRingHom := σr
      commutes' := fun r => by
        show σr (algebraMap k _ r) = _
        rw [← (zeroHomologyMap ψ₀).commutes r, hσ, AlgHom.commutes, AlgHom.commutes] }
  have hσu : σ u₁ = u₀ := by
    have e : σ u₀ * σ u₁ = 1 := by rw [← map_mul, hmul, map_one]
    calc σ u₁ = (u₀ * u₁) * σ u₁ := by rw [hmul, one_mul]
      _ = u₀ * (σ u₀ * σ u₁) := by rw [show σ u₀ = u₁ from hσ c, mul_assoc]
      _ = u₀ := by rw [e, mul_one]
  have hinv : ∀ y, σ (σ y) = y := fun y => by
    have h2 : (σ.comp σ).toRingHom = RingHom.id _ := IsLocalization.ringHom_ext (Submonoid.powers c)
      (RingHom.ext fun x => DFunLike.congr_fun (hext ((σ.comp σ).comp (zeroHomologyMap ψ₀))
        (zeroHomologyMap ψ₀) ((congrArg σ (hσ c)).trans hσu)) x)
    exact DFunLike.congr_fun h2 y
  have hbij : Function.Bijective σr :=
    Function.bijective_iff_has_inverse.2 ⟨σr, hinv, hinv⟩
  have hl₁ : letI := (zeroHomologyMap ψ₁).toRingHom.toAlgebra
      IsLocalization.Away c B.1.zeroHomology := by
    let := (zeroHomologyMap ψ₁).toRingHom.toAlgebra
    refine IsLocalization.Away.mk c hunit (fun z => ?_) fun a b hab => ?_
    · obtain ⟨n, x, hx⟩ := (by
        let := (zeroHomologyMap ψ₀).toRingHom.toAlgebra
        exact IsLocalization.Away.surj c (σ z) :
          ∃ (n : ℕ) (x : P.1.zeroHomology), σ z * u₀ ^ n = zeroHomologyMap ψ₀ x)
      refine ⟨n, x, ?_⟩
      have e := congrArg σ hx
      rw [map_mul, hinv, map_pow] at e
      exact (congrArg (fun v => z * v ^ n) (hσ c).symm).trans (e.trans (hσ x))
    · have e : zeroHomologyMap ψ₀ a = zeroHomologyMap ψ₀ b :=
        hbij.1 ((hσ a).trans ((show zeroHomologyMap ψ₁ a = zeroHomologyMap ψ₁ b from hab).trans
          (hσ b).symm))
      let := (zeroHomologyMap ψ₀).toRingHom.toAlgebra
      exact IsLocalization.Away.exists_of_eq c e
  refine ⟨B, ψ₀, ψ₁, t, ht, Localisation.isFlatMap_incl t, ?_, hl₀, hl₁, hmul⟩
  have hP : ∀ n ≠ 0, Subsingleton (P.1.homologyModule n) := fun n hn =>
    subsingleton_homologyModule_ofAlgebra k (MvPolynomial (Fin 1) k) hn
  refine isFlatMap_of_subsingleton ψ₁ ?_ hP fun n hn => ?_
  · have hflat : (zeroHomologyMap ψ₁).toRingHom.Flat := by
      let := (zeroHomologyMap ψ₁).toRingHom.toAlgebra
      have := hl₁
      exact IsLocalization.flat _ (Submonoid.powers c)
    rw [show homologyZeroMap ψ₁ = ((zeroClassEquiv B.1).toRingHom.comp
        (zeroHomologyMap ψ₁).toRingHom).comp (zeroClassEquiv P.1).symm.toRingHom from
      RingHom.ext fun r => (congrArg (homologyZeroMap ψ₁)
        ((zeroClassEquiv P.1).apply_symm_apply r).symm).trans
          (zeroClassEquiv_zeroHomologyMap ψ₁ _).symm]
    exact (RingHom.Flat.of_bijective (zeroClassEquiv P.1).symm.bijective).comp
      (hflat.comp (RingHom.Flat.of_bijective (zeroClassEquiv B.1).bijective))
  · have := hP n hn
    exact subsingleton_homologyModule_of_isFlatMap (Localisation.isFlatMap_incl t)

end DerivedGeometry

end
