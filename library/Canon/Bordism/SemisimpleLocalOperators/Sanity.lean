/-
Tests for theories with a semisimple algebra of local operators.
-/
import Canon.Bordism.BasedOn.Sanity
import Canon.Bordism.EulerTheory
import Canon.Bordism.SemisimpleLocalOperators
import Canon.Bordism.TwoDim.FrobeniusTheory.Sanity
import Canon.Lemmas.Bordism.ColouringRound
import Canon.Lemmas.Frobenius.Examples
import Canon.Lemmas.Frobenius.OfTrace
import Canon.Lemmas.HandleCalculus.StandardBalls
import Canon.Lemmas.HandleCalculus.SemisimpleEulerLocal
import Canon.Lemmas.Manifold.SphereConnected
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Tests for semisimple algebras of local operators

* Over a field the property says that an algebra on which the theory is based is semisimple.
* The colouring theory of every dimension at least two over a field has it, for any finite set of
  colours, so also for no colour and for several, where the algebra is not a field; the bordisms
  of the definition exist in every dimension at least two.
* The Euler characteristic theories of dimension four, which are invertible, have it.
* The theory of the dual numbers `k[X]/(X²)` and the colouring theory over the integers do not
  have it, and a vector whose square is zero in a semisimple algebra of local operators is zero.
-/

namespace BordismB

namespace SemisimpleLocalOperatorsSanity

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Colouring
open BasedOnSanity BallsRemovedSanity

open scoped TensorProduct

/-- **The notion of the sources.**  A theory based on a Frobenius algebra over a field has
semisimple algebra of local operators exactly when that algebra is semisimple; so it does not
matter which algebra is taken. -/
theorem iff_isSemisimpleRing_of_isBasedOn {m : ℕ} [NeZero m] {k : Type u} [Field k]
    {Z : TQFT m (ModuleCat.{u} k)} {A : Type u} [CommRing A] [Algebra k A] [Coalgebra k A]
    [FrobeniusAlgebra k A] (hA : Z.IsBasedOn A) :
    Z.HasSemisimpleLocalOperators ↔ IsSemisimpleRing A := by
  obtain ⟨p, b, c, e, ⟨W, ι, hW, rfl⟩, ⟨W₁, ι₁, hW₁, rfl⟩, -, hmul, hone, -⟩ := hA
  constructor
  · intro h
    obtain ⟨R, _, _, φ, h1, hm, hR⟩ := h W₁ ι₁ W ι hW₁ hW
    let f : R ≃ₐ[k] A := AlgEquiv.ofLinearEquiv (φ.symm.trans e)
      (by rw [LinearEquiv.trans_apply, ← h1, φ.symm_apply_apply]; exact hone)
      fun x y => by
        have h' := hm (φ.symm x) (φ.symm y)
        rw [φ.apply_symm_apply, φ.apply_symm_apply] at h'
        rw [LinearEquiv.trans_apply, ← h', φ.symm_apply_apply]
        exact hmul _ _
    exact f.toRingEquiv.isSemisimpleRing
  · intro hs V κ P π hV hP
    rw [mk_eq_mk_of_isStandardBallMinusTwoBalls hP hW, mk_eq_mk_of_isStandardBall hV hW₁]
    exact ⟨A, inferInstance, inferInstance, e, hone, hmul, hs⟩

/-- **The wording of the sources.**  Over a field the property says that the Jacobson radical of an
algebra on which the theory is based is zero. -/
theorem iff_jacobson_eq_bot_of_isBasedOn {m : ℕ} [NeZero m] {k : Type u} [Field k]
    {Z : TQFT m (ModuleCat.{u} k)} {A : Type u} [CommRing A] [Algebra k A] [Coalgebra k A]
    [FrobeniusAlgebra k A] [Module.Finite k A] (hA : Z.IsBasedOn A) :
    Z.HasSemisimpleLocalOperators ↔ Ring.jacobson A = ⊥ := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  exact (iff_isSemisimpleRing_of_isBasedOn hA).trans IsArtinianRing.isSemisimpleRing_iff_jacobson

/-- **Real example.**  In every dimension at least two, the colouring theory over a field with
any finite set of colours has semisimple algebra of local operators: the functions on the
colours. -/
theorem hasSemisimpleLocalOperators_colouringTQFT (k : Type u) [Field k] (m : ℕ) [NeZero m]
    (κ : Type) [Fintype κ] : (colouringTQFT k κ m).HasSemisimpleLocalOperators := by
  intro W ι P ι' hW hP
  have : ConnectedSpace (ClosedOrientedManifold.sphere m).carrier :=
    Manifold.connectedSpace_sphere m
  have : ConnectedSpace W.carrier := connectedSpace_of_isStandardBall hW
  have : ConnectedSpace P.carrier := connectedSpace_of_isStandardBallMinusTwoBalls hP
  refine ⟨κ → k, inferInstance, inferInstance, evalConst k κ (ClosedOrientedManifold.sphere m),
    ?_, fun x y => ?_, inferInstance⟩
  · funext a
    exact map_unit_apply_const (keepsConst_mk W) a
  · funext a
    exact (keepsConst_mk P _ a).trans rfl

/-- **The bordisms exist** in every dimension at least two, so the definition never holds for
want of them: in particular for `m = 3`, the dimension of four-dimensional theories. -/
theorem exists_pieces (m : ℕ) [NeZero m] :
    ∃ (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1)))
      (P : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
        (ClosedOrientedManifold.sphere m))
      (ι' : P.carrier → EuclideanSpace ℝ (Fin (m + 1))),
      IsStandardBall W ι ∧ IsStandardBallMinusTwoBalls P ι' := by
  obtain ⟨W, ι, hW⟩ := HandleCalculus.exists_standardBall (m := m) (NeZero.pos m)
  obtain ⟨P, ι', hP⟩ := HandleCalculus.exists_standardBallMinusTwoBalls (m := m) (NeZero.pos m)
  exact ⟨W, ι, P, ι', hW, hP⟩

/-- **Semisimplicity is used.**  A vector whose square in a semisimple algebra of local operators
is zero is zero. -/
theorem eq_zero_of_mul_self_eq_zero {m : ℕ} [NeZero m] {k : Type u} [CommRing k]
    {Z : TQFT m (ModuleCat.{u} k)} (h : Z.HasSemisimpleLocalOperators)
    {W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m)}
    {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    {P : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
      (ClosedOrientedManifold.sphere m)}
    {ι' : P.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    (hW : IsStandardBall W ι) (hP : IsStandardBallMinusTwoBalls P ι')
    (x : Z.obj (ClosedOrientedManifold.sphere m))
    (hx : (μ Z.toFunctor _ _ ≫ Z.map (Hom.mk P : ClosedOrientedManifold.sphere m ⊗
      ClosedOrientedManifold.sphere m ⟶ ClosedOrientedManifold.sphere m)).hom (x ⊗ₜ[k] x) = 0) :
    x = 0 := by
  obtain ⟨R, _, _, φ, -, hmul, _⟩ := h W ι P ι' hW hP
  have h0 : φ x * φ x = 0 := by rw [← hmul, hx, map_zero]
  exact φ.injective ((IsReduced.eq_zero (φ x) ⟨2, by rw [sq, h0]⟩).trans φ.map_zero.symm)

/-- The dual numbers are not semisimple. -/
theorem not_isSemisimpleRing_dualNumber (k : Type u) [Field k] :
    ¬ IsSemisimpleRing (DualNumber k) := by
  intro h
  have hr : IsReduced (DualNumber k) := inferInstance
  have h0 : (DualNumber.eps : DualNumber k) = 0 := hr.eq_zero _ ⟨2, by simp [pow_two]⟩
  simpa using congrArg TrivSqZeroExt.snd h0

/-- **What fails.**  The theory of the dual numbers, with the coefficient of `X` as trace, has an
algebra of local operators which is not semisimple. -/
theorem not_hasSemisimpleLocalOperators_dualNumber (k : Type u) [Field k]
    [Module.Finite k (DualNumber k)] [Module.Projective k (DualNumber k)]
    (hTr : Function.Bijective
      ((LinearMap.mul k (DualNumber k)).compr₂ (Frobenius.dualNumberForm k))) :
    ¬ (TQFT.ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k)
      hTr).HasSemisimpleLocalOperators := by
  intro h
  let _ : Coalgebra k (DualNumber k) := Frobenius.dualNumberCoalgebra k
  have : FrobeniusAlgebra k (DualNumber k) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  obtain ⟨φ, hφm, hφ1, hφt⟩ := FrobeniusTheorySanity.hasCircleAlgebra_ofFrobenius hTr
  exact not_isSemisimpleRing_dualNumber k ((iff_isSemisimpleRing_of_isBasedOn
    (isBasedOn_iff_frobeniusStructure.2 ⟨φ, hφm, hφ1, hφt⟩)).1 h)

/-- **What fails, with nothing assumed.**  Some two-dimensional theory over `ℚ` has an algebra of
local operators which is not semisimple. -/
theorem exists_not_hasSemisimpleLocalOperators :
    ∃ Z : TQFT 1 (ModuleCat.{0} ℚ), ¬ Z.HasSemisimpleLocalOperators := by
  have := FrobeniusTheorySanity.finite_dualNumber ℚ
  have := FrobeniusTheorySanity.projective_dualNumber ℚ
  exact ⟨_, not_hasSemisimpleLocalOperators_dualNumber ℚ
    (FrobeniusTheorySanity.bijective_dualNumberForm ℚ)⟩

/-- **What fails over a ring.**  Over the integers the two-dimensional colouring theory with one
colour has the algebra `ℤ`, which has no nilpotents and is not semisimple. -/
theorem not_hasSemisimpleLocalOperators_colouringTQFT_int :
    ¬ (colouringTQFT ℤ Unit 1).HasSemisimpleLocalOperators := by
  intro h
  obtain ⟨R, _, _, φ, h1, -, hs⟩ := h roundDisc roundDiscVal roundPantsBordism roundPantsVal
    isStandardBall_roundDisc isStandardBallMinusTwoBalls_roundPantsBordism
  have : ConnectedSpace (ClosedOrientedManifold.sphere 1).carrier :=
    Manifold.connectedSpace_sphere 1
  have : ConnectedSpace roundDisc.carrier :=
    connectedSpace_of_isStandardBall isStandardBall_roundDisc
  let : Module ℤ R := Algebra.toModule
  let g : ℤ ≃+ R := (LinearEquiv.funUnique Unit ℤ ℤ).symm.toAddEquiv.trans
    ((evalConst ℤ Unit (ClosedOrientedManifold.sphere 1)).symm.toAddEquiv.trans φ.toAddEquiv)
  have hg : g 1 = 1 := by
    rw [← h1]
    show φ ((evalConst ℤ Unit (ClosedOrientedManifold.sphere 1)).symm fun _ => 1) = _
    refine congrArg φ ((LinearEquiv.symm_apply_eq _).2 ?_)
    funext a
    exact (map_unit_apply_const (keepsConst_mk roundDisc) a).symm
  have hcast : g.toAddMonoidHom = (Int.castRingHom R).toAddMonoidHom :=
    AddMonoidHom.ext_int (hg.trans Int.cast_one.symm)
  have hbij : Function.Bijective (Int.castRingHom R) := by
    have he : ⇑(Int.castRingHom R) = ⇑g := (congrArg DFunLike.coe hcast).symm
    rw [he]
    exact g.bijective
  have hZ : IsSemisimpleRing ℤ := (RingEquiv.ofBijective _ hbij).symm.isSemisimpleRing
  exact Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

/-- **Real example, the invertible theories of the source.**  Every Euler characteristic theory
has semisimple local operators, whatever its two parameters. -/
theorem hasSemisimpleLocalOperators_eulerTQFT (c ℓ : ℂ) :
    (eulerTQFT 3 c ℓ).HasSemisimpleLocalOperators :=
  HandleCalculus.hasSemisimpleLocalOperators_eulerTQFT c ℓ

end SemisimpleLocalOperatorsSanity

end BordismB
