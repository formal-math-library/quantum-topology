/-
Tests for semisimple fusion algebras.
-/
import Canon.Bordism.EulerTheory
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Lemmas.Bordism.BallMinusTwoBalls
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.ColouringConst
import Canon.Bordism.BallsRemoved.Sanity
import Canon.Bordism.SemisimpleLocalOperators.Sanity
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.HandleCalculus.SemisimpleEulerLocal
import Canon.Lemmas.HandleCalculus.SemisimpleFusion
import Canon.Lemmas.Manifold.SphereConnected
import Mathlib.Algebra.DualNumber

/-!
# Tests for semisimple fusion algebras

* The Euler characteristic theories, which are invertible, have the line `ℂ` as fusion algebra,
  which is semisimple.
* Over one identification with `S² × S¹` the bordisms of each kind have one class, so any algebra
  that realises the fusion algebra decides its semisimplicity.
* The bordisms of the definition exist: `D³ × S¹` and the pair of pants times the circle, with
  ends one manifold identified with `S² × S¹`.
* In a semisimple fusion algebra only zero squares to zero.
* The colouring theory over a field has the functions on the colours as fusion algebra, which is
  semisimple; with two colours it is not a field.  Over the integers it is not semisimple, nor over
  the dual numbers, where it is a finite algebra over a field with nilpotents.
* The Euler characteristic and the colouring theories over a field are semisimple theories, those over
  the integers with a colour are not; a semisimple theory has no nilpotents in either algebra.
  Over a field no four-dimensional theory that fails is known, so the failing examples are over
  rings.
-/

namespace BordismB

namespace SemisimpleFusionAlgebraSanity

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff TensorProduct

/-- **The bordisms exist.**  One manifold identified with `S² × S¹` bounds a thickened circle
and is the three ends of a pair of pants times the circle, so the condition is not vacuous. -/
theorem exists_isThickenedCircle_isPantsTimesCircle :
    ∃ (Y : ClosedOrientedManifold 3)
      (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
      (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle)
      (P : BordismB (Y.sum Y) Y) (ι' : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle),
      Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e ∧
        IsThickenedCircle W e ι ∧ IsPantsTimesCircle P e ι' := by
  obtain ⟨W, ι, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_thickenedCircle
  obtain ⟨P, ι', k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := exists_pantsTimesCircle
  exact ⟨SphereCircle.manifold, SphereCircle.prod, W, ι, P, ι', SphereCircle.preserves_prod,
    ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩, ⟨⟨k₁, k₂, k₃, k₄⟩, k₅, k₆, k₇, k₈⟩⟩

open Colouring in
/-- The pieces are connected, and so is the manifold identified with `S² × S¹`. -/
theorem connectedSpace_of_pieces {Y : ClosedOrientedManifold 3}
    {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    {W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    {P : BordismB (Y.sum Y) Y} {ι' : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    (hW : IsThickenedCircle W e ι) (hP : IsPantsTimesCircle P e ι') :
    ConnectedSpace Y.carrier ∧ ConnectedSpace W.carrier ∧ ConnectedSpace P.carrier := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Manifold.connectedSpace_sphere 2
  refine ⟨e.symm.surjective.connectedSpace e.symm.continuous,
    connectedSpace_of_range W hW.1.2.1.continuous hW.1.1 ?_,
    connectedSpace_of_range P hP.1.2.1.continuous hP.1.1 ?_⟩
  · rw [hW.2.1]
    exact ((convex_closedBall _ _).isConnected (Metric.nonempty_closedBall.2 zero_le_one)).prod
      isConnected_univ
  · rw [hP.2.1]
    exact (EuclideanSpace.isConnected_closedBall_diff_two_balls (m := 2) one_le_two).prod
      isConnected_univ

open Colouring in
/-- **Real example.**  The colouring theory over a field with any finite set of colours has a
semisimple fusion algebra: the functions on the colours with the product at each colour. -/
theorem hasSemisimpleFusionAlgebra_colouringTQFT (k : Type u) [Field k] (κ : Type) [Fintype κ] :
    (colouringTQFT k κ 3).HasSemisimpleFusionAlgebra := by
  intro Y e W ι P ι' he hW hP
  obtain ⟨_, _, _⟩ := connectedSpace_of_pieces hW hP
  refine ⟨κ → k, inferInstance, inferInstance, evalConst k κ Y, ?_, fun x y => ?_, inferInstance⟩
  · funext a
    exact map_unit_apply_const (keepsConst_mk W) a
  · funext a
    exact (keepsConst_mk P _ a).trans rfl

open Colouring in
/-- **What fails.**  Over the integers the colouring theory with one colour has the fusion algebra
`ℤ`, which has no nilpotents and is not semisimple. -/
theorem not_hasSemisimpleFusionAlgebra_colouringTQFT_int :
    ¬ (colouringTQFT ℤ Unit 3).HasSemisimpleFusionAlgebra := by
  intro h
  obtain ⟨Y, e, W, ι, P, ι', he, hW, hP⟩ := exists_isThickenedCircle_isPantsTimesCircle
  obtain ⟨_, _, _⟩ := connectedSpace_of_pieces hW hP
  obtain ⟨R, _, _, φ, h1, -, hs⟩ := h Y e W ι P ι' he hW hP
  let : Module ℤ R := Algebra.toModule
  let g : ℤ ≃+ R := (LinearEquiv.funUnique Unit ℤ ℤ).symm.toAddEquiv.trans
    ((evalConst ℤ Unit Y).symm.toAddEquiv.trans φ.toAddEquiv)
  have hg : g 1 = 1 := by
    rw [← h1]
    show φ ((evalConst ℤ Unit Y).symm fun _ => 1) = _
    refine congrArg φ ((LinearEquiv.symm_apply_eq _).2 ?_)
    funext a
    exact (map_unit_apply_const (keepsConst_mk W) a).symm
  have hcast : g.toAddMonoidHom = (Int.castRingHom R).toAddMonoidHom :=
    AddMonoidHom.ext_int (hg.trans Int.cast_one.symm)
  have hbij : Function.Bijective (Int.castRingHom R) := by
    have hc : ⇑(Int.castRingHom R) = ⇑g := (congrArg DFunLike.coe hcast).symm
    rw [hc]
    exact g.bijective
  have hZ : IsSemisimpleRing ℤ := (RingEquiv.ofBijective _ hbij).symm.isSemisimpleRing
  exact Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

open Colouring in
/-- The fusion algebra of the colouring theory with one colour is the ground ring. -/
theorem isSemisimpleRing_of_hasSemisimpleFusionAlgebra_colouringTQFT (k : Type u) [CommRing k]
    (h : (colouringTQFT k Unit 3).HasSemisimpleFusionAlgebra) : IsSemisimpleRing k := by
  obtain ⟨Y, e, W, ι, P, ι', he, hW, hP⟩ := exists_isThickenedCircle_isPantsTimesCircle
  obtain ⟨_, _, _⟩ := connectedSpace_of_pieces hW hP
  obtain ⟨R, _, _, φ, h1, -, hs⟩ := h Y e W ι P ι' he hW hP
  let g : k ≃ₗ[k] R := (LinearEquiv.funUnique Unit k k).symm.trans
    ((evalConst k Unit Y).symm.trans φ)
  have hg : g 1 = 1 := by
    rw [← h1]
    show φ ((evalConst k Unit Y).symm fun _ => 1) = _
    refine congrArg φ ((LinearEquiv.symm_apply_eq _).2 ?_)
    funext a
    exact (map_unit_apply_const (keepsConst_mk W) a).symm
  have hc : ⇑(algebraMap k R) = ⇑g := funext fun a => by
    rw [Algebra.algebraMap_eq_smul_one, ← hg, ← map_smul, smul_eq_mul, mul_one]
  exact (RingEquiv.ofBijective (algebraMap k R) (hc ▸ g.bijective)).symm.isSemisimpleRing

/-- **What fails, with nilpotents.**  Over the dual numbers the fusion algebra of the colouring
theory with one colour is the dual numbers, which are finite over a field and not semisimple. -/
theorem not_hasSemisimpleFusionAlgebra_colouringTQFT_dualNumber (k : Type u) [Field k] :
    ¬ (colouringTQFT (DualNumber k) Unit 3).HasSemisimpleFusionAlgebra := fun h =>
  SemisimpleLocalOperatorsSanity.not_isSemisimpleRing_dualNumber k
    (isSemisimpleRing_of_hasSemisimpleFusionAlgebra_colouringTQFT _ h)

/-- **Real example, the invertible theories of the source.**  Every Euler characteristic theory
has a semisimple fusion algebra, whatever its two parameters. -/
theorem hasSemisimpleFusionAlgebra_eulerTQFT (c ℓ : ℂ) :
    (eulerTQFT 3 c ℓ).HasSemisimpleFusionAlgebra :=
  HandleCalculus.FusionAlgebra.hasSemisimpleFusionAlgebra_eulerTQFT c ℓ

/-- **Real example, the invertible theories of the source.**  Every Euler characteristic theory
is semisimple, whatever its two parameters. -/
theorem isSemisimple_eulerTQFT (c ℓ : ℂ) : (eulerTQFT 3 c ℓ).IsSemisimple :=
  HandleCalculus.isSemisimple_eulerTQFT c ℓ

/-- **Real example.**  The colouring theories over a field are semisimple, also with several
colours, where neither algebra is a field. -/
theorem isSemisimple_colouringTQFT (k : Type u) [Field k] (κ : Type) [Fintype κ] :
    (colouringTQFT k κ 3).IsSemisimple :=
  ⟨SemisimpleLocalOperatorsSanity.hasSemisimpleLocalOperators_colouringTQFT k 3 κ,
    hasSemisimpleFusionAlgebra_colouringTQFT k κ⟩

/-- **What fails.**  The colouring theory over the integers is not semisimple. -/
theorem not_isSemisimple_colouringTQFT_int : ¬ (colouringTQFT ℤ Unit 3).IsSemisimple :=
  fun h => not_hasSemisimpleFusionAlgebra_colouringTQFT_int h.2

/-- **Semisimplicity is used.**  A vector whose square in a semisimple fusion algebra is zero
is zero: the algebra has no nilpotents, as a semisimple commutative ring is reduced. -/
theorem eq_zero_of_mul_self_eq_zero {k : Type u} [CommRing k] {Z : TQFT 3 (ModuleCat.{u} k)}
    (h : Z.HasSemisimpleFusionAlgebra) {Y : ClosedOrientedManifold 3}
    {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    {W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    {P : BordismB (Y.sum Y) Y} {ι' : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    (he : Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (hW : IsThickenedCircle W e ι) (hP : IsPantsTimesCircle P e ι') (x : Z.obj Y)
    (hx : (μ Z.toFunctor Y Y ≫ Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] x) = 0) : x = 0 := by
  obtain ⟨R, _, _, φ, -, hmul, _⟩ := h Y e W ι P ι' he hW hP
  have h0 : φ x * φ x = 0 := by rw [← hmul, hx, map_zero]
  exact φ.injective ((IsReduced.eq_zero (φ x) ⟨2, by rw [sq, h0]⟩).trans φ.map_zero.symm)

/-- **Semisimplicity is used, in both algebras.**  In a semisimple theory only zero squares to
zero, at `S³` as at `S² × S¹`. -/
theorem eq_zero_of_mul_self_eq_zero_of_isSemisimple {k : Type u} [CommRing k]
    {Z : TQFT 3 (ModuleCat.{u} k)} (h : Z.IsSemisimple) :
    (∀ (W : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.sphere 3))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (3 + 1)))
      (P : BordismB ((ClosedOrientedManifold.sphere 3).sum (ClosedOrientedManifold.sphere 3))
        (ClosedOrientedManifold.sphere 3))
      (ι' : P.carrier → EuclideanSpace ℝ (Fin (3 + 1))),
      IsStandardBall W ι → IsStandardBallMinusTwoBalls P ι' →
      ∀ x : Z.obj (ClosedOrientedManifold.sphere 3), (μ Z.toFunctor _ _ ≫
        Z.map (Hom.mk P : ClosedOrientedManifold.sphere 3 ⊗ ClosedOrientedManifold.sphere 3 ⟶
          ClosedOrientedManifold.sphere 3)).hom (x ⊗ₜ[k] x) = 0 → x = 0) ∧
    ∀ (Y : ClosedOrientedManifold 3)
      (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
      (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle)
      (P : BordismB (Y.sum Y) Y) (ι' : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle),
      Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e →
      IsThickenedCircle W e ι → IsPantsTimesCircle P e ι' →
      ∀ x : Z.obj Y, (μ Z.toFunctor Y Y ≫ Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] x) = 0 →
        x = 0 :=
  ⟨fun _ _ _ _ hW hP => SemisimpleLocalOperatorsSanity.eq_zero_of_mul_self_eq_zero h.1 hW hP,
    fun _ _ _ _ _ _ he hW hP => eq_zero_of_mul_self_eq_zero h.2 he hW hP⟩

/-- **One class each.**  With one identification of the boundary all thickened circles have one
class, and so have all pants times the circle. -/
theorem mk_eq_mk_of_pieces {Y : ClosedOrientedManifold 3}
    {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    {W W' : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    {κ : W'.carrier → EuclideanSpace ℝ (Fin 3) × Circle} {P P' : BordismB (Y.sum Y) Y}
    {ι' : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    {κ' : P'.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    (hW : IsThickenedCircle W e ι) (hW' : IsThickenedCircle W' e κ)
    (hP : IsPantsTimesCircle P e ι') (hP' : IsPantsTimesCircle P' e κ') :
    (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y) = Hom.mk W' ∧
      (Hom.mk P : Y ⊗ Y ⟶ Y) = Hom.mk P' :=
  ⟨HandleCalculus.FusionAlgebra.mk_eq_mk_of_isThickenedCircle hW hW',
    HandleCalculus.FusionAlgebra.mk_eq_mk_of_isPantsTimesCircle hP hP'⟩

/-- **The notion of the source.**  An algebra with the unit and the product of the pieces over
one identification decides the condition over it: it holds exactly when that algebra is
semisimple. -/
theorem isSemisimpleRing_of_realises {k : Type u} [CommRing k] {Z : TQFT 3 (ModuleCat.{u} k)}
    (h : Z.HasSemisimpleFusionAlgebra) {Y : ClosedOrientedManifold 3}
    {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    {W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle} {P : BordismB (Y.sum Y) Y}
    {ι' : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (hW : IsThickenedCircle W e ι) (hP : IsPantsTimesCircle P e ι')
    {A : Type u} [CommRing A] [Algebra k A] (ψ : Z.obj Y ≃ₗ[k] A)
    (h1 : ψ ((ε Z.toFunctor ≫ Z.map (Hom.mk W :
      𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1)
    (hm : ∀ x y : Z.obj Y, ψ ((μ Z.toFunctor Y Y ≫
      Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) = ψ x * ψ y) : IsSemisimpleRing A :=
  (HandleCalculus.FusionAlgebra.iff_isSemisimpleRing ψ hW hP h1 hm).1 fun V η Q η' =>
    h Y e V η Q η' he

/-- **The notion of the source, conversely.**  If such an algebra is semisimple, the condition
holds for all bordisms over that identification. -/
theorem exists_semisimple_of_realises {k : Type u} [CommRing k] {Z : TQFT 3 (ModuleCat.{u} k)}
    {Y : ClosedOrientedManifold 3}
    {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    {W V : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    {η : V.carrier → EuclideanSpace ℝ (Fin 3) × Circle} {P Q : BordismB (Y.sum Y) Y}
    {ι' : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    {η' : Q.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    (hW : IsThickenedCircle W e ι) (hP : IsPantsTimesCircle P e ι')
    {A : Type u} [CommRing A] [Algebra k A] [IsSemisimpleRing A] (ψ : Z.obj Y ≃ₗ[k] A)
    (h1 : ψ ((ε Z.toFunctor ≫ Z.map (Hom.mk W :
      𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1)
    (hm : ∀ x y : Z.obj Y, ψ ((μ Z.toFunctor Y Y ≫
      Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) = ψ x * ψ y)
    (hV : IsThickenedCircle V e η) (hQ : IsPantsTimesCircle Q e η') :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : Z.obj Y ≃ₗ[k] R),
      φ ((ε Z.toFunctor ≫ Z.map (Hom.mk V :
        𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1 ∧
      (∀ x y : Z.obj Y, φ ((μ Z.toFunctor Y Y ≫
        Z.map (Hom.mk Q : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) = φ x * φ y) ∧
      IsSemisimpleRing R :=
  (HandleCalculus.FusionAlgebra.iff_isSemisimpleRing ψ hW hP h1 hm).2 inferInstance V η Q η' hV hQ

end SemisimpleFusionAlgebraSanity

end BordismB
