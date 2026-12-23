/-
Tests for semisimple sphere algebras.
-/
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Bordism.SemisimpleLocalOperators.Sanity
import Canon.Bordism.SemisimpleLocalOperators.SphereAlgebra
import Canon.Lemmas.Bordism.BallMinusTwoBalls
import Canon.Lemmas.Bordism.ColouringConst
import Canon.Lemmas.Bordism.SpherePantsUnit
import Canon.Lemmas.HandleCalculus.SemisimpleFusion
import Canon.Lemmas.Manifold.SphereConnected
import Mathlib.Algebra.DualNumber

/-!
# Tests for semisimple sphere algebras

* The pieces exist for every manifold identified with `S² × S¹`, are connected and have one class
  each.
* In every four-dimensional theory the vector of `S² × D²` is a unit for the product of the sphere
  times the pair of pants.
* The Euler characteristic theories, and the colouring theories over a field with any finite set of
  colours, have a semisimple sphere algebra; over the integers and over the dual numbers the
  colouring theory with one colour has not.
* In a semisimple sphere algebra only zero squares to zero, and the product is commutative and
  associative.
* An algebra that realises the sphere algebra decides its semisimplicity.
* The sphere algebra is not the fusion algebra: in an Euler characteristic theory neither the units
  nor the products agree.
-/

namespace BordismB

namespace SemisimpleSphereAlgebraSanity

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff TensorProduct

/-- **The bordisms exist.**  Every manifold identified with `S² × S¹` bounds `S² × D²` and is the
three ends of the sphere times the pair of pants; and there is such a manifold. -/
theorem exists_isSphereTimesDisc_isSphereTimesPants :
    (∃ (Y : ClosedOrientedManifold 3) (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle),
      Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) ∧
    ∀ (Y : ClosedOrientedManifold 3) (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle),
      Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e →
      ∃ (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
        (ι : W.carrier →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
        (P : BordismB (Y.sum Y) Y)
        (ι' : P.carrier →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)),
        IsSphereTimesDisc W e ι ∧ IsSphereTimesPants P e ι' := by
  refine ⟨⟨SphereCircle.manifold, SphereCircle.prod, SphereCircle.preserves_prod⟩,
    fun Y e he => ?_⟩
  obtain ⟨W, ι, hW⟩ := exists_sphereDisc he
  obtain ⟨P, ι', hP⟩ := exists_spherePants he
  exact ⟨W, ι, P, ι', hW, hP⟩

variable {Y : ClosedOrientedManifold 3} {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {W W' : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y}
  {ι : W.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
  {κ : W'.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
  {P P' : BordismB (Y.sum Y) Y}
  {ι' : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
  {κ' : P'.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
  {k : Type u} [CommRing k] {Z : TQFT 3 (ModuleCat.{u} k)}

open Colouring in
/-- The pieces are connected, and so is the manifold identified with `S² × S¹`. -/
theorem connectedSpace_of_pieces (hW : IsSphereTimesDisc W e ι) (hP : IsSphereTimesPants P e ι') :
    ConnectedSpace Y.carrier ∧ ConnectedSpace W.carrier ∧ ConnectedSpace P.carrier := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Manifold.connectedSpace_sphere 2
  refine ⟨e.symm.surjective.connectedSpace e.symm.continuous,
    connectedSpace_of_range W hW.1.2.1.continuous hW.1.1 ?_,
    connectedSpace_of_range P hP.1.2.1.continuous hP.1.1 ?_⟩
  · rw [hW.2.1]
    exact isConnected_univ.prod
      ((convex_closedBall _ _).isConnected (Metric.nonempty_closedBall.2 zero_le_one))
  · rw [hP.2.1]
    exact isConnected_univ.prod (EuclideanSpace.isConnected_closedBall_diff_two_balls le_rfl)

/-- **One class each.**  With one identification of the boundary all bordisms `S² × D²` have one
class, and so have all spheres times the pair of pants. -/
theorem mk_eq_mk_of_pieces (hW : IsSphereTimesDisc W e ι) (hW' : IsSphereTimesDisc W' e κ)
    (hP : IsSphereTimesPants P e ι') (hP' : IsSphereTimesPants P' e κ') :
    (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y) = Hom.mk W' ∧
      (Hom.mk P : Y ⊗ Y ⟶ Y) = Hom.mk P' :=
  ⟨Hom.mk_eq_mk (hW.1.equiv hW'.1 (hW.2.1.trans hW'.2.1.symm)
      (fun x => isEmptyElim (show (ClosedOrientedManifold.empty 3).carrier from x))
      fun y => (hW.2.2 y).trans (hW'.2.2 y).symm),
    Hom.mk_eq_mk (hP.1.equiv hP'.1 (hP.2.1.trans hP'.2.1.symm)
      (Sum.rec (fun y => (hP.2.2.1 y).trans (hP'.2.2.1 y).symm)
        fun y => (hP.2.2.2.1 y).trans (hP'.2.2.2.1 y).symm)
      fun y => (hP.2.2.2.2 y).trans (hP'.2.2.2.2 y).symm)⟩

/-- **The unit law holds in every theory**, semisimple or not: the vector of `S² × D²` is a unit for
the product of the sphere times the pair of pants. -/
theorem unit_mul (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (hW : IsSphereTimesDisc W e ι) (hP : IsSphereTimesPants P e ι') (x : Z.obj Y) :
    (μ Z.toFunctor Y Y ≫ Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom
      ((ε Z.toFunctor ≫ Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k) ⊗ₜ[k] x) =
        x :=
  TQFT.map_pants_unit he hW hP Z x

open Colouring in
/-- **Real example.**  The colouring theory over a field with any finite set of colours has a
semisimple sphere algebra: the functions on the colours with the product at each colour. -/
theorem hasSemisimpleSphereAlgebra_colouringTQFT (k : Type u) [Field k] (κ : Type) [Fintype κ] :
    (colouringTQFT k κ 3).HasSemisimpleSphereAlgebra := by
  intro Y e W ι P ι' he hW hP
  obtain ⟨_, _, _⟩ := connectedSpace_of_pieces hW hP
  refine ⟨κ → k, inferInstance, inferInstance, evalConst k κ Y, ?_, fun x y => ?_, inferInstance⟩
  · funext a
    exact map_unit_apply_const (keepsConst_mk W) a
  · funext a
    exact (keepsConst_mk P _ a).trans rfl

open Colouring in
/-- The sphere algebra of the colouring theory with one colour is the ground ring. -/
theorem isSemisimpleRing_of_hasSemisimpleSphereAlgebra_colouringTQFT (k : Type u) [CommRing k]
    (h : (colouringTQFT k Unit 3).HasSemisimpleSphereAlgebra) : IsSemisimpleRing k := by
  obtain ⟨⟨Y, e, he⟩, hex⟩ := exists_isSphereTimesDisc_isSphereTimesPants
  obtain ⟨W, ι, P, ι', hW, hP⟩ := hex Y e he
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

/-- **What fails.**  Over the integers the colouring theory with one colour has the sphere algebra
`ℤ`, which has no nilpotents and is not semisimple. -/
theorem not_hasSemisimpleSphereAlgebra_colouringTQFT_int :
    ¬ (colouringTQFT ℤ Unit 3).HasSemisimpleSphereAlgebra := fun h =>
  have := isSemisimpleRing_of_hasSemisimpleSphereAlgebra_colouringTQFT ℤ h
  Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

/-- **What fails, with nilpotents.**  Over the dual numbers the sphere algebra of the colouring
theory with one colour is the dual numbers, which are finite over a field and not semisimple. -/
theorem not_hasSemisimpleSphereAlgebra_colouringTQFT_dualNumber (k : Type u) [Field k] :
    ¬ (colouringTQFT (DualNumber k) Unit 3).HasSemisimpleSphereAlgebra := fun h =>
  SemisimpleLocalOperatorsSanity.not_isSemisimpleRing_dualNumber k
    (isSemisimpleRing_of_hasSemisimpleSphereAlgebra_colouringTQFT _ h)

/-- **Real example, the invertible theories.**  Every Euler characteristic theory has a semisimple
sphere algebra, a line, whatever its two parameters. -/
theorem hasSemisimpleSphereAlgebra_eulerTQFT (c ℓ : ℂ) :
    (eulerTQFT 3 c ℓ).HasSemisimpleSphereAlgebra := by
  intro Y e W ι P ι' he hW hP
  refine ⟨ℂ, inferInstance, Algebra.id ℂ, LinearEquiv.smulOfNeZero ℂ ℂ (Complex.exp (-(2 * c)))
    (Complex.exp_ne_zero _), ?_, fun x y => ?_, inferInstance⟩
  · show Complex.exp (-(2 * c)) * (eulerWeight c ℓ W * 1) = (1 : ℂ)
    rw [eulerWeight_sphereDisc hW, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  · show Complex.exp (-(2 * c)) * (eulerWeight c ℓ P * ((show ℂ from x) * (show ℂ from y))) =
      Complex.exp (-(2 * c)) * (show ℂ from x) * (Complex.exp (-(2 * c)) * (show ℂ from y))
    rw [eulerWeight_spherePants he hP]
    ring

/-- **Semisimplicity is used.**  A vector whose square in a semisimple sphere algebra is zero is
zero: the algebra has no nilpotents, as a semisimple commutative ring is reduced. -/
theorem eq_zero_of_mul_self_eq_zero (h : Z.HasSemisimpleSphereAlgebra)
    (he : Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (hW : IsSphereTimesDisc W e ι) (hP : IsSphereTimesPants P e ι') (x : Z.obj Y)
    (hx : (μ Z.toFunctor Y Y ≫ Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] x) = 0) : x = 0 := by
  obtain ⟨R, _, _, φ, -, hmul, _⟩ := h Y e W ι P ι' he hW hP
  have h0 : φ x * φ x = 0 := by rw [← hmul, hx, map_zero]
  exact φ.injective ((IsReduced.eq_zero (φ x) ⟨2, by rw [sq, h0]⟩).trans φ.map_zero.symm)

/-- A semisimple sphere algebra is commutative and associative. -/
theorem mul_comm_and_mul_assoc (h : Z.HasSemisimpleSphereAlgebra)
    (he : Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (hW : IsSphereTimesDisc W e ι) (hP : IsSphereTimesPants P e ι') :
    let m := fun x y : Z.obj Y =>
      (μ Z.toFunctor Y Y ≫ Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)
    (∀ x y, m x y = m y x) ∧ ∀ x y z, m (m x y) z = m x (m y z) := by
  obtain ⟨R, _, _, φ, -, hmul, -⟩ := h Y e W ι P ι' he hW hP
  refine ⟨fun x y => φ.injective ?_, fun x y z => φ.injective ?_⟩
  · exact (hmul x y).trans ((mul_comm _ _).trans (hmul y x).symm)
  · refine (hmul _ z).trans ((congrArg (· * φ z) (hmul x y)).trans ((mul_assoc _ _ _).trans ?_))
    exact ((congrArg (φ x * ·) (hmul y z)).symm.trans (hmul x _).symm)

/-- **The notion of the source.**  An algebra with the unit and the product of the pieces over one
identification decides the condition over it: if the condition holds, that algebra is
semisimple. -/
theorem isSemisimpleRing_of_realises (h : Z.HasSemisimpleSphereAlgebra)
    (he : Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (hW : IsSphereTimesDisc W e ι) (hP : IsSphereTimesPants P e ι') {A : Type u} [CommRing A]
    [Algebra k A] (ψ : Z.obj Y ≃ₗ[k] A)
    (h1 : ψ ((ε Z.toFunctor ≫ Z.map (Hom.mk W :
      𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1)
    (hm : ∀ x y : Z.obj Y, ψ ((μ Z.toFunctor Y Y ≫
      Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) = ψ x * ψ y) : IsSemisimpleRing A := by
  obtain ⟨R, _, _, φ, g1, gm, hR⟩ := h Y e W ι P ι' he hW hP
  let f : R ≃ₐ[k] A := AlgEquiv.ofLinearEquiv (φ.symm.trans ψ)
    (by rw [LinearEquiv.trans_apply, ← g1, φ.symm_apply_apply]; exact h1)
    fun x y => by
      have h' := gm (φ.symm x) (φ.symm y)
      rw [φ.apply_symm_apply, φ.apply_symm_apply] at h'
      rw [LinearEquiv.trans_apply, ← h', φ.symm_apply_apply]
      exact hm _ _
  exact f.toRingEquiv.isSemisimpleRing

/-- **The notion of the source, conversely.**  If such an algebra is semisimple, the condition holds
for all bordisms over that identification. -/
theorem exists_semisimple_of_realises (hW : IsSphereTimesDisc W e ι)
    (hP : IsSphereTimesPants P e ι') {A : Type u} [CommRing A] [Algebra k A] [IsSemisimpleRing A]
    (ψ : Z.obj Y ≃ₗ[k] A)
    (h1 : ψ ((ε Z.toFunctor ≫ Z.map (Hom.mk W :
      𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1)
    (hm : ∀ x y : Z.obj Y, ψ ((μ Z.toFunctor Y Y ≫
      Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) = ψ x * ψ y)
    (hW' : IsSphereTimesDisc W' e κ) (hP' : IsSphereTimesPants P' e κ') :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : Z.obj Y ≃ₗ[k] R),
      φ ((ε Z.toFunctor ≫ Z.map (Hom.mk W' :
        𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1 ∧
      (∀ x y : Z.obj Y, φ ((μ Z.toFunctor Y Y ≫
        Z.map (Hom.mk P' : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) = φ x * φ y) ∧
      IsSemisimpleRing R := by
  obtain ⟨h2, h3⟩ := mk_eq_mk_of_pieces hW' hW hP' hP
  rw [h2, h3]
  exact ⟨A, inferInstance, inferInstance, ψ, h1, hm, inferInstance⟩

/-- **Not the fusion algebra.**  On the same space `Z(S² × S¹)` stands the fusion algebra, with the
unit `D³ × S¹` and the product of the three-dimensional pair of pants times the circle.  In an Euler
characteristic theory neither the units nor the products of the two algebras agree. -/
theorem unit_ne_and_product_ne
    (he : Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (hW : IsSphereTimesDisc W e ι) (hP : IsSphereTimesPants P e ι')
    {V : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y} {η : V.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    {Q : BordismB (Y.sum Y) Y} {η' : Q.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    (hV : IsThickenedCircle V e η) (hQ : IsPantsTimesCircle Q e η') :
    (ε (eulerTQFT 3 1 0).toFunctor ≫ (eulerTQFT 3 1 0).map (Hom.mk W :
        𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : ℂ) ≠
      (ε (eulerTQFT 3 1 0).toFunctor ≫ (eulerTQFT 3 1 0).map (Hom.mk V :
        𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : ℂ) ∧
    (eulerTQFT 3 1 0).map (Hom.mk P : Y ⊗ Y ⟶ Y) ≠ (eulerTQFT 3 1 0).map (Hom.mk Q : Y ⊗ Y ⟶ Y) := by
  have hχ : AlgebraicTopology.eulerCharacteristic V.carrier = 0 := by
    let f : V.carrier ≃ₜ Circle × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ((((hV.1.2.1.continuous.isClosedEmbedding hV.1.1).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hV.2.1)).trans (Homeomorph.Set.prod _ _)).trans
          ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _))).trans (Homeomorph.prodComm _ _)
    rw [AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv f.toHomotopyEquiv]
    exact (Manifold.eulerCharacteristic_circle_prod_eq_zero
      (AlgebraicTopology.isHomologyFinite_of_convex (convex_closedBall _ _))).2
  have hV1 : eulerWeight 1 0 V = 1 := by
    simp [eulerWeight, hχ, eulerCharacteristic_eq_zero_of_sphereCircle (e := e),
      show AlgebraicTopology.eulerCharacteristic (𝟙_ (ClosedOrientedManifold 3)).carrier = 0 from
        ClosedOrientedManifold.eulerCharacteristic_empty 3]
  have hu : eulerWeight 1 0 W * 1 ≠ eulerWeight 1 0 V * 1 := fun h => by
    rw [eulerWeight_sphereDisc hW, hV1] at h
    have h1 := congrArg norm h
    norm_num [Complex.norm_exp] at h1
  refine ⟨hu, fun h => hu ?_⟩
  obtain ⟨R, _, _, φ, h1, hm, -⟩ :=
    HandleCalculus.FusionAlgebra.hasSemisimpleFusionAlgebra_eulerTQFT 1 0 Y e V η Q η' he hV hQ
  have h2 := unit_mul (Z := eulerTQFT 3 1 0) he hW hP (eulerWeight 1 0 V * 1 : ℂ)
  rw [h] at h2
  exact φ.injective (((mul_one _).symm.trans (congrArg (_ * ·) h1.symm)).trans
    ((hm _ _).symm.trans (congrArg φ h2)))

end SemisimpleSphereAlgebraSanity

end BordismB
