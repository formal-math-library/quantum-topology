/-
The algebra of local operators and the fusion algebra of a field theory.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveSemisimple
import Canon.Lemmas.Bordism.SemisimpleFusionAlgebra
import Canon.Lemmas.Bordism.SemisimpleLocalOperators
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.HandleCalculus.StandardBalls

/-!
# The algebras of a field theory

For `m ≥ 1` the value `Z(S^m)` of a field theory `Z` of dimension `m + 1` is a commutative algebra,
with the ball minus two balls as product and the ball as unit.  For `m = 3` the value of `S² × S¹`
is one as well, with the pair of pants times the circle as product and `D³ × S¹` as unit.

## Main results

* `BordismB.TQFT.exists_localOperatorAlgebra`: the algebra of local operators.
* `BordismB.TQFT.exists_fusionAlgebra`: the fusion algebra.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open BordismB.HandleCalculus.RoundAlgebra
open scoped Manifold ContDiff TensorProduct

universe u

namespace BordismB.TQFT

/-- **The algebra of local operators.**  For every field theory `Z` of dimension `m + 1 ≥ 2` there
is a commutative algebra `A` with a linear bijection from `Z(S^m)` to `A` which takes the vector of
the ball to the unit and the map of the ball minus two balls to the product, and the theory has
semisimple local operators if and only if `A` is a semisimple ring. -/
theorem exists_localOperatorAlgebra {m : ℕ} [NeZero m] {k : Type u} [CommRing k]
    (Z : TQFT m (ModuleCat.{u} k)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A)
      (e : Z.obj (ClosedOrientedManifold.sphere m) ≃ₗ[k] A),
      (∀ (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
        (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))), IsStandardBall W ι →
          e ((ε Z.toFunctor ≫ Z.map (Hom.mk W :
            𝟙_ (ClosedOrientedManifold m) ⟶ ClosedOrientedManifold.sphere m)).hom (1 : k)) = 1) ∧
      (∀ (P : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
          (ClosedOrientedManifold.sphere m))
        (ι : P.carrier → EuclideanSpace ℝ (Fin (m + 1))), IsStandardBallMinusTwoBalls P ι →
          ∀ x y : Z.obj (ClosedOrientedManifold.sphere m),
            e ((μ Z.toFunctor _ _ ≫ Z.map (Hom.mk P :
              ClosedOrientedManifold.sphere m ⊗ ClosedOrientedManifold.sphere m ⟶
                ClosedOrientedManifold.sphere m)).hom (x ⊗ₜ[k] y)) = e x * e y) ∧
      (Z.HasSemisimpleLocalOperators ↔ IsSemisimpleRing A) := by
  have hm : 0 < m := Nat.pos_of_neZero m
  obtain ⟨W, ι, hW⟩ := _root_.HandleCalculus.exists_standardBall hm
  obtain ⟨P, κ, hP⟩ := _root_.HandleCalculus.exists_standardBallMinusTwoBalls hm
  obtain ⟨A, _, _, e, one, mul⟩ := exists_commAlgebra_of_model (ballModel hm) (by omega)
    (realises_of_isStandardBall hm hW) (realises_of_isStandardBallMinusTwoBalls hm hP) Z
  refine ⟨A, inferInstance, inferInstance, e, fun V η hV => ?_, fun Q η hQ => ?_,
    hasSemisimpleLocalOperators_iff_isSemisimpleRing hW hP e one mul⟩
  · rw [(realises_of_isStandardBall hm hV).mk_eq_mk (realises_of_isStandardBall hm hW)]
    exact one
  · rw [(realises_of_isStandardBallMinusTwoBalls hm hQ).mk_eq_mk
      (realises_of_isStandardBallMinusTwoBalls hm hP)]
    exact mul

/-- **The fusion algebra.**  For every four-dimensional field theory `Z` and every manifold `Y`
identified with `S² × S¹` there is a commutative algebra `A` with a linear bijection from `Z(Y)` to
`A` which takes the vector of the thickened circle to the unit and the map of the pair of pants
times the circle to the product, and the fusion algebra of the theory is semisimple if and only if
`A` is a semisimple ring. -/
theorem exists_fusionAlgebra {k : Type u} [CommRing k] (Z : TQFT 3 (ModuleCat.{u} k))
    {Y : ClosedOrientedManifold 3} {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (ψ : Z.obj Y ≃ₗ[k] A),
      (∀ (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
        (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle), IsThickenedCircle W e ι →
          ψ ((ε Z.toFunctor ≫ Z.map (Hom.mk W :
            𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1) ∧
      (∀ (P : BordismB (Y.sum Y) Y) (ι : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle),
        IsPantsTimesCircle P e ι → ∀ x y : Z.obj Y,
          ψ ((μ Z.toFunctor Y Y ≫ Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) =
            ψ x * ψ y) ∧
      (Z.HasSemisimpleFusionAlgebra ↔ IsSemisimpleRing A) := by
  let f : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereCircle.manifold.carrier := e.trans SphereCircle.prod.symm
  have hf : Y.orientation.Preserves SphereCircle.manifold.orientation f :=
    he.diffeomorph_trans SphereCircle.preserves_prod.diffeomorph_symm
  obtain ⟨W₀, ι, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_thickenedCircle
  obtain ⟨P₀, κ, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := exists_pantsTimesCircle
  have hW : IsThickenedCircle (W₀.relabelOut f.symm hf.diffeomorph_symm) e ι :=
    IsThickenedCircle.relabelOut (e := SphereCircle.prod) hf.diffeomorph_symm
      (fun y => e.apply_symm_apply _) ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩
  have hP := IsPantsTimesCircle.relabel (e := e) (e' := SphereCircle.prod) hf
    (fun y => SphereCircle.prod.apply_symm_apply _) ⟨⟨k₁, k₂, k₃, k₄⟩, k₅, k₆, k₇, k₈⟩
  obtain ⟨A, _, _, ψ, one, mul⟩ := exists_commAlgebra_of_model (torusModel he) (by norm_num)
    (realises_of_isThickenedCircle he hW) (realises_of_isPantsTimesCircle he hP) Z
  refine ⟨A, inferInstance, inferInstance, ψ, fun V η hV => ?_, fun Q η hQ => ?_,
    hasSemisimpleFusionAlgebra_iff_isSemisimpleRing he hW hP ψ one mul⟩
  · rw [(realises_of_isThickenedCircle he hV).mk_eq_mk (realises_of_isThickenedCircle he hW)]
    exact one
  · rw [(realises_of_isPantsTimesCircle he hQ).mk_eq_mk (realises_of_isPantsTimesCircle he hP)]
    exact mul

end BordismB.TQFT
