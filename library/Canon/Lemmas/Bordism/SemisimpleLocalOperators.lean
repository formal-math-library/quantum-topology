/-
Field theories with a semisimple algebra of local operators.
-/
import Canon.Bordism.SemisimpleLocalOperators
import Canon.Lemmas.Bordism.EuclideanDomain

/-!
# Semisimple algebras of local operators

For `m ≥ 1` a field theory `Z` of dimension `m + 1` makes the space `Z(S^m)` an algebra, with the
ball minus two balls as product and the ball as unit.

## Main results

* `BordismB.TQFT.hasSemisimpleLocalOperators_iff_isSemisimpleRing`: `Z` has semisimple local
  operators exactly when this algebra is semisimple.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

universe u

namespace BordismB.TQFT

/-- Let `A` be the algebra of local operators of the theory `Z`: the space `Z(S^m)`, read through
a linear bijection `e`, with the vector of the ball `W` as its unit and the map of the ball minus
two balls `P` as its product.  Then `Z` has semisimple local operators if and only if `A` is a
semisimple ring. -/
theorem hasSemisimpleLocalOperators_iff_isSemisimpleRing {m : ℕ} [NeZero m] {k : Type u}
    [CommRing k] {Z : TQFT m (ModuleCat.{u} k)}
    {W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m)}
    {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    {P : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
      (ClosedOrientedManifold.sphere m)}
    {ι' : P.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    (hW : IsStandardBall W ι) (hP : IsStandardBallMinusTwoBalls P ι')
    {A : Type u} [CommRing A] [Algebra k A] (e : Z.obj (ClosedOrientedManifold.sphere m) ≃ₗ[k] A)
    (one : e ((ε Z.toFunctor ≫ Z.map (Hom.mk W :
      𝟙_ (ClosedOrientedManifold m) ⟶ ClosedOrientedManifold.sphere m)).hom (1 : k)) = 1)
    (mul : ∀ x y : Z.obj (ClosedOrientedManifold.sphere m),
      e ((μ Z.toFunctor _ _ ≫ Z.map (Hom.mk P :
        ClosedOrientedManifold.sphere m ⊗ ClosedOrientedManifold.sphere m ⟶
          ClosedOrientedManifold.sphere m)).hom (x ⊗ₜ[k] y)) = e x * e y) :
    Z.HasSemisimpleLocalOperators ↔ IsSemisimpleRing A := by
  constructor
  · intro h
    obtain ⟨R, _, _, φ, h1, hm, hR⟩ := h W ι P ι' hW hP
    let f : R ≃ₐ[k] A := AlgEquiv.ofLinearEquiv (φ.symm.trans e)
      (by rw [LinearEquiv.trans_apply, ← h1, φ.symm_apply_apply]; exact one)
      fun x y => by
        have h' := hm (φ.symm x) (φ.symm y)
        rw [φ.apply_symm_apply, φ.apply_symm_apply] at h'
        rw [LinearEquiv.trans_apply, ← h', φ.symm_apply_apply]
        exact mul _ _
    exact f.toRingEquiv.isSemisimpleRing
  · intro hs V κ Q π hV hQ
    have hVW : Hom.mk V = Hom.mk W :=
      Hom.mk_eq_mk (Equiv.of_isSmoothDomain_euclidean ⟨hV.1.1, hV.1.2.1, hV.1.2.2.1⟩
        ⟨hW.1.1, hW.1.2.1, hW.1.2.2.1⟩ hV.1.2.2.2 hW.1.2.2.2 (hV.2.1.trans hW.2.1.symm)
        (fun x => isEmptyElim x) fun z => (hV.2.2 z).trans (hW.2.2 z).symm)
    have hQP : Hom.mk Q = Hom.mk P :=
      Hom.mk_eq_mk (Equiv.of_isSmoothDomain_euclidean ⟨hQ.1.1, hQ.1.2.1, hQ.1.2.2.1⟩
        ⟨hP.1.1, hP.1.2.1, hP.1.2.2.1⟩ hQ.1.2.2.2 hP.1.2.2.2 (hQ.2.1.trans hP.2.1.symm)
        (fun x => by
          rcases x with z | z
          · exact (hQ.2.2.1 z).trans (hP.2.2.1 z).symm
          · exact (hQ.2.2.2.1 z).trans (hP.2.2.2.1 z).symm)
        fun z => (hQ.2.2.2.2 z).trans (hP.2.2.2.2 z).symm)
    rw [hQP, hVW]
    exact ⟨A, inferInstance, inferInstance, e, one, mul, hs⟩

end BordismB.TQFT
