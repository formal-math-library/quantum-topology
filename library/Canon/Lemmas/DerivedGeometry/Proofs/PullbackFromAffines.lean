import Canon.DerivedGeometry.IntegralTransform
import Canon.Lemmas.DerivedGeometry.Proofs.DGQCohLimit
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits

/-!
# Quasi-coherent sheaves are extended from affines

Quasi-coherent sheaves on a prestack `Y` are the limit of the modules over the affines over `Y`, and
the projection to an affine `f : Spec R ⟶ Y` is the pullback `f^*`, as sheaves on `Spec R` are the
modules over `R` by their value at the identity point.  So sheaves with pullback are the right Kan
extension of modules with base change on affines (Gaitsgory and Rozenblyum, Chapter 3, Section 1.1).

## Main results

* `DerivedGeometry.Prestack.exists_isEquivalence_limit_monoidalPullback`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Quasi-coherent sheaves with pullback are extended from affines.**  Let `D` be the functor
`R ↦ Mod_R` on animated algebras.  Its limit over the affines over a prestack `Y` is `QCoh(Y)`, and
the projection of the limit to an affine `f : Spec R ⟶ Y` is the pullback `f^*`, followed by the
value of a sheaf on `Spec R` at the identity point. -/
theorem exists_isEquivalence_limit_monoidalPullback
    {D : SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k) ⟶ CatInfty.{u + 1}}
    {e : catElements (onDGAlgebras k D) ⟶ _}
    (he : IsClassifyingEquivalence (onDGAlgebras k D) (dgModulesProj k) e) {Y : Prestack k}
    (c : DiagramLimit (SSet.uliftFunctor.{u + 2, u + 1}.map Y.proj ≫ D)) :
    ∃ θ : (CatInfty.obj c.apex).obj ⟶ (QCoh Y : SSet.{u + 1}), IsEquivalence θ ∧
      ∀ (R : (DGAlgebra k) _⦋0⦌) (f : Spec ((toAnimated k).app _ R) ⟶ Y),
        ∃ l : Edge c.apex ((onDGAlgebras k D).app _ ⟨R⟩),
          l.edge = (c.leg ⟨(Hom.points f).app _ (Spec.identityPoint _)⟩).edge ∧
            AreNaturallyEquivalentOver (moduleFamilyProj k)
              (θ ≫ (QCoh Y).ι ≫ monoidalPullback.1 f ≫
                evaluation _ (Spec.dgIdentityPoint R) ≫ (Mod _).ι)
              ((CatInfty.functor l).hom ≫ catElements.inclusion _ _ ≫ e ≫
                (InfinityCat.fibre _ _).ι) := by
  obtain ⟨θ, hθ, h⟩ := ((exists_isEquivalence_limit_dgModules k).2 D e he Y).2 c
  refine ⟨θ, hθ, fun R f => ?_⟩
  obtain ⟨l, hl, hy⟩ := h ((dgPointsMap f).app _ (Spec.dgIdentityPoint R))
  refine ⟨l, hl, ?_⟩
  have hf : monoidalPullback.1 f ≫ evaluation _ (Spec.dgIdentityPoint R) ≫ (Mod _).ι = _ :=
    pullback_evaluation_ι f (Spec.dgIdentityPoint R)
  rw [hf]
  exact hy

end DerivedGeometry.Prestack
