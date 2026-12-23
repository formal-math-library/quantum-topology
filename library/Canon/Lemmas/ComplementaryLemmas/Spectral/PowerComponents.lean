import Canon.AlgebraicGeometry.Spectral.Pi0Algebra
import Canon.Lemmas.ComplementaryLemmas.Spectral.ConstantGroup
import Canon.Lemmas.ComplementaryLemmas.Spectral.Power

/-!
# Path components of powers

The path components of a power of an `E∞`-ring `R`, seen as an algebra over `R`, are the power of
the ordinary ring `π₀R`.

## Main results

* `ComplementaryLemmas.powerComponentsIso`: the isomorphism.
* `ComplementaryLemmas.powerComponentsIso_map`: it is natural in the exponent.
-/

universe u

open CategoryTheory EInfinityRingSpace Opposite ComplementaryLemmas.Spectral

noncomputable section

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring)

/-- The path components of a power of `R` are the power of `π₀R`. -/
def powerComponentsIso (S : Type u) :
    CommAlgCat.of R₀.ring (S → R₀.ring) ≅
      (pathComponentsFunctor R₀).obj ((powerFunctor R).obj (op S)) :=
  CommAlgCat.isoMk
    { (powerPi0Ring S R₀).equiv with
      map_mul' := (powerPi0Ring S R₀).map_mul
      map_add' := (powerPi0Ring S R₀).map_add
      commutes' := fun x => by
        refine (Equiv.eq_symm_apply _).1 ?_
        obtain ⟨a, ha⟩ := ZerothHomotopy.mk_surjective (R₀.equiv x)
        have : R₀.equiv.symm (.mk a) = x := (Equiv.symm_apply_eq _).2 ha
        change _ = (powerPi0Ring S R₀).equiv.symm (componentsMap (diagonal R S) (R₀.equiv x))
        rw [← ha]
        exact funext fun _ => this.symm }

/-- The isomorphism is natural in the exponent. -/
theorem powerComponentsIso_map {S T : Type u} (f : S → T) :
    (powerComponentsIso R₀ T).hom ≫ (pathComponentsFunctor R₀).map ((powerFunctor R).map (↾f).op) =
      CommAlgCat.ofHom (precompAlgHom R₀.ring f) ≫ (powerComponentsIso R₀ S).hom := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)
  obtain ⟨x, rfl⟩ := (powerPi0Ring T R₀).equiv.symm.surjective z
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  change componentsMap (powerMap R f) ((powerPi0Ring T R₀).equiv ((powerPi0Ring T R₀).equiv.symm
    (.mk x))) = (powerPi0Ring S R₀).equiv ((powerPi0Ring S R₀).equiv.symm (.mk fun s => x (f s)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

end ComplementaryLemmas
