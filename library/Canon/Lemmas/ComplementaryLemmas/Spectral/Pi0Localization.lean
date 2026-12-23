import Canon.Lemmas.ComplementaryLemmas.Spectral.DiscreteAlgebra
import Canon.Lemmas.ComplementaryLemmas.Spectral.LocalizedNerve
import Canon.Lemmas.ComplementaryLemmas.Spectral.OpenComponents
import Canon.Lemmas.ComplementaryLemmas.Spectral.Pi0Algebra

/-!
# The ordinary algebras as a localisation

An algebra over an ordinary ring `k` among the `E∞` ring spaces and its ring of path components are
joined by maps that are bijective on path components. So the ordinary algebras over `k` are the
localisation of all the algebras at these maps.

## Main results

* `ComplementaryLemmas.Spectral.isLocalization_pi0Algebra`: the functor `π₀` is a localisation.
-/

universe u

open CategoryTheory EInfinityRingSpace SSet

namespace ComplementaryLemmas.Spectral

section Ordinary

open ModuleFunctor

variable (P : Operad.EInfinityPair.{u}) (k : Type u) [CommRing k]

variable {P k} in
/-- The structural map of an algebra over `k`, with the path components made open. -/
def scalarsToOpen (B : Under (ofCommRing P k)) : (ofCommRing P k).Hom (openComponents B.right) where
  toContinuousMap := ⟨fun r => .of (Hom.toContinuousMap B.hom r), continuous_bot⟩
  isHom_add c y := Hom.isHom_add B.hom c y
  isHom_mul c y := Hom.isHom_mul B.hom c y

/-- The algebras over `k`, with their path components made open. -/
def opened : Under (ofCommRing P k) ⥤ Under (ofCommRing P k) where
  obj B := Under.mk (scalarsToOpen B : ofCommRing P k ⟶ openComponents B.right)
  map {_ B'} f := Under.homMk (openComponentsMap f.right) (ModuleFunctor.hom_ext
    (ContinuousMap.ext fun r => congrArg (fun g : (ofCommRing P k).Hom B'.right =>
      OpenComponents.of (g.toContinuousMap r)) (Under.w f)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An algebra over `k` is the one with open path components, up to the topology. -/
def openedTo : opened P k ⟶ 𝟭 _ where
  app B := Under.homMk (openComponentsTo B.right) rfl
  naturality _ _ _ := rfl

/-- The projection to the path components, if they are open. -/
noncomputable def openedToOrdinary : opened P k ⟶ pi0Algebra P k ⋙ discreteAlgebra P k where
  app B := Under.homMk (homOfPi0 (pi0Ring B) (.id (Components B))) rfl
  naturality _ _ _ := rfl

variable {P k}

/-- The functor `π₀` inverts the maps that are bijective on path components. -/
theorem isIso_pi0Algebra_map_iff {B B' : Under (ofCommRing P k)} (f : B ⟶ B') :
    IsIso ((pi0Algebra P k).map f) ↔
      Function.Bijective (Hom.toContinuousMap f.right).onPathComponents :=
  ConcreteCategory.isIso_iff_bijective ((pi0Algebra P k).map f)

/-- Making the path components open is inverted by `π₀`. -/
theorem isIso_map_openedTo (B : Under (ofCommRing P k)) :
    IsIso ((pi0Algebra P k).map ((openedTo P k).app B)) :=
  (isIso_pi0Algebra_map_iff _).2 isWeakHomotopyEquiv_val.1

/-- The projection to the path components is inverted by `π₀`. -/
theorem isIso_map_openedToOrdinary (B : Under (ofCommRing P k)) :
    IsIso ((pi0Algebra P k).map ((openedToOrdinary P k).app B)) := by
  refine (isIso_pi0Algebra_map_iff _).2 ((congrArg Function.Bijective (funext fun x => ?_)).mp
    ((discretePi0 P (Components B)).equiv.bijective.comp
      (isEquivalence_openComponentsTo B.right).1))
  obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective x
  rfl

open CobordismGeneral.Localisation in
variable (P k) in
/-- **The ordinary algebras over `k` are the localisation of all the algebras** at the maps that are
bijective on path components. -/
theorem isLocalization_pi0Algebra : InfinityCat.IsLocalization (nerveMap (pi0Algebra P k))
    {e | Function.Bijective (Hom.toContinuousMap
      (e : ComposableArrows (Under (ofCommRing P k)) 1).hom.right).onPathComponents} := by
  have h := isLocalization_nerveMap_of_natEquiv (pi0Algebra P k) (discreteAlgebra P k)
    (discreteAlgebraPathComponents P k).symm fun L _ i hi => by
      have h₁ := InfinityCat.natEquiv_nerveMap_comp_of_app hi (openedTo P k) isIso_map_openedTo
      have h₂ := InfinityCat.natEquiv_nerveMap_comp_of_app hi (openedToOrdinary P k)
        isIso_map_openedToOrdinary
      exact natEquiv_trans (natEquiv_symm h₁) h₂
  simp only [isIso_pi0Algebra_map_iff] at h
  exact h

end Ordinary

end ComplementaryLemmas.Spectral
