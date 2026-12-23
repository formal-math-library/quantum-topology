import Canon.Bridge.Proofs.StableHomotopy.HomotopyCategory
import Canon.Lemmas.StableHomotopy.ActMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.Orthogonality

/-!
# The two parts of the library' Borel equivariant spectra

For a finite discrete group, a naive equivariant spectrum is a spectrum of the other part of the library with
an action by maps of spectra. The Borel weak equivalences correspond, so the Borel homotopy
categories are equivalent.

## Main definitions

* `GSpectrum.toBorel`, `GSpectrum.ofBorel`: the functors between the categories, mutually inverse.
* `GSpectrum.hoBorelEquivalence`, `GSpectrum.borelClassesEquivOther X Y`: the equivalence of the
  Borel homotopy categories and the bijection of their morphisms.
-/

noncomputable section

open CategoryTheory

namespace GSpectrum

open Canon.StableHomotopy (BorelSpectrum borelEquivalences stableEquivalences)
open Canon.StableHomotopy.Spectrum (stableHomotopyMap)

variable {G : Type} [Group G] [TopologicalSpace G] [Finite G]

/-- A naive equivariant spectrum read as a Borel spectrum of the other part of the library: an element acts by
its map of spectra. -/
def toBorel : GSpectrum.{0} G ⥤ BorelSpectrum G where
  obj X :=
    { V := SequentialSpectrum.toOther.obj X.toSequentialSpectrum
      ρ :=
        { toFun := fun g => SequentialSpectrum.toOther.map (X.actMap g)
          map_one' := Canon.StableHomotopy.Spectrum.Hom.ext
            (funext fun n => ContinuousMap.ext fun x => X.act_one n x)
          map_mul' := fun g h => Canon.StableHomotopy.Spectrum.Hom.ext
            (funext fun n => ContinuousMap.ext fun x => X.act_mul n g h x) } }
  map f :=
    { hom := SequentialSpectrum.toOther.map f.hom
      comm := fun g => Canon.StableHomotopy.Spectrum.Hom.ext
        (funext fun n => ContinuousMap.ext fun x => f.hom_act n g x) }

variable [DiscreteTopology G]

/-- A Borel spectrum of the other part of the library read as a naive equivariant spectrum. -/
def ofBorel : BorelSpectrum G ⥤ GSpectrum.{0} G where
  obj X :=
    { toSequentialSpectrum := SequentialSpectrum.ofOther.obj X.V
      act := fun n g => (show X.V ⟶ X.V from X.ρ g).app n
      act_one := fun n x =>
        DFunLike.congr_fun (congrArg (fun a : X.V ⟶ X.V => a.app n) (map_one X.ρ)) x
      act_mul := fun n g h x =>
        DFunLike.congr_fun (congrArg (fun a : X.V ⟶ X.V => a.app n) (map_mul X.ρ g h)) x
      continuous_act := fun n => continuous_prod_of_discrete_left.2 fun g =>
        ((show X.V ⟶ X.V from X.ρ g).app n).continuous
      act_base := fun n g => (show X.V ⟶ X.V from X.ρ g).map_base n
      act_structMap := fun n g t x => (show X.V ⟶ X.V from X.ρ g).comm n t x }
  map {X Y} f :=
    { hom := SequentialSpectrum.ofOther.map f.hom
      hom_act := fun n g x =>
        DFunLike.congr_fun (congrArg (fun a : X.V ⟶ Y.V => a.app n) (f.comm g)) x }

omit [DiscreteTopology G] in
/-- A map is a Borel weak equivalence exactly when it is one in the other part of the library. -/
theorem borelEquivalences_toBorel_iff {X Y : GSpectrum.{0} G} (f : X ⟶ Y) :
    borelEquivalences G (toBorel.map f) ↔ borelWeakEquivalences G f :=
  SequentialSpectrum.stableEquivalences_toOther_iff f.hom

/-- The functor between the Borel homotopy categories induced by `GSpectrum.toBorel`. -/
def hoToBorel : BorelHomotopyCategory.{0} G ⥤ Canon.StableHomotopy.BorelHomotopyCategory G :=
  Localization.Construction.lift (toBorel ⋙ (borelEquivalences G).Q) fun _ _ f hf =>
    (borelEquivalences G).Q_inverts _ ((borelEquivalences_toBorel_iff f).2 hf)

/-- The functor between the Borel homotopy categories induced by `GSpectrum.ofBorel`. -/
def hoOfBorel : Canon.StableHomotopy.BorelHomotopyCategory G ⥤ BorelHomotopyCategory.{0} G :=
  Localization.Construction.lift (ofBorel ⋙ toBorelHomotopyCategory G) fun _ _ f hf =>
    (borelWeakEquivalences G).Q_inverts _ ((borelEquivalences_toBorel_iff (ofBorel.map f)).1 hf)

/-- Reading back and forth is the identity of the Borel homotopy category. -/
theorem hoToBorel_comp_hoOfBorel : hoToBorel ⋙ hoOfBorel = 𝟭 (BorelHomotopyCategory.{0} G) :=
  Localization.Construction.uniq _ _ rfl

/-- Reading forth and back is the identity of the other part of the library's Borel homotopy category. -/
theorem hoOfBorel_comp_hoToBorel :
    hoOfBorel ⋙ hoToBorel = 𝟭 (Canon.StableHomotopy.BorelHomotopyCategory G) :=
  Localization.Construction.uniq _ _ rfl

/-- The equivalence of the Borel homotopy categories of the two parts of the library. -/
def hoBorelEquivalence :
    BorelHomotopyCategory.{0} G ≌ Canon.StableHomotopy.BorelHomotopyCategory G :=
  .mk hoToBorel hoOfBorel (eqToIso hoToBorel_comp_hoOfBorel.symm)
    (eqToIso hoOfBorel_comp_hoToBorel)

/-- The comparison functor of the Borel homotopy categories is bijective on morphisms. -/
theorem bijective_hoToBorel_map (A B : BorelHomotopyCategory.{0} G) :
    Function.Bijective (hoToBorel.map : (A ⟶ B) → _) :=
  hoBorelEquivalence.fullyFaithfulFunctor.map_bijective A B

/-- The bijection of the equivariant homotopy classes of maps of the two parts of the library. -/
def borelClassesEquivOther (X Y : GSpectrum.{0} G) :
    BorelHomotopyClasses X Y ≃
      Canon.StableHomotopy.BorelHomotopyClasses (toBorel.obj X) (toBorel.obj Y) :=
  Equiv.ofBijective (fun u => hoToBorel.map u) (bijective_hoToBorel_map _ _)

variable {X Y Z : GSpectrum.{0} G}

/-- The class of a map goes to the class of the map. -/
theorem borelClassesEquivOther_map (f : X ⟶ Y) :
    borelClassesEquivOther X Y ((toBorelHomotopyCategory G).map f) =
      (borelEquivalences G).Q.map (toBorel.map f) :=
  rfl

/-- The bijection of classes respects composition. -/
theorem borelClassesEquivOther_comp (u : BorelHomotopyClasses X Y) (v : BorelHomotopyClasses Y Z) :
    borelClassesEquivOther X Z (u ≫ v) =
      borelClassesEquivOther X Y u ≫ borelClassesEquivOther Y Z v :=
  hoToBorel.map_comp u v

omit [Finite G] [DiscreteTopology G] in
/-- The comparison of homotopy groups commutes with the action. -/
theorem homotopyGroupToOther_act (X : GSpectrum.{0} G) (g : G) (n : ℤ)
    (x : X.toSequentialSpectrum.homotopyGroup n) :
    X.toSequentialSpectrum.homotopyGroupToOther n
        (SequentialSpectrum.Hom.homotopyGroupMap (X.actMap g) n x) =
      stableHomotopyMap (SequentialSpectrum.toOther.map (X.actMap g)) n
        (X.toSequentialSpectrum.homotopyGroupToOther n x) :=
  SequentialSpectrum.homotopyGroupEquivOther_map n (X.actMap g) x

end GSpectrum
