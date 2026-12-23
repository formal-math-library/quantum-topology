import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Basic
import Canon.FurtherTheory.StolzTeichner.TopologicalModularForms
import Mathlib.AlgebraicTopology.SingularSet

/-!
# Preoriented elliptic curves

A preorientation of an elliptic curve `E` over a ring spectrum `A` is a map from the two-sphere to
the space of sections `E(A)` that sends the base point to zero. Such a map is a map of derived
schemes from `S² × Spec A` to `E`, where `S² × Spec A` has the space of `Spec A` and the functions
`O^{S²}`.

## Main definitions

* `ComplementaryLemmas.PreorientedCurve`: the category of preoriented elliptic curves over ring spectra.
* `ComplementaryLemmas.PreorientedCurve.classical`: the elliptic curve over `π₀A` underlying one over `A`.
* `AlgebraicGeometry.Spectral.ClassicalShadow.preorientedClassifyingSpace`: the space of preoriented
  elliptic curves over a ring spectrum.
-/

open CategoryTheory Limits Opposite FurtherNotions FurtherTheory AlgebraicGeometry
  AlgebraicGeometry.Spectral MonoidalCategory

noncomputable section

namespace ComplementaryLemmas

namespace SpectralScheme

/-- The functor `A ↦ A^L` of ring spectra. -/
abbrev mapsFrom (L : TopCat.{0}) : CommutativeRingSpectrum ⥤ CommutativeRingSpectrum :=
  commutativeFunctionRing.flip.obj (op L)

/-- The maps `A → A^L` whose values are constant. -/
def constantMaps (L : TopCat.{0}) : 𝟭 CommutativeRingSpectrum ⟶ mapsFrom L where
  app A := ObjectProperty.homMk
    { f n a := ⟨fun _ => a, continuous_const.continuousGeneratedBy⟩
      continuous_f n := MapSpace.continuous_iff.2 fun _ => continuous_fst
      f_base n := rfl
      f_act n C x := rfl
      f_σ n m k h x v := rfl
      f_μ n m k h x y := rfl
      f_ι := rfl }

/-- The evaluation `A^L → A` at a point of `L`. -/
def evalMaps {L : TopCat.{0}} (x : L) : mapsFrom L ⟶ 𝟭 CommutativeRingSpectrum where
  app A := ObjectProperty.homMk
    { f n := fun g : MapSpace L (A.obj.X n) => g x
      continuous_f n := (MapSpace.continuous_iff.1 continuous_id (K := .of PUnit)
        (.const _ x)).comp (continuous_id.prodMk (continuous_const (y := PUnit.unit)))
      f_base n := rfl
      f_act n C x := rfl
      f_σ n m k h x v := rfl
      f_μ n m k h x y := rfl
      f_ι := rfl }

/-- The two-sphere. -/
abbrev twoSphere : TopCat.{0} := .of (OnePoint (Fin 2 → ℝ))

/-- The product `S² × X`, with the space of `X` and the functions `O^{S²}`. -/
abbrev sphereTimes : SpectralScheme ⥤ PresheafedSpace.{_, _, 0} CommutativeRingSpectrum :=
  toSpace ⋙ (mapsFrom twoSphere).mapPresheaf

/-- The inclusion of `X` in `S² × X` at the base point `∞` of the sphere. -/
def atInfty (X : SpectralScheme) : toSpace.obj X ⟶ sphereTimes.obj X :=
  (NatTrans.onPresheaf (evalMaps (L := twoSphere) OnePoint.infty)).app X.space

/-- The projection from `S² × X` to `X`. -/
def sphereProj (X : SpectralScheme) : sphereTimes.obj X ⟶ toSpace.obj X :=
  (NatTrans.onPresheaf (constantMaps twoSphere)).app X.space

theorem atInfty_sphereProj (X : SpectralScheme) : atInfty X ≫ sphereProj X = 𝟙 (toSpace.obj X) := by
  refine PresheafedSpace.ext _ _ rfl (NatTrans.ext (funext fun U => ?_))
  have h : X.space.presheaf.map (𝟙 U) = 𝟙 _ := X.space.presheaf.map_id U
  refine Eq.trans ?_ h
  rfl

/-- The product `S² × X` as a pointed space over `X`. -/
def sphereOver (X : SpectralScheme) : Under (Over.mk (𝟙 (toSpace.obj X))) :=
  Under.mk (Over.homMk (U := Over.mk (𝟙 _)) (V := Over.mk (sphereProj X)) (atInfty X)
    (atInfty_sphereProj X))

/-- The space `X(ℤ)` over the base `X(0)`, with its zero section, for a functor `X` on lattices. -/
def pointedSpace (X : AbLattice.{0}ᵒᵖ ⥤ SpectralScheme) :
    Under (Over.mk (𝟙 (toSpace.obj (X.obj (lattice 0))))) :=
  Under.mk (Over.homMk (U := Over.mk (𝟙 _))
    (V := Over.mk (toSpace.map (X.map (isTerminalLattice.from (lattice 1)))))
    (toSpace.map (X.map (isInitialLattice.to (lattice 1)))) (by
      refine (toSpace.map_comp _ _).symm.trans ((congrArg toSpace.map ?_).trans (toSpace.map_id _))
      exact (X.map_comp _ _).symm.trans
        ((congrArg X.map (isTerminalLattice.hom_ext _ _)).trans (X.map_id _))))

end SpectralScheme

open SpectralScheme ClassicalShadow

/-- A preoriented elliptic curve: a strict elliptic curve `E` over a ring spectrum `A` and a map
from the two-sphere to the space of sections of `E` that sends the base point to the zero section.

See more: lurie-elliptic-survey p.19, lurie-elliptic-survey p.28
Convention: a map from the sphere to the space of sections is given as a map from `S² × Spec A` to `E` of pointed spaces over `Spec A`. -/
structure PreorientedCurve where
  /-- The elliptic curve, as a commutative group scheme. -/
  group : AbLattice.{0}ᵒᵖ ⥤ SpectralScheme
  isEllipticCurve : strictEllipticCurves group
  /-- The preorientation, as a map of pointed spaces over the base. -/
  preorientation : sphereOver (group.obj (lattice 0)) ⟶ pointedSpace group

namespace PreorientedCurve

/-- The map from `S² × Spec A` to the elliptic curve `E`. -/
def sphereMap (X : PreorientedCurve) :
    sphereTimes.obj (X.group.obj (lattice 0)) ⟶ toSpace.obj (X.group.obj (lattice 1)) :=
  X.preorientation.right.left

/-- A map of preoriented elliptic curves over a map of their bases: a map of commutative group
schemes that respects the preorientations and makes the first curve the pullback of the second.
Since the curves are flat, this is asked of the underlying schemes. -/
@[ext]
structure Hom (X Y : PreorientedCurve) where
  /-- The map of commutative group schemes. -/
  map : X.group ⟶ Y.group
  isPullback : IsPullback (scheme.map (map.app (lattice 1)))
    ((overBase isTerminalLattice X.group).obj (lattice 1)).hom
    ((overBase isTerminalLattice Y.group).obj (lattice 1)).hom
    (specFunctions.map (map.app (lattice 0)))
  sphereMap_comp : X.sphereMap ≫ toSpace.map (map.app (lattice 1)) =
    sphereTimes.map (map.app (lattice 0)) ≫ Y.sphereMap

instance : Category PreorientedCurve where
  Hom := Hom
  id X := ⟨𝟙 _, by
    show IsPullback (scheme.map (𝟙 _)) _ _ (specFunctions.map (𝟙 _))
    rw [scheme.map_id, specFunctions.map_id]
    exact IsPullback.id_horiz _, by
    show _ ≫ toSpace.map (𝟙 _) = sphereTimes.map (𝟙 _) ≫ _
    rw [toSpace.map_id, sphereTimes.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.map ≫ g.map, by
    show IsPullback (scheme.map (_ ≫ _)) _ _ (specFunctions.map (_ ≫ _))
    rw [scheme.map_comp, specFunctions.map_comp]
    exact f.isPullback.paste_horiz g.isPullback, by
    show _ ≫ toSpace.map (_ ≫ _) = sphereTimes.map (_ ≫ _) ≫ _
    rw [toSpace.map_comp, sphereTimes.map_comp, Category.assoc, ← g.sphereMap_comp]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) f.sphereMap_comp).trans
      (Category.assoc _ _ _))⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

variable (X : PreorientedCurve)

theorem isCommGroup : commGroups X.group :=
  X.isEllipticCurve.1.choose

theorem isEllipticCurve_pointedScheme : IsEllipticCurve _ (pointedScheme X.isCommGroup) := by
  obtain ⟨⟨h, g, hg, a⟩, d⟩ := X.isEllipticCurve
  exact ⟨a.toIsProper, d, a.toGeometricallyConnected, g, hg⟩

/-- The elliptic curve over `π₀A` underlying a preoriented elliptic curve over `A`. -/
def classical : PreorientedCurve ⥤ EllipticCurve.Total.{0} where
  obj X := ⟨_, ⟨pointedScheme X.isCommGroup, X.isEllipticCurve_pointedScheme⟩⟩
  map {X Y} f :=
    { ring := FurtherNotions.homotopyRing.map (functions.map (f.map.app (lattice 0))).unop
      map := scheme.map (f.map.app (lattice 1))
      isPullback := f.isPullback
      zero_comp := by
        have h : scheme.map (X.group.map (isInitialLattice.to (lattice 1))) ≫
            scheme.map (f.map.app (lattice 1)) = scheme.map (f.map.app (lattice 0)) ≫
              scheme.map (Y.group.map (isInitialLattice.to (lattice 1))) := by
          rw [← scheme.map_comp, f.map.naturality, scheme.map_comp]
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (baseIso_naturality X.isCommGroup Y.isCommGroup f.map)).trans (Category.assoc _ _ _)) }
  map_id X := EllipticCurve.Total.Hom.ext
    (congrArg Quiver.Hom.unop ((functions ⋙ FurtherNotions.homotopyRing.op).map_id _)) (scheme.map_id _)
  map_comp f g := EllipticCurve.Total.Hom.ext
    (congrArg Quiver.Hom.unop ((functions ⋙ FurtherNotions.homotopyRing.op).map_comp _ _))
    (scheme.map_comp _ _)

/-- The ring spectrum over which a preoriented elliptic curve is given. -/
def base : PreorientedCurve ⥤ CommutativeRingSpectrumᵒᵖ where
  obj X := functions.obj (X.group.obj (lattice 0))
  map f := functions.map (f.map.app (lattice 0))
  map_id _ := functions.map_id _
  map_comp _ _ := functions.map_comp _ _

/-- The preoriented elliptic curves over the ring spectrum `A` and the equivalences between them:
the preoriented elliptic curves over ring spectra that are equivalent to `A` by a given map from
`A`. -/
abbrev CurvesOver (A : CommutativeRingSpectrum) : Type 1 :=
  ObjectProperty.FullSubcategory fun X : CostructuredArrow base (op A) =>
    TopologicalModularForms.stableEquivalences X.hom.unop

end PreorientedCurve

end ComplementaryLemmas

/-- The space `E′(A)` of preoriented elliptic curves over the ring spectrum `A`: the classifying
space of the category of these curves and the equivalences between them.

See more: lurie-elliptic-survey p.28
Convention: the curves may be given over ring spectra equivalent to `A`. -/
def AlgebraicGeometry.Spectral.ClassicalShadow.preorientedClassifyingSpace
    (A : CommutativeRingSpectrum) : TopCat.{1} :=
  SSet.toTop.obj (nerve (ComplementaryLemmas.PreorientedCurve.CurvesOver A))
