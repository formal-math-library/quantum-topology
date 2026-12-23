import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.DerivedGeometry.PerfectStacks.FibreProduct.Stack
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitConnected
import Canon.Lemmas.InfinityCat.LocalAlongExistence

/-!
# Locality along Postnikov towers and squares, and fibre products by paths

A left fibration over animated algebras is *Postnikov local* when it is local along the Postnikov
cones of semifree algebras, along the squares of their stages and along the squares of split
square-zero extensions of ordinary algebras.  Fibre products by paths keep this, and so the
comparison on split extensions applies to their maps.

## Main definitions and results

* `DerivedGeometry.IsPostnikovLocal`: the three families of locality conditions.
* `DerivedGeometry.IsPostnikovLocal.pathFibreProduct`: fibre products by paths.
* `DerivedGeometry.IsPostnikovLocal.isEquivalenceOver`: the criterion for maps of local objects.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The inclusion of a diagram in a cone over it is a monomorphism. -/
theorem mono_coneInclusion {J : Type} [SmallCategory J] {D : J ⥤ CommDGAlgCat.{u} k} (c : Cone D) :
    Mono (coneInclusion c).left := by
  change Mono (nerveMap (shapeIncl.{u} J))
  have : (shapeIncl.{u} J).Faithful :=
    ⟨fun {_ _} f g h => ULift.ext _ _ (WithInitial.incl.map_injective (congrArg ULift.down h))⟩
  exact SSet.mono_nerveMap_of_injective _ fun a b h =>
    ULift.ext _ _ (WithInitial.of.inj (congrArg ULift.down h))

/-- Local along the cones of Postnikov towers of semifree algebras, the squares of their stages
and the squares of split square-zero extensions. -/
structure IsPostnikovLocal (W : Over (animatedAlgebras k : SSet.{u + 1})) : Prop where
  tower : ∀ (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥), IsSemifree A →
    SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) W ∧
      ∀ n, SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) W
  split : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ),
    SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) W

variable {X U V : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Fibre products by paths of Postnikov local left fibrations are Postnikov local. -/
theorem IsPostnikovLocal.pathFibreProduct (hX : leftFibrations X.hom)
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) (hlX : IsPostnikovLocal X)
    (hlU : IsPostnikovLocal U) (hlV : IsPostnikovLocal V) (f : X ⟶ V) (g : U ⟶ V) :
    IsPostnikovLocal (InfinityCat.pathFibreProduct f g) where
  tower A hA hs :=
    have := mono_coneInclusion (postnikovCone hA)
    ⟨isLocalAlong_pathFibreProduct _ f g hX hU hV (hlX.tower A hA hs).1 (hlU.tower A hA hs).1
      (hlV.tower A hA hs).1, fun n =>
        have := mono_coneInclusion (postnikovSquareZero hA n).squareCone
        isLocalAlong_pathFibreProduct _ f g hX hU hV
          ((hlX.tower A hA hs).2 n) ((hlU.tower A hA hs).2 n) ((hlV.tower A hA hs).2 n)⟩
  split T _ _ N _ _ _ _ _ _ m :=
    have := mono_coneInclusion (splitSquareZero k T N m).squareCone
    isLocalAlong_pathFibreProduct _ f g hX hU hV (hlX.split T N m) (hlU.split T N m)
      (hlV.split T N m)

variable {Y : Over (animatedAlgebras k : SSet.{u + 1})}

/-- A map of Postnikov local left fibrations with contractible fibres over discrete algebras,
connected ones over `T ⊕ N[m]` for `m ≥ 2` and the same components over `T ⊕ N[1]` is an
equivalence over animated algebras. -/
theorem IsPostnikovLocal.isEquivalenceOver (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (hlX : IsPostnikovLocal X) (hlY : IsPostnikovLocal Y)
    (hdX : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre X B)))
    (hdY : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre Y B)))
    (hcX : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ), 2 ≤ m →
      Subsingleton (SSet.π₀ (algebraFibre X (squareZeroShift k T N m))))
    (hcY : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ), 2 ≤ m →
      Subsingleton (SSet.π₀ (algebraFibre Y (squareZeroShift k T N m))))
    (hone : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N],
      Function.Bijective
        (SSet.mapπ₀ (overFibreMap f (resolvedPoint (squareZeroShift k T N (1 : ℕ)))))) :
    IsEquivalenceOver X.hom Y.hom f.left :=
  isEquivalenceOver_of_splitExtensions hT hX hY f hlX.tower hlY.tower
    hlX.split hlY.split hdX hdY hcX hcY hone

end DerivedGeometry

end
