import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Chart
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartBaseChange

/-!
# Bounded trivialised torsors and their twist coordinates

A trivialised torsor over `Spec R` is in the band of width `m` with twist coordinates `N` when in
every chart, after every change of the base, its lattice lies in that band and has the image of
`N` as twist coordinates.

## Main definitions

* `AlgebraicGeometry.BeilinsonDrinfeld.Chart.ofIsPushout`: the chart on a pushout.
* `AlgebraicGeometry.BeilinsonDrinfeld.basePoint`, `AlgebraicGeometry.BeilinsonDrinfeld.baseClass`:
  inverse images along a change of the base.
* `AlgebraicGeometry.BeilinsonDrinfeld.IsBandCoords`: bounded torsors with their coordinates.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped TensorProduct
open BeilinsonDrinfeldGrassmannian (IsGraphChart sectionOfIsPushout)
open Grassmannian (extendSubmodule)

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Finite I]
  {R : Type u} [CommRing R] [Algebra k R]

section Base

variable (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

/-- The inverse image of a point of `X^I` along a change of the base. -/
abbrev basePoint (x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I) :
    (Spec (.of R')).asOver (Spec (.of k)) ⟶ power X I :=
  algHomEquivSpec (IsScalarTower.toAlgHom k R R') ≫ x

variable [IsSeparated X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The inverse image of a trivialised torsor along a change of the base. -/
def baseClass {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I}
    (cls : TrivialisedTorsor.Class G (openInclusion (offGraphs x))) :
    TrivialisedTorsor.Class G (openInclusion (offGraphs (basePoint R' x))) :=
  cls.pullbackOpen (X ◁ algHomEquivSpec (IsScalarTower.toAlgHom k R R')) (offGraphs_comp_le _ x)

end Base

variable {𝒲 : ChartFamily X} {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I}

namespace Chart

variable (C : Chart 𝒲 x) (R' S' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
  [IsScalarTower k R R'] [CommRing S'] [Algebra k S'] [Algebra R' S'] [IsScalarTower k R' S']
  [Algebra C.S S'] [IsScalarTower k C.S S'] [Algebra R S'] [IsScalarTower R R' S']
  [IsScalarTower R C.S S'] [Algebra.IsPushout R R' C.S S']

/-- The chart on a pushout. -/
@[simps h S a σ]
def ofIsPushout : Chart 𝒲 (basePoint R' x) where
  h := C.h
  S := S'
  a := (IsScalarTower.toAlgHom k C.S S').comp C.a
  σ i := sectionOfIsPushout R' S' (C.σ i)
  isPointChart := C.isPointChart.of_isPushout
  isGraphChart := by
    have h := C.isGraphChart_coordinate.of_isPushout (R' := R') (S' := S')
    rwa [sections, List.map_map] at h

/-- The map to the chart on a pushout is a map of charts. -/
theorem algHomEquivSpec_comp_chartMap :
    algHomEquivSpec (IsScalarTower.toAlgHom k C.S S') ≫ chartMap R (𝒲.w C.h) C.a =
      chartMap R' (𝒲.w (C.ofIsPushout R' S').h) (C.ofIsPushout R' S').a ≫
        X ◁ algHomEquivSpec (IsScalarTower.toAlgHom k R R') := by
  show _ = chartMap R' (𝒲.w C.h) ((IsScalarTower.toAlgHom k C.S S').comp C.a) ≫ _
  apply CartesianMonoidalCategory.hom_ext
  · simp [chartMap, algHomEquivSpec_comp]
  · have h : (IsScalarTower.toAlgHom k C.S S').comp (IsScalarTower.toAlgHom k R C.S) =
        (IsScalarTower.toAlgHom k R' S').comp (IsScalarTower.toAlgHom k R R') :=
      AlgHom.ext fun r => (IsScalarTower.algebraMap_apply R C.S S' r).symm.trans
        (IsScalarTower.algebraMap_apply R R' S' r)
    simp [chartMap, ← algHomEquivSpec_comp, h]

end Chart

variable [IsSeparated X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]

/-- After every change of the base and in every chart, the lattice of the trivialised torsor lies
in the band of width `m` and its twist coordinates are the image of `N`. -/
structure IsBandCoords (𝔐 : HopfAlgebra.MatrixModel k H) {M : ℕ} (s : ∀ h, Fin M → 𝒲.A h)
    (m : ℕ) (cls : TrivialisedTorsor.Class ((Spec (.of H)).asOver (Spec (.of k)))
      (openInclusion (offGraphs x)))
    (N : Submodule R (ULift.{u} (Fin M) × Fin 𝔐.n → R)) : Prop where
  /-- The lattices lie in the band. -/
  inBand : ∀ (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
    (C : Chart 𝒲 (basePoint R' x)),
    HopfAlgebra.InBand C.eqn m (C.lattice 𝔐 (baseClass R' cls))
  /-- They have the prescribed coordinates. -/
  coords_eq : ∀ (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
    (C : Chart 𝒲 (basePoint R' x)),
    C.coords s m (C.lattice 𝔐 (baseClass R' cls)) = extendSubmodule R' N

end AlgebraicGeometry.BeilinsonDrinfeld
