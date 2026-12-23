import Canon.Lemmas.DerivedGeometry.ArtinStack.Smooth
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.IdentityPoint
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints

/-!
# Discrete points of the affine of a discrete point

The affine of a point over a discrete algebra has the identity as initial point, and the map of
algebras of an edge out of it is the map of the arrow at its end.  Smooth edges have smooth maps.

## Main results

* `DerivedGeometry.DiscretePoint.identity`: the identity point.
* `DerivedGeometry.DiscretePoint.hom_slicePointEdge`: maps out of it.
* `DerivedGeometry.DiscretePoint.smooth_hom`: smooth edges.
* `DerivedGeometry.DiscretePoint.algebra_smooth`: points of smooth stacks.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.DiscretePoint

variable {k : Type u} [CommRing k] {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- The identity point of the affine of a point over a discrete algebra. -/
def identity (y : DiscretePoint p) :
    DiscretePoint (altSlice.forget (SSet.const y.pt : Δ[0] ⟶ P) ≫ p) where
  pt := identityPoint y.pt
  R := y.R
  over := (congrArg (p.app _) (SSet.yonedaEquiv_const y.pt)).trans y.over

/-- Two identifications of `π₀` with an algebra differ by a transport. -/
private theorem ringIso_inv_eq {a b : (animatedAlgebras k) _⦋0⦌} {R : CommAlgCat.{u} k}
    (ha : a = discreteVertex R) (hb : b = discreteVertex R)
    (l : pointRing (animatedAlgebras.piZero k) (𝟙 _) a =
      pointRing (animatedAlgebras.piZero k) (𝟙 _) b) :
    (eqToIso (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) hb) ≪≫
        discreteRingIso R).inv =
      (eqToIso (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) ha) ≪≫
        discreteRingIso R).inv ≫ eqToHom l := by
  subst ha hb
  simp

/-- **Maps out of the identity.**  The map of an edge out of the identity is the map of the arrow
at its end. -/
theorem hom_slicePointEdge (y : DiscretePoint p)
    (x : DiscretePoint (altSlice.forget (SSet.const y.pt : Δ[0] ⟶ P) ≫ p))
    (ω : Edge (identity y).pt x.pt) :
    hom (x := y) (y := x.map (altSlice.forget _) rfl) (slicePointEdge x.pt) = hom ω := by
  let π := animatedAlgebras.piZero k
  let σ := altSlice.forget (SSet.const y.pt : Δ[0] ⟶ P)
  obtain ⟨l, h⟩ : ∃ l : pointRing π p y.pt = pointRing π (σ ≫ p) (identity y).pt,
      pointMap π p (slicePointEdge x.pt) = eqToHom l ≫ pointMap π (σ ≫ p) ω := by
    refine ⟨?_, ?_⟩
    · exact congrArg (fun z ↦ NerveEdge.obj ((p ≫ π).app _ z))
        (SSet.yonedaEquiv_const y.pt).symm
    · exact DerivedGeometry.slicePointEdge_hom (p ≫ π) ω
  have hy : (identity y).ringIso.inv = y.ringIso.inv ≫ eqToHom l := by
    exact ringIso_inv_eq y.over (identity y).over l
  refine (congrArg (fun m ↦ y.ringIso.inv ≫ m ≫ x.ringIso.hom) h).trans ?_
  refine Eq.trans ?_ (congrArg (fun m ↦ m ≫ pointMap π (σ ≫ p) ω ≫ x.ringIso.hom) hy).symm
  simp only [Category.assoc]
  exact (Category.assoc _ _ _).symm

/-- A point of the affine of `y` over a discrete algebra from an edge out of `y`. -/
theorem exists_slicePoint {y z : DiscretePoint p} (e : Edge y.pt z.pt) :
    ∃ x : DiscretePoint (altSlice.forget (SSet.const y.pt : Δ[0] ⟶ P) ≫ p),
      (altSlice.forget (SSet.const y.pt : Δ[0] ⟶ P)).app _ x.pt = z.pt ∧
        (slicePointEdge x.pt).edge = e.edge := by
  obtain ⟨w, hw, hwe⟩ := exists_slicePointEdge_eq e
  exact ⟨⟨w, z.R, (congrArg (p.app _) hw).trans z.over⟩, hw, hwe⟩

/-- Smooth edges have smooth maps. -/
theorem smooth_hom {x y : DiscretePoint p} (e : Edge x.pt y.pt)
    (h : animatedAlgebras.IsSmooth (p.app _ e.edge)) : (hom e).hom.toRingHom.Smooth := by
  have h' : (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom.Smooth :=
    nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
      (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ f.hom.toRingHom.Smooth)
      (e.map (p ≫ animatedAlgebras.piZero k)) h.2
  have key : ∀ {R A B S : CommAlgCat.{u} k} (a : R ≅ A) (m : A ⟶ B) (b : B ≅ S),
      m.hom.toRingHom.Smooth → (a.hom ≫ m ≫ b.hom).hom.toRingHom.Smooth := by
    intro R A B S a m b hm
    exact ((RingHom.Smooth.of_bijective (f := a.hom.hom.toRingHom)
      (ConcreteCategory.bijective_of_isIso a.hom)).comp hm).comp
        (RingHom.Smooth.of_bijective (f := b.hom.hom.toRingHom)
          (ConcreteCategory.bijective_of_isIso b.hom))
  exact key x.ringIso.symm _ y.ringIso h'

/-- A point over a discrete algebra that is smooth over the ground ring has a smooth algebra. -/
theorem algebra_smooth_of_isSmoothOverBase {Y : Prestack k} (y : DiscretePoint Y.proj)
    (hy : animatedAlgebras.IsSmoothOverBase (Y.proj.app _ y.pt)) : Algebra.Smooth k y.R := by
  obtain ⟨e, he⟩ := y.over ▸ hy
  exact RingHom.smooth_algebraMap.1
    (DiscreteValues.algebraMap_of_piZeroMap RingHom.Smooth.respectsIso (A := y.R) e he.2)

/-- A point over a discrete algebra of a smooth stack that is smooth has a smooth algebra. -/
theorem algebra_smooth {Y : Prestack k} (hY : Prestack.IsSmoothStack Y)
    (y : DiscretePoint Y.proj) (hy : Prestack.IsSmoothPoint Y y.pt) : Algebra.Smooth k y.R :=
  y.algebra_smooth_of_isSmoothOverBase (hY.isSmoothOverBase hy)

end DerivedGeometry.DiscretePoint
