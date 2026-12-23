/-
Smooth walls in a bordism and their pictures as networks of world sheets.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic
import Canon.Surface.Torus
import Canon.TensorCat.SymmetricFrobenius

/-!
# Smooth models of bordisms with walls

A surface with coloured circles is modelled by disjoint smooth annuli, each with a marked point.
A bordism with walls is modelled by smooth bicollared world sheets which near the ends are the
products of the annuli with the collars: sheets without bulk insertions, with regular modules on
their boundaries and the product as the field at every marked point.  A picture of the model is
the network of the prescription on every sheet, placed in the bordism by the bicollar.

Ribbons enter the bordism at the marked points of both ends, so the outgoing end carries the
marks with the negative sign.

## Main definitions

* `DefectTQFT.RTDefect.WallAlgebra θ`: the colours of walls.
* `DefectTQFT.RTDefect.CircleModel θ S`: surfaces with circles, `CircleModel.marked`.
* `DefectTQFT.RTDefect.IsWallSheet`: the world sheets of walls.
* `DefectTQFT.RTDefect.WallModel`: bordisms with walls, `WallModel.IsPicture`.
-/

open Set Function CategoryTheory MonoidalCategory MonObj ComonObj TensorCat BordismB DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The colour of a wall: a Δ-separable symmetric Frobenius algebra. -/
structure WallAlgebra where
  /-- The object. -/
  obj : C
  [frobenius : FrobeniusObj obj]
  symmetric : IsSymmetricAlgebra obj θ ε[obj]
  separable : Δ[obj] ≫ μ[obj] = 𝟙 obj

instance (A : WallAlgebra θ) : FrobeniusObj A.obj := A.frobenius

/-- Coloured circles on a surface: disjoint positive smooth annuli, the second coordinate leaving
the region before the circle, each marked at the middle point over `1`. -/
structure CircleModel (S : BordismB.ExtendedSurface) where
  /-- The number of circles. -/
  count : ℕ
  /-- The annuli. -/
  annulus : Fin count → Circle × ℝ → S.surface.carrier
  isLocalDiffeomorph : ∀ a, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (annulus a)
  preserves : ∀ a,
    (Surface.circleOrientation.prod FRS.realLine).Preserves S.surface.orientation (annulus a)
  injective : Injective fun p : Fin count × (Circle × ℝ) => annulus p.1 p.2
  /-- The colours. -/
  algebra : Fin count → WallAlgebra θ

variable {θ}

namespace CircleModel

variable {S : BordismB.ExtendedSurface} (P : CircleModel θ S)

/-- The marked point of a circle, framed along the fibre of its annulus. -/
def mark (positive : Bool) (a : Fin P.count) : MarkedPoint C S.surface where
  pt := P.annulus a (1, 0)
  positive := positive
  vec := mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (P.annulus a) (1, 0) ((0 : EuclideanSpace ℝ (Fin 1)), 1)
  vec_ne_zero h := by
    have := ((P.isLocalDiffeomorph a _).mfderivToContinuousLinearEquiv (by simp)).injective
      (a₁ := ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))) (a₂ := 0)
      (h.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd this)
  colour := (P.algebra a).obj

omit [Preadditive C] [MonoidalPreadditive C] in
theorem injOn_pt_mark (positive : Bool) :
    Set.InjOn MarkedPoint.pt (range (P.mark positive)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
  obtain rfl : a = b :=
    congrArg Prod.fst (P.injective (a₁ := (a, ((1 : Circle), (0 : ℝ)))) (a₂ := (b, (1, 0))) h)
  rfl

/-- The decorated surface of the circles, with the marks of the given sign. -/
def marked (positive : Bool) : DecoratedSurface C where
  toExtendedSurface := S
  marks := range (P.mark positive)
  finite_marks := finite_range _
  injOn_pt := P.injOn_pt_mark positive

end CircleModel

/-- The world sheet of a wall: no bulk insertion, regular modules on the boundary and, at every
boundary insertion, the product, with a positive germ. -/
structure IsWallSheet {A : C} [FrobeniusObj A] (X : FRS.WorldSheet k A) : Prop where
  isEmpty_bulk : IsEmpty X.Bulk
  segmentLabel_eq : ∀ y, X.segmentLabel y = Mod.regular A
  source_eq : ∀ b, X.bdrySource b = Mod.regular A
  target_eq : ∀ b, X.bdryTarget b = Mod.regular A
  colour_eq : ∀ b, X.bdryColour b = A
  field_eq : ∀ b, Arrow.mk (X.bdryField b) = Arrow.mk μ[A]
  positive : ∀ b, FRS.IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)

/-- The figure in a bordism of a network placed by `Φ`. -/
def placedFigure {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q} {A : C}
    [FrobeniusObj A] {X : FRS.WorldSheet k A} (Φ : X.carrier × ℝ → V.carrier)
    (h : X.carrier → ℝ) (N : FRS.Network X) : BordismFigure C V.carrier :=
  ((fun z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ)) x × C =>
      ⟨Φ z.1, mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) Φ z.1 z.2.1,
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) Φ z.1 z.2.2.1, z.2.2.2⟩) '' N.strandFigure h,
    (fun w => (Φ ∘ w.1, w.2)) '' N.couponFigure)

variable {S S' : BordismB.ExtendedSurface}

variable (k) in
/-- Walls in a bordism between surfaces with circles: connected bicollared sheets, near the two
ends the products of the annuli with the collars, with one boundary insertion over the mark of each
circle. -/
structure WallModel (P : CircleModel θ S) (P' : CircleModel θ S')
    (V : BordismB S.surface S'.surface) where
  /-- The number of sheets. -/
  count : ℕ
  /-- Their colours. -/
  algebra : Fin count → WallAlgebra θ
  /-- The sheets. -/
  sheet : ∀ a, FRS.WorldSheet k (algebra a).obj
  isWallSheet : ∀ a, IsWallSheet (sheet a)
  /-- Every sheet is one component of the walls. -/
  connectedSpace : ∀ a, ConnectedSpace (sheet a).carrier
  /-- The bicollars, their middles being the walls. -/
  band : ∀ a, (sheet a).carrier × ℝ → V.carrier
  isLocalDiffeomorph_band : ∀ a,
    IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ (band a)
  preserves_band : ∀ a,
    ((sheet a).orientation.prod FRS.realLine).Preserves V.orientation (band a)
  injective_band : Injective fun p : Σ a, (sheet a).carrier × ℝ => band p.1 p.2
  /-- The sheet at each circle of the two ends. -/
  owner : Fin P.count ⊕ Fin P'.count → Fin count
  algebra_owner : ∀ b, algebra (owner b) = Sum.elim P.algebra P'.algebra b
  /-- The collars of the sheets at the circles. -/
  rim : ∀ b, EuclideanHalfSpace 1 × Circle → (sheet (owner b)).carrier
  isLocalDiffeomorph_rim : ∀ b, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (rim b)
  injective_rim : Injective fun p : Σ _ : Fin P.count ⊕ Fin P'.count,
    EuclideanHalfSpace 1 × Circle => (⟨owner p.1, rim p.1 p.2⟩ : Σ a, (sheet a).carrier)
  boundary_eq : ∀ a, ∀ x ∈ (𝓡∂ 2).boundary (sheet a).carrier,
    ∃ b z, (⟨owner b, rim b (Manifold.halfLineMk 0, z)⟩ : Σ a, (sheet a).carrier) = ⟨a, x⟩
  /-- The insertion at each circle. -/
  port : ∀ b, (sheet (owner b)).Bdry
  bdryPt_port : ∀ b, (sheet (owner b)).bdryPt (port b) = rim b (Manifold.halfLineMk 0, 1)
  exists_port : ∀ a (i : (sheet a).Bdry),
    ∃ b, (⟨owner b, port b⟩ : Σ a, (sheet a).Bdry) = ⟨a, i⟩
  exists_product : ∃ δ > (0 : ℝ), ∀ (u : EuclideanHalfSpace 1), u.1 0 < δ → ∀ z r,
    (∀ i, band (owner (.inl i)) (rim (.inl i) (u, z), r) = V.inCollar (u, P.annulus i (z, r))) ∧
      ∀ i, band (owner (.inr i)) (rim (.inr i) (u, z), r) = V.outCollar (u, P'.annulus i (z, r))

namespace WallModel

variable {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}

/-- The graph is a picture of the model: on every sheet a carried network of the prescription,
placed by the bicollar. -/
def IsPicture (M : WallModel k P P' V)
    (G : CobordismGraph (S := P.marked true) (S' := P'.marked false) V) : Prop :=
  ∃ (D : ∀ a, FRS.Double (M.sheet a)) (N : ∀ a, FRS.Network (M.sheet a)),
    (∀ a, (N a).IsFRS (D a) ∧ ∃ F, FRS.IsCarried (D a) (N a) F) ∧
      G.figure = ⨆ a, placedFigure (M.band a) (D a).height (N a)

end WallModel

end DefectTQFT.RTDefect

end
