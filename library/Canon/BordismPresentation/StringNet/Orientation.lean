/-
Oriented piecewise-linear surfaces, their discs and their paths.
-/
import Canon.PL.Map
import Canon.PL.Orientable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Oriented piecewise-linear surfaces

String nets live on oriented surfaces in the piecewise-linear category. A surface without
boundary is here a piecewise-linear manifold with charts in `ℂ`, the plane with its standard
orientation. An orientation is a family of positively oriented charts. It says which embedded
squares are discs of the surface with the orientation of the plane, and with it what
counterclockwise means around a point and along the boundary of a disc.

## Main definitions

* `BordismPresentation.StringNet.SurfaceOrientation`: an orientation of a surface.
* `BordismPresentation.StringNet.unitSquare`, `openUnitSquare`: the standard disc and its interior.
* `BordismPresentation.StringNet.IsEmbeddedDisc`: an embedded, positively oriented closed disc.
* `BordismPresentation.StringNet.IsPLPath`: a piecewise-linear path on `[0, 1]`.
-/

open Set Topology
open scoped Manifold Complex

universe s

namespace BordismPresentation.StringNet

/-- The closed unit square of the plane. -/
def unitSquare : Set ℂ :=
  Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1

/-- The points of the unit square on none of its sides. -/
def openUnitSquare : Set ℂ :=
  Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1

variable (S : Type s) [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- An orientation of a piecewise-linear surface without boundary: charts of its piecewise-linear
structure that cover it and are counted as positively oriented. The change of coordinates from
one of them to another is near every point of their common domain a selection among affine maps
of the plane with positive determinant. A surface is Hausdorff, and this is recorded here.

See more: kirillov-string-net-turaev-viro p.10
See more: kirillov-string-net-turaev-viro p.2
Convention: the case without boundary, as the closed surfaces of §4–5 and these less points, of the PL surfaces of §2, which may have one; Hausdorff, modelled on ℂ with its standard orientation. An orientation is given by an atlas of positive charts, and compatible atlases give the same discs. -/
structure SurfaceOrientation where
  /-- The positively oriented charts. -/
  charts : Set (OpenPartialHomeomorph S ℂ)
  /-- They belong to the piecewise-linear structure. -/
  subset_maximalAtlas : charts ⊆ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S
  /-- They cover the surface. -/
  exists_chart : ∀ x, ∃ e ∈ charts, x ∈ e.source
  /-- Their changes of coordinates preserve the orientation of the plane. -/
  compatible : ∀ e ∈ charts, ∀ e' ∈ charts, ∀ x ∈ e.source ∩ e'.source,
    PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) (e' ∘ e.symm) (e x)
  /-- The surface is Hausdorff. -/
  t2Space : T2Space S := by infer_instance

variable {S}

/-- A path of the surface that is piecewise linear on `[0, 1]`. -/
def IsPLPath (γ : ℝ → S) : Prop :=
  PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc (0 : ℝ) 1).domRestrict γ)

/-- A map of the plane is positive at `z` for an orientation of the surface when, read in every
positive chart around its value at `z`, it is near `z` a selection among affine maps of positive
determinant. -/
def SurfaceOrientation.IsPositiveAt (σ : SurfaceOrientation S) (h : ℂ → S) (z : ℂ) : Prop :=
  ∀ e ∈ σ.charts, h z ∈ e.source → PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) (e ∘ h) z

/-- An embedded closed disc in the part `U` of an oriented surface: a map of the plane that is a
piecewise-linear embedding of the unit square into `U` and preserves the orientation in the
interior of the square.

See more: kirillov-string-net-turaev-viro p.2
See more: kirillov-string-net-turaev-viro p.6
Convention: the source's standard disc is a square, here [0, 1]² in place of [-1, 1]²; only the values of the map on the square matter, and being continuous and injective there it is an embedding, as the square is compact and an oriented surface Hausdorff. -/
structure IsEmbeddedDisc (σ : SurfaceOrientation S) (U : Set S) (h : ℂ → S) : Prop where
  /-- It is piecewise linear on the square. -/
  isPLMap : PL.IsPLMap 𝓘(ℝ, ℂ) (unitSquare.domRestrict h)
  /-- It is injective on the square. -/
  injOn : InjOn h unitSquare
  /-- It lands in `U`. -/
  mapsTo : MapsTo h unitSquare U
  /-- It preserves the orientation inside the square. -/
  positive : ∀ z ∈ openUnitSquare, σ.IsPositiveAt h z

/-- A disc in a part of a surface is a disc in every larger part. -/
theorem IsEmbeddedDisc.mono {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}
    (hh : IsEmbeddedDisc σ U h) (hU : U ⊆ U') : IsEmbeddedDisc σ U' h :=
  ⟨hh.isPLMap, hh.injOn, fun _ hz => hU (hh.mapsTo hz), hh.positive⟩

end BordismPresentation.StringNet
