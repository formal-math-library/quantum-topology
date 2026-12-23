/-
The maps on the instanton homology J♯ induced by foams with dots.
-/
import Canon.FurtherTheorems.DottedFoams.DotSection
import Canon.FurtherTheorems.DottedFoams.DottedFoam

/-!
# The cobordism map of a foam with dots

The map of a foam with dots on the instanton homology `J♯` is formed on the cobordism of the foam
with the moduli spaces cut down at the dots.  The operator of an edge of a web is the map of the
cylinder with one dot over the edge.

## Main definitions

* `DottedFoam.ofFoam`: foams without dots among the foams with dots.
* `DottedCobordismData`: auxiliary data on the cobordism of a foam with dots.
* `DottedCobordismData.InducesMap`: the map of a foam with dots.
* `IsEdgeOperator`: the operator of an edge.
-/

noncomputable section

namespace FurtherTheorems.DottedFoams

open InstantonWeb

variable {K₀ K₁ : Web}

/-- The foam `F`, without any dots, as a foam with dots.

See more: kronheimer-mrowka-tait-colorings-instanton p.26 -/
def DottedFoam.ofFoam (F : Foam K₀ K₁) : DottedFoam K₀ K₁ where
  foam := F
  dots := ∅
  finite_dots := Set.finite_empty
  isFacetPoint _ h := h.elim

/-- The dot `q` as a point of the completed cobordism, in the line times the 3-sphere. -/
def DottedFoam.point (F : DottedFoam K₀ K₁) (q : F.dots) : CylinderSpace :=
  (q.1.1, toSphere q.1.2)

/-- Auxiliary data on the cobordism of a foam with dots between the data `a` and `b`: data for the
foam, and sections of the line bundles of the dots which cut down the moduli spaces.

See more: kronheimer-mrowka-tait-colorings-instanton p.25 ; kronheimer-mrowka-tait-colorings-instanton p.27 -/
structure DottedCobordismData (F : DottedFoam K₀ K₁) (a : SharpData K₀) (b : SharpData K₁) where
  /-- The data for the foam. -/
  toCobordismData : CobordismData F.foam a b
  /-- The sections of the line bundles of the dots. -/
  cut : DotCut toCobordismData.cobordism F.point

/-- The linear map `f` is `J♯` of the foam with dots, formed with the auxiliary data: the map on
homology of the completed cobordism with the dots.

See more: kronheimer-mrowka-tait-colorings-instanton p.25 ; kronheimer-mrowka-tait-colorings-instanton p.27 -/
def DottedCobordismData.InducesMap {F : DottedFoam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁}
    (D : DottedCobordismData F a b) (f : a.homology →ₗ[ZMod 2] b.homology) : Prop :=
  D.cut.InducesMap f

/-- The linear map `u` is the **operator `u_e` of the edge `e`** on `J♯(K)`, the map of the cylinder
on `K` with a single dot over `e`: wherever over `e` the dot is, there are auxiliary data, and `u`
is the map of the cylinder for each of them.

See more: kronheimer-mrowka-tait-colorings-instanton p.26
Convention: for `J♯`, the page's homology with the marking at infinity of a web in space; that all data and all places of the dot give one map is part of the notion. -/
def IsEdgeOperator {K : Web} (e : K.Edge) (a : SharpData K) (u : a.homology →ₗ[ZMod 2] a.homology) :
    Prop :=
  ∀ F : DottedFoam K K, F.IsEdgeDot e →
    Nonempty (DottedCobordismData F a a) ∧ ∀ D : DottedCobordismData F a a, D.InducesMap u

end FurtherTheorems.DottedFoams
