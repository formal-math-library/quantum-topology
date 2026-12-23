import Canon.Export.Skein.PlusStated
import Canon.Export.Skein.SimpleDiagramTangle
import Canon.Skein.Stated

/-!
# Shifted lifts and ordered versions of simple multicurves

A tangle of a marked surface, whose ends lie over marked points, gives a stated tangle of the
punctured surface: all its ends are slid off the marked points along the boundary, in one sense
and without changing their heights, and are stated `+`.

## Main definitions

* `Export.IsShiftedLift`: the stated tangle is obtained from the tangle by this slide.
* `Export.IsClassLift`: the tangle is an ordered version of a simple multicurve of the class.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Export

/-- The plane over which surfaces are modelled has dimension two, as an instance for the curves
of multicurves. -/
instance fact_finrank_surfaceModel : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The path `w` sets out from `w 0` along the boundary in the direction that the orientation `o`
induces on it: in one oriented chart at the boundary, `w u` is a boundary point after `w 0` for
every small positive `u`. -/
def LeavesPositively (o : Manifold.Orientation (𝓡∂ 2) S) (w : ℝ → S) : Prop :=
  ∃ ψ : EuclideanHalfSpace 2 → S, Skein.IsOrientedHalfDisc o ψ ∧
    ∃ x ∈ Skein.standardHalfDisc, x.1 0 = 0 ∧ ψ x = w 0 ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ y ∈ Skein.standardHalfDisc,
        y.1 0 = 0 ∧ y.1 1 < x.1 1 ∧ ψ y = w u

/-- The stated tangle `T'` of the punctured surface `U` is a **shifted lift** of the tangle `T`,
whose ends lie over the marked points, those not in `U`: there is a smooth family of bands which
is `T` at the time `0` and a tangle over `U` at every later time up to `1`, where it is `T'`;
every end keeps its height, sets out from its marked point along the boundary in the direction
that the orientation `o` induces, and so moves on one boundary edge; and every end of `T'` is
stated `+`.  For the orientation `o` of the surface this is Lê's assignment of a stated tangle
to a tangle of the marked surface, up to isotopy, and `-o` gives the slide in the other sense.

Lê moves the ends alone, which is `Published5.IsEndShift`.  Here the rest of the tangle may move as
well, so that `T` has many shifted lifts; those in the punctured surface of a marked surface are
isotopic to the tangle with moved ends (`Links5.isotopicB_of_isShiftedLift`).  The marked points are
meant to lie on the boundary: a strand over a missing interior point could leave it on either side.

See more: le-triangular p.28
Convention: sliding slightly is read as a smooth family of tangles whose ends leave along the boundary in the induced direction, outward normal first, and may move on in the boundary edge entered; the rest of the tangle, which stays in place in the source, may move as well, so that the result is fixed up to isotopy only; o is an argument, so that -o gives the opposite sense. -/
def IsShiftedLift (o : Manifold.Orientation (𝓡∂ 2) S) {U : TopologicalSpace.Opens S}
    (T : Skein.MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ))
    (T' : Skein.StatedSurfaceTangle (𝓡∂ 2) U) : Prop :=
  IsPlusStated T' ∧ ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → S × ℝ)
    (a : ℝ → Fin m → ℝ × ℝ → S × ℝ),
    Skein.IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a ∧
    Skein.IsTangleParam (𝓡∂ 2) ((U : Set S)ᶜ) (c 0) (a 0) ∧
    T.1.1 = Skein.bandSystemSet (c 0) (a 0) ∧
    (∀ u ∈ Ioc (0 : ℝ) 1,
      Skein.IsTangleParam (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S) (c u) (a u) ∧
      ∀ p ∈ Skein.bandSystemSet (c u) (a u), p.1 ∈ U) ∧
    (∀ j, ∀ t ∈ ({0, 1} : Set ℝ), LeavesPositively o (fun u => (a u j (t, 0)).1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, (a u j (t, s)).2 = (a 0 j (t, s)).2) ∧
    (fun p : U × ℝ => ((p.1 : S), p.2)) '' T'.1.1 = Skein.bandSystemSet (c 1) (a 1)

/-- The tangle `T` of the marked surface is an **ordered version of a simple multicurve of the
class** `c`: it stands vertically over the curves of a simple multicurve of that class, its ends
at every marked point being at distinct heights.  This is the link without simultaneous ends
whose underlying multicurve has the class `c`; the element of the class in the skein algebra is
a power of the square root of the parameter times the class of any such tangle.

On a compact surface with finitely many marked points, all on the boundary, every class has such a
tangle (`Export.exists_isClassLift`), and the elements of two of them differ by a power of the
square root of the parameter (`Export.IsClassLift.exists_mk_eq_smul_mk`).  Which power belongs to
which order, and so the element of the class itself, is not defined here.

See more: muller-skein-cluster-marked-surfaces p.10
See more: muller-skein-cluster-marked-surfaces p.14
Convention: an ordered version is the link with a strict order of the ends at every marked point, in any order; it is not the link with simultaneous ends, which is no tangle, and no power of the square root of the parameter is attached here. -/
def IsClassLift {M : Set S} (T : Skein.MarkedTangle (𝓡∂ 2) M)
    (c : Skein.SimpleMulticurveClass (𝓡∂ 2) M) : Prop :=
  ∃ (n : ℕ) (D : Fin n → Skein.HomotopicMulticurves.MarkedCurve (𝓡∂ 2) S M)
    (h : Skein.IsSimpleMulticurve (Finset.univ.val.map D)),
    IsSimpleDiagramTangle T (fun i => (D i).loop) (fun i => (D i).toFun) ∧
      Skein.SimpleMulticurveClass.mk (Finset.univ.val.map D) h = c

end Export
