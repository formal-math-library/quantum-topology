/-
The homology of the complex of webs of an oriented link diagram.
-/
import Canon.Diagram.Basic
import Canon.FoamCategories.Sl2.LinkComplex
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# The link homology of an oriented link diagram

The complex of webs `⟦L⟧₂` of an oriented link diagram `L` is an invariant of framed links.
Multiplied by `q ^ w`, with `w` the writhe of `L`, it no longer depends on the framing. Its terms
are webs from a sequence of labels `ℓ` to itself, so the graded functor
`HOM(1_ℓ, -) = ⊕_t Hom(q^{-t} 1_ℓ, -)` takes it to a complex of graded abelian groups, `Kh₂(L)`.

* `FoamCat.Sl2.homDegree ℓ k`: the part of `HOM(1_ℓ, -)` of degree `k`.
* `FoamCat.Sl2.khComplex`: the complex `Kh₂(L)`, one degree at a time.
* `FoamCat.Sl2.linkHomology`: its homology.
-/

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The part of degree `k` of `HOM(1_ℓ, -)`: the foams of degree zero from the identity web
shifted by `-k`, so that on an unshifted web these are the foams from `1_ℓ` whose degree, in the
source's sense, is `k`. -/
def homDegree (ℓ : Labels m) (k : ℤ) :
    (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⥤ AddCommGrpCat :=
  preadditiveCoyoneda.obj (Opposite.op (FoamZero.web [] (-k) rfl))

/-- The graded Hom functor is additive. -/
instance homDegree_additive (ℓ : Labels m) (k : ℤ) : (homDegree ℓ k).Additive := by
  unfold homDegree
  infer_instance

/-- The part of degree `k` of the complex `Kh₂(L)` of an oriented link diagram `L`: the functor
`HOM(1_ℓ, -)` applied to the renormalised complex of webs `q ^ w ⟦L⟧₂`, for the writhe `w` of `L`
and `⟦L⟧₂` as in `FoamCat.Sl2.linkComplex`. The factor `q ^ w` raises degrees by `w`, so this is the
part of degree `k - w` for `⟦L⟧₂` itself. The diagram `L` is drawn by a composite `D` from `ℓ` to
itself. No label of `ℓ` is `1`, so no strand of `D` ends on the boundary and `L` is a diagram of a
link; the hypothesis `IsClosedLabels ℓ` excludes the composites that draw tangles with end points.
Up to homotopy it is the Khovanov complex of the diagram, by
`FurtherTheory.SkewHowe.nonempty_khComplex_homotopyEquiv`.

See more: lqr-khovanov-homology-skew p.160
See more: lqr-khovanov-homology-skew p.159
See more: lqr-khovanov-homology-skew p.166
Convention: `Φ` of p.166 is the foamation; upright letters `T_i^±1`; one whose strands run opposite ways is p.159's turned crossing, as in `linkComplex`; one graded part at a time, over `ℤ`: the part `k` is the summand `t = -k` of `HOM`; parameter `0`; any `ℓ` without `1`. -/
def khComplex {ℓ : Labels m} (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (o : (linkDiagram ℓ w).Orientation) (k : ℤ) :
    CochainComplex AddCommGrpCat ℤ :=
  ((homDegree ℓ (k - (linkDiagram ℓ w).writhe o)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (linkComplex hℓ w hw o).1

/-- The link homology of an oriented link diagram `L`: the homology of the complex `Kh₂(L)`,
`FoamCat.Sl2.khComplex`, in homological degree `h` and degree `k`. As the source asserts, it is the
Khovanov homology of `L`, in every bidegree: this is the theorem
`FurtherTheory.Sl2Homology.nonempty_equiv_khovanov`. The diagram `L` is drawn by a
composite of divided powers and Rickard complexes from `ℓ` to itself. A letter `crossing (e, i)` is
`T_i` for `e = 1`, a positive crossing of two upward strands, and `T_i⁻¹` for `e = -1`, a negative
one; the number `i` only says which uprights cross. As no label of `ℓ` is `1`, no strand ends on the
boundary. Every link diagram is drawn in this way (`FoamCat.Sl2.exists_linkDiagram_iso`). The
orientation `o` directs every component of `L`, along its arcs and straight through its crossings.

See more: lqr-khovanov-homology-skew p.160
See more: lqr-khovanov-homology-skew p.166
Convention: `Φ` of p.166 is the foamation; a letter `crossing (e, i)` is `T_i^e`, `e = ±1`, on strands drawn upright; gradings as in `khComplex`; by parts `(h, k)`, over `ℤ`, so a cup on a circle has `k = 1`; parameter `0`; any `ℓ` without `1`; each component of the link is directed one of its two ways. -/
def linkHomology {ℓ : Labels m} (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (o : (linkDiagram ℓ w).Orientation) (h k : ℤ) :
    AddCommGrpCat :=
  (khComplex hℓ w hw o k).homology h

end FoamCat.Sl2

end
