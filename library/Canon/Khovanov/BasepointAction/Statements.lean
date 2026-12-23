/-
Links detected by the Khovanov module: statements.
-/
import Canon.Diagram.NumberedDiagram
import Canon.Khovanov.BasepointAction
import Canon.Knot.Sphere
import Canon.Knot.SplitLink
import Canon.Knot.Standard
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The Khovanov module detects the unlink and split links

The Khovanov homology over the field of two elements of a diagram of a link with `n` components,
with one marked point on each component, is a module over `F₂[X_1, …, X_n] / (X_i²)` by
`KhovanovB.basepointModule`.  The statements are made for all diagrams and all marked points.

## Main statements

* `KhovanovB.isotopic_trivialLink_of_basepointModule`: the module detects the unlink.
* `KhovanovB.isSplitLink_iff_exists_free_basepointModule`: the module detects split links.
-/

open scoped Manifold
open Metric

namespace KhovanovB

open Diagram

/-- **The Khovanov module detects the unlink (Hedden–Ni).** Let `L` be a link in the 3-sphere with
`m ≥ 1` components and `U` the unlink with `m` components.  Both have diagrams with one marked
point on each component, the module of `L` does not depend on these choices up to isomorphism, and if for such diagrams the Khovanov homologies over the
field of two elements, ungraded and with the actions of one marked point on each component, are
isomorphic as modules over `F₂[X_1, …, X_m] / (X_1², …, X_m²)`, then `L` is isotopic to `U`.

Catalogue: qt-thm-w-heddenni-the-khovanov-module-detects-the-unlink
First proved or stated (we believe): Hedden, Ni (2012), Khovanov module and the detection of unlinks. -/
theorem isotopic_trivialLink_of_basepointModule {m : ℕ} (hm : 1 ≤ m)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin m) (p : Fin m → D.Edge),
      D.IsNumberedDiagramOfSphere o L e ∧ IsBasepointFamily D e p) ∧
    (∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
      (e : D.Component ≃ Fin m) (e' : D'.Component ≃ Fin m)
      (p : Fin m → D.Edge) (p' : Fin m → D'.Edge),
      D.IsNumberedDiagramOfSphere o L e → D'.IsNumberedDiagramOfSphere o' L e' →
      IsBasepointFamily D e p → IsBasepointFamily D' e' p' →
      letI := basepointModule (ZMod 2) D p
      letI := basepointModule (ZMod 2) D' p'
      Nonempty (TotalHomology (ZMod 2) D ≃ₗ[BasepointAlgebra (ZMod 2) (Fin m)]
        TotalHomology (ZMod 2) D')) ∧
    (∃ (D' : PD) (o' : D'.Orientation) (e' : D'.Component ≃ Fin m) (p' : Fin m → D'.Edge),
      D'.IsNumberedDiagramOfSphere o' (Knot.trivialLink m).toSphere e' ∧
        IsBasepointFamily D' e' p') ∧
    ∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
      (e : D.Component ≃ Fin m) (e' : D'.Component ≃ Fin m)
      (p : Fin m → D.Edge) (p' : Fin m → D'.Edge),
      D.IsNumberedDiagramOfSphere o L e →
      D'.IsNumberedDiagramOfSphere o' (Knot.trivialLink m).toSphere e' →
      IsBasepointFamily D e p → IsBasepointFamily D' e' p' →
      (letI := basepointModule (ZMod 2) D p
       letI := basepointModule (ZMod 2) D' p'
       Nonempty (TotalHomology (ZMod 2) D ≃ₗ[BasepointAlgebra (ZMod 2) (Fin m)]
        TotalHomology (ZMod 2) D')) →
      L.IsotopicB (Knot.trivialLink m).toSphere :=
  sorry

/-- **The Khovanov module detects split links (Lipshitz–Sarkar).** Let `L` be a link in the
3-sphere with `n` components.  It has a diagram `D` with one marked point on each component, its module
depends on neither choice up to isomorphism, and for every such `D` the link `L` is split if and only if, for some components `i ≠ j`, the Khovanov homology of `D` over the field
of two elements is free as a module over `F₂[X_i, X_j] / (X_i², X_j²)`.

Catalogue: qt-thm-w-khovanov-module-over-f-2-detects-split-links-lip
Convention: a link of the sphere is split when it is isotopic to a split link of `ℝ³`, the two groups of components inside and outside a round ball; this is the separation by an embedded sphere, tame spheres in the sphere bounding balls.
First proved or stated (we believe): Lipshitz, Sarkar (2019), Khovanov homology detects split links. -/
theorem isSplitLink_iff_exists_free_basepointModule {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n) (p : Fin n → D.Edge),
      D.IsNumberedDiagramOfSphere o L e ∧ IsBasepointFamily D e p) ∧
    (∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
      (e : D.Component ≃ Fin n) (e' : D'.Component ≃ Fin n)
      (p : Fin n → D.Edge) (p' : Fin n → D'.Edge),
      D.IsNumberedDiagramOfSphere o L e → D'.IsNumberedDiagramOfSphere o' L e' →
      IsBasepointFamily D e p → IsBasepointFamily D' e' p' →
      letI := basepointModule (ZMod 2) D p
      letI := basepointModule (ZMod 2) D' p'
      Nonempty (TotalHomology (ZMod 2) D ≃ₗ[BasepointAlgebra (ZMod 2) (Fin n)]
        TotalHomology (ZMod 2) D')) ∧
    ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n) (p : Fin n → D.Edge),
      D.IsNumberedDiagramOfSphere o L e → IsBasepointFamily D e p →
      ((∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
          L.IsotopicB L₀.toSphere ∧ L₀.IsSplitLink) ↔
        ∃ i j : Fin n, i ≠ j ∧
          letI := basepointModule (ZMod 2) D ![p i, p j]
          Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) D)) :=
  sorry

end KhovanovB
