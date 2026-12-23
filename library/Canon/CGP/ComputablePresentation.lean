/-
Computable surgery presentations of compatible triples, for the weight modules of the unrolled
quantum group of `sl(2)`.
-/
import Canon.CGP.SurgeryPresentation

/-!
# Computable surgery presentations of compatible triples

Let `(M, T, ω)` be a compatible triple: `T` is a ribbon graph in the oriented 3-manifold `M`
coloured by weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`, and `ω`
is a class of `H¹(M ∖ T; ℂ/2ℤ)` whose values on the meridians of the edges of `T` are the
degrees of their colours.  Let `L` be a framed link of the 3-sphere which is a surgery
presentation of the triple, and let `g_ω` be the colouring of the edges of `L ∪ T` induced by
`ω`.  The presentation is computable when either `L` is not empty and `g_ω` takes on every
component of `L` a value of `(ℂ/2ℤ) ∖ (ℤ/2ℤ)`, or `L` is empty and some edge of `T` is coloured
by a projective module.

## Main definitions

* `CGP.IsComputableSurgeryPresentation r T w Tb φ Λ κ g`: the link with the tube `Tb` is a
  computable surgery presentation of the compatible triple `(M, T, w)`.
-/

universe u

open CategoryTheory Metric
open scoped Manifold ContDiff

namespace CGP

open QuantumGroup UnrolledSl2 AlgebraicTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The framed link `L` of the 3-sphere is a computable surgery presentation of the compatible
triple `(M, T, w)`, where `T` is a ribbon graph in the oriented manifold `M` coloured by weight
modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}` and `w` is a class of
`H¹(M ∖ T; ℂ/2ℤ)`:

* the triple is compatible: the colour of every edge of `T` is homogeneous of the degree that
  `w` takes on the meridians of the edge;
* `L`, with its tube `Tb`, the surgery map `φ` and the drawing `Λ` of `L ∪ T` with the annuli
  `κ i` over the components of `L`, is a surgery presentation of `T`, and `g` is the colouring
  `g_w` of the edges of `L ∪ T` induced by `w`, that is, its one induced colouring;
* either `L` is not empty and `g_w (L_i)` lies in `(ℂ/2ℤ) ∖ (ℤ/2ℤ)` for every component `L_i`
  of `L`, or `L` is empty and some edge of `T` is coloured by a projective module.

See more: bcgp-non-semisimple-tqft p.8
Convention: the source's `r ≥ 2`, odd or twice odd, is any `r ≥ 1` here; `g_w` is a parameter, required to be the unique induced colouring; `ℤ/2ℤ` is the image of `ℤ` in `ℂ/2ℤ`; a projective module is a projective object of the weight modules; when `L` is empty the edges of `T` are the ribbons of `Λ`. -/
def IsComputableSurgeryPresentation (r : ℕ) [NeZero r]
    (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
    (κ : Fin n → Fin Λ.graph.ribbons)
    (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop :=
  IsCompatible r T w ∧ (∀ g', IsPresentationColouring Tb φ Λ κ T w g' ↔ g' = g) ∧
    ((n ≠ 0 ∧ ∀ i (k : ℤ), g (κ i) ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      (n = 0 ∧ ∃ ρ, Projective (Λ.colouring.ribbon ρ)))

end CGP
