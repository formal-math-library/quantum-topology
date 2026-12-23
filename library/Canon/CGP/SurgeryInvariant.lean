/-
The invariant `N` of Costantino, Geer and Patureau-Mirand of a compatible triple, computed from a
computable surgery presentation.
-/
import Canon.CGP.KirbyColor
import Canon.CGP.RenormalizedGraph
import Canon.CGP.SurgeryPresentation
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The surgery invariant `N` of a compatible triple

Let `r ≥ 2` be an integer not divisible by `4`, `q = e^{iπ/r}`, and let `C` be the category of
weight modules of the unrolled quantum group of `sl(2)`.  For a compatible triple `(M, T, ω)`
with a computable surgery presentation `L`, Costantino, Geer and Patureau-Mirand put

`N(M, T, ω) = F'(L ∪ T) / (Δ₊^p Δ₋^s)`,

where the components of `L` are coloured by Kirby colours of the degrees that `ω` gives them,
`F'` is the renormalised invariant of `C`-coloured ribbon graphs in `ℝ³`, and `(p, s)` is the
signature of the linking matrix of `L`.

## Main definitions

* `CGP.surgeryNormalization r B`: the factor `Δ₊^p Δ₋^s` for a linking matrix `B` of signature
  `(p, s)`.
* `CGP.IsSurgeryValue r T ω x`: `x` is a value of `N(M, T, ω)`, computed from some computable
  surgery presentation and some Kirby colours.
* `CGP.IsTripleDiffeomorphism f T ω T' ω'`: `f` is an orientation-preserving diffeomorphism of
  triples.

The value of `F'` on a ribbon graph of the cube with Kirby-coloured components is
`CGP.IsKirbyColouredValue`.
-/

universe u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open QuantumGroup UnrolledSl2 AlgebraicTopology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type u} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- The normalisation factor `Δ₊^p Δ₋^s` of a framed link with the linking matrix `B`, where
`(p, s)` is the signature of `B`: the numbers of its positive and of its negative eigenvalues,
counted with multiplicity. -/
def surgeryNormalization (r : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : ℂ :=
  deltaPlus r ^ (B.map (Int.cast : ℤ → ℝ)).posInertia *
    deltaMinus r ^ (B.map (Int.cast : ℤ → ℝ)).negInertia

/-- The number `x` is a value of the invariant `N(M, T, ω)` of Costantino, Geer and
Patureau-Mirand of a compatible triple: a ribbon graph `T` in the oriented 3-manifold `M`
coloured by weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`, `r` not
divisible by `4`, and a class `ω` of `H¹(M ∖ T; ℂ/2ℤ)` compatible with the colours
(`CGP.IsCompatible`):

`x = F'(L ∪ T) / (Δ₊^p Δ₋^s)`

for some computable surgery presentation of `(M, T, ω)` by a framed link `L` of the 3-sphere,
where every component `L_i` is coloured by a Kirby colour `Ω_{α_i}` of degree `g_ω(L_i)`, the
value of `ω` on a meridian of `L_i`, and `(p, s)` is the signature of the linking matrix of
`L`: the numbers of its positive and of its negative eigenvalues.

In detail: `L` has a tube `Tb`, whose parallels are its framing, and surgery along it gives `M`
through the map `φ` of the 3-sphere; the ribbon diagram `Λ` of the cube is `L ∪ T` read in
`ℝ³`, with the annuli `κ i` over the components of `L`; `g` is the colouring of the ribbons of
`Λ` induced by `ω`; `α i` is a complex number of class `g (κ i)` modulo `2`; the linking matrix
has the linking numbers of the parallels with their components on the diagonal.

In `F'` a ribbon stands for its colour where it is directed upwards, and for the dual of its colour
where it is directed downwards.  The source has it the other way round, as Turaev's functor.  Its
value `N(M, S, ω)`, `RefinedNotions.IsDownwardSurgeryValue`, for graphs with coupons or without, is the
value here for the graph `S` with all its ribbons directed the other way, in the same colours, and
the class `-ω` (`RefinedNotions.isDownwardSurgeryValue_iff_reversed`); every graph here is such a
reversed graph.  With the directions kept, the value here for `T` and `ω` is the source's for a
graph on the ribbons of `T` in which projective colours are kept and the others change by a duality
(`RefinedNotions.exists_isDownwardSurgeryValue_iff`), and for a link it is the source's for the link
itself (`RefinedNotions.isDownwardSurgeryValue_iff_of_link`).

See more: bcgp-non-semisimple-tqft p.8
Convention: a relation: the value rests on a choice of presentation and Kirby colours, harmless by the sources' theorem; outside the sources' range there is no value: a triple that is not compatible or has no computable presentation, `r < 2`, `4 ∣ r`. -/
def IsSurgeryValue (r : ℕ) [NeZero r] (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    Prop :=
  ¬ 4 ∣ r ∧ IsCompatible r T w ∧
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty)
      (κ : Fin n → Fin Λ.graph.ribbons)
      (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (α : Fin n → ℂ) (v : ℂ),
      IsComputablePresentation T w Tb φ Λ κ g ∧
        (∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i)) ∧
        IsKirbyColouredValue r Λ κ α v ∧
        x = v / surgeryNormalization r
          (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1)

/-- The diffeomorphism `f : M → M'` is an orientation-preserving diffeomorphism from the triple
`(M, T, ω)` to the triple `(M', T', ω')`, for ribbon graphs `T` in `M` and `T'` in `M'` and
classes `ω` of `H¹(M ∖ T; G)` and `ω'` of `H¹(M' ∖ T'; G)`: it preserves orientation, it carries
`T` onto `T'` as coloured ribbon graphs, `f(T) = T'`, and it pulls `ω'` back to `ω`,
`ω = f^*(ω')`.

See more: costantino-geer-patureau-surgery-non-semisimple p.29
See more: bcgp-non-semisimple-tqft p.8
Convention: the sources' diffeomorphisms of triples, orientation-preserving as in their theorem; `f(T) = T'` as coloured framed graphs: colours, directions, framings and bases of coupons, not their parametrisations; the pull-back is that of singular cohomology along `f` between the complements of the graphs. -/
def IsTripleDiffeomorphism {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    {G : Type*} [AddCommGroup G] (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (T : RibbonGraphB.InManifold C o) (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1)
    (T' : RibbonGraphB.InManifold C o') (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1) : Prop :=
  (∀ p, o.PreservesAt o' f p) ∧ T.Carries f T' ∧
    ∃ h : MapsTo f (T.support)ᶜ (T'.support)ᶜ,
      singularCohomologyB.map ℤ G 1
        ⟨h.restrict f _ _, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ w' = w

end CGP
