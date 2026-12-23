/-
Proof of the description of the Dijkgraaf–Witten state space of a closed surface.
-/
import Canon.FiniteGauge.Cylinder.Statements
import Canon.Lemmas.Bordism.FundamentalClass
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.FiniteGauge.CylinderSections

/-!
# The Dijkgraaf–Witten state space of a closed surface: proof

The cycle of an oriented triangulation that induces the orientation of the surface is a
fundamental cycle, so it is homologous to the given fundamental cycle, and the line bundles for
the two cycles consist of the same functions. On a surface the elements of the line of a bundle
are given by their values on the cycle of the triangulation, where they change with the choice
of points by the transgression phases of the triangulation. The weight of a flat colouring of
the cylinder is the transgression phase between the points that it marks on the two ends, so
the normalised state sum of the cylinder averages a function of the flat colourings of the
surface over the points of a bundle over the vertices, with the transgression phases as
weights. Such an average is a projector, and the functions that it fixes are the invariant
sections of the line bundle, read on the flat colourings.
Over a connected surface the bundles are classified by their holonomy, and the sections of a
bundle of lines over an action groupoid are the functions that the arrows multiply by the
scalars of a trivialisation.
-/

universe v

namespace FiniteGauge

open CategoryTheory

/-- Proof of the description of the state space of a closed surface as the space of sections of
the transgression line bundle.

Route: the source (Freed–Quinn) defines the state space as the space of invariant sections and
obtains its description over a connected surface from the classification of bundles by their
holonomy; the text compares it with the image of the cylinder state sum of Dijkgraaf–Witten. Here
the statement is the case of a closed oriented surface of
`FiniteGauge.range_cylinderStateSum_equiv_sections_of_chartedSpace`, which is proved for every
compact Hausdorff surface with a triangulation, every orientation of the triangulation and every
base cycle to which the cycle `∑ sign Δ • Δ` of the oriented triangulation is homologous: the
hypothesis on `o`, that the oriented triangulation has the fundamental class of the surface, says
that this cycle is a fundamental cycle of the surface
(`BordismB.ClosedOrientedManifold.fundamentalClass_eq_iff`, with
`TriangulationB.Orientation.cycle_id`), and two fundamental cycles of a closed oriented manifold
differ by a boundary (`BordismB.ClosedOrientedManifold.exists_boundary_eq_sub`, from
`Manifold.IsFundamentalCycle.exists_boundary_eq_sub`). The general statement is proved as follows:
(0) the line bundles for two homologous base cycles consist of the same functions, by a natural
unitary isomorphism (`FiniteGauge.lineBundleRebaseIso`, from
`AlgebraicTopology.homologousChains_eq_of_mem`), so the base cycle may be taken to be the cycle of
the triangulation; every singular `3`-cycle of a triangulated surface is a boundary
(`TriangulationB.exists_singularChainBoundary_eq_of_card_le` with
`TriangulationB.card_le_of_chartedSpace`), so the cochain of a bundle vanishes on `3`-cycles, an
element of the line of a bundle is given by its value on the cycle of the triangulation, which can
be any complex number (`FiniteGauge.PrincipalBundleB.lineEquiv`, by Stokes' theorem for the prism,
`FiniteGauge.PrincipalBundleB.linearCombination_prismCochain_boundary`, and the additivity of the
prism cochains on cycles, `FiniteGauge.PrincipalBundleB.linearCombination_prismCochain_add`), every
line has dimension one (`FiniteGauge.PrincipalBundleB.finrank_line`), and restriction to the cycle
of the triangulation is a natural unitary isomorphism from the line bundle to the lattice line
bundle, whose lines consist of the functions of the choices of points that change by the
transgression phases of the triangulation (`FiniteGauge.lineBundleIso`); (1) the transgression
phases of a `3`-cocycle multiply (`FiniteGauge.PrincipalBundleB.transgressionPhase_mul`: the prism
between three choices of points is cut into `4`-simplices, one cocycle identity each); (2) the
weight of a flat colouring of the cylinder is the transgression phase between the points over the
two ends (`TriangulationB.Cylinder.Orientation.weight_colouring_mul_transgressionPhase`: every
bundle over the cylinder is pulled back from the surface,
`FiniteGauge.PrincipalBundleB.exists_map_fst`; the cocycle of the bundle vanishes on the cylinder
chain up to the prisms over the ends, because the third homology of a triangulated surface vanishes,
`TriangulationB.subsingleton_singularHomology_of_card_le`); (3) the flat colourings of the cylinder
with a given top end correspond to the points of the bundle over the other vertices, so the state
sum is the average over the points over the vertices
(`TriangulationB.Cylinder.stateSum_apply_colouring`); (4) such an average is idempotent and its
image consists of the functions that change by the transgression phase
(`FiniteGauge.PrincipalBundleB.isIdempotentElem_and_range_of_apply_colouring`), which are the
sections of the lattice line bundle
(`FiniteGauge.PrincipalBundleB.exists_linearMap_sections_colouring`, from the classification of
bundles with points over the vertices by their flat colourings), hence of the line bundle
(`FiniteGauge.PrincipalBundleB.nonempty_range_linearEquiv_sections_lineBundle`, with
`ModuleCat.nonempty_sectionsSubmodule_linearEquiv_of_iso`); (5) over a connected surface the
holonomy is an equivalence to the action groupoid
(`FiniteGauge.PrincipalBundleB.nonempty_equivalence_homGroupoid_of_chartedSpace`), the arrows of the
line bundle transported along any equivalence are unitary, so they act on unit vectors of the lines
by scalars of the circle (`LinearIsometryEquiv.exists_circle_smul_eq_of_finrank_eq_one`), and the
sections are the functions twisted by these scalars
(`FiniteGauge.PrincipalBundleB.exists_circle_linearMap_range_lineBundle`, from
`FiniteGauge.PrincipalBundleB.exists_circle_linearMap_range_of_equivalence` and
`ModuleCat.exists_linearMap_sectionsSubmodule`). Departures: the source proves the gluing law of the
theory by an integration theory of cocycles over manifolds with boundary; here the classifying space
is the nerve of the group, the lines are restricted to the cycle of the triangulation, and the
cylinder is computed directly, without gluing. Compactness and the Hausdorff property of the surface
are not used in the general statement: they follow from the finite triangulation. The smooth
structure of the surface and the hypothesis that the orientation of the triangulation is the one
induced by the orientation of the surface are used only to compare the cycle of the triangulation
with the fundamental cycle `y`. -/
theorem range_cylinderStateSum_equiv_sections_proved {G : Type v} [Group G] [Finite G]
    {ω : G → G → G → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (S : BordismB.ClosedOrientedManifold 2) (y : BordismB.FundamentalCycle S)
    (T : TriangulationB S.carrier) (o : T.Orientation 2)
    (ho : S.fundamentalClass = T.fundamentalClass o)
    (C : T.Cylinder) (ε : C.Orientation o) :
    (∀ P : PrincipalBundleB G S.carrier,
        Module.finrank ℂ ((lineBundle ω hω y).obj P) = 1) ∧
      IsIdempotentElem (C.stateSum ε ω) ∧
      Nonempty (LinearMap.range (C.stateSum ε ω) ≃ₗ[ℂ]
        {s : ∀ P : PrincipalBundleB G S.carrier, (lineBundle ω hω y).obj P //
          IsInvariantSection (lineBundle ω hω y) s}) ∧
      ∀ [ConnectedSpace S.carrier] (x : S.carrier),
        Nonempty
            (PrincipalBundleB G S.carrier ≌ HomGroupoid (FundamentalGroup S.carrier x) G) ∧
          ∀ (E : PrincipalBundleB G S.carrier ≌ HomGroupoid (FundamentalGroup S.carrier x) G)
            (ℓ : ∀ ρ, (E.inverse ⋙ lineBundle ω hω y).obj ρ),
            (∀ ρ, ‖ℓ ρ‖ = 1) →
            ∃ c : ∀ ⦃ρ ρ' : HomGroupoid (FundamentalGroup S.carrier x) G⦄,
                (ρ ⟶ ρ') → Circle,
              (∀ ⦃ρ ρ' : HomGroupoid (FundamentalGroup S.carrier x) G⦄ (φ : ρ ⟶ ρ'),
                (E.inverse ⋙ lineBundle ω hω y).map φ (ℓ ρ) = (c φ : ℂ) • ℓ ρ') ∧
              ∃ Φ : LinearMap.range (C.stateSum ε ω) →ₗ[ℂ]
                  (HomGroupoid (FundamentalGroup S.carrier x) G → ℂ),
                Function.Injective Φ ∧
                  Set.range Φ =
                    {f | ∀ ⦃ρ ρ' : HomGroupoid (FundamentalGroup S.carrier x) G⦄
                      (φ : ρ ⟶ ρ'), f ρ' = (c φ : ℂ) * f ρ} :=
  range_cylinderStateSum_equiv_sections_of_chartedSpace hω T o C ε
    (S.exists_boundary_eq_sub y.isFundamentalCycle
      (o.cycle_id ▸ (S.fundamentalClass_eq_iff o).1 ho.symm))

end FiniteGauge
