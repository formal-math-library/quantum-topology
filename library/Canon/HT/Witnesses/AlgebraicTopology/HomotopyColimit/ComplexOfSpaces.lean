import Canon.AlgebraicTopology.HomotopyColimit.ComplexOfSpaces
import Mathlib.Analysis.Complex.Circle

open CategoryTheory CategoryTheory.SemiSimplicialObject

namespace HT.Witnesses.AlgebraicTopology.HomotopyColimit.ComplexOfSpaces

/-- Hatcher's `X_G` for the circle group `S¹` acting on itself by left translation: the space `S¹`
at the one vertex of `BS¹`, left multiplication by `g` on the edge `[g]`.
Original citation: Hatcher, Algebraic Topology, §4.G.
See more: Wikipedia, Equivariant cohomology, Definitions (Borel construction). -/
noncomputable def circleTranslation : TopCat.ComplexOfSpaces (classifyingSpace Circle) :=
  TopCat.ComplexOfSpaces.ofMulAction Circle Circle

/-- Hatcher's `X_G` for the circle group `S¹` acting on `ℂ` by multiplication: the space `ℂ` at the
one vertex of `BS¹`, multiplication by `g` on the edge `[g]`.
Original citation: Hatcher, Algebraic Topology, §4.G.
See more: Wikipedia, Equivariant cohomology, Definitions (Borel construction). -/
noncomputable def circleOnComplex : TopCat.ComplexOfSpaces (classifyingSpace Circle) :=
  TopCat.ComplexOfSpaces.ofMulAction Circle ℂ

/-- The map of complexes of spaces `S¹_{S¹} → ℂ_{S¹}` over `BS¹` given at the vertex by the
`S¹`-equivariant inclusion `S¹ ⊆ ℂ`; the square over the edge `[g]` is `g · z = g * z`.
Original citation: Hatcher, Algebraic Topology, §4.G.
See more: Wikipedia, Equivariant cohomology, Definitions (Borel construction). -/
noncomputable def circleInclusion : circleTranslation.Hom circleOnComplex where
  app _ := TopCat.ofHom ⟨((↑) : Circle → ℂ), continuous_subtype_val⟩
  naturality e := by
    ext (z : Circle)
    change ((e.1.1 1 * z : Circle) : ℂ) = (e.1.1 1 : ℂ) * (z : ℂ)
    exact Circle.coe_mul _ _

/-- The inclusion `S¹ → ℂ` underlying `circleInclusion` is injective and not surjective
(`0 ∉ S¹`): the map is not an isomorphism of complexes of spaces. -/
theorem circleInclusion_app_not_surjective (v : OneSkeleton (classifyingSpace Circle)) :
    Function.Injective (circleInclusion.app v) ∧
      ¬ Function.Surjective (circleInclusion.app v) := by
  refine ⟨fun a b h ↦ Subtype.ext h, fun h ↦ ?_⟩
  obtain ⟨z, hz⟩ := h (0 : ℂ)
  exact Circle.coe_ne_zero z hz

end HT.Witnesses.AlgebraicTopology.HomotopyColimit.ComplexOfSpaces
