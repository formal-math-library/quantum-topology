/-
Additivity of the genus of knots under connected sum: proof.
-/
import Canon.Knot.GenusAdditivity.Statements
import Canon.Lemmas.Knot.GenusSum

/-!
# The genus of a connected sum: proof

The statement is reduced to knots of `ℝ³` by the stereographic chart (`Knot.genus_toSphere`,
`Knot.genus_eq_of_isotopic_sphere`), where it is `Knot.genus_eq_add_of_isConnectedSum`: the two
inequalities are proved by gluing two spanning surfaces along an arc and by cutting a spanning
surface of a sum along a plane that separates the summands.
-/

open scoped Manifold
open Metric

namespace Knot

/-- **Additivity of the genus**.  If the knot `K` of the 3-sphere is a connected sum of the knots
`K₁` and `K₂` of the 3-sphere, then the genus of `K` is the sum of the genera of `K₁` and `K₂`;
proved.

Route: the source states the formula without proof.  The proof of the literature (Schubert;
Rolfsen, Knots and links, Chapter 5, Section A) has two halves, both followed here for knots of
`ℝ³` (`Knot.genus_eq_add_of_isConnectedSum`), to which the statement is reduced by
`Knot.genus_eq_of_isotopic_sphere` and `Knot.genus_toSphere`.
(1) `g(K₁ # K₂) ≤ g(K₁) + g(K₂)`: there the boundary connected sum of two Seifert surfaces of
least genus is a Seifert surface of the sum; here `Knot.exists_isSumPosition_isOrientedSpan`
(each surface is made flat near a point of its knot and the two are glued along an arc,
`Knot.IsSumPosition.exists_isOrientedSpan_glue`), with `Knot.IsConnectedSum.isotopic` for the
independence of the sum of the choices.
(2) `g(K₁) + g(K₂) ≤ g(K₁ # K₂)`: there a Seifert surface of least genus of the sum is put in
general position with respect to the sphere that separates the summands, the circles of
intersection are removed by surgery along innermost discs, and the remaining arc cuts the surface
into Seifert surfaces of the summands; here `Knot.IsSumPosition.exists_isSpanning_split`, with
the separating sphere replaced by a plane `x₀ = c`: a transverse level
(`Knot.IsSpanning.exists_isRegularLevel`), one compression for each circle
(`Knot.IsSpanning.exists_surgery`, from the flow box
`Knot.exists_diffeomorph_product_of_transverse` and `Knot.exists_compression`), the flattening
of the surface along the remaining arc (`Knot.IsSpanning.exists_flat_of_isConnected`) and the
cut (`Knot.IsSpanning.cut`).
Departures.  The surfaces of the construction are compact connected two-sided smooth surfaces
with the knot as boundary (`Knot.IsOrientedSpan`), and in place of the genus the rank of the
group of classes of maps to the circle is followed through gluing, compression and cutting
(`Bruschlinsky.finite_and_finrank_le_of_surgery`); a Seifert surface is two-sided
(`Knot.IsSeifertSurface.exists_isOrientedSpan`), and a two-sided surface is a Seifert surface
whose rank is twice its genus (`Knot.IsOrientedSpan.exists_isOfType`, by the classification of
surfaces in the form `BordismB.exists_isOfType_of_homeomorph`).  The existence of a Seifert
surface, which the source takes from Rolfsen (Seifert's algorithm), is here
`Knot.exists_isOrientedSpan`: a regular level of the solid angle of the knot. -/
theorem genus_eq_add_of_isSphereConnectedSum_proved
    (K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsSphereConnectedSum K₁ K₂ K) :
    genus K = genus K₁ + genus K₂ := by
  obtain ⟨k₁, k₂, k, h₁, h₂, h₃, hs⟩ := h
  rw [genus_eq_of_isotopic_sphere h₁, genus_eq_of_isotopic_sphere h₂,
    genus_eq_of_isotopic_sphere h₃, genus_toSphere, genus_toSphere, genus_toSphere]
  exact genus_eq_add_of_isConnectedSum hs

end Knot
