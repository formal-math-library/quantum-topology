/-
Fibred alternating links: proof.
-/
import Canon.Knot.CrowellMurasugi.Proofs.Basic
import Canon.Knot.CrowellMurasugi.Proofs.Fibred
import Canon.Lemmas.Knot.CrowellMurasugi.MonicTransfer
import Canon.Manifold3.Stallings.Proofs

/-!
# An alternating link is fibred exactly when its Alexander polynomial is monic

Fibred links have monic polynomials; conversely a monic polynomial gives the exterior a class with
finitely generated kernel, to which Stallings' fibration theorem applies.  The other statements of
`Canon.Knot.CrowellMurasugi.Statements` are proved in `Proofs/Genus.lean`, `Proofs/Breadth.lean`
and `Proofs/AlternatingCoefficients.lean`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial

namespace Knot

/-- **An alternating link is fibred exactly when its Alexander polynomial is monic.**

Route: the page quotes the theorem from Murasugi without proof. Departure: the decomposition of an
alternating diagram into a sum of special alternating ones, for which the leading coefficient is
multiplicative and a sum of fibres is a fibre, is not used. The link has a Seifert matrix by
Seifert's algorithm (`Knot.exists_isSeifertMatrix_of_isAlternating`), and the polynomial is monic
for all its Seifert matrices or for none (`Knot.IsSeifertMatrix.isMonic_seifertAlexander`). A fibred
link has a monic polynomial, because its Alexander module is a finitely generated abelian group
(`Knot.exists_isSeifertMatrix_isMonic_of_isFibred`). Conversely monic extreme coefficients make the
Seifert circles a tree, parallel crossings merged, by Crowell's tree sum
(`Knot.CrowellMurasugi.isTree_circleAdj_of_isMonic`); then the Wirtinger presentation gives the
total linking number a finitely generated kernel (`Knot.CrowellMurasugi.fg_ker_of_isAcyclic`), and
the exterior is irreducible (`Knot.Tube.exists_exteriorHom`). So Stallings' fibration theorem
(`Manifold3.exists_smoothSurfaceBundle_fiber_fundamentalGroup_proved`) fibres it with each meridian
winding once, and the fibration extends over the tubes
(`Knot.CrowellMurasugi.isFibred_of_bundle_inducing`). -/
theorem isFibred_iff_isMonic_seifertAlexander_of_isAlternating_proved {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hs : ¬L.IsSplitLink)
    (hL : L.IsAlternating) :
    (∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V) ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V →
        (L.toSphere.IsFibred ↔
          V.seifertAlexander ≠ 0 ∧ LaurentPolynomial.IsMonic V.seifertAlexander) := by
  refine ⟨exists_isSeifertMatrix_of_isAlternating hn hs hL, fun r V hV => ?_⟩
  obtain ⟨D, o, hD, ha⟩ := hL
  refine ⟨fun h => IsSeifertMatrix.isMonic_seifertAlexander_of_isFibred hn hD h hV, fun h => ?_⟩
  obtain ⟨T, hT, hirr, x, φ, hsurj, hfg, h2, hmer⟩ :=
    CrowellMurasugi.exists_exterior_class_of_isMonic hn hD ha
      (hD.isConnected_of_not_isSplitLink hn hs) hV h.2
  have := CrowellMurasugi.pathConnectedSpace_exterior_toSphere T
  have : CompactSpace ↥T.toSphere.exterior :=
    isCompact_iff_compactSpace.1 T.toSphere.isCompact_exterior
  obtain ⟨cs, hm, hval, hret⟩ := T.toSphere.exists_linkExteriorAtlas
  obtain ⟨p, hp, -, ⟨e, he⟩, -⟩ :=
    Manifold3.exists_smoothSurfaceBundle_fiber_fundamentalGroup_proved hirr x φ hsurj hfg h2
  exact CrowellMurasugi.isFibred_of_bundle_inducing hn T hT hval hret p hp x φ e he hmer

end Knot
