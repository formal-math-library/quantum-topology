/-
Knot Floer homology detects fibred knots.
-/
import Canon.KnotFloer.Proofs.Fibred.TopGroup
import Canon.KnotFloer.Statements

/-!
# Knot Floer homology detects fibred knots

An infinite cyclic group at the genus makes a knot fibred and its least Seifert surfaces fibre
surfaces.

## Main results

* `KnotFloer.isFibred_of_top_addEquiv_int_proved`
-/

open scoped Manifold DirectSum

namespace KnotFloer

/-- **Knot Floer homology detects fibred knots**: an infinite cyclic group at the genus makes the
knot fibred and each of its least Seifert surfaces a fibre surface.

Route: none of the steps of the cited proof is used: neither the invariance of sutured Floer
homology under product disks (Ni, Proposition 2.9), nor that the exterior cut along the surface is a
homology product (Proposition 3.1), nor the theorems on horizontal decompositions, product annuli
and characteristic product regions (4.1, 5.1 and 6.2). The proof follows Juhász (Floer homology and
surface decompositions), but without sutured Floer homology. Rank one is carried modulo two, by
`Grid.Diagram.zmod_two_of_addEquiv_int`, as the absence of two odd parts on the cut exterior
(`FarFloer.FibredDetection.not_hasTwoParts_firstPiece`). In place of his decomposition theorem, two
odd parts of a piece after a cut give two of the piece before it
(`FarFloer.FibredDetection.hasTwoParts_of_child`). The hierarchy is
`FarFloer.FibredDetection.property_of_not_hasTwoParts`; detection of products is
`FarFloer.FibredDetection.isGermOnto_of_productSheet` and, by rigidity of cyclic covers,
`FarFloer.FibredDetection.isGermOnto_of_pair`; the fibration of the exterior is
`FarFloer.FibredDetection.exists_isPageFunction_toSphereThree_image`. -/
theorem isFibred_of_top_addEquiv_int_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {n : ℕ} (G : Grid.Diagram n) (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n)
    (h : Nonempty
      ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => ((Knot.genus K : ℕ) : ℚ)) ≃+ ℤ)) :
    Knot.IsFibred K ∧
      ∀ F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Knot.IsSeifertSurface K F → Surface.IsOfType F (Knot.genus K) 1 0 →
          Knot.IsFibreSurface K F :=
  ⟨isFibred_of_top hG S i h, fun _ => isFibreSurface_of_top hG S i h⟩

end KnotFloer
