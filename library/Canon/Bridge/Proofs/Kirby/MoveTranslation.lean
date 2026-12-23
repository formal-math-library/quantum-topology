import Canon.Bridge.Proofs.Kirby.BandedSlideMove
import Canon.Bridge.Proofs.Kirby.BlowUp

/-!
# Kirby moves of framed links of period one as moves of framed links in space

A blow-up, its inverse and a handle slide of framed links of period one are each a chain of
isotopies in space and of Kirby moves between the images in the sphere.

## Main results

* `Canon.SpatialFramedLink.IsKirbyMove.eqvGen_isMove`.
-/

noncomputable section

open scoped Manifold

namespace Canon.SpatialFramedLink

/-- A Kirby move of framed links of period one joins their integer-framed links by isotopies in
space and Kirby moves of the images in the sphere. -/
theorem IsKirbyMove.eqvGen_isMove {F G : SpatialFramedLink} (h : F.IsKirbyMove G) {m n : ℕ}
    (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents) :
    Relation.EqvGen (fun x y : Σ k, Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k =>
        x.2.IsotopicB y.2 ∨ Kirby.IsMove x.2.toSphere y.2.toSphere)
      ⟨m, Knot.IntFramedLink.ofPeriodOne F a⟩ ⟨n, Knot.IntFramedLink.ofPeriodOne G b⟩ := by
  rcases h with h | h | h
  · exact Kirby.eqvGen_isMove_of_isBlowUp h a b
  · exact .symm _ _ (Kirby.eqvGen_isMove_of_isBlowUp h b a)
  · exact h.eqvGen_isMove a b

end Canon.SpatialFramedLink
