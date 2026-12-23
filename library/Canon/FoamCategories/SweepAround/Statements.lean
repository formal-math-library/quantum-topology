/-
The sweep-around property of Khovanov–Rozansky homology: statement.
-/
import Canon.FoamCategories.Lasagna.LinkKhR
import Canon.FoamCategories.SweepAround

/-!
# The sweep-around property

The loop of links that drags an outer arc once around a sphere enclosing the rest of the link
induces the identity on `gl_N` Khovanov–Rozansky homology over the integers.
-/

open scoped Manifold ContDiff

namespace FoamCat

/-- **The sweep-around property.**  For `N ≥ 1`, a link `L` of `ℝ³` and a sweep-around loop `f` at
`L`, around any round sphere: the homology of `L` over `ℤ` is read bijectively at each of its
pictures, of which there is one; the loop has a track; and for every track `S` of it the map of
`S` is the identity, which is the only map of `S`.  The bijective reading says that the homology
does not depend on the picture; the identity in particular keeps both degrees.

For every ring of coefficients the readings carry each bidegree onto the same one
(`FoamCat.LinkKhR.bijective_eval_diagram`), and every link cobordism has exactly one map
(`FoamCat.existsUnique_isKhRMap`).

Catalogue: qt-thm-w-sweep-around-property-for-gl-n-khovanovrozansky

First proved or stated (we believe): Morrison–Walker–Wedrich (2019), Invariants of 4-manifolds from Khovanov-Rozansky link homology.
See more: mww-invariants-4-manifolds p.3
See more: mww-invariants-4-manifolds p.12
Convention: links are unframed, with the writhe-corrected gradings, as the loop does not change a framing; homology of a link that is not drawn is that of the isotopic drawn links, and the map of a cobordism is the common one of all movies presenting it. -/
theorem sweepAround_isKhRMap_id {N : ℕ} (hN : 1 ≤ N) {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (f : Knot.Link.Isotopy L L) (hf : IsSweepAround c R f) :
    Nonempty (LinkPicture L) ∧
    (∀ P : LinkPicture L, Function.Bijective (LinkKhR.eval (N := N) (k := ℤ) P)) ∧
    (∃ S : Knot.LinkCobordism L L, S.IsTrackOf f) ∧
    ∀ S : Knot.LinkCobordism L L, S.IsTrackOf f →
      IsKhRMap N ℤ S (LinearMap.id : LinkKhR N ℤ L →ₗ[ℤ] LinkKhR N ℤ L) ∧
        ∀ g : LinkKhR N ℤ L →ₗ[ℤ] LinkKhR N ℤ L, IsKhRMap N ℤ S g → g = LinearMap.id :=
  sorry

end FoamCat
