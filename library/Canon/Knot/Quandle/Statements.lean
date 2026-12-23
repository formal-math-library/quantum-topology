/-
Statements: invariance of the fundamental quandle of a knot, its symmetry under reversed
mirroring, and the theorem of Joyce and Matveev.
-/
import Canon.Knot.Quandle
import Canon.Knot.HomeomorphEquivalence
import Canon.Knot.TameKnot

/-!
# The fundamental quandle of a knot: statements

Oriented knots of the oriented `3`-sphere are parametrised circles.  The fundamental quandle
determines a tame knot up to orientation-preserving homeomorphisms of the sphere and passing to
the reversed mirror image.
-/

open Metric Topology Manifold

namespace Knot

/-- **Equivalent knots have isomorphic fundamental quandles.**  If the tame oriented knots `k` and
`k'` are equivalent, the fundamental quandles formed from any oriented tubular neighbourhoods and
any base points in their exteriors are isomorphic.  With `k' = k` this says that the quandle does
not depend on these choices.

Catalogue: qt-thm-w-equivalent-knots-have-isomorphic-fundamental-qua
First proved or stated (we believe): Joyce (1982), A classifying invariant of knots, the knot quandle; independently Matveev (1982), Distributive groupoids in knot theory. -/
theorem fundamentalQuandle_isIsomorphic_of_homeomorphEquivalent
    (k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hk : IsTameCurve k)
    (hk' : IsTameCurve k') (hkk' : HomeomorphEquivalent k k')
    (ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : IsOrientedNeighbourhood k ν) (h' : IsOrientedNeighbourhood k' ν')
    (p : neighbourhoodExterior ν) (p' : neighbourhoodExterior ν') :
    Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p') :=
  sorry

/-- **The fundamental quandle does not distinguish a knot from its reversed mirror image.**  For a
tame oriented knot `k` and an orientation-reversing homeomorphism `ρ` of the sphere, the
fundamental quandles of the knot `ρ ∘ reverseCurve k`, the reversed mirror image formed with `ρ`,
and of `k` are isomorphic.

Catalogue: qt-thm-w-the-knot-quandle-does-not-distinguish-a-knot-fro
First proved or stated (we believe): Joyce (1982), A classifying invariant of knots, the knot quandle; independently Matveev (1982), Distributive groupoids in knot theory. -/
theorem fundamentalQuandle_reversedMirror_isIsomorphic
    (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hk : IsEmbedding k)
    (hkt : IsTameKnot (Set.range k))
    (ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hρ : (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) ρ)
    (ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : IsOrientedNeighbourhood k ν) (h' : IsOrientedNeighbourhood (ρ ∘ reverseCurve k) ν')
    (p : neighbourhoodExterior ν) (p' : neighbourhoodExterior ν') :
    Quandle.IsIsomorphic (FundamentalQuandle h' p') (FundamentalQuandle h p) :=
  sorry

/-- **Theorem of Joyce and Matveev.**  The fundamental quandle of an embedded oriented circle
with a tubular neighbourhood does not depend, up to isomorphism, on the neighbourhood or on the
base point; and if `k` and `k'` are two such circles, with base points in the interiors of the
exteriors, whose fundamental quandles are isomorphic, then `k'` is equivalent to `k` or to its
reversed mirror image, by the reflection as by every other orientation-reversing homeomorphism;
equivalently some homeomorphism of the sphere carries the image of `k` onto that of `k'` and either
preserves both orientations or reverses both.

Catalogue: qt-thm-w-joycematveev-isomorphic-knot-quandles-force-equi
First proved or stated (we believe): Joyce (1982), A classifying invariant of knots, the knot quandle [conclusion stated for unoriented knots]; Matveev (1982), Distributive groupoids in knot theory [independently]. -/
theorem homeomorphEquivalent_or_reversedMirror_of_fundamentalQuandle_isIsomorphic :
    (∀ (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsOrientedNeighbourhood k ν) (h' : IsOrientedNeighbourhood k ν')
      (p : neighbourhoodExterior ν) (p' : neighbourhoodExterior ν'),
      Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p')) ∧
    ∀ (k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsOrientedNeighbourhood k ν) (h' : IsOrientedNeighbourhood k' ν')
      (p : neighbourhoodExterior ν) (p' : neighbourhoodExterior ν'),
      (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ interior (neighbourhoodExterior ν) →
      (p' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ interior (neighbourhoodExterior ν') →
      Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p') →
      (HomeomorphEquivalent k k' ∨ HomeomorphEquivalent (reversedMirror k) k') ∧
        (∀ ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) ρ →
            HomeomorphEquivalent k k' ∨ HomeomorphEquivalent (ρ ∘ reverseCurve k) k') ∧
        ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          g '' Set.range k = Set.range k' ∧
            ((sphereOrientation 3).HomeomorphPreserves (sphereOrientation 3) g ∧
                CarriesOrientation g k k' ∨
              (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) g ∧
                CarriesOrientation g k (reverseCurve k')) :=
  sorry

/-- **Reversed-mirror equivalence as a homeomorphism of pairs.**  Let `r` be an
orientation-reversing homeomorphism of the sphere.  The class of the reversed mirror image
`r ∘ reverseCurve k` does not depend on `r`, so it is that of `reversedMirror k`, formed with the
reflection in a great 2-sphere; and for tame oriented knots `k`, `k'` the following are equivalent:
`k'` is equivalent to `k` or to its reversed mirror image; some homeomorphism of the sphere carries the
image of `k` onto that of `k'` and exactly one of these holds: it preserves both orientations, or
it reverses both.

Catalogue: qt-thm-w-reversed-mirror-equivalence-as-an-orientation-co
First proved or stated (we believe): Standard. -/
theorem homeomorphEquivalent_or_reversedMirror_iff
    (k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hk : IsTameCurve k)
    (hk' : IsTameCurve k')
    (r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hr : (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) r) :
    (∀ r' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) r' →
          HomeomorphEquivalent (r ∘ reverseCurve k) (r' ∘ reverseCurve k)) ∧
      HomeomorphEquivalent (r ∘ reverseCurve k) (reversedMirror k) ∧
      ((HomeomorphEquivalent k k' ∨ HomeomorphEquivalent k' (r ∘ reverseCurve k)) ↔
        ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          g '' Set.range k = Set.range k' ∧
            Xor ((sphereOrientation 3).HomeomorphPreserves (sphereOrientation 3) g ∧
                CarriesOrientation g k k')
              ((sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) g ∧
                CarriesOrientation g k (reverseCurve k'))) :=
  sorry

end Knot
