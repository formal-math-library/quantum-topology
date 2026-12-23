/-
The loci attached to caps and crossings in the varieties of Cautis and Kamnitzer.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Relations

/-!
# The correspondences of caps and crossings

For a position `i` among `n + 2` points the locus `X` of `Y_{n+2}` consists of the chains whose
member two steps above `i` is the whole preimage under `z` of the member at `i`.  Deleting the two
steps maps it to `Y_n`, so it is also a correspondence inside `Y_n × Y_{n+2}`.  The locus `Z` of a
crossing at `i` consists of the pairs of chains that differ at most in the member between the two
steps.  Each is given on points, and then as a closed subscheme of schemes with these points.

## Main definitions

* `CautisKamnitzer.Chain.InCapLocus`: the locus `X` in `Y_{n+2}`.
* `CautisKamnitzer.Chain.InCapCorrespondence`: the same locus inside `Y_n × Y_{n+2}`.
* `CautisKamnitzer.Chain.InCrossingLocus`: the locus `Z` inside `Y_{n+2} × Y_{n+2}`.
* `CautisKamnitzer.IsCapCorrespondence`: the scheme `X` with its inclusion and its map `q`.
* `CautisKamnitzer.IsCrossingSubscheme`: the scheme `Z` inside the product.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

namespace CautisKamnitzer

variable {A : Type} [CommRing A] {N n : ℕ}

namespace Chain

/-- The chain lies in the **locus of a cap** at the points `i` and `i + 1` (counted from one,
`i - 1` being the value of the index): the member `i + 1` is the preimage of the member `i - 1`
under `z`.

See more: cautis-kamnitzer-knot-homology-derived p.5
Convention: the index counts from zero, so `i : Fin (n + 1)` stands for the source's `i + 1` and runs over the `n + 1` pairs of neighbours among `n + 2` points; the source's last value, with no member above, is omitted. The variety is given by its points in algebras over `ℂ`, with `n + 2 ≤ N`. -/
def InCapLocus (i : Fin (n + 1)) (L : Chain A N (n + 2)) : Prop :=
  L.member (i + 2) = (L.member i).comap (shift A N)

/-- The chains `M` of length `n` and `L` of length `n + 2` are **related by the cap** at `i`: they
have the same members up to `i`, and from `i` on the member `k + 2` of `L` is the preimage under
`z` of the member `k` of `M`.  Equivalently `L` is in the locus of the cap and `M` is the chain
`L 1, …, L i, z L (i+3), …, z L (n+2)`; this is the locus inside `Y_n × Y_{n+2}`, the graph of
the map `q`.

See more: cautis-kamnitzer-knot-homology-derived p.5
Convention: `i` is counted from zero, and the shorter chain comes first; the source writes the condition with images, `M k = z L (k+2)`, which for `n + 2 ≤ N` is the same, and `N` is meant so large. -/
def InCapCorrespondence (i : Fin (n + 1)) (M : Chain A N n) (L : Chain A N (n + 2)) : Prop :=
  CapRel i M L

/-- The pair of chains lies in the **locus of a crossing** at `i`: their members agree, except
possibly the member `i + 1`.

See more: cautis-kamnitzer-knot-homology-derived p.16
Convention: `i` is counted from zero, so the free member is the source's `L_i`; the members are those of indices up to the length of the chains. -/
def InCrossingLocus (i : Fin (n + 1)) (L L' : Chain A N (n + 2)) : Prop :=
  CrossRel i L L'

end Chain

variable {Y Y' X Z : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} {p' : Y' ⟶ Spec (.of ℂ)}

/-- The scheme `X` with a map `ι` to `Y_{n+2}` and a map `q` to `Y_n` is the **correspondence of
the cap** at `i`: `ι` is a closed immersion, both maps are over `ℂ`, and a pair of points of the
two varieties comes from a point of `X` exactly when their chains are related by the cap.  Thus
`ι` is the inclusion of the locus, `q` deletes the two steps, and the pair of them embeds `X` in
the product.

See more: cautis-kamnitzer-knot-homology-derived p.5
Convention: the subscheme is determined up to unique isomorphism by its points in all algebras; `N` is meant to be at least `n + 2`. -/
def IsCapCorrespondence (P : PointsModel N n p) (P' : PointsModel N (n + 2) p') (i : Fin (n + 1))
    (ι : X ⟶ Y') (q : X ⟶ Y) : Prop :=
  IsClosedImmersion ι ∧ q ≫ p = ι ≫ p' ∧
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g₀ : complexAlgebraPoints p A)
      (g : complexAlgebraPoints p' A),
        (∃ h : Spec (.of A) ⟶ X, h ≫ q = g₀.1 ∧ h ≫ ι = g.1) ↔
          Chain.InCapCorrespondence i (P.pointsEquiv A g₀) (P'.pointsEquiv A g)

/-- The map `ι` is the inclusion of the **subscheme of a crossing** at `i` in the product of two
copies of `Y_{n+2}` over `ℂ`: it is a closed immersion and a pair of points lies in it exactly
when their chains lie in the locus of the crossing.

See more: cautis-kamnitzer-knot-homology-derived p.16
Convention: the subscheme is determined up to unique isomorphism by its points in all algebras. -/
def IsCrossingSubscheme (P : PointsModel N (n + 2) p) (i : Fin (n + 1))
    (ι : Z ⟶ pullback p p) : Prop :=
  IsClosedImmersion ι ∧
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g g' : complexAlgebraPoints p A),
      (∃ h : Spec (.of A) ⟶ Z, h ≫ ι ≫ pullback.fst p p = g.1 ∧
          h ≫ ι ≫ pullback.snd p p = g'.1) ↔
        Chain.InCrossingLocus i (P.pointsEquiv A g) (P.pointsEquiv A g')

end CautisKamnitzer

end
