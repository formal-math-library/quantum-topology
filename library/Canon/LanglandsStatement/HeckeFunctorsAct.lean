import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.Equivalence

/-!
# Comparisons of composites of transports

For a coCartesian fibration the transports along two composable edges compose to a transport along
their composite, and two transports along one edge differ by a transformation that is unique up
to homotopy once it is asked to commute with them.  A square of edges, that is, two triangles with
one long side, thereby has a canonical equivalence between the two composites of associated
functors: the comparison of their transports, and not merely some equivalence.

## Main definitions

* `SatakeTheory.IsCompositeTransport p σ P Q c`: `c` is a composite of transports to the values of
  `P` and of `Q`, over the triangle `σ`.
* `SatakeTheory.IsTransportComparison p e c c' θ`: the transformation `θ` carries the transport `c`
  over `e` to the transport `c'`.
* `SatakeTheory.CanonicalEquivalence p σ σ'`: a canonical equivalence of the square made of `σ`
  and `σ'`, with the functors and the transports that it compares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {X S : SSet.{u}} (p : X ⟶ S) {s t v : S _⦋0⦌}

/-- The map `c` is a composite of coCartesian transports over the triangle `σ` with sides `f`, `g`
and long side `e`: a family of triangles of `X` over `σ`, indexed by the fibre over `s`, has as
first side a coCartesian transformation over `f` to the values of `P`, as second side the
restriction along `P` of a coCartesian transformation over `g` to the values of `Q`, and as long
side `c`.

See more: lurie-htt p.357 ; groth-short-course p.47
Convention: coCartesian rather than Cartesian edges, so arrows are those of the source reversed; the associated functors are those between the fibres themselves. -/
def IsCompositeTransport {f : Edge s t} {g : Edge t v} {e : Edge s v}
    (σ : Edge.CompStruct f g e) (P : (fibre p s : SSet.{u}) ⟶ fibre p t)
    (Q : (fibre p t : SSet.{u}) ⟶ fibre p v)
    (c : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X) : Prop :=
  ∃ (τ : (fibre p s : SSet.{u}) ⊗ Δ[2] ⟶ X) (h : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X)
      (k : (fibre p t : SSet.{u}) ⊗ Δ[1] ⟶ X),
    IsCoCartesianTransformation p f.edge h ∧ ι₀ ≫ h = (fibre p s).ι ∧
      ι₁ ≫ h = P ≫ (fibre p t).ι ∧
    IsCoCartesianTransformation p g.edge k ∧ ι₀ ≫ k = (fibre p t).ι ∧
      ι₁ ≫ k = Q ≫ (fibre p v).ι ∧
    τ ≫ p = snd _ _ ≫ yonedaEquiv.symm σ.simplex ∧
      _ ◁ stdSimplex.δ 2 ≫ τ = h ∧ _ ◁ stdSimplex.δ 0 ≫ τ = P ▷ Δ[1] ≫ k ∧
      _ ◁ stdSimplex.δ 1 ≫ τ = c

/-- The transformation `θ` of maps into the fibre over the end of `e` carries the transport `c`
over `e` to the transport `c'`: a family of triangles over the degenerate triangle on `e` has
sides `c` and `θ` and long side `c'`.

See more: lurie-htt p.357 ; groth-short-course p.46
Convention: θ goes from the end of c to the end of c'; coCartesian rather than Cartesian edges, so arrows are those of the source reversed. -/
def IsTransportComparison {K : SSet.{u}} (e : Edge s v) (c c' : K ⊗ Δ[1] ⟶ X)
    (θ : K ⊗ Δ[1] ⟶ (fibre p v : SSet.{u})) : Prop :=
  ∃ ρ : K ⊗ Δ[2] ⟶ X, ρ ≫ p = snd _ _ ≫ yonedaEquiv.symm (S.σ 1 e.edge) ∧
    _ ◁ stdSimplex.δ 2 ≫ ρ = c ∧ _ ◁ stdSimplex.δ 0 ≫ ρ = θ ≫ (fibre p v).ι ∧
    _ ◁ stdSimplex.δ 1 ≫ ρ = c'

/-- A canonical equivalence of the square made of the triangles `σ` and `σ'`: composites of
transports over `σ` to the values of functors `first` and `second` and over `σ'` to those of
`first'` and `second'`, and the invertible transformation from `first ≫ second` to
`first' ≫ second'` that carries the one transport to the other.

See more: lurie-htt p.357 ; hopkins-lurie-ambidexterity p.92 ; groth-short-course p.47 ; groth-short-course p.46
Convention: a square is two triangles with one long side; push-forwards, not pullbacks, so arrows of the sources are reversed; the functors come with their transports, which fix the equivalence up to homotopy; meaningful for any p, with existence for coCartesian fibrations. -/
structure CanonicalEquivalence {t' : S _⦋0⦌} {f : Edge s t} {g : Edge t v} {f' : Edge s t'}
    {g' : Edge t' v} {e : Edge s v} (σ : Edge.CompStruct f g e)
    (σ' : Edge.CompStruct f' g' e) where
  /-- The functor along the first side of `σ`. -/
  first : (fibre p s : SSet.{u}) ⟶ fibre p t
  /-- The functor along the second side of `σ`. -/
  second : (fibre p t : SSet.{u}) ⟶ fibre p v
  /-- The functor along the first side of `σ'`. -/
  first' : (fibre p s : SSet.{u}) ⟶ fibre p t'
  /-- The functor along the second side of `σ'`. -/
  second' : (fibre p t' : SSet.{u}) ⟶ fibre p v
  /-- The transport to the values of `first` and `second`. -/
  transport : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X
  /-- The transport to the values of `first'` and `second'`. -/
  transport' : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X
  /-- The equivalence itself. -/
  hom : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ (fibre p v : SSet.{u})
  isComposite : IsCompositeTransport p σ first second transport
  isComposite' : IsCompositeTransport p σ' first' second' transport'
  ι₀_hom : ι₀ ≫ hom = first ≫ second
  ι₁_hom : ι₁ ≫ hom = first' ≫ second'
  isInvertible : IsInvertibleTransformation hom
  isComparison : IsTransportComparison p e transport transport' hom

end SatakeTheory
