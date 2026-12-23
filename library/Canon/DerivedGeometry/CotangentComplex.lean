import Canon.AlgebraicTopology.Quasicategory.CotangentComplex.Relative
import Canon.DerivedGeometry.Derivation
import Canon.InfinityCat.CoCartesian

/-!
# Pushouts of animated algebras and cofibre sequences of modules along a map

The notions in which the transitivity and base change of cotangent complexes are stated.

## Main definitions

* `DerivedGeometry.animatedAlgebras.IsPushout q`: a square of animated algebras is a pushout.
* `DerivedGeometry.animatedModules.IsCofibreSequenceAlong g p₁ p₂`: two maps of pairs form,
  after base change along `g`, a cofibre sequence of modules.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A square of animated algebras is a pushout: its target is the relative tensor product of
the two maps out of its source. Along a flat map of ordinary algebras it is the square of the tensor
product (`DerivedGeometry.isPushout_of_flat`); the corner of any pushout of ordinary algebras is the
derived tensor product, which need not be an ordinary algebra
(`DerivedGeometry.exists_isHomologyBijective_of_isPushout`,
`DerivedGeometry.not_isPushout_of_point`). So it is a colimit diagram on the join of a span with a
point, an initial object of the slice under the span (`SSet.isPushoutSquare_iff_exists_sliceUnder`).

See more: lurie-htt, Section 4.4.2 -/
def animatedAlgebras.IsPushout (q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k) : Prop :=
  SSet.IsPushoutSquareMap q

/-- For an edge `g : B ⟶ C` of animated algebras, a map `p₁ : L ⟶ L'` of pairs over `g` and a map
`p₂ : L' ⟶ L''` of modules over `C` form a *cofibre sequence along `g`*: `p₁` is a coCartesian
map `L ⟶ C ⊗_B L` over `g` followed by a map `v` of modules over `C`, and `v` and `p₂` lie in a
pushout square of modules over `C` whose remaining corner is a zero object.  The triangle `τ` of
the two factors of `p₁` lies over the degenerate triangle of `g` and the identity of `C`.

See more: lurie-ha, Definition 1.1.1.4
Convention: the cofibre sequence is taken among connective modules, in which cofibres are those of all modules. -/
def animatedModules.IsCofibreSequenceAlong (g : (animatedAlgebras k) _⦋1⦌)
    (p₁ p₂ : (animatedModules k) _⦋1⦌) : Prop :=
  ∃ τ : (animatedModules k) _⦋2⦌,
    (animatedModules.toAlgebra k).app _ τ = (animatedAlgebras k).σ 1 g ∧
    IsCoCartesianEdge (animatedModules.toAlgebra k) ((animatedModules k).δ 2 τ) ∧
    (animatedModules k).δ 1 τ = p₁ ∧
    ∃ (M L' Z L'' : (modulesOver ((animatedAlgebras k).δ 0 g)) _⦋0⦌)
      (v : Edge M L') (w : Edge L' L'') (z : Edge M Z) (z' : Edge Z L'') (h : Edge M L'')
      (τ₁ : Edge.CompStruct z z' h) (τ₂ : Edge.CompStruct v w h),
      v.edge.1 = (animatedModules k).δ 0 τ ∧ w.edge.1 = p₂ ∧ IsZeroVertex _ Z ∧
        IsPushoutSquare τ₁ τ₂

end DerivedGeometry
