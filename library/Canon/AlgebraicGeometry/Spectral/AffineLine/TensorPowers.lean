import Canon.AlgebraicGeometry.Spectral.AffineLine
import Canon.AlgebraicTopology.SimplicialSet.TwistedArrow
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Tensor products of tuples and maps out of them

A symmetric monoidal ∞-category `D` whose tensor product is the coproduct has a functor
`(A₁, …, Aₙ) ↦ A₁ ⊗ ⋯ ⊗ Aₙ` on tuples. It turns a commutative coalgebra `A` of `D` into a functor
`⟨n⟩ ↦ A^{⊗n}` from `N(Fin∗)ᵒᵖ` to `D`, and so into the functor `(B, ⟨n⟩) ↦ Map(A^{⊗n}, B)`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace ComplementaryLemmas

/-- The edge `⟨1⟩ → ⟨n⟩` of `N(Fin∗)ᵒᵖ` opposite to the map `⟨n⟩ → ⟨1⟩` of `Fin∗` that sends
every `i ≠ ∗` to `1`.
See more: Lurie, Elliptic Cohomology I, Variant 3.4.2 (The Spectrum of a Bialgebra).
Catalogue: ht-def-spectrum-of-a-bialgebra-object-as-a-cmon-valued-functor. -/
def foldOpEdge (n : ℕ) : (nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ) _⦋1⦌ :=
  (nerve.edgeMk (AsSmall.up.map (FinBasedSet.fold n)).op).edge

/-- The functor `(A₁, …, Aₙ) ↦ A₁ ⊗ ⋯ ⊗ Aₙ` on the tuples of objects of a symmetric monoidal
∞-category `D` whose tensor product is the coproduct, for instance `D = CAlg(C)`. The tuples are
the objects of the total space `X` of the Cartesian fibration `q : X ⟶ N(Fin∗)ᵒᵖ` that presents
`D`, which is the fibre of `q` over `⟨1⟩`. The functor is the identity on `D`. Over the opposite
of `⟨n⟩ → ⟨1⟩`, the `q`-Cartesian edge that ends at `(A₁, …, Aₙ)` starts at `A₁ ⊗ ⋯ ⊗ Aₙ`, and
the functor makes it invertible. Read in `Dᵒᵖ`, this is a Cartesian structure.
See more: Lurie, Elliptic Cohomology I, Variant 3.4.2 (The Spectrum of a Bialgebra).
Catalogue: ht-def-spectrum-of-a-bialgebra-object-as-a-cmon-valued-functor. -/
structure TensorOfTuples {X : SSet.{u}} (q : X ⟶ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ) where
  /-- The functor on tuples. -/
  toMap : X ⟶ fiber q (finPointedOpVertex 1)
  /-- The functor is the identity on tuples of length one. -/
  restrict : pullback.fst _ _ ≫ toMap = 𝟙 (fiber q (finPointedOpVertex 1))
  /-- The value at `(A₁, …, Aₙ)` is `A₁ ⊗ ⋯ ⊗ Aₙ`. -/
  isInvertible {x y : X _⦋0⦌} (n : ℕ) (e : Edge x y) : q.app _ e.edge = foldOpEdge n →
    IsCartesianEdge q e.edge → InfinityCat.IsInvertibleEdge (e.map toMap)

/-- The total space of `(B, ⟨n⟩) ↦ Map(M⟨n⟩, B)` for `M : N(Fin∗)ᵒᵖ ⟶ Q`: edges `M⟨n⟩ → B`.
See more: Lurie, Elliptic Cohomology I, Variant 3.4.2 (The Spectrum of a Bialgebra).
Catalogue: ht-def-spectrum-of-a-bialgebra-object-as-a-cmon-valued-functor. -/
abbrev mapsFromTotal {Q : SSet.{u}} (M : nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ ⟶ Q) : SSet.{u} :=
  pullback (twistedDiagonal Q) (lift
    (snd Q (nerve (AsSmall.{u} FinBasedSet.Skel)) ≫ nerveReverse _ ≫ opFunctor.map M) (fst _ _))

/-- The functor `Q × N(Fin∗) → S`, `(B, ⟨n⟩) ↦ Map(M⟨n⟩, B)`, for `M : N(Fin∗)ᵒᵖ ⟶ Q`, as a left
fibration: the twisted arrows of `Q` pulled back along `(B, ⟨n⟩) ↦ (M⟨n⟩, B)`.
See more: Lurie, Elliptic Cohomology I, Variant 3.4.2 (The Spectrum of a Bialgebra).
Catalogue: ht-def-spectrum-of-a-bialgebra-object-as-a-cmon-valued-functor. -/
def mapsFrom {Q : SSet.{u}} (M : nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ ⟶ Q) :
    mapsFromTotal M ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel) :=
  pullback.snd _ _

end ComplementaryLemmas

end
