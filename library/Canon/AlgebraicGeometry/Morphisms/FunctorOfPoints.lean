import Mathlib.AlgebraicGeometry.Morphisms.Flat

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A morphism of schemes `f : X ⟶ Y` is faithfully flat if it is flat and surjective on
underlying topological spaces. Equivalently, the map of geometric spaces `|X| → |Y|` is onto.
For a map of affine schemes `Spec S ⟶ Spec R` this is faithful flatness of the ring map `R → S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.5(1), p. 13.
Original citation: Poonen, Rational Points on Varieties, §3.3.
See more: Vistoli, Notes on Grothendieck topologies, fibered categories and descent theory,
arXiv:math/0412512, Definition 1.10.
Catalogue: ht-def-faithfully-flat-morphism. -/
class FaithfullyFlat (f : X ⟶ Y) : Prop extends Flat f, Surjective f

end AlgebraicGeometry
