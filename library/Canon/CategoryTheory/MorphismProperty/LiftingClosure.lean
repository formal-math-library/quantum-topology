import Canon.CategoryTheory.MorphismProperty.LiftingProperty

namespace CategoryTheory

namespace MorphismProperty

universe v u

variable {C : Type u} [Category.{v} C]

/-- The class `I-fib` of *`I`-fibrations* of a class `I` of maps in a category `C`: the maps
having the right lifting property against every `I`-projective map, i.e. against every map with
the left lifting property against `I`. In Mathlib's notation this is `I.llp.rlp`: a map
`p` is an `I`-fibration iff `HasLiftingProperty i p` for every `i` with `I.llp i`. No hypothesis
on `C` or on `I` is needed.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.2.7(4) (p. 29).
Catalogue: ht-def-i-fibration. -/
def fib (I : MorphismProperty C) : MorphismProperty C :=
  I.llp.rlp

end MorphismProperty

end CategoryTheory
