import Canon.AlgebraicTopology.Theta.Morphism

/-!
# The space of endomorphisms of an object of a presheaf of spaces on `Θ_n`

For a presheaf of spaces `C` on `Θ_n`, a level `k ≤ n` and an object `x` of `C`, the space of
`k`-endomorphisms of `x` is the mapping space of `C` over the boundary of the `k`-fold identity
of `x`: the homotopy fibre of the source-target map out of the space of `k`-morphisms.
-/

universe u

open CategoryTheory Opposite

namespace CategoryTheory.Theta

variable {n : ℕ}

/-- The space `kEnd_C(x)` of k-endomorphisms of `x`: `Map_C` at the boundary of the k-fold `id_x`.
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
See more: Ayala–Francis, The cobordism hypothesis, §1.1, notation list, item 'kEndC(c)', p. 5.
Catalogue: qt-def-k-endomorphisms-of-an-object. -/
abbrev endSpace (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k ≤ n) (x : objects C) :
    TopCat.{u} :=
  mappingSpace C k h (sourceTarget C k h (identities C 0 k (Nat.zero_le k) h x))

end CategoryTheory.Theta
