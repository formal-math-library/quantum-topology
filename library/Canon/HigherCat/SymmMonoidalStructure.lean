import Canon.HigherCat.GammaComplete

/-!
# Symmetric monoidal structures on (∞,n)-categories

An (∞,n)-category is a complete n-fold Segal space, an n-uple simplicial space of a special
kind.  A symmetric monoidal structure on one of them, `C`, is a product on `C` that is
commutative, associative and unital up to all higher homotopies: the structure of an algebra
over an `E_∞`-operad.  Here it is given in Segal's form.  A functor `A` from Segal's category
`Γ` of finite pointed sets records all the powers of `C` at once: the value `A⟨m⟩` stands for
the `m`-fold power of `C`, the maps of `A` between the values are the products, the units and
the permutations of the factors, and their coherence is the functoriality of `A`.

## Main definitions

* `HigherCat.SymmMonoidalStructure C`: a symmetric monoidal structure on the n-uple simplicial
  space `C`.
-/

universe u

open CategoryTheory

namespace HigherCat

variable {n : ℕ}

/-- A symmetric monoidal structure on an n-uple simplicial space `C`, which makes `C` a
symmetric monoidal (∞,n)-category.  It consists of a functor `gamma` from Segal's category `Γ`
to n-uple simplicial spaces that is a symmetric monoidal complete n-fold Segal space, so that
every value of `gamma` is a complete n-fold Segal space and, for every `m`, the `m` Segal
morphisms `⟨m⟩ ⟶ ⟨1⟩` induce an equivalence from the value at `⟨m⟩` to the `m`-fold power of
the value at `⟨1⟩`, and of an isomorphism of the value at `⟨1⟩` with `C`.  The value at `⟨2⟩`
with its map to the value at `⟨1⟩` induced by the map `⟨2⟩ ⟶ ⟨1⟩` that sends `1` and `2` to
`1` gives the product of `C`, the value at `⟨0⟩` gives the unit, and the exchange of `1` and
`2` in `⟨2⟩` gives the symmetry.  An n-uple simplicial space with such a structure is a
complete n-fold Segal space.

See more: schommer-pries-invertible-tft p.6
See more: schommer-pries-dualizability-low-dimensional p.21
See more: schommer-pries-invertible-tft p.6
See more: calaque-scheimbauer-infinity-n-cobordisms p.21
Convention: an algebra over E_∞ is given in Segal's form, as a functor A from Γ whose value A⟨m⟩ stands for the m-fold power of C, with A⟨1⟩ identified with C by an isomorphism; the values of A are complete n-fold Segal spaces and its Segal maps are levelwise weak equivalences. -/
structure SymmMonoidalStructure (C : NUpleSimplicialSpace.{u} n) where
  /-- The functor from `Γ` whose value at `⟨m⟩` stands for the `m`-fold power of `C`. -/
  gamma : SegalGamma ⥤ NUpleSimplicialSpace.{u} n
  /-- The values are complete n-fold Segal spaces and the Segal maps are equivalences. -/
  isSymmetricMonoidalComplete : IsSymmetricMonoidalComplete gamma
  /-- The value at `⟨1⟩` is `C`. -/
  underlyingIso : gamma.obj (1 : ℕ) ≅ C

end HigherCat
