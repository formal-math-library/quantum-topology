/-
The hom categories `U*(n, m)` of the 2-category `U*` of Lauda for quantum `sl₂`.
-/
import Canon.CategoryTheory.Preadditive.Graded
import Canon.KacMoody.LaudaTwoCategory

/-!
# The hom categories `U*(n, m)` of Lauda's 2-category for quantum `sl₂`

The 2-category `U*` of Lauda has the integers as objects.  For integers `n` and `m` its
1-morphisms from `n` to `m` and the 2-morphisms between them form a category `U*(n, m)` whose
groups of morphisms are graded: a graded additive category with translation.

* `KacMoody.Lauda.UStar.ofInt`: the integer `n` as an object of `U*`.
* `KacMoody.Lauda.StarHom n m`: the graded category `U*(n, m)`, with the composition functors
  `U*(n, m) × U*(m, l) → U*(n, l)`.
* `KacMoody.Lauda.StarHom.comp n n' n''`: the composition functor
  `U*(n, n') × U*(n', n'') → U*(n, n'')`.

The tests are in `Canon/KacMoody/LaudaHomCategory/Sanity.lean`.
-/

open CategoryTheory Bicategory

namespace KacMoody.Lauda

/-- The integer `n` as an object of the 2-category `U*`. -/
def UStar.ofInt (n : ℤ) : UStar :=
  (⟨PresentedBicategory.mk n⟩ : Translated Diagrams)

/-- The hom category `U*(n, m)` of the 2-category `U*` of Lauda for quantum `sl₂`, for integers
`n` and `m`: the category of the 1-morphisms of `U*` from `n` to `m` and of the 2-morphisms
between them, with the grading of its groups of morphisms and with the composition functors
`U*(n, m) × U*(m, l) → U*(n, l)`.

An object is a finite formal direct sum of shifted composites `x{s}`: here `x` is a word in `E`
and `F` that leads from `n` to `m`, so that `m = n + 2 (a - b)` for the number `a` of its
letters `E` and the number `b` of its letters `F`, and `s` is an integer, the grading shift.
A morphism between two such sums is a matrix of 2-morphisms of diagrams between the words of
the summands, that is of classes modulo the relations of `U*` of the `ℤ`-linear combinations
of the diagrams that are composed vertically and horizontally from the generators.

The group of the morphisms from `x` to `y` is graded, the direct sum of the subgroups of the
homogeneous morphisms of degree `s`: a matrix has degree `d` when its entry from a summand
`x{t}` to a summand `y{t'}` has degree `d + t - t'` as a 2-morphism of diagrams.  So an
identity has degree `0`; the identity 2-morphism of a word `x` is an isomorphism of degree
`s` from `x` to `x{s}` and one of degree `-s` from `x{s}` to `x`; and between composites
without shifts a dot has degree `2`, a crossing has degree `-2`, the cup `1_n ⇒ F E 1_n` and
the cap `F E 1_n ⇒ 1_n` have degree `n + 1`, and the cup `1_n ⇒ E F 1_n` and the cap
`E F 1_n ⇒ 1_n` have degree `1 - n`.  The composition of `U*` joins two words end to end and
adds their shifts, places two diagrams side by side, and adds degrees.

The category has a zero object, the empty sum, and direct sums, the formal ones with
injections and projections of degree zero, and the shifts `x{s}` are the translates of `x`:
it is a graded additive category with translation.

The value is the type of the objects bundled with its structure: the category, the abelian
groups of morphisms with biadditive composition, the grading of these groups
(`CategoryTheory.GradedPreadditive`) and, for every integer `l`, the composition functor
`U*(n, m) × U*(m, l) → U*(n, l)`, the horizontal composition of `U*`.  The instances
`KacMoody.Lauda.StarHom.category`, `KacMoody.Lauda.StarHom.preadditive` and
`KacMoody.Lauda.StarHom.gradedPreadditive` and the functors `KacMoody.Lauda.StarHom.comp`
are the components of this bundle.

The generating 2-morphisms are the dot on `E`, the crossing on `E E` and the four cups and
caps; the dot on `F` and the crossing on `F F` are their mates under the adjunctions.

See more: lauda-categorification-quantum-sl2 p.27
See more: lauda-categorification-quantum-sl2 p.28
See more: lauda-categorification-quantum-sl2 p.27
Convention: `U*` is the bicategory `KacMoody.Lauda.UStar`, graded by `KacMoody.Lauda.starGrading`; the value is its hom category from `n` to `m` with, for each `l`, the functor `U*(n, m) × U*(m, l) → U*(n, l)` of its horizontal composition: for `x` and `y` the word of `y` followed by that of `x`. -/
noncomputable def StarHom (n m : ℤ) : Bundled fun C : Type 1 =>
    (_ : Category.{0} C) ×' (_ : Preadditive C) ×' (_ : GradedPreadditive C) ×'
      ∀ l : ℤ, C × (UStar.ofInt m ⟶ UStar.ofInt l) ⥤ (UStar.ofInt n ⟶ UStar.ofInt l) :=
  ⟨UStar.ofInt n ⟶ UStar.ofInt m, inferInstance, inferInstance,
    { homDeg := fun x y s => starGrading.deg x y s
      isInternal := fun x y => starGrading.isInternal x y
      id_mem := fun x => starGrading.id_mem x
      comp_mem := fun hf hg => starGrading.comp_mem hf hg },
    fun l => Functor.uncurry.obj (precomposing (UStar.ofInt n) (UStar.ofInt m) (UStar.ofInt l))⟩

namespace StarHom

/-- The category structure of `U*(n, m)`: the objects are the 1-morphisms of `U*` from `n` to
`m`, the morphisms are the 2-morphisms of `U*`, composed vertically. -/
noncomputable instance category (n m : ℤ) : Category.{0} (StarHom n m) :=
  (StarHom n m).str.1

/-- The additive structure of `U*(n, m)`: the morphisms between two objects form an abelian
group and composition is biadditive. -/
noncomputable instance preadditive (n m : ℤ) : Preadditive (StarHom n m) :=
  (StarHom n m).str.2.1

/-- The grading of `U*(n, m)`: the subgroups of the homogeneous morphisms of each degree. -/
noncomputable instance gradedPreadditive (n m : ℤ) : GradedPreadditive (StarHom n m) :=
  (StarHom n m).str.2.2.1

/-- The composition functor `U*(n, n') × U*(n', n'') → U*(n, n'')`, the horizontal composition
of `U*`: the composite of two objects joins their words end to end and adds their shifts, and
the composite of two morphisms places their diagrams side by side. -/
noncomputable def comp (n n' n'' : ℤ) : StarHom n n' × StarHom n' n'' ⥤ StarHom n n'' :=
  (StarHom n n').str.2.2.2 n''

end StarHom

end KacMoody.Lauda
