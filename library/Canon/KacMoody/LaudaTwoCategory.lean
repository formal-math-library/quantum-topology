/-
The 2-category `U` of Lauda for quantum `sl₂`: the 2-morphisms of degree zero of `U*`.
-/
import Canon.KacMoody.DividedPower.RankOne
import Canon.Lemmas.Bicategory.DegreeZero
import Canon.Lemmas.Bicategory.LocalMatGraded

/-!
# The 2-categories `U*` and `U` of Lauda for quantum `sl₂`

Lauda's categorification of quantum `sl₂` is a 2-category `U*` given by generators and
relations in a calculus of string diagrams.  Its objects are the integers, its 1-morphisms are
the finite formal direct sums of composites of `E` and `F` with grading shifts, and its
2-morphisms form graded abelian groups.  The 2-category `U` has the objects and the
1-morphisms of `U*` and only the 2-morphisms of degree zero.

* `KacMoody.Lauda.Diagrams`: the diagrams, the 2-category `KacMoody.U` over `ℤ` for `sl₂`;
  `KacMoody.Lauda.diagramsGrading`, its grading.
* `KacMoody.Lauda.UStar`, `KacMoody.Lauda.starGrading`: the graded 2-category `U*`.
* `KacMoody.Lauda.U`: the 2-category `U`.

The tests are in `Canon/KacMoody/LaudaTwoCategory/Sanity.lean`.
-/

open CategoryTheory Bicategory

namespace KacMoody.Lauda

/-- The 2-category of the string diagrams of Lauda for quantum `sl₂`, before grading shifts
and direct sums are adjoined: the 2-category `KacMoody.U` over the integers for one colour,
the weights `ℤ`, the simple root `2`, the identity as the pairing with the simple coroot, and
bubbles of degree zero equal to `1`.  Its objects are the integers `n`, its 1-morphisms from
`n` to `m` are the words in `E` and `F` leading from `n` to `m`, where `E` raises the weight
by `2` and `F` lowers it by `2`, and its 2-morphisms are the classes of the `ℤ`-linear
combinations of diagrams modulo the relations. -/
abbrev Diagrams : Type :=
  KacMoody.U ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)

/-- The grading of the diagrams: a dot has degree `2`, a crossing has degree `-2`, and the
cups and caps in a region `n` have degrees `1 + n` and `1 - n`. -/
@[instance_reducible]
noncomputable def diagramsGrading : Grading Diagrams :=
  U.grading ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) sl2CartanDatum
    (fun _ _ => rfl) (fun _ => rfl) fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The objects of the 2-category `U*` of Lauda for quantum `sl₂`, a type that carries the
2-category: its objects are the integers, a 1-morphism from `n` to `m` is a finite family of
pairs `x{s}` of a word `x` in `E` and `F` leading from `n` to `m` and an integer `s`, the
formal direct sum of the shifted composites `x{s}`, and a 2-morphism is a matrix of
2-morphisms of diagrams between the words. -/
abbrev UStar : Type :=
  LocalMatObj (Translated Diagrams)

/-- The grading of `U*`: a diagram of degree `d` from `x` to `y`, read between the shifted
composites `x{t}` and `y{t'}`, has degree `d - t + t'`, and a matrix between formal direct sums is
homogeneous of some degree when all its entries have that degree.  So, as for Lauda, the identity
of `x` has degree `s` from `x` to `x{s}` and degree `-s` from `x{s}` to `x`. -/
@[instance_reducible]
noncomputable def starGrading : Grading UStar :=
  LocalMat.grading (G := Translated.grading (G := diagramsGrading))

/-- The 2-category `U` of Lauda for quantum `sl₂`: the sub-2-category of `U*` with the objects
of `U*`, the 1-morphisms of `U*` and the 2-morphisms of `U*` of degree zero, those that
preserve the degree.  Here `U*` is the 2-category given by generators and relations in the
graded calculus of string diagrams: its objects are the integers `n`; its 1-morphisms from
`n` to `m` are the formal direct sums of the shifted composites `x{s}`, for the words `x` in
`E` and `F` leading from `n` to `m` and the integers `s`; its 2-morphisms between two such
sums are the matrices of classes of `ℤ`-linear combinations of diagrams, and they form a
graded abelian group (`KacMoody.Lauda.starGrading`).  So for any two 1-morphisms `x`, `y` the
2-morphisms from `x` to `y` of `U` are the homogeneous 2-morphisms of degree zero of `U*`.  As
the identity is a map of degree `s` from `x` to `x{s}`, a diagram of degree `d` is a 2-morphism
of `U` from `x{s}` to `y{s - d}`: a bubble of degree `2k` is one from `1_n{s}` to `1_n{s - 2k}`.

The value is the type of the objects bundled with its structure: the 2-category, the abelian
groups of 2-morphisms with biadditive vertical composition, and the additivity of horizontal
composition in each variable.  The instances `KacMoody.Lauda.U.bicategory`,
`KacMoody.Lauda.U.homPreadditive` and `KacMoody.Lauda.U.locallyPreadditive` are the components
of this bundle.

See more: lauda-categorification-quantum-sl2 p.38
See more: lauda-categorification-quantum-sl2 p.38
Convention: `U*` is `Mat_` of the shifts of `KacMoody.U` over `ℤ` for `sl₂` (weights `ℤ`, root `2`, degree-zero bubbles `1`), composed diagrammatically; `x → x{s}` by the identity has degree `s` (Lauda §5.2), so a diagram of degree `d` is a degree-zero map `x{s} → y{s - d}`, like the bubbles of p.40. -/
noncomputable def U : Bundled fun C : Type => (_ : Bicategory.{0, 1} C) ×'
    (_ : ∀ a b : C, Preadditive (a ⟶ b)) ×' LocallyPreadditive C :=
  ⟨DegreeZero starGrading, DegreeZero.bicategory starGrading,
    DegreeZero.instPreadditiveHom starGrading, DegreeZero.instLocallyPreadditive starGrading⟩

namespace U

/-- The 2-category structure of `U`: the objects and the 1-morphisms are those of `U*`, the
2-morphisms are the 2-morphisms of degree zero of `U*`, and identities, compositions and the
associativity and unit constraints are those of `U*`. -/
noncomputable instance bicategory : Bicategory.{0, 1} U :=
  U.str.1

/-- The additive structure of `U`: the 2-morphisms between two 1-morphisms of `U` form an
abelian group and vertical composition is biadditive. -/
noncomputable instance homPreadditive (a b : U) : Preadditive (a ⟶ b) :=
  U.str.2.1 a b

/-- Horizontal composition in `U` is additive in each variable. -/
instance locallyPreadditive : LocallyPreadditive U :=
  U.str.2.2

end U

end KacMoody.Lauda
