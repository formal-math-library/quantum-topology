import Canon.ClassicalLanglands.DModule.BaseChange
import Canon.ClassicalLanglands.DModule.DerivedTensorProduct
import Canon.ClassicalLanglands.DModule.ExceptionalDirectImage
import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.ClassicalLanglands.DModule.StarPullback
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The six operations on holonomic D-modules

Inverse and direct images, duality and the tensor product preserve bounded complexes with holonomic
cohomology, with the adjunctions, the comparison for proper maps and base change.
-/

universe w u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry

/-- Over an algebraically closed field `k` of characteristic zero let every scheme be smooth,
separated and of finite type, and let `Hol(Y)` be the bounded complexes of left `D_Y`-modules with
holonomic cohomology.

* The dual of an object of `Hol(Y)` and the derived tensor product over `O` of two are in
  `Hol(Y)`, and `D ∘ D ≅ id` on `Hol(Y)`.
* For every `f : Y ⟶ Y'` the functors `f^!`, `f_*`, `f_! = D f_* D` and `f^* = D f^! D` preserve
  `Hol`, and on `Hol` the functor `f_!` is left adjoint to `f^!` and `f^*` to `f_*`; if `f` is
  proper then `f_! ≅ f_*` on `Hol(Y)`.
* For a cartesian square with `f' : Z ⟶ Y''` and `g' : Z ⟶ Y` the base changes of `f : Y ⟶ Y'`
  and `g : Y'' ⟶ Y'` there is a base-change map `g^! f_* ⟶ f'_* g'^!` on `Hol(Y)`, and every
  such map is an isomorphism.

Catalogue: qt-thm-w-gl-holonomic-six-operations
First proved or stated (we believe): Bernstein (c. 1983), Algebraic theory of D-modules [lecture notes]; Kashiwara (1978), On the holonomic systems of linear differential equations II.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Etingof, Introduction to algebraic D-modules, 4.2; Chen, Geometric Representation Theory I,
Lecture 11, Fact 10.5; Mustaţă, D-modules and singularities, Theorem 6.51
Convention: adjunctions are those of the functors restricted to the full subcategories `Hol`; a base-change map of a square is given by the construction of HTT 1.7.3 through the graph of g, a closed immersion, followed by the projection. -/
theorem holonomic_six_operations {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    (∀ (Y : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] [IsSeparated Y.hom]
      [QuasiCompact Y.hom],
        (∀ M, holonomicComplexes Y M → holonomicComplexes Y ((duality Y).obj (.op M))) ∧
        (∀ M N, holonomicComplexes Y M → holonomicComplexes Y N →
          holonomicComplexes Y ((derivedTensorProduct Y).obj (M, N))) ∧
        Nonempty ((holonomicComplexes Y).ι ⋙ (duality Y).rightOp ⋙ duality Y ≅
          (holonomicComplexes Y).ι)) ∧
    (∀ (Y Y' : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] [IsSeparated Y.hom]
      [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom]
      (f : Y ⟶ Y'),
        (∃ (hpush : ∀ M, holonomicComplexes Y M → holonomicComplexes Y' ((directImage f).obj M))
          (hpull : ∀ N, holonomicComplexes Y' N → holonomicComplexes Y ((shriekPullback f).obj N))
          (hbang : ∀ M, holonomicComplexes Y M →
            holonomicComplexes Y' ((exceptionalDirectImage f).obj M))
          (hstar : ∀ N, holonomicComplexes Y' N →
            holonomicComplexes Y ((starPullback f).obj N)),
          Nonempty ((holonomicComplexes Y').lift
                ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f)
                (fun M => hbang M.obj M.property) ⊣
              (holonomicComplexes Y).lift ((holonomicComplexes Y').ι ⋙ shriekPullback f)
                (fun N => hpull N.obj N.property)) ∧
          Nonempty ((holonomicComplexes Y).lift ((holonomicComplexes Y').ι ⋙ starPullback f)
                (fun N => hstar N.obj N.property) ⊣
              (holonomicComplexes Y').lift ((holonomicComplexes Y).ι ⋙ directImage f)
                (fun M => hpush M.obj M.property))) ∧
        (IsProper f.left → Nonempty ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f ≅
          (holonomicComplexes Y).ι ⋙ directImage f))) ∧
    ∀ (Y Y' Y'' Z : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] [IsSeparated Y.hom]
      [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom]
      [Smooth Y''.hom] [IsSeparated Y''.hom] [QuasiCompact Y''.hom]
      [Smooth Z.hom] [IsSeparated Z.hom] [QuasiCompact Z.hom]
      (g' : Z ⟶ Y) (f' : Z ⟶ Y'') (f : Y ⟶ Y') (g : Y'' ⟶ Y'),
        IsPullback g'.left f'.left f.left g.left →
          (∃ e : (holonomicComplexes Y).ι ⋙ directImage f ⋙ shriekPullback g ⟶
              (holonomicComplexes Y).ι ⋙ shriekPullback g' ⋙ directImage f',
              IsBaseChangeMap g' f' f g e) ∧
            ∀ e, IsBaseChangeMap g' f' f g e → IsIso e := sorry

end ClassicalLanglands
