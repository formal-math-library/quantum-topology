import Canon.ClassicalLanglands.DModule.Duality
import Canon.ClassicalLanglands.DModule.InverseImage

/-!
# Inverse image conjugated by duality

For a map `f : X ⟶ Y` of smooth schemes the functor `f^*` on complexes of D-modules is
`D_X f^! D_Y`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The inverse image `f^* = D_X ∘ f^! ∘ D_Y` along a map `f : X ⟶ Y` of smooth schemes. It is not
the derived inverse image of O-modules `Lf^*`, of which `f^!` is a shift. A standard treatment has smooth
algebraic varieties over the complex numbers; here `X` and `Y` are smooth over any field of
characteristic zero and need not be separated, nor `Y` quasi-compact.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Etingof, Introduction to algebraic D-modules, §3.7
Convention: the functor is defined on all complexes; it has the usual meaning on complexes with holonomic cohomology, and `X` is quasi-compact as for `f^!`. -/
def starPullback (f : X ⟶ Y) [QuasiCompact X.hom] :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  (duality Y).rightOp ⋙ (shriekPullback f).op ⋙ duality X

end ClassicalLanglands
