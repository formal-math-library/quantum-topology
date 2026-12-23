import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve

/-!
# The point as a reflection of a category with a terminal object

The map from the nerve of a category to the point has a right adjoint, in the 2-category of
quasicategories, if the category has a terminal object.  The unit of this adjunction is invertible
only if all objects are terminal.
-/

universe u

open CategoryTheory Limits SSet InfinityCat

namespace ComplementaryLemmas.TerminalPoint

variable (C : Type u) [SmallCategory C] [HasTerminal C]

/-- The functor from the point to a category with the terminal object as value. -/
noncomputable def terminalPoint : PUnit.{u + 1} ⥤ C := (Functor.const _).obj (⊤_ C)

/-- The functor to the point is left adjoint to the terminal object. -/
noncomputable def terminalAdjunction : (Functor.const C).obj PUnit.unit ⊣ terminalPoint C :=
  .mkOfUnitCounit
    { unit :=
        { app X := terminal.from X
          naturality _ _ _ := terminalIsTerminal.hom_ext _ _ }
      counit := { app _ := 𝟙 _ }
      left_triangle := rfl
      right_triangle := by
        ext
        exact terminalIsTerminal.hom_ext _ _ }

/-- For a category with a terminal object, the map from its nerve to the point is left adjoint to
the terminal object, as a map of quasicategories. -/
theorem nonempty_adjunction : Nonempty (Bicategory.Adjunction
    (nerveQCatMap ((Functor.const C).obj PUnit.unit)) (nerveQCatMap (terminalPoint C))) :=
  (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1
    ⟨OrdinaryMonads.nerveQCatAdjunction (terminalAdjunction C)⟩

end ComplementaryLemmas.TerminalPoint
