/-
Compact objects among the ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Continuous
import Canon.Lemmas.FurtherTheory.AlgTwoRex

/-!
# Compact filtered diagrams

* `CategoryTheory.IndDiagram.isFinitelyPresentable_map₂_obj`: a functor of two variables, applied to
  diagrams, preserves compact objects.
-/

universe u

namespace CategoryTheory.IndDiagram

open HigherFusion.IsInvertibleBraidedCategory

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {M : Type (u + 1)} [Category.{u} M] {N : Type (u + 1)} [Category.{u} N]
variable {P : Type (u + 1)} [Category.{u} P]

/-- A functor of two variables, applied to two compact diagrams, gives a compact diagram. -/
theorem isFinitelyPresentable_map₂_obj (T : M ⥤ N ⥤ P) {X : IndDiagram M} {Y : IndDiagram N}
    (hX : IsFinitelyPresentable.{u} X) (hY : IsFinitelyPresentable.{u} Y) :
    IsFinitelyPresentable.{u} (((map₂ T).obj X).obj Y) := by
  obtain ⟨m, ⟨r⟩⟩ := exists_retract isIndCompletion_embed X
  obtain ⟨n, ⟨s⟩⟩ := exists_retract isIndCompletion_embed Y
  have : IsCardinalPresentable (embed.obj ((T.obj m).obj n)) Cardinal.aleph0.{u} :=
    isIndCompletion_embed.isFinitelyPresentable_obj _
  let e : embed.obj ((T.obj m).obj n) ≅ ((map₂ T).obj (embed.obj m)).obj (embed.obj n) :=
    ((compEmbedIso T).app m).app n
  have := isCardinalPresentable_of_iso e Cardinal.aleph0.{u}
  exact ((r.map ((map₂ T).flip.obj Y)).trans
    (s.map ((map₂ T).obj (embed.obj m)))).isCardinalPresentable Cardinal.aleph0.{u}

end CategoryTheory.IndDiagram
