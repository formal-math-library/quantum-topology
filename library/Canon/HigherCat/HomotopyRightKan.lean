import Canon.HigherCat.Core
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.Discrete

/-!
# Homotopy right Kan extensions of diagrams of simplicial sets

For a functor `f : C ⥤ D` of small categories, a natural transformation from the restriction of a
presheaf of simplicial sets on `D` to one on `C` may exhibit the first as the homotopy right Kan
extension of the second.  The derived right Kan extension is computed by homotopy coherent
transformations out of the representable presheaves restricted to `C`.

## Main definitions

* `HigherCat.IsHomotopyRightKanExtension f η`: `η` exhibits its source as the homotopy right Kan
  extension of its target along `f`.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace HigherCat

variable {C D : Type} [SmallCategory C] [SmallCategory D]

/-- A natural transformation `η : f.op ⋙ G ⟶ F` exhibits `G` as the homotopy right Kan extension
of `F` along `f`.  This says that for some levelwise weak equivalence from `F` to an injectively
fibrant diagram `F'` the map `G ⟶ f_* F ⟶ f_* F'` is a levelwise weak equivalence
(`HigherCat.isHomotopyRightKanExtension_iff_ran`).

It is defined by coherent transformations: for some levelwise weak equivalence `w` from `F` to a
diagram `F'` of Kan complexes and for every object `d` of `D`, a weak equivalence is given by
restricting the coherent transformations from the presheaf represented by `d` to `G` along `f` and
composing them with `η` and `w`.  The source of this map is the value of `G` at `d`, by the coherent
Yoneda lemma, and its target is the value at `d` of the derived right Kan extension of `F`.

See more: lurie-htt p.851
See more: lurie-htt p.852
Convention: A is simplicial sets and f.op is the source's f; coherent transformations into levelwise Kan complexes compute f_* of an injectively fibrant replacement, so F' is asked only to be levelwise Kan. -/
def IsHomotopyRightKanExtension (f : C ⥤ D) {G : Dᵒᵖ ⥤ SSet.{0}} {F : Cᵒᵖ ⥤ SSet.{0}}
    (η : f.op ⋙ G ⟶ F) : Prop :=
  ∃ (F' : Cᵒᵖ ⥤ SSet.{0}) (w : F ⟶ F'),
    (∀ c, SSet.KanComplex (F'.obj c)) ∧ (∀ c, IsWeakEquivalence (w.app c)) ∧
      ∀ d : D, IsWeakEquivalence
        (coherentNat.reindex f.op (yoneda.obj d ⋙ SimplicialObject.const Type) G ≫
          coherentNat.postcomp _ (η ≫ w))

end HigherCat

end
