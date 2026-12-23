import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan.Fibration
import Canon.Models.TerminalSimplicialCategory
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

open CategoryTheory MonoidalCategory HomotopicalAlgebra SimplicialCategory
open TerminalSimplicialCategory

universe u

namespace DwyerKanFibrationSanity

open SSet.modelCategoryQuillen in
/-- The printed description of the fibrant objects: `C → C[∆⁰]` is a fibration of simplicial
categories iff every mapping space of `C` is a Kan complex. Clause (i) holds for any `C`: the
homotopy category of the target has one object and one morphism. -/
theorem isDwyerKanFibration_toPt_iff (C : Type u) [EnrichedCategory SSet.{0} C] :
    (toPt C).IsDwyerKanFibration ↔ ∀ X Y : C, SSet.KanComplex (X ⟶[SSet.{0}] Y) := by
  constructor
  · intro h X Y
    exact (isFibrant_iff_of_isTerminal ((toPt C).map X Y)
      CartesianMonoidalCategory.isTerminalTensorUnit).2 (h.fibration X Y)
  · intro h
    refine ⟨fun a b e => ⟨a, Iso.refl a, rfl, ?_⟩, fun X Y => ?_⟩
    · obtain ⟨x, hx⟩ := SSet.π₀.mk_surjective (X := 𝟙_ SSet.{0})
        ((toPt C).homotopyCategoryMap.map (Iso.refl a).hom ≫ eqToHom rfl)
      obtain ⟨y, hy⟩ := SSet.π₀.mk_surjective (X := 𝟙_ SSet.{0}) e.hom
      have hxy : x = y := SSet.yonedaEquiv.symm.injective
        (CartesianMonoidalCategory.toUnit_unique _ _)
      exact hx.symm.trans ((congrArg SSet.π₀.mk hxy).trans hy)
    · exact (isFibrant_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).1 (h X Y)

/-- The simplicial category of Kan complexes is fibrant: its mapping spaces `Map(X, Y)` are the
internal homs `Y^X` of Kan complexes, which are Kan complexes. -/
theorem isDwyerKanFibration_toPt_kanComplexes :
    (toPt (ObjectProperty.FullSubcategory (SSet.KanComplex : ObjectProperty SSet.{0})))
      |>.IsDwyerKanFibration :=
  (isDwyerKanFibration_toPt_iff _).2 fun _ Y => by
    have := Y.property
    show SSet.KanComplex ((ihom _).obj Y.obj)
    infer_instance

open SSet.modelCategoryQuillen in
/-- Identities are fibrations of simplicial categories: `π₀` of the identity lifts an isomorphism
to itself, and identities of simplicial sets are Kan fibrations. -/
theorem isDwyerKanFibration_id (C : Type u) [EnrichedCategory SSet.{0} C] :
    (EnrichedFunctor.id SSet.{0} C).IsDwyerKanFibration := by
  refine ⟨fun a b e => ⟨b, e, rfl, ?_⟩, fun X Y => ?_⟩
  · obtain ⟨x, hx⟩ := SSet.π₀.mk_surjective
      (X := ((show C from a) ⟶[SSet.{0}] (show C from b))) e.hom
    rw [← hx]
    exact (Category.comp_id _).trans rfl
  · show Fibration (𝟙 _)
    infer_instance

end DwyerKanFibrationSanity
