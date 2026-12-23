import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointColimit
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointFamilies
import Canon.Lemmas.InfinityCat.ConstantDiagramColimit
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Colimits of small diagrams of points

A small simplicial set is, up to weak equivalence, the space of points of a Kan complex, so it has
a family of points which is a colimit cocone.  By uniqueness of colimits every family of points on
it which is a colimit cocone is a weak equivalence onto the mapping space: a space is the colimit
of a constant diagram at the point only on shapes of its homotopy type.

See more: Lurie, *Higher topos theory*, Corollary 4.4.4.9.

## Main results

* `InfinityCat.isWeakEquivalence_of_isColimitCocone_points`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet

namespace InfinityCat

/-- In the spaces a family of points on a small simplicial set which is a colimit cocone is a weak
equivalence onto the mapping space. -/
theorem isWeakEquivalence_of_isColimitCocone_points {M : SSet.{u + 1}}
    [∀ m, Small.{u} (M.obj m)] {z : kanComplexNerve.{u} _⦋0⦌}
    {θ : M ⟶ SSet.mapSpace kanComplexNerve.{u} kanComplexNerve.point z}
    (hθ : IsColimitCocone (MapSpace.family θ) z) : HigherCat.IsWeakEquivalence θ := by
  have : kanComplexNerve.{u}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨M₀, ⟨e⟩⟩ := Ulift.exists_iso.{u + 1} M
  obtain ⟨R, η, hR, hη⟩ := HigherCat.exists_functor_anodyneExtensions_kanComplex.{u}
  -- a small Kan replacement
  let M' := uliftFunctor.{u + 1}.obj (R.obj M₀)
  have : SSet.KanComplex M' := (Ulift.kanComplex_iff _).2 (hR M₀)
  have : ∀ m, Small.{u} (M'.obj m) := fun m => (Ulift.small_obj_iff _ m).2 inferInstance
  obtain ⟨y, θ', hθ', -⟩ := exists_weakEquivalence_pointFamily M'
  let χ : M ⟶ SSet.mapSpace kanComplexNerve.{u} kanComplexNerve.point y :=
    e.inv ≫ uliftFunctor.{u + 1}.map (η.app M₀) ≫ θ'
  have hχ : HigherCat.IsWeakEquivalence χ :=
    (HigherCat.isWeakEquivalence_of_isIso _).comp
      ((HigherCat.IsWeakEquivalence.of_anodyneExtensions
        (Ulift.anodyneExtensions_map (hη M₀))).comp hθ')
  exact isWeakEquivalence_of_isColimitCocone_family hθ
    (isColimitCocone_iff_isColimitCylinder.2
      (isColimitCylinder_of_isWeakEquivalence_points _ _ χ rfl hχ)) hχ

end InfinityCat
