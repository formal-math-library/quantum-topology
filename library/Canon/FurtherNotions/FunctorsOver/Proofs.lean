import Canon.Lemmas.ComparisonTheorems.EquivalentOver.Relative
import Canon.FurtherNotions.FunctorsOver.Statements

/-!
# Equivalences between maps over a base are recognised on components: proof

The criterion is proved in `Canon.Lemmas.ComparisonTheorems.EquivalentOver` for the fibre of an inner
fibration as a subcomplex; here it is carried over to the fibre as a pullback.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace ComparisonTheorems.EquivalentOver

variable {C D S : SSet.{u}} {p : C ⟶ S} {q : D ⟶ S}

/-- The component at a vertex is invertible exactly when the value there is. -/
theorem isInvertibleEdge_component_iff (h : (Export.liftSpace p q) _⦋1⦌) (k : C _⦋0⦌) :
    (SSet.fiber q (p.app _ k)).IsInvertibleEdge (component h k) ↔
      (InfinityCat.fibre q (p.app _ k) : SSet.{u}).IsInvertibleEdge ((valueAt p q k).app _ h) := by
  have he : (fiberIso q _).hom.app _ (component h k) = (valueAt p q k).app _ h := Subtype.ext (by
    refine Eq.trans (b := (pullback.fst _ _ : SSet.fiber q _ ⟶ D).app _ (component h k)) rfl
      (Eq.trans ?_ (valueAt_app k h).symm)
    rw [component, ← SSet.yonedaEquiv_comp, pullback.lift_fst])
  refine ⟨fun hk => he ▸ InfinityCat.LocalizationExistence.isInvertibleEdge_app _ hk, fun hk => ?_⟩
  rw [← he] at hk
  simpa using InfinityCat.LocalizationExistence.isInvertibleEdge_app (fiberIso q _).inv hk

/-- The maps over the base of an inner fibration form an infinity-category whose equivalences are
recognised on components.

Route: the source states both forms of the relation side by side, without proof. That `Fun_S(C, D)`
is an infinity-category is its Corollary 2.3.2.5, here `FurtherTheory.quasicategory_mapOver`. An
equivalence has invertible components because evaluation at a vertex is a map of simplicial sets.
Conversely a transformation with invertible components has a left inverse by
`exists_prism_of_invertible`, and so has that inverse (`isInvertibleEdge_mapOver_iff`). The prism is
built over the simplices of `C`, one at a time: there the pullback of `q` is an inner fibration of
infinity-categories, for which equivalences are coCartesian (Proposition 2.4.1.5, here
`InfinityCat.isCoCartesianEdge_of_isInvertibleEdge`) and invertibility in a functor category is
known to be pointwise (`InfinityCat.isInvertibleEdge_curry_of_components`). The last clause is the
second form of the relation, `areEquivalentOver_iff_exists_transformation`, with nothing held
fixed. -/
theorem areEquivalentOver_iff_areNaturallyEquivalentOver_proved {C D S : SSet.{u}} (p : C ⟶ S)
    (q : D ⟶ S) [SSet.InnerFibration q] :
    ∃ (_ : SSet.Quasicategory (Export.liftSpace p q))
      (_ : ∀ s : S _⦋0⦌, SSet.Quasicategory (SSet.fiber q s)),
      (∀ {F G : (Export.liftSpace p q) _⦋0⦌} (h : SSet.Edge F G),
        (h.IsEquivalence ↔ ∃ g l : SSet.Edge G F,
          Nonempty (h.CompStruct g (.id F)) ∧ Nonempty (l.CompStruct h (.id G))) ∧
        (h.IsEquivalence ↔ ∀ k : C _⦋0⦌, (SSet.Edge.mk' (component h.edge k)).IsEquivalence)) ∧
      ∀ F G : C ⟶ D, F ≫ q = p → G ≫ q = p →
        (AreEquivalentOver (⊥ : C.Subcomplex).ι q F G ↔
          InfinityCat.AreNaturallyEquivalentOver q F G) := by
  have hC : SSet.Quasicategory (Export.liftSpace p q) := FurtherTheory.quasicategory_mapOver p q
  have hf : ∀ s : S _⦋0⦌, SSet.Quasicategory (SSet.fiber q s) := fun s =>
    (SSet.fiberQCat q s).property
  have hi : ∀ {F G : (Export.liftSpace p q) _⦋0⦌} (h : SSet.Edge F G),
      h.IsEquivalence ↔ InfinityCat.IsInvertibleEdge h := fun h =>
    (SSet.isInvertibleEdge_iff_isIso_homMk h).symm.trans
      (InfinityCat.isInvertibleEdge_iff_edge h).symm
  refine ⟨hC, hf, fun h => ⟨hi h, ?_⟩, fun F G _ _ => areEquivalentOver_bot_iff⟩
  refine (SSet.isInvertibleEdge_iff_isIso_homMk h).symm.trans
    ((isInvertibleEdge_mapOver_iff h).trans (forall_congr' fun k => ?_))
  exact (isInvertibleEdge_component_iff h.edge k).symm.trans
    (SSet.isInvertibleEdge_iff_isIso_homMk (SSet.Edge.mk' (component h.edge k)))

end ComparisonTheorems.EquivalentOver
