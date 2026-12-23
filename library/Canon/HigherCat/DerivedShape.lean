import Canon.HigherCat.CechLocal
import Canon.HigherCat.HomotopyColimit
import Canon.Lemmas.HigherCat.BorelDerived
import Canon.Lemmas.HigherCat.CechLocalShape

/-!
# The left derived shape functor

The shape functor `B∫` is the left adjoint of the functor `Δ` that sends a simplicial set with an
action of the simplicial group of `GL(d, ℝ)` to the constant presheaf on cartesian spaces. Its
total left derived functor `LB∫` goes from the homotopy category of these presheaves with the
Čech-local structure to the homotopy category of simplicial sets with an action. It exists: the
Borel homotopy colimit, which is the shape of a resolution by an objectwise weak equivalence,
inverts the Čech-local weak equivalences by the nerve theorem for good open covers.

## Main definitions

* `CartesianSpace.leftDerivedShape d`: the left derived shape functor `LB∫` for `GL(d, ℝ)`.
-/

open CategoryTheory MonoidalCategory Opposite Limits

noncomputable section

namespace CartesianSpace

variable (G : SSet.{0}) [GrpObj G]

/-- The shape functor has a left derived functor at the Čech-local weak equivalences. -/
theorem hasLeftDerivedFunctor_shape
    [(Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} G ⥤ _).IsRightAdjoint] :
    ((Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} G ⥤ _).leftAdjoint ⋙
      (MorphismProperty.inverseImage (fun _ _ f => HigherCat.IsWeakEquivalence f)
        (Mod.forget G)).Q).HasLeftDerivedFunctor (cechWeakEquivalences G) := by
  let V : MorphismProperty (Mod SSet.{0} G) :=
    MorphismProperty.inverseImage (fun _ _ f => HigherCat.IsWeakEquivalence f) (Mod.forget G)
  have key : ∃ (LB : (cechWeakEquivalences G).Localization ⥤ V.Localization)
      (e : (cechWeakEquivalences G).Q ⋙ LB ≅
        HigherCat.borelHomotopyColimit CartesianSpaceᵒᵖ G ⋙ V.Q)
      (τ : HigherCat.borelHomotopyColimit CartesianSpaceᵒᵖ G ⟶
        (Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} G ⥤ _).leftAdjoint),
      LB.IsLeftDerivedFunctor (e.hom ≫ Functor.whiskerRight τ V.Q)
        (cechWeakEquivalences G) := HigherCat.borelHomotopyColimit.exists_isLeftDerivedFunctor G
    (fun _ _ φ => cechWeakEquivalences_of_objectwise φ)
    (fun _ _ _ hφ => isWeakEquivalence_borelHomotopyColimit_map_of_cech hφ)
    (Adjunction.ofIsRightAdjoint (Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} G ⥤ _))
  obtain ⟨LB, e, τ, h⟩ := key
  exact Functor.HasLeftDerivedFunctor.mk' LB (L := (cechWeakEquivalences G).Q)
    (e.hom ≫ Functor.whiskerRight τ V.Q)

/-- The left derived shape functor `LB∫` for the general linear group `GL(d, ℝ)`: the total left
derived functor of the shape functor `B∫`, the left adjoint of the functor `Δ` that sends a
simplicial set with an action of the simplicial group of `GL(d, ℝ)` to the constant presheaf on
cartesian spaces. It goes from the homotopy category of presheaves on cartesian spaces with
values in simplicial sets with an action of this group, localised at the Čech-local weak
equivalences, to the homotopy category of simplicial sets with an action, localised at the
equivariant maps that are weak homotopy equivalences.

See more: grady-pavlov-geometric-cobordism-hypothesis p.31
See more: grady-pavlov-geometric-cobordism-hypothesis p.31
Convention: the group is the singular simplicial group on extended simplices; an equivariant map is a weak equivalence when it is one of underlying simplicial sets; homotopy categories are localisations at the weak equivalences, and the derived functor is the right Kan extension along the localisation functor.-/
def leftDerivedShape (d : ℕ) :
    (cechWeakEquivalences (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
      (Matrix.GeneralLinearGroup (Fin d) ℝ))).Localization ⥤
    (MorphismProperty.inverseImage (fun _ _ f => HigherCat.IsWeakEquivalence f)
      (Mod.forget (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
        (Matrix.GeneralLinearGroup (Fin d) ℝ)))).Localization :=
  let G := ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
    (Matrix.GeneralLinearGroup (Fin d) ℝ)
  have := HigherCat.borelHomotopyColimit.isRightAdjoint_const (J := CartesianSpaceᵒᵖ) G
  have := hasLeftDerivedFunctor_shape G
  let V : MorphismProperty (Mod SSet.{0} G) :=
    MorphismProperty.inverseImage (fun _ _ f => HigherCat.IsWeakEquivalence f) (Mod.forget G)
  ((Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} G ⥤ _).leftAdjoint ⋙
      V.Q).totalLeftDerived
    (cechWeakEquivalences G).Q (cechWeakEquivalences G)

end CartesianSpace
