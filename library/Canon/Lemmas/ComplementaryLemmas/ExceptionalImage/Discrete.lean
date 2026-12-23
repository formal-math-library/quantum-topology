import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.FiniteCover
import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheaf

/-!
# The exceptional inverse image on a finite discrete space

Let `a` be the map from a finite discrete space to the point. The exceptional inverse image along
`a` exists. It is the inverse image, so it takes a module to the constant sheaf.

## Main results

* `ComplementaryLemmas.exceptionalInverseImageOfDiscrete`
* `ComplementaryLemmas.nonempty_functor_obj_iso_constantSheaf`
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf MicrolocalSheaf

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [Ring R] {X : TopCat.{u}} [Finite X] [DiscreteTopology X]
  (a : X ⟶ TopCat.of PUnit.{u + 1}) [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} ((TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} R))]

variable (R) in
/-- The exceptional inverse image along the map from a finite discrete space to the point exists. -/
def exceptionalInverseImageOfDiscrete : ExceptionalInverseImage R a :=
  let e := Finite.equivFin X
  let i (j : Fin (Nat.card X)) : TopCat.of PUnit.{u + 1} ⟶ X :=
    TopCat.ofHom ⟨fun _ ↦ e.symm j, continuous_const⟩
  exceptionalInverseImageOfSheets (i := i)
    (fun _ ↦ ⟨.of_subsingleton _, isClosed_discrete _⟩)
    (fun x ↦ ⟨e x, ⟨PUnit.unit, e.symm_apply_apply x⟩, fun _ ⟨_, hj⟩ ↦
      (e.symm_apply_eq.1 hj).symm ▸ rfl⟩) fun _ ↦ rfl

/-- Let `a` be the map from a finite discrete space to the point. Then `a^! M` is the constant
sheaf. -/
theorem nonempty_functor_obj_iso_constantSheaf (E : ExceptionalInverseImage R a)
    (M : ModuleCat.{u} R) : Nonempty (E.functor.obj
      ((DerivedCategory.singleFunctor _ 0).obj (constantSheafObj R (TopCat.of PUnit.{u + 1}) M)) ≅
        (DerivedCategory.singleFunctor _ 0).obj (constantSheafObj R X M)) := by
  obtain ⟨e⟩ := nonempty_exceptionalInverseImage_iso E (exceptionalInverseImageOfDiscrete R a)
  exact ⟨e.app _ ≪≫ derivedInverseImageConstantIso R a M⟩

end ComplementaryLemmas
