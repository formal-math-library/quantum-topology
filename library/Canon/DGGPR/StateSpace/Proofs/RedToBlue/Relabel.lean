import Canon.Lemmas.DGGPR.Bichrome.Labels
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Recolour
import Canon.Lemmas.TensorCat.FamilyTwist

/-!
# Families read at other labels carry diagrams along

Reading the families of objects of a ribbon category at other labels respects products, duals,
braidings and twists index by index.

## Main definitions

* `DGGPR.relabelBraided`: reading families at other labels is a braided functor.

## Main results

* `DGGPR.isRecolouring_relabel`: reading families at other labels is a recolouring.
-/

open CategoryTheory MonoidalCategory
open LatticeConjectures.Skein (IsRecolouring)

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {A B : Type u} (s : B → A)

/-- Reading families at other labels is a braided functor. -/
@[instance_reducible]
def relabelBraided : (relabel s : (Discrete A ⥤ C) ⥤ (Discrete B ⥤ C)).Braided :=
  { Functor.Monoidal.whiskeringLeft C (Discrete.functor fun b => Discrete.mk (s b)) with
    braided := fun _ _ => NatTrans.ext (funext fun _ =>
      (Category.id_comp _).trans (Category.comp_id _).symm) }

attribute [local instance] relabelBraided

/-- Reading families at other labels respects the structure of ribbon categories. -/
theorem isRecolouring_relabel (θ : 𝟭 C ≅ 𝟭 C) :
    IsRecolouring (relabel s : (Discrete A ⥤ C) ⥤ (Discrete B ⥤ C))
      (TensorCat.familyTwist fun _ => θ) (TensorCat.familyTwist fun _ => θ) := by
  have key : ∀ {G H G' H' : Discrete B ⥤ C} (f : G ⟶ H) (g : G' ⟶ H'), G = G' → H = H' →
      (∀ b, f.app b ≍ g.app b) → f ≍ g := by
    rintro G H _ _ f g rfl rfl h
    exact heq_of_eq (NatTrans.ext (funext fun b => eq_of_heq (h b)))
  have hs := isStrictOnObjects_relabel (C := C) s
  exact
    { isStrictOnObjects_relabel s with
      map_ε := HEq.rfl
      map_μ := fun _ _ => HEq.rfl
      map_coevaluation := fun X => key _ _ rfl
        (congrArg ((relabel s).obj X ⊗ ·) (hs.obj_dual X)) fun _ => HEq.rfl
      map_evaluation := fun X => key _ _
        (congrArg (· ⊗ (relabel s).obj X) (hs.obj_dual X)) rfl fun _ => HEq.rfl
      map_twist := fun _ => rfl }

end DGGPR
