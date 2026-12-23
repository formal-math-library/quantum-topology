/-
Pivotal functors through left duals, and through right duals between the monoidal opposites.
-/
import Canon.Lemmas.SharedLemmasB.PivotalOpposite
import Canon.Lemmas.TensorCat.PivotalFunctorDual

/-!
# Pivotal functors between monoidal opposites

A monoidal functor gives a monoidal functor between the monoidal opposites. The first is pivotal for
left duals exactly when the second is pivotal for right duals.

## Main results

* `ComplementaryLemmas.PivotalFunctor.mopMap`: the functor between the monoidal opposites.
* `ComplementaryLemmas.PivotalFunctor.isPivotalFunctor_mopMap_iff`.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace ComplementaryLemmas.PivotalFunctor

open CategoryTheory MonoidalCategory MonoidalOpposite SharedLemmasB TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D)

/-- A functor, between the monoidal opposites. -/
abbrev mopMap : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ :=
  unmopFunctor C ⋙ F ⋙ mopFunctor D

/-- A monoidal functor is monoidal between the monoidal opposites. -/
@[instance_reducible]
def mopMapMonoidal [F.Monoidal] : (mopMap F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso F).mop
      μIso X Y := (Functor.Monoidal.μIso F (unmop Y) (unmop X)).mop
      μIso_hom_natural_left f X' := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.μ_natural_right F (unmop X') f.unmop)
      μIso_hom_natural_right X' f := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.μ_natural_left F f.unmop (unmop X'))
      associativity X Y Z := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.associativity_inv F (unmop Z) (unmop Y) (unmop X))
      left_unitality X := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.right_unitality F (unmop X))
      right_unitality X := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.left_unitality F (unmop X)) }

attribute [local instance] mopMapMonoidal PivotalOpposite.rightRigid PivotalOpposite.pivotal

variable [F.Monoidal] [LeftRigidCategory C] [PivotalCategory C] [LeftRigidCategory D]
  [PivotalCategory D]

/-- A monoidal functor is pivotal for left duals exactly when it is pivotal for right duals between
the monoidal opposites. -/
theorem isPivotalFunctor_mopMap_iff : IsPivotalFunctor (mopMap F) ↔ F.IsPivotal := by
  rw [isPivotalFunctor_iff]
  constructor
  · intro h A
    exact congrArg Quiver.Hom.unmop (h (mop A))
  · intro h X
    exact Quiver.Hom.unmop_inj (h (unmop X))

end ComplementaryLemmas.PivotalFunctor
