/-
Representations of a quotient group as representations of the group.
-/
import Canon.Lemmas.TensorCat.SubcategoryLift
import Mathlib.RepresentationTheory.FDRep

/-!
# Representations of a quotient group

For a normal subgroup `N` of a group `G` the representations of `G ⧸ N` are the representations of
`G` on which `N` acts as the identity, as tensor categories.

* `Checks.RepNilpotent.isTensorEquivalent_quotient`
-/

open CategoryTheory MonoidalCategory

namespace Checks.RepNilpotent

universe u

section Restriction

variable (V : Type*) [Category V] [MonoidalCategory V] {G H : Type*} [Monoid G] [Monoid H]
  (f : G →* H)

/-- Restriction of actions along a homomorphism is a monoidal functor, with identities as its
structure maps. -/
@[instance_reducible]
def resMonoidal : (Action.res V f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) fun g => by
        change (𝟙_ (Action V G)).ρ g ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙_ (Action V H)).ρ (f g)
        simp
      μIso := fun X Y => Action.mkIso (Iso.refl _) fun g => by
        change ((Action.res V f).obj X ⊗ (Action.res V f).obj Y).ρ g ≫ 𝟙 _ =
          𝟙 _ ≫ (X ⊗ Y).ρ (f g)
        rw [Category.comp_id, Category.id_comp]
        rfl
      μIso_hom_natural_left := fun _ _ => by ext; dsimp [Action.res, Action.mkIso]; simp
      μIso_hom_natural_right := fun _ _ => by ext; dsimp [Action.res, Action.mkIso]; simp
      associativity := fun _ _ _ => by ext; dsimp [Action.res, Action.mkIso]; simp
      left_unitality := fun _ => by ext; dsimp [Action.res, Action.mkIso]; simp
      right_unitality := fun _ => by ext; dsimp [Action.res, Action.mkIso]; simp }

end Restriction

attribute [local instance] resMonoidal

variable {k G : Type u} [Field k] [Group G]

/-- The representations of `G ⧸ N` form a tensor category equivalent to that of the representations
of `G` on which `N` acts as the identity. -/
theorem isTensorEquivalent_quotient (N : Subgroup G) [N.Normal] (P : ObjectProperty (FDRep k G))
    [P.IsMonoidal] (hP : ∀ V, P V ↔ ∀ n ∈ N, V.ρ n = 1) :
    TensorCat.IsTensorEquivalent k (FDRep k (G ⧸ N)) P.FullSubcategory := by
  have : (Action.res (FGModuleCat k) (QuotientGroup.mk' N)).Full :=
    Action.full_res _ _ (QuotientGroup.mk'_surjective N)
  refine TensorCat.SubcategoryLift.isTensorEquivalent P
    (Action.res (FGModuleCat k) (QuotientGroup.mk' N)) (fun X => (hP _).2 fun n hn => ?_)
    fun Y hY => ?_
  · exact (congrArg (FDRep.ρ X) ((QuotientGroup.eq_one_iff n).2 hn)).trans (map_one _)
  · have h : N ≤ (Action.ρ Y).ker := fun n hn => by
      rw [MonoidHom.mem_ker]
      exact FGModuleCat.hom_ext ((hP Y).1 hY n hn)
    exact ⟨⟨Y.V, QuotientGroup.lift N (Action.ρ Y) h⟩, ⟨Action.mkIso (Iso.refl _) fun g => rfl⟩⟩

end Checks.RepNilpotent
