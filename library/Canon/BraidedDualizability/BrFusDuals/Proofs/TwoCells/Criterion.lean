import Canon.BraidedDualizability.BrFusAdjoints.Proofs.FunctorAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Simples
import Canon.Lemmas.PrTensor.CenteredAdjunction

/-!
# When a 3-morphism of `BrFus` is an equivalence

A centered bimodule functor between 2-morphisms of `BrFus` is an equivalence in `BrFus` as soon as
its underlying functor is one: the adjoint of Theorem 5.21 of Brochier, Jordan and Snyder is then
an inverse.

* `BraidedDualizability.TwoCells.isIso_of_isIso_app`: a bimodule transformation with invertible
  components is invertible.
* `BraidedDualizability.TwoCells.exists_equivalence_of_isEquivalence`: the criterion.
* `BraidedDualizability.TwoCells.exists_equivalence_of_surjective`: an endomorphism hitting every
  simple object up to isomorphism is an equivalence.
-/

universe u

namespace BraidedDualizability.TwoCells

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

/-- A 4-morphism all of whose components are invertible is invertible. -/
theorem isIso_of_isIso_app {M N : CenteredBimod C D} {f g : M ⟶ N} (η : f ⟶ g)
    (h : ∀ m, IsIso (η.1.app m)) : IsIso η := by
  have := h
  have : IsIso η.1 := NatIso.isIso_of_isIso_app η.1
  refine ⟨⟨inv η.1, fun c m => ?_, fun m d => ?_⟩, ?_, ?_⟩
  · rw [← cancel_epi (η.1.app (c ⊙ₗ m)), ← Category.assoc, ← η.2.1, Category.assoc,
      ← MonoidalLeftAction.actionHomRight_comp, ← NatTrans.comp_app, IsIso.hom_inv_id]
    simp
  · rw [← cancel_epi (η.1.app (m ⊙ᵣ d)), ← Category.assoc, ← η.2.2, Category.assoc,
      ← MonoidalRightAction.comp_actionHomLeft, ← NatTrans.comp_app, IsIso.hom_inv_id]
    simp
  · exact CenteredBimod.hom₂_ext fun m => by
      change (η.1 ≫ inv η.1).app m = _
      rw [IsIso.hom_inv_id]
      rfl
  · exact CenteredBimod.hom₂_ext fun m => by
      change (inv η.1 ≫ η.1).app m = _
      rw [IsIso.inv_hom_id]
      rfl

variable {S : SubBrTens k} (hS : S.IsBrFus) {X Y : S.Obj} {E E' : S.One X Y}

include hS

/-- A 3-morphism of `BrFus` whose underlying functor is an equivalence is an equivalence in
`BrFus`. -/
theorem exists_equivalence_of_isEquivalence {M N : S.Two E E'} (F : S.Three M N)
    [F.1.toHom.toBimoduleFunctor.toFunctor.IsEquivalence] :
    ∃ e : Bicategory.Equivalence M.1 N.1, e.hom = F.1 ∧ S.three e.inv := by
  obtain ⟨-, G, ⟨adj⟩⟩ := FunctorAdjoints.exists_adjoints_three hS F
  let adj' := CenteredBimod.adjunctionToFunctor adj
  have := adj'.isEquivalence_right_of_isEquivalence_left
  have hu : IsIso adj'.unit := inferInstance
  have hc : IsIso adj'.counit := inferInstance
  have := isIso_of_isIso_app adj.unit fun m => by
    rw [← CenteredBimod.adjunctionToFunctor_unit adj]
    exact inferInstanceAs (IsIso (adj'.unit.app m))
  have := isIso_of_isIso_app adj.counit fun n => by
    rw [← CenteredBimod.adjunctionToFunctor_counit adj]
    exact inferInstanceAs (IsIso (adj'.counit.app n))
  exact ⟨{ hom := F.1, inv := G.1, unit := asIso adj.unit, counit := asIso adj.counit,
           left_triangle := by ext; exact adj.left_triangle }, rfl, G.2⟩

/-- An endomorphism of a 2-morphism of `BrFus` that hits every simple object up to isomorphism
is an equivalence in `BrFus`. In particular this holds for one that fixes every object up to
isomorphism and for one with a one-sided inverse. -/
theorem exists_equivalence_of_surjective {M : S.Two E E'} (F : S.Three M M)
    (h : ∀ m, Simple m → ∃ x, Nonempty (F.1.toHom.toBimoduleFunctor.toFunctor.obj x ≅ m)) :
    ∃ e : Bicategory.Equivalence M.1 M.1, e.hom = F.1 ∧ S.three e.inv := by
  obtain ⟨hab, hM⟩ := Closure.exists_isIndFiniteSemisimple ((hS.2.2.2.1 M.1).1 M.2)
  let _ := hab.abelian
  have := F.1.toHom.toBimoduleFunctor.isRightExactLinear.1
  have := F.1.toHom.toBimoduleFunctor.isRightExactLinear.2.1
  have := F.1.toHom.preservesColimits
  have := isEquivalence_of_surjective_on_simples k F.1.toHom.toBimoduleFunctor.toFunctor
    fun m hm => h m hm
  exact exists_equivalence_of_isEquivalence hS F

end BraidedDualizability.TwoCells
