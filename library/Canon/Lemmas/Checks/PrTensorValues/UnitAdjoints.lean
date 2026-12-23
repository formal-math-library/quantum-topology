/-
The finiteness condition on the unit object of a multifusion category, in terms of adjoints.
-/
import Canon.Lemmas.CategoryTheory.BraidedLoop
import Canon.Lemmas.CategoryTheory.Presentable.AdjointFunctor
import Canon.Lemmas.Checks.PrTensorValues.CompactFusion
import Canon.Lemmas.PrTensor.ModuleCompact
import Canon.Lemmas.PrTensor.UnitFunctor
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Endomorphisms of the unit object and dualizability

The unit functor `V ↦ V ⊗ 𝟙` from vector spaces to a tensor category is one of the functors whose
cocontinuous adjoints dualizability asks for. Its right adjoint is `Hom(𝟙, -)`. In a category with
all other properties of a multifusion category this functor has a cocontinuous right adjoint in its
turn exactly when the endomorphisms of the unit object form a finite-dimensional space.

## Main statements

* `Checks.PrFusion.isFinitelyPresentable_unit`: the unit object is compact.
* `Checks.PrFusion.finite_end_unit_iff`: the endomorphisms of the unit object form a
  finite-dimensional space exactly when `Hom(𝟙, -)` has a cocontinuous right adjoint.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite PrTensor PrTensorLemmas

namespace Checks.PrFusion

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A]

/-- If every object is a direct sum of simple objects and there are finitely many simple objects up
to isomorphism, then the unit object is compact: as its endomorphisms commute, no simple object
occurs in it twice. -/
theorem isFinitelyPresentable_unit (hE : HasEnoughCompactProjectives k A)
    (hS : ∀ X : A, IsDirectSumOfSimples X)
    (hn : ∃ (n : ℕ) (S : Fin n → A), ∀ X : A, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    IsFinitelyPresentable.{u} (𝟙_ A) := by
  obtain ⟨J, T, c, hT, ⟨hc⟩, ⟨e⟩⟩ := hS (𝟙_ A)
  obtain ⟨n, S, hn⟩ := hn
  have hcomm (a b : c.pt ⟶ c.pt) : a ≫ b = b ≫ a := by
    have h := RibbonCategory.tensorUnit_end_comm (e.hom ≫ a ≫ e.inv) (e.hom ≫ b ≫ e.inv)
    simpa using h
  choose f hf using fun j => hn (T j) (hT j)
  have hinj : Function.Injective f := fun i j hij => by
    obtain ⟨φ⟩ := hf i
    obtain ⟨ψ⟩ := hf j
    rw [← hij] at ψ
    have h := hcomm (TensorCat.cofanProj hc i ≫ (φ ≪≫ ψ.symm).hom ≫ c.inj j)
      (TensorCat.cofanProj hc j ≫ (φ ≪≫ ψ.symm).inv ≫ c.inj i)
    refine TensorCat.cofanIdem_injective hc (fun i => have := hT i; Simple.not_isZero _) ?_
    simpa [TensorCat.cofanIdem, reassoc_of% TensorCat.cofan_inj_cofanProj_self hc] using h
  have : Finite J := Finite.of_injective f hinj
  cases nonempty_fintype J
  let b : Bicone T := Bicone.ofColimitCocone hc
  let g : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  exact (isFinitelyPresentable_iff_isSemisimpleObject hE hS _).2
    ⟨Fintype.card J, T ∘ g, b.whisker g, fun i => hT (g i),
      ⟨(b.whiskerIsBilimitIff g).symm (biconeIsBilimitOfColimitCoconeOfIsColimit hc)⟩, ⟨e⟩⟩

/-- **The condition on the endomorphisms of the unit object.**  In a cp-rigid tensor category with
finitely many simple objects in which every object is a direct sum of simple objects, the
endomorphisms of the unit object form a finite-dimensional space exactly when the cocontinuous
functor `Hom(𝟙, -)` to vector spaces has a cocontinuous right adjoint. -/
theorem finite_end_unit_iff (h : IsCpRigid k A) (hS : ∀ X : A, IsDirectSumOfSimples X)
    (hn : ∃ (n : ℕ) (S : Fin n → A),
      (∀ i, Simple (S i)) ∧ ∀ X : A, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    Module.Finite k (End (𝟙_ A)) ↔ ∃ R : ModuleCat.{u} k ⥤ A,
      Nonempty (homUnit k A ⊣ R) ∧ PreservesColimitsOfSize.{u, u} R := by
  have h1 : IsFinitelyPresentable.{u} (𝟙_ A) := isFinitelyPresentable_unit
    h.hasEnoughCompactProjectives hS (hn.imp fun _ => Exists.imp fun _ => And.right)
  constructor
  · intro hfin
    have hA : IsPrMultifusion k A := ⟨h, hS, hn, hfin⟩
    have : PreservesColimitsOfSize.{u, u} (homUnit k A) := isCompactProjective_unit hA
    have := h.locallyPresentable
    have := (homUnit k A).isLeftAdjoint_of_isLocallyPresentable
    have adj := Adjunction.ofIsLeftAdjoint (homUnit k A)
    refine ⟨_, ⟨adj⟩, ?_⟩
    obtain ⟨hcolim, ι, G, hG, hcl⟩ := h.hasEnoughCompactProjectives
    refine preservesColimits_of_comp_linearCoyoneda k _ G hG hcl fun i => ?_
    have := adj.right_adjoint_additive
    have := TensorCat.linear_rightAdjoint (k := k) adj
    obtain ⟨e⟩ := nonempty_linearCoyoneda_adjunction k adj (G i)
    have : Module.Finite k ((homUnit k A).obj (G i)) := finite_hom hA h1
      (isFinitelyPresentable_of_preservesColimits_linearCoyoneda k _ (hG i))
    have := preservesColimits_linearCoyoneda_of_finite k ((homUnit k A).obj (G i))
    exact preservesColimits_of_natIso e
  · rintro ⟨R, ⟨adj⟩, hR⟩
    have := Cardinal.fact_isRegular_aleph0.{u}
    have : R.IsCardinalAccessible Cardinal.aleph0.{u} :=
      Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.2 inferInstance
    exact moduleFinite_of_isFinitelyPresentable ((homUnit k A).obj (𝟙_ A))
      (adj.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{u} (𝟙_ A))

end Checks.PrFusion
