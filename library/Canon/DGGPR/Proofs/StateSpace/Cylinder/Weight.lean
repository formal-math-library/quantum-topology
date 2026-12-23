/-
Decorated cobordisms that differ only in their weights have proportional images.
-/
import Canon.DGGPR.CobordismFunctor
import Canon.Lemmas.DGGPR.Operations.Union
import Canon.Lemmas.DGGPR.EmptyCobordism
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# The weight in a symmetric monoidal functor on admissible cobordisms

The cobordism without points of weight `n` is an invertible endomorphism of the empty surface, so
a symmetric monoidal functor to finite-dimensional vector spaces sends it to a non-zero scalar.
As the disjoint union with it adds `n` to the weight, a cobordism and the same one with another
weight have proportional images.

## Main results

* `DGGPR.IsAdmissibleTQFT.exists_map_eq_smul`.
-/

open CategoryTheory MonoidalCategory BordismB

noncomputable section

universe v u

namespace DGGPR

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → FGModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- An endomorphism of the space of the empty surface is a scalar. -/
theorem exists_eq_smul_id (u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty)
    (f : obj DecoratedSurface.empty ⟶ obj DecoratedSurface.empty) :
    ∃ c : k, f = c • 𝟙 (obj DecoratedSurface.empty) := by
  have hg : ∀ g : 𝟙_ (FGModuleCat.{v} k) ⟶ 𝟙_ (FGModuleCat.{v} k),
      ∃ c : k, g = c • 𝟙 (𝟙_ (FGModuleCat.{v} k)) := fun g => by
    refine ⟨g.hom.hom (1 : k), FGModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
    change g.hom.hom (1 : k) = g.hom.hom (1 : k) • (1 : k)
    exact (mul_one _).symm
  obtain ⟨c, hc⟩ := hg (u.hom ≫ f ≫ u.inv)
  refine ⟨c, ?_⟩
  have h1 := congrArg (fun g => u.inv ≫ g ≫ u.hom) hc
  simpa using h1

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Whiskering by the space of the empty surface is injective on morphisms. -/
theorem eq_of_whiskerRight_eq (u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty)
    {X Y : FGModuleCat.{v} k} {A B : X ⟶ Y}
    (h : A ▷ obj DecoratedSurface.empty = B ▷ obj DecoratedSurface.empty) : A = B := by
  have h1 : ∀ F : X ⟶ Y, F =
      (ρ_ X).inv ≫ X ◁ u.hom ≫ F ▷ obj DecoratedSurface.empty ≫ Y ◁ u.inv ≫ (ρ_ Y).hom :=
    fun F => by
      rw [← Category.assoc (X ◁ u.hom), whisker_exchange, Category.assoc,
        whiskerLeft_hom_inv_assoc, MonoidalCategory.rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [h1 A, h1 B, h]

/-- The scalar of the cobordism without points of a weight is not zero. -/
theorem IsAdmissibleTQFT.exists_map_ofIsEmpty (htq : IsAdmissibleTQFT obj map μ u) (n : ℤ)
    (h : (DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty n).IsAdmissible) :
    ∃ c : k, c ≠ 0 ∧ map _ h = c • 𝟙 (obj DecoratedSurface.empty) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_id u (map _ h)
  refine ⟨c, fun h0 => ?_, hc⟩
  have ha : ∀ m : ℤ, (DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty m).IsAdmissible := fun m x => isEmptyElim x
  have h1 := htq.map_comp _ _ _ (ha n) (ha (-n)) (ha (n + -n))
    (DecoratedCobordism.isGluing_ofIsEmpty _ _ _ n (-n))
  have h2 : map _ (ha (n + -n)) = 𝟙 (obj DecoratedSurface.empty) := by
    refine htq.map_id _ _ _ ?_
    rw [add_neg_cancel]
    exact DecoratedCobordism.isMappingCylinder_ofIsEmpty _ _ _
  rw [h2, hc, h0, zero_smul, Limits.zero_comp] at h1
  have h3 : (u.hom ≫ 𝟙 _ ≫ u.inv : 𝟙_ (FGModuleCat.{v} k) ⟶ _) = u.hom ≫ 0 ≫ u.inv := by rw [h1]
  rw [Category.id_comp, u.hom_inv_id, Limits.zero_comp, Limits.comp_zero] at h3
  exact one_ne_zero (α := k) (LinearMap.congr_fun
    (congrArg (fun g : 𝟙_ (FGModuleCat.{v} k) ⟶ 𝟙_ (FGModuleCat.{v} k) => g.hom.hom) h3) (1 : k))

/-- **Cobordisms that differ only in the weight have proportional images.** -/
theorem IsAdmissibleTQFT.exists_map_eq_smul (htq : IsAdmissibleTQFT obj map μ u)
    {S T : DecoratedSurface C} (M M' : DecoratedCobordism S T) (hM : M.IsAdmissible)
    (hM' : M'.IsAdmissible)
    (h : ({ M with weight := M'.weight } : DecoratedCobordism S T).IsDiffeomorphic M') :
    ∃ c : k, c ≠ 0 ∧ map M' hM' = c • map M hM := by
  set M₁ : DecoratedCobordism S T := { M with weight := M'.weight }
  have hM₁ : M₁.IsAdmissible := hM
  have ha : ∀ m : ℤ, (DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty m).IsAdmissible := fun m x => isEmptyElim x
  obtain ⟨c, hc0, hc⟩ := htq.exists_map_ofIsEmpty _ (ha (M'.weight - M.weight))
  obtain ⟨U, hUA, hU⟩ := DecoratedCobordism.exists_isDisjointUnion M
    (DecoratedCobordism.ofIsEmpty DecoratedSurface.empty DecoratedSurface.empty
      (M'.weight - M.weight))
  have hU₁ : M₁.IsDisjointUnion (DecoratedCobordism.ofIsEmpty DecoratedSurface.empty
      DecoratedSurface.empty 0) U := by
    obtain ⟨ψ, hψ, h1, h2, hw⟩ := hU
    refine ⟨ψ, hψ, h1, h2, hw.trans ?_⟩
    change M.weight + (M'.weight - M.weight) = M'.weight + 0
    ring
  have hUA' := hUA hM (ha _)
  have e1 := htq.μ_natural M _ U hM (ha _) hUA' hU
  have e2 := htq.μ_natural M₁ _ U hM₁ (ha _) hUA' hU₁
  rw [htq.map_id _ _ (ha 0) (DecoratedCobordism.isMappingCylinder_ofIsEmpty _ _ _),
    tensorHom_id] at e2
  rw [hc, ← e2, cancel_mono] at e1
  refine ⟨c, hc0, ?_⟩
  rw [← htq.map_congr M₁ M' hM₁ hM' h]
  refine eq_of_whiskerRight_eq u ?_
  rw [← e1, MonoidalLinear.smul_whiskerRight, ← tensorHom_id, tensorHom_def]
  simp [MonoidalLinear.whiskerLeft_smul]

end DGGPR

end
