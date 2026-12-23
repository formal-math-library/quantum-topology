import Canon.Lemmas.TensorCat.HomTensor
import Canon.TensorCat.Deligne
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The first variable of a Deligne product

Let `T : C × D ⥤ E` exhibit `E` as the Deligne product of two linear categories, so that the
morphisms `T (X, Y) ⟶ T (X', Y')` are the tensors of the morphisms `X ⟶ X'` and `Y ⟶ Y'`.

* `TensorCat.IsDeligneProduct.eq_zero_of_forall_right_eq_zero`: there is no non-zero morphism
  `T (X, Y) ⟶ T (X', Y')` when there is none from `Y` to `Y'`.
* `TensorCat.IsDeligneProduct.exists_eq_map_of_forall_eq_smul`,
  `TensorCat.IsDeligneProduct.eq_of_map_eq`: when the morphisms `Y ⟶ Y'` are the multiples of a
  non-zero morphism `g₀`, the morphisms `T (X, Y) ⟶ T (X', Y')` are the `T (f, g₀)`, for a
  unique `f : X ⟶ X'`.
* `TensorCat.IsDeligneProduct.full_prod'_const_comp`,
  `TensorCat.IsDeligneProduct.faithful_prod'_const_comp`: for an object `Y₀` of `D` whose
  endomorphisms are the scalars, the functor `c ↦ T (ι c, Y₀)` is full, resp. faithful, when
  `ι` is.
* `TensorCat.IsDeligneProduct.additive_prod'_const_comp`,
  `TensorCat.IsDeligneProduct.linear_prod'_const_comp`: the functor `c ↦ T (ι c, Y₀)` is
  additive, resp. linear, when `ι` is.
-/

open CategoryTheory TensorProduct

universe w v v₄ u₁ u₂ u₃ u₄

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

/-- In a Deligne product there is no non-zero morphism `T (X, Y) ⟶ T (X', Y')` when there is
no non-zero morphism `Y ⟶ Y'`. -/
theorem IsDeligneProduct.eq_zero_of_forall_right_eq_zero (hT : IsDeligneProduct k T) {X X' : C}
    {Y Y' : D} (h0 : ∀ g : Y ⟶ Y', g = 0) (q : T.obj (X, Y) ⟶ T.obj (X', Y')) : q = 0 := by
  obtain ⟨e, -⟩ := hT.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective q
  have ht : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul f g => rw [h0 g, TensorProduct.tmul_zero]
    | add s t hs ht => rw [hs, ht, add_zero]
  rw [ht, map_zero]

/-- In a Deligne product, when every morphism `Y ⟶ Y'` is a multiple of `g₀`, every morphism
`T (X, Y) ⟶ T (X', Y')` is `T (f, g₀)` for a morphism `f : X ⟶ X'`. -/
theorem IsDeligneProduct.exists_eq_map_of_forall_eq_smul (hT : IsDeligneProduct k T) {X X' : C}
    {Y Y' : D} (g₀ : Y ⟶ Y') (h : ∀ g : Y ⟶ Y', ∃ a : k, g = a • g₀)
    (q : T.obj (X, Y) ⟶ T.obj (X', Y')) : ∃ f : X ⟶ X', q = T.map (Prod.mkHom f g₀) := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective q
  have ht : ∃ f : X ⟶ X', t = f ⊗ₜ[k] g₀ := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
    | tmul f g =>
      obtain ⟨a, rfl⟩ := h g
      exact ⟨a • f, by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']⟩
    | add s t hs ht =>
      obtain ⟨f, rfl⟩ := hs
      obtain ⟨f', rfl⟩ := ht
      exact ⟨f + f', (TensorProduct.add_tmul _ _ _).symm⟩
  obtain ⟨f, rfl⟩ := ht
  exact ⟨f, he f g₀⟩

/-- In a Deligne product, `T (f, g₀) = T (f', g₀)` for a non-zero morphism `g₀` only if
`f = f'`. -/
theorem IsDeligneProduct.eq_of_map_eq (hT : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    {f f' : X ⟶ X'} {g₀ : Y ⟶ Y'} (hg : g₀ ≠ 0)
    (h : T.map (Prod.mkHom f g₀) = T.map (Prod.mkHom f' g₀)) : f = f' := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv X X' Y Y'
  rw [← he, ← he] at h
  have h1 : (f - f') ⊗ₜ[k] g₀ = 0 := by
    rw [TensorProduct.sub_tmul, e.injective h, sub_self]
  rcases (tmul_eq_zero_iff _ _).1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · exact absurd h2 hg

variable {B : Type u₄} [Category.{v₄} B]

/-- In a Deligne product, for a full functor `ι : B ⥤ C` and an object `Y₀` of `D` all of whose
endomorphisms are scalars, the functor `c ↦ T (ι c, Y₀)` is full. -/
theorem IsDeligneProduct.full_prod'_const_comp (hT : IsDeligneProduct k T) (ι : B ⥤ C) [ι.Full]
    (Y₀ : D) (h : ∀ g : Y₀ ⟶ Y₀, ∃ a : k, g = a • 𝟙 Y₀) :
    (Functor.prod' ι ((Functor.const B).obj Y₀) ⋙ T).Full := by
  refine ⟨fun {c c'} q => ?_⟩
  obtain ⟨f, hf⟩ := hT.exists_eq_map_of_forall_eq_smul (X := ι.obj c) (X' := ι.obj c') (𝟙 Y₀) h q
  obtain ⟨f₀, rfl⟩ := ι.map_surjective f
  exact ⟨f₀, hf.symm⟩

/-- In a Deligne product, for a faithful functor `ι : B ⥤ C` and a non-zero object `Y₀` of
`D`, the functor `c ↦ T (ι c, Y₀)` is faithful. -/
theorem IsDeligneProduct.faithful_prod'_const_comp (hT : IsDeligneProduct k T) (ι : B ⥤ C)
    [ι.Faithful] (Y₀ : D) (h0 : 𝟙 Y₀ ≠ 0) :
    (Functor.prod' ι ((Functor.const B).obj Y₀) ⋙ T).Faithful := by
  refine ⟨fun {c c'} f f' hff => ι.map_injective ?_⟩
  exact hT.eq_of_map_eq (Y := Y₀) (Y' := Y₀) h0 hff

/-- In a Deligne product, for an additive functor `ι : B ⥤ C` and an object `Y₀` of `D`, the
functor `c ↦ T (ι c, Y₀)` is additive. -/
theorem IsDeligneProduct.additive_prod'_const_comp [Preadditive B] (hT : IsDeligneProduct k T)
    (ι : B ⥤ C) [ι.Additive] (Y₀ : D) :
    (Functor.prod' ι ((Functor.const B).obj Y₀) ⋙ T).Additive := by
  refine ⟨fun {c c'} {f g} => ?_⟩
  obtain ⟨e, he⟩ := hT.exists_homEquiv (ι.obj c) (ι.obj c') Y₀ Y₀
  change T.map (Prod.mkHom (ι.map (f + g)) (𝟙 Y₀)) =
    T.map (Prod.mkHom (ι.map f) (𝟙 Y₀)) + T.map (Prod.mkHom (ι.map g) (𝟙 Y₀))
  rw [ι.map_add]
  exact map_add_left_of_tmul e.toLinearMap he _ _ _

/-- In a Deligne product, for a linear functor `ι : B ⥤ C` and an object `Y₀` of `D`, the
functor `c ↦ T (ι c, Y₀)` is linear. -/
theorem IsDeligneProduct.linear_prod'_const_comp [Preadditive B] [Linear k B]
    (hT : IsDeligneProduct k T) (ι : B ⥤ C) [ι.Linear k] (Y₀ : D) :
    (Functor.prod' ι ((Functor.const B).obj Y₀) ⋙ T).Linear k := by
  refine ⟨fun {c c'} f a => ?_⟩
  obtain ⟨e, he⟩ := hT.exists_homEquiv (ι.obj c) (ι.obj c') Y₀ Y₀
  change T.map (Prod.mkHom (ι.map (a • f)) (𝟙 Y₀)) = a • T.map (Prod.mkHom (ι.map f) (𝟙 Y₀))
  rw [ι.map_smul]
  exact map_smul_left_of_tmul e.toLinearMap he _ _ _

end TensorCat
