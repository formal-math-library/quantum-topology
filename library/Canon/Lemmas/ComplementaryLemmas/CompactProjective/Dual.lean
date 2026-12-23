import Canon.CategoryTheory.Enriched.CompactProjective.Cocontinuous
import Canon.CategoryTheory.Enriched.Representable
import Canon.Lemmas.ComplementaryLemmas.CompactProjectiveCopower

/-!
# Enriched functors with a right adjoint preserve weighted colimits

A `V`-functor `G` with a right adjoint preserves weighted colimits. So does the enriched hom-functor
out of an object `x` of `V` with a dual: its right adjoint is the internal hom out of the dual.
-/

universe w u u₁ u₂

open CategoryTheory MonoidalCategory Opposite

namespace ComplementaryLemmas.CompactProjective

attribute [local instance] MonoidalClosed.enrichedCategorySelf

section Adjoint

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {M : Type u₁} [EnrichedCategory V M]
  {N : Type u₂} [EnrichedCategory V N] (G : EnrichedFunctor V M N)

/-- The map `M(y, r) ⟶ N(G y, n)` that a map `u` from `G r` to `n` gives. -/
def adjunctionMap {r : M} {n : N} (u : 𝟙_ V ⟶ (G.obj r ⟶[V] n)) (y : M) :
    (y ⟶[V] r) ⟶ (G.obj y ⟶[V] n) :=
  G.map y r ≫ (ρ_ _).inv ≫ _ ◁ u ≫ eComp V (G.obj y) (G.obj r) n

/-- The maps `M(y, r) ⟶ N(G y, n)` are natural in `y`. -/
theorem tensorHom_eComp_adjunctionMap {r : M} {n : N} (u : 𝟙_ V ⟶ (G.obj r ⟶[V] n)) {y y' : M}
    {B A : V} (f : B ⟶ (y' ⟶[V] y)) (g : A ⟶ (y ⟶[V] r)) :
    ((f ⊗ₘ g) ≫ eComp V y' y r) ≫ adjunctionMap G u y' =
      ((f ≫ G.map y' y) ⊗ₘ (g ≫ adjunctionMap G u y)) ≫ eComp V _ _ _ := by
  have h : eComp V (G.obj y') (G.obj y) (G.obj r) ≫ (ρ_ _).inv ≫ _ ◁ u ≫
      eComp V (G.obj y') (G.obj r) n =
      _ ◁ ((ρ_ _).inv ≫ _ ◁ u ≫ eComp V (G.obj y) (G.obj r) n) ≫
        eComp V (G.obj y') (G.obj y) n := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← e_assoc, associator_inv_naturality_right_assoc]
    simp
  rw [adjunctionMap, Category.assoc, G.map_comp_assoc, h, tensorHom_comp_tensorHom_assoc,
    adjunctionMap]
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A `V`-functor with a right adjoint, given on objects by maps `u` that classify the maps out of
the values of `G`, preserves small weighted colimits. -/
theorem preservesWeightedColimits_of_rightAdjoint [MonoidalClosed V] [BraidedCategory V]
    (h : ∀ n : N, ∃ (r : M) (u : 𝟙_ V ⟶ (G.obj r ⟶[V] n)), ∀ y : M, IsIso (adjunctionMap G u y)) :
    PreservesWeightedColimits G := by
  intro D _ W F c hc A n (ν : ∀ d, W.obj (op d) ⊗ A ⟶ (G.obj (F.obj d) ⟶[V] n)) hν
  obtain ⟨r, u, hu⟩ := h n
  obtain ⟨g, hg, hg'⟩ := hc A r (fun d => ν d ≫ inv (adjunctionMap G u (F.obj d))) fun d d' => by
    rw [← cancel_mono (adjunctionMap G u (F.obj d)), tensorHom_eComp_adjunctionMap]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact hν d d'
  refine ⟨g ≫ adjunctionMap G u c.pt, fun d => ?_,
    fun (g₁ : A ⟶ (G.obj c.pt ⟶[V] n)) hg₁ => ?_⟩
  · refine (tensorHom_eComp_adjunctionMap G u (c.ι d) g).symm.trans ?_
    rw [hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · refine (IsIso.comp_inv_eq _).1 (hg' (g₁ ≫ inv (adjunctionMap G u c.pt)) fun d => ?_)
    rw [← cancel_mono (adjunctionMap G u (F.obj d)), tensorHom_eComp_adjunctionMap]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact hg₁ d

end Adjoint

section Self

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]

open MonoidalClosed Copower

/-- Composition `[x, y] ⊗ [y, z] ⟶ [x, z]` is the evaluation of `[y, z]` on the tensor product of
the dual of `x` and `y`. -/
theorem comp_toDualTensor (x y z : V) [HasLeftDual x] :
    MonoidalClosed.comp x y z ≫ toDualTensor x z =
      toDualTensor x y ▷ _ ≫ (α_ _ _ _).hom ≫ (ᘁx) ◁ uncurry (𝟙 ((ihom y).obj z)) := by
  have h := tensorLeftHomEquiv_tensor (Y' := x) (toDualTensor x y) (𝟙 ((ihom y).obj z))
  rw [Equiv.symm_apply_eq, tensorHom_id, tensorHom_id,
    tensorLeftHomEquiv_symm_toDualTensor] at h
  refine (tensorLeftHomEquiv _ (ᘁx) x _).symm.injective ?_
  rw [← Category.assoc, h, ← tensorLeftHomEquiv_naturality, Equiv.symm_apply_apply,
    tensorLeftHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_toDualTensor,
    whiskerLeft_uncurry_id, MonoidalClosed.comp_eq, uncurry_curry, compTranspose_eq,
    uncurry_id_eq_ev, uncurry_id_eq_ev, Category.assoc]

/-- If `x` has a dual, a map out of `[x, y]` is a map from `y` to the internal hom out of the dual
of `x`. -/
theorem isIso_curry_toDualTensor (x y n : V) [HasLeftDual x] :
    IsIso (curry (toDualTensor x y ▷ (ihom y).obj ((ihom (ᘁx)).obj n) ≫ (α_ _ _ _).hom ≫
      uncurry (uncurry (𝟙 ((ihom y).obj ((ihom (ᘁx)).obj n)))))) := by
  refine ⟨curry (curry ((α_ _ _ _).inv ≫ inv (toDualTensor x y) ▷ _ ≫
    uncurry (𝟙 ((ihom ((ihom x).obj y)).obj n)))), ?_, ?_⟩
  · refine uncurry_injective (uncurry_injective ?_)
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, whiskerLeft_uncurry_id,
      uncurry_curry, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc]
  · refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← uncurry_natural_left, ← uncurry_natural_left,
      Category.comp_id, uncurry_curry, uncurry_curry, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- In a closed monoidal category, enriched over itself, the enriched hom-functor out of an object
with a dual preserves small weighted colimits. In particular this holds for the unit object. -/
theorem preservesWeightedColimits_of_hasLeftDual [BraidedCategory V] (x : V) [HasLeftDual x] :
    PreservesWeightedColimits (closedEnrichedCoyoneda V x) := by
  refine preservesWeightedColimits_of_rightAdjoint _ fun (n : V) =>
    ⟨(ihom (ᘁx : V)).obj n, eHomEquiv V (toDualTensor x _ ≫ uncurry (𝟙 ((ihom (ᘁx : V)).obj n))),
      fun (y : V) => ?_⟩
  have h : adjunctionMap (closedEnrichedCoyoneda V x)
    (eHomEquiv V (toDualTensor x _ ≫ uncurry (𝟙 ((ihom (ᘁx : V)).obj n)))) y =
    curry (MonoidalClosed.comp x y _) ≫ (ihom ((ihom x).obj y)).map
      (toDualTensor x _ ≫ uncurry (𝟙 ((ihom (ᘁx : V)).obj n))) := by
    rw [← enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
    rfl
  rw [h, ← curry_natural_right, ← Category.assoc, comp_toDualTensor, Category.assoc, Category.assoc,
    whiskerLeft_uncurry_id]
  exact isIso_curry_toDualTensor x y n

end Self

end ComplementaryLemmas.CompactProjective
