/-
The R-matrix of the central monad given by conjugation coends, and the braiding it gives on
modules.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.Free
import Canon.Lemmas.CategoryTheory.CentralMonad.Modules

/-!
# The R-matrix of the central monad

For a choice `K` of conjugation coends, `CentralMonad.rMatrix K X Y : X ⊗ Y ⟶ T Y ⊗ T X` is the
universal family `X ⊗ Y ⟶ Y ⊗ T X` followed by the inclusion of `Y`. It is natural and satisfies
the three axioms of an R-matrix of a bimonad (`rMatrix_comul`, `rMatrix_tensor_left`,
`rMatrix_tensor_right`). For modules `r : T M ⟶ M`, `s : T N ⟶ N` the morphism
`τ = (s ⊗ r) ∘ R : M ⊗ N ⟶ N ⊗ M` is the half-braiding of `M` at `N` (`rMatrix_tensorHom_action`);
it is invertible (`isIso_rMatrix_action`), linear (`rMatrix_action_linear`), natural and
satisfies both hexagons.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

namespace CentralMonad

open ConjCoend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : ∀ V : C, ConjCoend V)

/-- The R-matrix `X ⊗ Y ⟶ T Y ⊗ T X`. -/
def rMatrix (X Y : C) : X ⊗ Y ⟶ (K Y).T ⊗ (K X).T :=
  (K X).u Y ≫ (K Y).ι ▷ (K X).T

/-- The R-matrix followed by a tensor product of morphisms. -/
theorem rMatrix_tensorHom {X Y A B : C} (φ : (K Y).T ⟶ A) (ψ : (K X).T ⟶ B) :
    rMatrix K X Y ≫ (φ ⊗ₘ ψ) = (K X).u Y ≫ Y ◁ ψ ≫ ((K Y).ι ≫ φ) ▷ B := by
  rw [rMatrix, Category.assoc, tensorHom_def', comp_whiskerRight, ← whisker_exchange_assoc]

/-- The R-matrix is natural in both arguments. -/
@[reassoc]
theorem rMatrix_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ rMatrix K X' Y' = rMatrix K X Y ≫ (map K g ⊗ₘ map K f) := by
  rw [rMatrix_tensorHom, ← ι_naturality, rMatrix, tensorHom_def, Category.assoc,
    (K X').u_natural_assoc, ← Category.assoc, ← u_map, Category.assoc, comp_whiskerRight]

/-- The R-matrix followed by a morphism that restricts to the identity on `Y`. -/
theorem rMatrix_action_left {X Y B : C} (s : (K Y).T ⟶ Y) (hs : (K Y).ι ≫ s = 𝟙 Y)
    (ψ : (K X).T ⟶ B) : rMatrix K X Y ≫ (s ⊗ₘ ψ) = (K X).u Y ≫ Y ◁ ψ := by
  rw [rMatrix_tensorHom, hs, id_whiskerRight, Category.comp_id]

/-- The R-matrix is the inclusions followed by the braiding of free central objects. -/
theorem ι_tensor_β (X Y : C) :
    ((K X).ι ⊗ₘ (K Y).ι) ≫ (K X).β (K Y).T = rMatrix K X Y := by
  rw [rMatrix, tensorHom_def, Category.assoc, (K X).β_natural, ← Category.assoc, ι_β]

section LeftRigid

variable [LeftRigidCategory C]

/-- First R-matrix axiom: the R-matrix commutes with the comonoidal structure. -/
theorem rMatrix_comul (X Y : C) :
    map K (rMatrix K X Y) ≫ comul K (K Y).T (K X).T ≫ (mu K Y ⊗ₘ mu K X) =
      comul K X Y ≫ rMatrix K (K X).T (K Y).T ≫ (mu K Y ⊗ₘ mu K X) := by
  have h : freeMap K (rMatrix K X Y) ≫ freeTensor K (K Y).T (K X).T ≫
      (counit K (K Y).center ⊗ₘ counit K (K X).center) =
        freeTensor K X Y ≫ (β_ (K X).center (K Y).center).hom := by
    erw [freeTensor_counit K (K Y).center (K X).center]
    apply center_hom_ext
    simp only [Center.comp_f]
    erw [ι_freeMap_assoc, ι_freeTensor_assoc, ι_counit K ((K Y).center ⊗ (K X).center)]
    erw [Category.comp_id]
    exact (ι_tensor_β K X Y).symm
  have h' := congrArg Center.Hom.f h
  simp only [Center.comp_f, Center.tensor_f, counit_center_f, freeMap_f] at h'
  rw [rMatrix_action_left K (mu K Y) (ι_mu K Y), u_mu]
  exact h'

/-- Second R-matrix axiom: the R-matrix at a tensor product on the left. -/
theorem rMatrix_tensor_left (X Y W : C) :
    rMatrix K (X ⊗ Y) W ≫ (K W).T ◁ comul K X Y =
      (α_ X Y W).hom ≫ X ◁ rMatrix K Y W ≫ (α_ _ _ _).inv ≫
        rMatrix K X (K W).T ▷ (K Y).T ≫ (mu K W ⊗ₘ 𝟙 (K X).T) ▷ (K Y).T ≫ (α_ _ _ _).hom := by
  rw [← comp_whiskerRight_assoc, rMatrix_action_left K (mu K W) (ι_mu K W),
    MonoidalCategory.whiskerLeft_id, Category.comp_id, rMatrix, rMatrix, Category.assoc,
    ← whisker_exchange, ← Category.assoc, u_comul]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, whiskerRight_tensor]
  rw [Iso.hom_inv_id_assoc, associator_inv_naturality_middle_assoc]
  simp only [← comp_whiskerRight_assoc, (K X).u_natural]

/-- Third R-matrix axiom: the R-matrix at a tensor product on the right. -/
theorem rMatrix_tensor_right (X Y W : C) :
    rMatrix K X (Y ⊗ W) ≫ comul K Y W ▷ (K X).T =
      (α_ X Y W).inv ≫ rMatrix K X Y ▷ W ≫ (α_ _ _ _).hom ≫
        (K Y).T ◁ rMatrix K (K X).T W ≫ (K Y).T ◁ ((K W).T ◁ mu K X) ≫ (α_ _ _ _).inv := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  have e : rMatrix K (K X).T W ≫ (K W).T ◁ mu K X = (K X).β W ≫ (K W).ι ▷ (K X).T := by
    rw [← id_tensorHom, rMatrix_tensorHom, Category.comp_id, ← Category.assoc, u_mu]
  rw [e, rMatrix, rMatrix, Category.assoc, ← comp_whiskerRight, ι_comul]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (K X).u Y ▷ W ⊗≫
          ((K Y).ι ▷ ((K X).T ⊗ W) ≫ (K Y).T ◁ (K X).β W) ⊗≫
            (K Y).T ◁ (K W).ι ▷ (K X).T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((K X).u Y ▷ W ≫ (α_ Y (K X).T W).hom ≫ Y ◁ (K X).β W) ⊗≫
          (K Y).ι ▷ (W ⊗ (K X).T) ⊗≫ (K Y).T ◁ (K W).ι ▷ (K X).T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [u_β, tensorHom_def]; monoidal

end LeftRigid

section Modules

/-- On modules, the R-matrix followed by the actions is the half-braiding of the first module. -/
theorem rMatrix_tensorHom_action {M N : C} (r : (K M).T ⟶ M) (s : (K N).T ⟶ N)
    (hs : (K N).ι ≫ s = 𝟙 N) : rMatrix K M N ≫ (s ⊗ₘ r) = (K M).u N ≫ N ◁ r :=
  rMatrix_action_left K s hs r

/-- The braiding of modules is natural. -/
theorem rMatrix_action_natural {M M' N N' : C} (r : (K M).T ⟶ M) (r' : (K M').T ⟶ M')
    (s : (K N).T ⟶ N) (s' : (K N').T ⟶ N') (f : M ⟶ M') (g : N ⟶ N')
    (hf : map K f ≫ r' = r ≫ f) (hg : map K g ≫ s' = s ≫ g) :
    (f ⊗ₘ g) ≫ rMatrix K M' N' ≫ (s' ⊗ₘ r') =
      (rMatrix K M N ≫ (s ⊗ₘ r)) ≫ (g ⊗ₘ f) := by
  rw [rMatrix_naturality_assoc, MonoidalCategory.tensorHom_comp_tensorHom, hf, hg,
    Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

variable [LeftRigidCategory C]

/-- The braiding of modules is invertible. -/
theorem isIso_rMatrix_action {M N : C} (r : (K M).T ⟶ M) (s : (K N).T ⟶ N)
    (hr₁ : (K M).ι ≫ r = 𝟙 M) (hr₂ : map K r ≫ r = mu K M ≫ r) (hs : (K N).ι ≫ s = 𝟙 N) :
    IsIso (rMatrix K M N ≫ (s ⊗ₘ r)) := by
  rw [rMatrix_tensorHom_action K r s hs]
  exact Iso.isIso_hom ((halfBraidingOfAction K r hr₁ hr₂).β N)

/-- The braiding of modules is linear. -/
theorem rMatrix_action_linear {M N : C} (r : (K M).T ⟶ M) (s : (K N).T ⟶ N)
    (hr : map K r ≫ r = mu K M ≫ r) (hs : map K s ≫ s = mu K N ≫ s) :
    map K (rMatrix K M N ≫ (s ⊗ₘ r)) ≫ comul K N M ≫ (s ⊗ₘ r) =
      (comul K M N ≫ (r ⊗ₘ s)) ≫ rMatrix K M N ≫ (s ⊗ₘ r) := by
  rw [map_comp, Category.assoc, map_comul_assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    hr, hs, ← MonoidalCategory.tensorHom_comp_tensorHom]
  have h := rMatrix_comul K M N =≫ (s ⊗ₘ r)
  simp only [Category.assoc] at h
  rw [h, MonoidalCategory.tensorHom_comp_tensorHom, ← hr, ← hs,
    ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, rMatrix_naturality_assoc]

/-- First hexagon: the braiding of a tensor product of modules with a module. -/
theorem rMatrix_action_hexagon_left {L M N : C} (r : (K L).T ⟶ L) (s : (K M).T ⟶ M)
    (t : (K N).T ⟶ N) (ht : (K N).ι ≫ t = 𝟙 N) :
    rMatrix K (L ⊗ M) N ≫ (t ⊗ₘ (comul K L M ≫ (r ⊗ₘ s))) =
      (α_ L M N).hom ≫ L ◁ (rMatrix K M N ≫ (t ⊗ₘ s)) ≫ (α_ _ _ _).inv ≫
        (rMatrix K L N ≫ (t ⊗ₘ r)) ▷ M ≫ (α_ _ _ _).hom := by
  rw [rMatrix_action_left K t ht, rMatrix_action_left K t ht, rMatrix_action_left K t ht,
    MonoidalCategory.whiskerLeft_comp, ← Category.assoc, u_comul, tensorHom_def']
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  calc
    _ = 𝟙 _ ⊗≫ L ◁ (K M).u N ⊗≫ ((K L).u N ▷ (K M).T ≫ (N ⊗ (K L).T) ◁ s) ⊗≫
          N ◁ r ▷ M ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Second hexagon: the braiding of a module with a tensor product of modules. -/
theorem rMatrix_action_hexagon_right {L M N : C} (r : (K L).T ⟶ L) (s : (K M).T ⟶ M)
    (t : (K N).T ⟶ N) (hr : map K r ≫ r = mu K L ≫ r) (hs : (K M).ι ≫ s = 𝟙 M)
    (ht : (K N).ι ≫ t = 𝟙 N) :
    rMatrix K L (M ⊗ N) ≫ ((comul K M N ≫ (s ⊗ₘ t)) ⊗ₘ r) =
      (α_ L M N).inv ≫ (rMatrix K L M ≫ (s ⊗ₘ r)) ▷ N ≫ (α_ _ _ _).hom ≫
        M ◁ (rMatrix K L N ≫ (t ⊗ₘ r)) ≫ (α_ _ _ _).inv := by
  have hst : (K (M ⊗ N)).ι ≫ comul K M N ≫ (s ⊗ₘ t) = 𝟙 (M ⊗ N) := by
    rw [ι_comul_assoc, MonoidalCategory.tensorHom_comp_tensorHom, hs, ht, id_tensorHom_id]
  rw [rMatrix_action_left K _ hst, rMatrix_action_left K s hs, rMatrix_action_left K t ht]
  have key : r ▷ N ≫ (K L).u N ≫ N ◁ r = (K L).β N ≫ N ◁ r := by
    rw [← u_map_assoc, ← MonoidalCategory.whiskerLeft_comp, hr,
      MonoidalCategory.whiskerLeft_comp, u_mu_assoc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (K L).u M ▷ N ⊗≫ M ◁ (r ▷ N ≫ (K L).u N ≫ N ◁ r) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((K L).u M ▷ N ≫ (α_ M (K L).T N).hom ≫ M ◁ (K L).β N) ⊗≫
          M ◁ N ◁ r ⊗≫ 𝟙 _ := by rw [key]; monoidal
    _ = _ := by rw [u_β]; monoidal

end Modules

end CentralMonad

end CategoryTheory
