/-
Comparison of two choices of conjugation coends.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.CentreIso
import Canon.Lemmas.CategoryTheory.CentralMonad.Fusion
import Canon.Lemmas.CategoryTheory.CentralMonad.RMatrix

/-!
# Comparison of two choices of conjugation coends

Two families `K`, `K'` of conjugation coends are related by a unique family of isomorphisms
`cmp V : (K V).T ≅ (K' V).T` that carries one universal family to the other. It is an isomorphism
of the two monads, respects the comonoidal structures and the R-matrices, and carries the action
of a half-braiding to its action.

* `CentralMonad.cmp`, `CentralMonad.u_cmpHom`, `CentralMonad.cmp_natural`.
* `CentralMonad.ι_cmp`, `CentralMonad.mu_cmp`, `CentralMonad.comul_cmp`,
  `CentralMonad.comulUnit_cmp`, `CentralMonad.rMatrix_cmp`, `CentralMonad.cmp_actionOfBraiding`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K K' : ∀ V : C, ConjCoend V)

/-- The morphism between two conjugation coends of `V` that respects the universal families. -/
noncomputable def cmpHom (V : C) : (K V).T ⟶ (K' V).T :=
  (K V).desc₀ (K' V).u fun f => (K' V).u_natural f

/-- The comparison morphism carries one universal family to the other. -/
@[reassoc]
theorem u_cmpHom (V Z : C) : (K V).u Z ≫ Z ◁ cmpHom K K' V = (K' V).u Z :=
  (K V).u_desc₀ _ (fun f => (K' V).u_natural f) Z

/-- The two comparison morphisms compose to the identity. -/
theorem cmpHom_comp (V : C) : cmpHom K K' V ≫ cmpHom K' K V = 𝟙 _ := by
  apply (K V).hom_ext₀
  intro Z
  rw [MonoidalCategory.whiskerLeft_comp, u_cmpHom_assoc, u_cmpHom,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The comparison of two conjugation coends of `V`. -/
@[simps]
noncomputable def cmp (V : C) : (K V).T ≅ (K' V).T where
  hom := cmpHom K K' V
  inv := cmpHom K' K V
  hom_inv_id := cmpHom_comp K K' V
  inv_hom_id := cmpHom_comp K' K V

/-- The comparison is natural. -/
@[reassoc]
theorem cmp_natural {V W : C} (f : V ⟶ W) :
    map K f ≫ cmpHom K K' W = cmpHom K K' V ≫ map K' f := by
  apply (K V).hom_ext₀
  intro Z
  rw [MonoidalCategory.whiskerLeft_comp, u_map_assoc, u_cmpHom,
    MonoidalCategory.whiskerLeft_comp, u_cmpHom_assoc, u_map]

/-- The comparison respects the inclusions. -/
@[reassoc]
theorem ι_cmp (V : C) : (K V).ι ≫ cmpHom K K' V = (K' V).ι := by
  dsimp only [ConjCoend.ι]
  calc
    _ = (ρ_ V).inv ≫ ((K V).u (𝟙_ C) ≫ 𝟙_ C ◁ cmpHom K K' V) ≫ (λ_ (K' V).T).hom := by
      monoidal
    _ = _ := by rw [u_cmpHom]

/-- The comparison respects the half-braidings. -/
theorem cmp_β (V U : C) :
    cmpHom K K' V ▷ U ≫ (K' V).β U = (K V).β U ≫ U ◁ cmpHom K K' V := by
  apply (K V).hom_ext
  intro Z
  calc
    _ = 𝟙 _ ⊗≫ ((K V).u Z ≫ Z ◁ cmpHom K K' V) ▷ U ⊗≫ Z ◁ (K' V).β U := by monoidal
    _ = 𝟙 _ ⊗≫ ((K' V).u Z ▷ U ≫ (α_ Z (K' V).T U).hom ≫ Z ◁ (K' V).β U) := by
      rw [u_cmpHom]; monoidal
    _ = 𝟙 _ ⊗≫ ((α_ V Z U).hom ≫ (K V).u (Z ⊗ U) ≫ (α_ Z U (K V).T).hom) ⊗≫
          Z ◁ U ◁ cmpHom K K' V := by
      rw [(K' V).u_β, ← u_cmpHom K K' V]; monoidal
    _ = 𝟙 _ ⊗≫ ((K V).u Z ▷ U ≫ (α_ Z (K V).T U).hom ≫ Z ◁ (K V).β U) ⊗≫
          Z ◁ U ◁ cmpHom K K' V := by
      rw [(K V).u_β]
    _ = _ := by monoidal

/-- The comparison respects the multiplications. -/
theorem mu_cmp (V : C) :
    mu K V ≫ cmpHom K K' V =
      (map K (cmpHom K K' V) ≫ cmpHom K K' (K' V).T) ≫ mu K' V := by
  apply (K (K V).T).hom_ext₀
  intro Z
  rw [MonoidalCategory.whiskerLeft_comp, u_mu_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, u_map_assoc, u_cmpHom_assoc,
    u_mu]
  exact (cmp_β K K' V Z).symm

/-- The comparison carries the action of a half-braiding to its action. -/
@[reassoc]
theorem cmp_actionOfBraiding {M : C} (b : HalfBraiding M) :
    cmpHom K K' M ≫ actionOfBraiding K' b = actionOfBraiding K b := by
  refine (actionOfBraiding_eq K fun Z => ?_).symm
  rw [MonoidalCategory.whiskerLeft_comp, u_cmpHom_assoc, u_actionOfBraiding]

/-- The comparison respects the morphisms `R`. -/
theorem rMatrix_cmp (X Y : C) :
    rMatrix K X Y ≫ (cmpHom K K' Y ⊗ₘ cmpHom K K' X) = rMatrix K' X Y := by
  rw [rMatrix_tensorHom, ι_cmp, ← Category.assoc, u_cmpHom]
  rfl

/-- Composing the two universal families with two morphisms, one after the other. -/
theorem comulFamily_comp_hom {V W A B : C} (f : (K V).T ⟶ A)
    (g : (K W).T ⟶ B) (Z : C) :
    ((α_ V W Z).hom ≫ V ◁ (K W).u Z ≫ (α_ V Z (K W).T).inv ≫ (K V).u Z ▷ (K W).T ≫
        (α_ Z (K V).T (K W).T).hom) ≫ Z ◁ (f ⊗ₘ g) =
      (α_ V W Z).hom ≫ V ◁ ((K W).u Z ≫ Z ◁ g) ≫ (α_ V Z B).inv ≫
        ((K V).u Z ≫ Z ◁ f) ▷ B ≫ (α_ Z A B).hom := by
  rw [MonoidalCategory.tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ V ◁ (K W).u Z ⊗≫ ((K V).u Z ▷ (K W).T ≫ (Z ⊗ (K V).T) ◁ g) ⊗≫
          Z ◁ f ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

variable [LeftRigidCategory C]

/-- The comparison respects the comonoidal structures. -/
theorem comul_cmp (V W : C) :
    comul K V W ≫ (cmpHom K K' V ⊗ₘ cmpHom K K' W) =
      cmpHom K K' (V ⊗ W) ≫ comul K' V W := by
  apply (K (V ⊗ W)).hom_ext₀
  intro Z
  simp only [MonoidalCategory.whiskerLeft_comp, u_cmpHom_assoc]
  rw [u_comul, ← Category.assoc, u_comul]
  refine (comulFamily_comp_hom K _ _ Z).trans ?_
  simp only [u_cmpHom]

/-- The comparison respects the counits. -/
theorem comulUnit_cmp : cmpHom K K' (𝟙_ C) ≫ comulUnit K' = comulUnit K := by
  apply (K (𝟙_ C)).hom_ext₀
  intro Z
  rw [MonoidalCategory.whiskerLeft_comp, u_cmpHom_assoc, u_comulUnit, u_comulUnit]

end CategoryTheory.CentralMonad
