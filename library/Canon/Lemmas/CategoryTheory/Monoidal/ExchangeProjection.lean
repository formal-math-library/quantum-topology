import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange

/-!
# Projection maps and exchange maps

In a square of monoidal left adjoints commuting up to a monoidal transformation the projection
maps of the two sides correspond under the exchange maps. So the projection formula for the
first side holds as soon as it holds after every functor of a jointly conservative family which
has invertible exchange maps. This is how the projection formula for pushforward along an affine
map of stacks reduces to restriction of scalars of modules at each point.

## Main results

* `CategoryTheory.Adjunction.map_projectionMap_exchangeMap`: the compatibility.
* `CategoryTheory.Adjunction.isIso_map_projectionMap`: the projection map after `Q`.
-/

namespace CategoryTheory.Adjunction

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
  {P : A ⥤ B} {Q : A ⥤ A'} {P' : A' ⥤ B'} {Q' : B ⥤ B'}
  [P.Monoidal] [Q.Monoidal] [P'.Monoidal] [Q'.Monoidal]
  {R : B ⥤ A} {R' : B' ⥤ A'} (adjP : P ⊣ R) (adjP' : P' ⊣ R')
  (e : Q ⋙ P' ⟶ P ⋙ Q') [NatTrans.IsMonoidal e]

/-- A monoidal transformation of composites commutes with the comparison maps of tensor
products. -/
theorem app_tensor_comp_δ (X Y : A) :
    e.app (X ⊗ Y) ≫ Q'.map (δ P X Y) ≫ δ Q' _ _ =
      P'.map (δ Q X Y) ≫ δ P' _ _ ≫ (e.app X ⊗ₘ e.app Y) := by
  have h := NatTrans.IsMonoidal.tensor (τ := e) X Y
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj, assoc] at h
  rw [← cancel_epi (P'.map (μ Q X Y)), ← cancel_epi (μ P' (Q.obj X) (Q.obj Y)),
    reassoc_of% h]
  simp [← Functor.map_comp_assoc]

/-- The projection map of `P`, moved by `Q` and the exchange map, is the projection map of `P'`
at the exchanged objects. -/
theorem map_projectionMap_exchangeMap (X : A) (Y : B) :
    Q.map (adjP.projectionMap X Y) ≫ exchangeMap adjP adjP' e (P.obj X ⊗ Y) ≫
        R'.map (δ Q' (P.obj X) Y) =
      δ Q X (R.obj Y) ≫ Q.obj X ◁ exchangeMap adjP adjP' e Y ≫
        adjP'.projectionMap (Q.obj X) (Q'.obj Y) ≫ R'.map (e.app X ▷ Q'.obj Y) := by
  have hc : P.map (adjP.projectionMap X Y) ≫ adjP.counit.app (P.obj X ⊗ Y) =
      δ P X (R.obj Y) ≫ P.obj X ◁ adjP.counit.app Y := by
    simp [projectionMap, homEquiv_unit]
  have hn := e.naturality (adjP.projectionMap X Y)
  simp only [Functor.comp_map] at hn
  have hy : P'.map (exchangeMap adjP adjP' e Y) ≫ adjP'.counit.app (Q'.obj Y) =
      e.app (R.obj Y) ≫ Q'.map (adjP.counit.app Y) := by
    simp [exchangeMap, homEquiv_unit]
  have hp : adjP'.projectionMap (Q.obj X) (Q'.obj Y) = adjP'.homEquiv _ _
      (δ P' (Q.obj X) (R'.obj (Q'.obj Y)) ≫ P'.obj (Q.obj X) ◁ adjP'.counit.app (Q'.obj Y)) :=
    rfl
  rw [exchangeMap, hp, ← homEquiv_naturality_right,
    ← homEquiv_naturality_left, ← homEquiv_naturality_right, ← homEquiv_naturality_left,
    ← homEquiv_naturality_left]
  congr 1
  simp only [assoc]
  rw [reassoc_of% hn, ← Q'.map_comp_assoc, hc, Functor.map_comp, assoc]
  dsimp only [Functor.id_obj, Functor.comp_obj] at hy ⊢
  rw [← δ_natural_right,
    reassoc_of% (app_tensor_comp_δ e X (R.obj Y)), ← δ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hy, MonoidalCategory.whiskerLeft_comp, assoc,
    MonoidalCategory.tensorHom_def', assoc, ← whisker_exchange]

/-- The projection map of `P` becomes invertible after `Q` when the exchange maps and the
projection map of `P'` are invertible. -/
theorem isIso_map_projectionMap (X : A) (Y : B) [IsIso e]
    [IsIso (exchangeMap adjP adjP' e Y)] [IsIso (exchangeMap adjP adjP' e (P.obj X ⊗ Y))]
    [IsIso (adjP'.projectionMap (Q.obj X) (Q'.obj Y))] :
    IsIso (Q.map (adjP.projectionMap X Y)) := by
  have h := map_projectionMap_exchangeMap adjP adjP' e X Y
  have : IsIso (Q.map (adjP.projectionMap X Y) ≫ exchangeMap adjP adjP' e (P.obj X ⊗ Y) ≫
      R'.map (δ Q' (P.obj X) Y)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (exchangeMap adjP adjP' e (P.obj X ⊗ Y) ≫
    R'.map (δ Q' (P.obj X) Y))

end CategoryTheory.Adjunction
