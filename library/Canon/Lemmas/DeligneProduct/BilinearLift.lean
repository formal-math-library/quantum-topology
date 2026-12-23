/-
The braided functor from the linear product induced by a bilinear functor of two variables.
-/
import Canon.Lemmas.TensorCat.MatCompletion
import Canon.TensorCat.DeligneProduct
import Canon.TensorCat.ProdBraided

/-!
# The functor from the linear product induced by a bilinear functor

Let `T : C × D ⥤ E` be a functor of two variables of `k`-linear categories that is bilinear on
morphisms: on each pair of morphism spaces it factors through a linear map of their tensor
product.

* `TensorCat.bilinearLift`: the functor from the `k`-linear product `C ⊗ₖ D`
  (`TensorCat.LinearProduct`) to `E` that is `T` on objects and sends a tensor `f ⊗ g` to
  `T (f, g)`; it is linear.
* `TensorCat.bilinearLiftMonoidal`, `TensorCat.bilinearLiftBraided`: it is monoidal when `T` is,
  and braided when `T` is braided for the product braiding.
-/

open CategoryTheory MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u₁ u₂ u₃

namespace TensorCat

section Lift

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}
  (hT : ∀ (X X' : C) (Y Y' : D), ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k]
    (T.obj (X, Y) ⟶ T.obj (X', Y')), ∀ f g, e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))

/-- The functor from the `k`-linear product `C ⊗ₖ D` induced by a bilinear functor `T`: it is `T`
on objects and sends a tensor `f ⊗ g` of morphisms to `T (f, g)`. -/
noncomputable def bilinearLift : LinearProduct k C D ⥤ E where
  obj p := T.obj (p.1, p.2)
  map {p q} t := (hT p.1 q.1 p.2 q.2).choose t
  map_id p := ((hT p.1 p.1 p.2 p.2).choose_spec (𝟙 p.1) (𝟙 p.2)).trans (T.map_id _)
  map_comp s t :=
    map_map₂_comp_of_tmul (hT _ _ _ _).choose (hT _ _ _ _).choose_spec (hT _ _ _ _).choose
      (hT _ _ _ _).choose_spec (hT _ _ _ _).choose (hT _ _ _ _).choose_spec s t

/-- The induced functor sends the tensor `f ⊗ g` to `T (f, g)`. -/
theorem bilinearLift_map_homMk {p q : LinearProduct k C D} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    (bilinearLift hT).map (LinearProduct.homMk f g) = T.map (Prod.mkHom f g) :=
  (hT p.1 q.1 p.2 q.2).choose_spec f g

instance bilinearLift_additive : (bilinearLift hT).Additive where
  map_add {p q s t} := (hT p.1 q.1 p.2 q.2).choose.map_add s t

instance bilinearLift_linear : (bilinearLift hT).Linear k where
  map_smul {p q} s a := (hT p.1 q.1 p.2 q.2).choose.map_smul a s

end Lift

section Monoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E]
  {T : C × D ⥤ E} [T.Monoidal]
  (hT : ∀ (X X' : C) (Y Y' : D), ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k]
    (T.obj (X, Y) ⟶ T.obj (X', Y')), ∀ f g, e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))

/-- The tensorators of a bilinear functor are natural for all morphisms of the linear
product. -/
theorem bilinearLift_tensorHom_comp_μ
    {p p' q q' : LinearProduct k C D} (s : p ⟶ p') (t : q ⟶ q') :
    ((bilinearLift hT).map s ⊗ₘ (bilinearLift hT).map t) ≫ μ T (p'.1, p'.2) (q'.1, q'.2) =
      μ T (p.1, p.2) (q.1, q.2) ≫ (bilinearLift hT).map (s ⊗ₘ t) := by
  induction s using LinearProduct.hom_induction with
  | add s s' hs hs' =>
    rw [Functor.map_add, MonoidalPreadditive.add_tensor]
    erw [Preadditive.add_comp]
    rw [hs, hs',
      show (s + s') ⊗ₘ t = (s ⊗ₘ t) + (s' ⊗ₘ t) from LinearProduct.tensorHom_add_left s s' t,
      Functor.map_add]
    exact (Preadditive.comp_add _ _ _ _ _ _).symm
  | homMk f g =>
    induction t using LinearProduct.hom_induction with
    | add t t' ht ht' =>
      rw [Functor.map_add, MonoidalPreadditive.tensor_add]
      erw [Preadditive.add_comp]
      rw [ht, ht',
        show LinearProduct.homMk f g ⊗ₘ (t + t') =
          (LinearProduct.homMk f g ⊗ₘ t) + (LinearProduct.homMk f g ⊗ₘ t') from
          LinearProduct.tensorHom_add_right _ t t',
        Functor.map_add]
      exact (Preadditive.comp_add _ _ _ _ _ _).symm
    | homMk f' g' =>
      rw [bilinearLift_map_homMk, bilinearLift_map_homMk]
      exact (μ_natural T (X := (p.1, p.2)) (Y := (p'.1, p'.2)) (X' := (q.1, q.2))
        (Y' := (q'.1, q'.2)) (Prod.mkHom f g) (Prod.mkHom f' g')).trans
        (congrArg (μ T (p.1, p.2) (q.1, q.2) ≫ ·)
          (bilinearLift_map_homMk hT (p := p ⊗ q) (q := p' ⊗ q') (f ⊗ₘ f') (g ⊗ₘ g')).symm)

/-- The functor from the linear product induced by a monoidal bilinear functor `T` is
monoidal, with the tensorator and the unit comparison of `T`. -/
@[instance_reducible]
noncomputable def bilinearLiftMonoidal : (bilinearLift hT).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso T
      μIso := fun p q => Functor.Monoidal.μIso T (p.1, p.2) (q.1, q.2)
      μIso_hom_natural_left := by
        intro p p' s q
        have key := bilinearLift_tensorHom_comp_μ hT s (𝟙 q)
        rw [(bilinearLift hT).map_id] at key
        exact (congrArg (· ≫ μ T (p'.1, p'.2) (q.1, q.2))
          (MonoidalCategory.tensorHom_id
              ((bilinearLift hT).map s) ((bilinearLift hT).obj q)).symm).trans
          key
      μIso_hom_natural_right := by
        intro q q' p t
        have key := bilinearLift_tensorHom_comp_μ hT (𝟙 p) t
        rw [(bilinearLift hT).map_id] at key
        exact (congrArg (· ≫ μ T (p.1, p.2) (q'.1, q'.2))
          (MonoidalCategory.id_tensorHom
              ((bilinearLift hT).obj p) ((bilinearLift hT).map t)).symm).trans
          key
      associativity := by
        intro p q r
        refine Eq.trans ?_ (Functor.LaxMonoidal.associativity T (p.1, p.2) (q.1, q.2)
          (r.1, r.2))
        exact congrArg (fun z => μ T (p.1, p.2) (q.1, q.2) ▷ T.obj (r.1, r.2) ≫
            μ T (p.1 ⊗ q.1, p.2 ⊗ q.2) (r.1, r.2) ≫ z)
          (bilinearLift_map_homMk hT (p := (p ⊗ q) ⊗ r) (q := p ⊗ (q ⊗ r)) (α_ p.1 q.1 r.1).hom
            (α_ p.2 q.2 r.2).hom)
      left_unitality := by
        intro p
        refine (Functor.LaxMonoidal.left_unitality T (p.1, p.2)).trans ?_
        exact congrArg (fun z => ε T ▷ T.obj (p.1, p.2) ≫ μ T (𝟙_ C, 𝟙_ D) (p.1, p.2) ≫ z)
          (bilinearLift_map_homMk hT (p := 𝟙_ (LinearProduct k C D) ⊗ p) (q := p) (λ_ p.1).hom
            (λ_ p.2).hom).symm
      right_unitality := by
        intro p
        refine (Functor.LaxMonoidal.right_unitality T (p.1, p.2)).trans ?_
        exact congrArg (fun z => T.obj (p.1, p.2) ◁ ε T ≫ μ T (p.1, p.2) (𝟙_ C, 𝟙_ D) ≫ z)
          (bilinearLift_map_homMk hT (p := p ⊗ 𝟙_ (LinearProduct k C D)) (q := p) (ρ_ p.1).hom
            (ρ_ p.2).hom).symm }

end Monoidal

section Braided

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [BraidedCategory E]
  {T : C × D ⥤ E} [T.Monoidal]
  (hT : ∀ (X X' : C) (Y Y' : D), ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k]
    (T.obj (X, Y) ⟶ T.obj (X', Y')), ∀ f g, e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))

attribute [local instance] bilinearLiftMonoidal

/-- The functor from the linear product induced by a monoidal bilinear functor that is braided for
the product braiding is braided, for the factorwise braiding of the linear product. -/
@[instance_reducible]
noncomputable def bilinearLiftBraided (hb : IsProdBraided T) : (bilinearLift hT).Braided where
  braided p q :=
    (congrArg (μ T (p.1, p.2) (q.1, q.2) ≫ ·)
      (bilinearLift_map_homMk hT (p := p ⊗ q) (q := q ⊗ p) (β_ p.1 q.1).hom
        (β_ p.2 q.2).hom)).trans
      (hb p.1 q.1 p.2 q.2)

end Braided

end TensorCat
