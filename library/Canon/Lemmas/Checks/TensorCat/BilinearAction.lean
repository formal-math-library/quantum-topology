/-
Linear module categories through the tensor product of linear categories.
-/
import Canon.TensorCat.DeligneProduct
import Canon.TensorCat.ModuleCategory

/-!
# Linear module categories as linear functors on a tensor product of categories

Cooke (Definition 1.11) gives the action of a `k`-linear monoidal category `C` on a `k`-linear
category `M` as a functor on the tensor product `C ⊗ₖ M` of linear categories.  Mathlib's actions
are functors on `C × M`, and `TensorCat.ActionLinear` asks them to be bilinear on morphisms.

* `actionLinear_iff_exists_functor`: an action is bilinear exactly when it factors through a
  `k`-linear functor `C ⊗ₖ M ⥤ M`.
-/

universe w v u₁ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorProduct

namespace Checks.BilinearAction

variable (k : Type w) [CommRing k] (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C]
  (M : Type u₂) [Category.{v} M] [Preadditive M] [Linear k M]

/-- The universal bilinear functor from `C × M` to the tensor product `C ⊗ₖ M` of linear categories,
which sends `(f, g)` to `f ⊗ g`. -/
def pair : C × M ⥤ LinearProduct k C M where
  obj p := p
  map f := LinearProduct.homMk f.1 f.2

variable [MonoidalCategory C] [MonoidalLeftAction C M]

variable {k C M}

/-- The linear extension of `f ⊗ g ↦ f ⊙ₗₘ g`, for an action that is bilinear on morphisms. -/
def homMap (h : ActionLinear k C M) (p q : LinearProduct k C M) :
    (p ⟶ q) →ₗ[k] (p.1 ⊙ₗ p.2 ⟶ q.1 ⊙ₗ q.2) :=
  TensorProduct.lift (LinearMap.mk₂ k (fun (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) => f ⊙ₗₘ g)
    (fun f f' g => by simp [actionHom_def, h.add_actionHomLeft])
    (fun r f g => by simp [actionHom_def, h.smul_actionHomLeft])
    (fun f g g' => by simp [actionHom_def, h.actionHomRight_add])
    (fun r f g => by simp [actionHom_def, h.actionHomRight_smul]))

/-- The linear functor `C ⊗ₖ M ⥤ M` given by an action that is bilinear on morphisms. -/
def ofActionLinear (h : ActionLinear k C M) : LinearProduct k C M ⥤ M where
  obj p := p.1 ⊙ₗ p.2
  map {p q} := homMap h p q
  map_id p := by
    change 𝟙 p.1 ⊙ₗₘ 𝟙 p.2 = _
    rw [actionHom_id, id_actionHomLeft]
  map_comp {p q r} s t := by
    induction s using LinearProduct.hom_induction with
    | add s s' hs hs' => rw [Preadditive.add_comp, map_add, map_add, Preadditive.add_comp, hs, hs']
    | homMk f g =>
      induction t using LinearProduct.hom_induction with
      | add t t' ht ht' =>
        rw [Preadditive.comp_add, map_add, map_add, Preadditive.comp_add, ht, ht']
      | homMk f' g' => exact actionHom_comp f f' g g'

variable (k C M)

/-- **Linear module categories in the form of Cooke, Definition 1.11.**  An action of `C` on `M` is
bilinear on morphisms if and only if it comes from a `k`-linear functor `C ⊗ₖ M ⥤ M`. -/
theorem actionLinear_iff_exists_functor :
    ActionLinear k C M ↔ ∃ (F : LinearProduct k C M ⥤ M) (_ : F.Additive) (_ : F.Linear k),
      Nonempty (pair k C M ⋙ F ≅ Functor.uncurry.obj (curriedAction C M)) := by
  constructor
  · intro h
    exact ⟨ofActionLinear h, ⟨fun {p q f g} => map_add (homMap h p q) f g⟩,
      ⟨fun {p q} f r => map_smul (homMap h p q) r f⟩,
      ⟨NatIso.ofComponents (fun p => Iso.refl _) fun {p q} f => by
        change (f.1 ⊙ₗₘ f.2) ≫ 𝟙 _ = 𝟙 _ ≫ f.1 ⊵ₗ p.2 ≫ q.1 ⊴ₗ f.2
        rw [Category.comp_id, Category.id_comp, actionHom_def]⟩⟩
  · rintro ⟨F, _, _, ⟨α⟩⟩
    have key : ∀ (c c' : C) (m m' : M), ∃ E : (c ⟶ c') ⊗[k] (m ⟶ m') →ₗ[k] (c ⊙ₗ m ⟶ c' ⊙ₗ m'),
        ∀ (f : c ⟶ c') (g : m ⟶ m'), f ⊙ₗₘ g = E (f ⊗ₜ g) := fun c c' m m' =>
      ⟨(Linear.homCongr k (α.app (c, m)) (α.app (c', m'))).toLinearMap ∘ₗ
        F.mapLinearMap k (X := (c, m)) (Y := (c', m')), fun f g =>
          (actionHom_def f g).trans ((NatIso.naturality_1 α (Prod.mkHom f g)).symm.trans
            (Category.assoc _ _ _).symm)⟩
    refine ⟨fun {c c'} f g m => ?_, fun c {m m'} f g => ?_, fun r {c c'} f m => ?_,
      fun r c {m m'} f => ?_⟩
    · obtain ⟨E, hE⟩ := key c c' m m
      simp only [← actionHom_id, hE, TensorProduct.add_tmul, map_add]
    · obtain ⟨E, hE⟩ := key c c m m'
      simp only [← id_actionHom, hE, TensorProduct.tmul_add, map_add]
    · obtain ⟨E, hE⟩ := key c c' m m
      simp only [← actionHom_id, hE, ← TensorProduct.smul_tmul', map_smul]
    · obtain ⟨E, hE⟩ := key c c m m'
      simp only [← id_actionHom, hE, TensorProduct.tmul_smul, map_smul]

end Checks.BilinearAction
