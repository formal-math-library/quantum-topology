/-
Families of morphisms natural in two vector spaces.
-/
import Canon.Lemmas.TensorCat.Dual.VectTensorator

/-!
# Families of morphisms natural in two vector spaces

* `Checks.eq_of_naturality_of_unit₂`: two such families, out of a functor that is right exact and
  linear in each variable, agree as soon as they agree at the one-dimensional spaces.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w

namespace Checks

/-- Two families of morphisms that are natural in two vector spaces, out of a functor that is right
exact and linear in each variable, agree as soon as they agree at the one-dimensional spaces. -/
theorem eq_of_naturality_of_unit₂ {k : Type w} [Field k] {L : Type (w + 1)} [Category.{w} L]
    [Preadditive L] [Linear k L] {G G' : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ L}
    (hG : IsRightExactBilinear k G)
    {a b : ∀ V W : FGModuleCat.{w} k, (G.obj V).obj W ⟶ (G'.obj V).obj W}
    (ha : ∀ {V V' W W' : FGModuleCat.{w} k} (f : V ⟶ V') (g : W ⟶ W'),
      (G.map f).app W ≫ (G.obj V').map g ≫ a V' W' = a V W ≫ (G'.map f).app W ≫ (G'.obj V').map g)
    (hb : ∀ {V V' W W' : FGModuleCat.{w} k} (f : V ⟶ V') (g : W ⟶ W'),
      (G.map f).app W ≫ (G.obj V').map g ≫ b V' W' = b V W ≫ (G'.map f).app W ≫ (G'.obj V').map g)
    (h : a (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) =
      b (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k))) : a = b := by
  have key {c : ∀ V W : FGModuleCat.{w} k, (G.obj V).obj W ⟶ (G'.obj V).obj W}
      (hc : ∀ {V V' W W' : FGModuleCat.{w} k} (f : V ⟶ V') (g : W ⟶ W'),
        (G.map f).app W ≫ (G.obj V').map g ≫ c V' W' =
          c V W ≫ (G'.map f).app W ≫ (G'.obj V').map g) :
      ∃ α : G ⟶ G', ∀ V W, (α.app V).app W = c V W :=
    ⟨{ app := fun V =>
        { app := c V
          naturality := fun W W' g => by simpa using hc (𝟙 V) g }
       naturality := fun V V' f => by
        ext W
        simpa using hc f (𝟙 W) }, fun _ _ => rfl⟩
  obtain ⟨α, hα⟩ := key ha
  obtain ⟨β, hβ⟩ := key hb
  obtain rfl : α = β := natTrans₂_ext_of_app_unit hG (by rw [hα, hβ, h])
  funext V W
  rw [← hα, hβ]

end Checks
