import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.HomCongr

/-!
# Natural bijections between morphisms, carried along equivalences

Let the morphisms between the objects of two categories, seen in a third one, be the morphisms
`A Y ⟶ Q (B X)` for equivalences `A` and `B`. Then a natural bijection between two such families of
morphisms is one between the morphisms `n ⟶ Q v`.
-/

namespace CategoryTheory

variable {U U' K K' V V' N N' D D' : Type*} [Category* U] [Category* U'] [Category* K]
  [Category* K'] [Category* V] [Category* V'] [Category* N] [Category* N'] [Category* D]
  [Category* D']

/-- Natural bijections between sets of morphisms, carried along equivalences. -/
theorem exists_natural_equiv {a : K ⥤ D} {b : U ⥤ D} {a' : K' ⥤ D'} {b' : U' ⥤ D'} (A : K ≌ N)
    (B : U ≌ V) {A' : K' ⥤ N'} {B' : U' ⥤ V'} {Q : V ⥤ N} {Q' : V' ⥤ N'} {e : K ⥤ K'} {f : U ⥤ U'}
    {β : ∀ Y X, (a.obj Y ⟶ b.obj X) ≃ (a'.obj (e.obj Y) ⟶ b'.obj (f.obj X))}
    (hβ : ∀ {Y Y₁ X X₁} (y : Y₁ ⟶ Y) (x : X ⟶ X₁) g, β Y₁ X₁ (a.map y ≫ g ≫ b.map x) =
      a'.map (e.map y) ≫ β Y X g ≫ b'.map (f.map x))
    {γ : ∀ Y X, (a.obj Y ⟶ b.obj X) ≃ (A.functor.obj Y ⟶ Q.obj (B.functor.obj X))}
    (hγ : ∀ {Y Y₁ X X₁} (y : Y₁ ⟶ Y) (x : X ⟶ X₁) g, γ Y₁ X₁ (a.map y ≫ g ≫ b.map x) =
      A.functor.map y ≫ γ Y X g ≫ Q.map (B.functor.map x))
    {γ' : ∀ Y X, (a'.obj Y ⟶ b'.obj X) ≃ (A'.obj Y ⟶ Q'.obj (B'.obj X))}
    (hγ' : ∀ {Y Y₁ X X₁} (y : Y₁ ⟶ Y) (x : X ⟶ X₁) g, γ' Y₁ X₁ (a'.map y ≫ g ≫ b'.map x) =
      A'.map y ≫ γ' Y X g ≫ Q'.map (B'.map x)) :
    ∃ α : ∀ n v, (n ⟶ Q.obj v) ≃
        ((A.inverse ⋙ e ⋙ A').obj n ⟶ Q'.obj ((B.inverse ⋙ f ⋙ B').obj v)),
      (∀ {n n₁} (y : n₁ ⟶ n) {v} (g : n ⟶ Q.obj v),
        α n₁ v (y ≫ g) = (A.inverse ⋙ e ⋙ A').map y ≫ α n v g) ∧
      ∀ {n v v₁} (g : n ⟶ Q.obj v) (x : v ⟶ v₁),
        α n v₁ (g ≫ Q.map x) = α n v g ≫ Q'.map ((B.inverse ⋙ f ⋙ B').map x) := by
  let δ (n : N) (v : V) : (n ⟶ Q.obj v) ≃
      (A.functor.obj (A.inverse.obj n) ⟶ Q.obj (B.functor.obj (B.inverse.obj v))) :=
    ((A.counitIso.app n).symm.homCongr (Q.mapIso (B.counitIso.app v)).symm)
  have hδ {n n₁ : N} {v v₁ : V} (y : n₁ ⟶ n) (x : v ⟶ v₁) (g : n ⟶ Q.obj v) :
      δ n₁ v₁ (y ≫ g ≫ Q.map x) = A.functor.map (A.inverse.map y) ≫ δ n v g ≫
        Q.map (B.functor.map (B.inverse.map x)) := by
    simp [δ, ← Functor.map_comp]
  let α (n v) := (δ n v).trans (((γ _ _).symm.trans (β _ _)).trans (γ' _ _))
  have hα {n n₁ : N} {v v₁ : V} (y : n₁ ⟶ n) (x : v ⟶ v₁) (g : n ⟶ Q.obj v) :
      α n₁ v₁ (y ≫ g ≫ Q.map x) = A'.map (e.map (A.inverse.map y)) ≫ α n v g ≫
        Q'.map (B'.map (f.map (B.inverse.map x))) := by
    obtain ⟨h, hh⟩ := (γ _ _).surjective (δ n v g)
    have h₁ : (γ _ _).symm (δ n₁ v₁ (y ≫ g ≫ Q.map x)) =
        a.map (A.inverse.map y) ≫ h ≫ b.map (B.inverse.map x) := by
      rw [Equiv.symm_apply_eq, hγ, hδ, hh]
    simp only [α, Equiv.trans_apply, h₁, ← hh, Equiv.symm_apply_apply, hβ, hγ']
  exact ⟨α, fun {n n₁} y {v} g => by simpa using hα y (𝟙 v) g,
    fun {n v v₁} g x => by simpa using hα (𝟙 n) x g⟩

end CategoryTheory
