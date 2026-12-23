import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Types.Basic

/-!
# Absolute colimits of sets

A colimit of sets is kept by every functor as soon as it can be computed at one object `o` of the
diagram, up to maps with sections, and one span of the diagram joins any two elements at `o` with
the same image.

## Main result

* `Checks.AbsoluteColimit.nonempty_isColimit_mapCocone`
-/

open CategoryTheory Limits

namespace Checks.AbsoluteColimit

universe w v u v' u'

variable {J : Type u} [Category.{v} J] {D : J ⥤ Type w}

/-- **An absolute colimit.**  Let the leg of a cocone of sets at `o` be onto, let every object have
a map to one that is covered by an object over `o`, and let the elements at `o` with the same image
be joined by elements at `m`.  Then the image of the cocone under every functor is a colimit
cocone. -/
theorem nonempty_isColimit_mapCocone (c : Cocone D) {o : J}
    (hsurj : Function.Surjective (c.ι.app o))
    (hmove : ∀ x : J, ∃ (y z : J) (_ : x ⟶ y) (g : z ⟶ y) (_ : z ⟶ o),
      Function.Surjective (D.map g))
    {m l r : J} (p : m ⟶ l) (i : o ⟶ l) (p' : m ⟶ r) (i' : o ⟶ r)
    (hker : ∀ a b : D.obj o, c.ι.app o a = c.ι.app o b →
      ∃ e, D.map p e = D.map i a ∧ D.map p' e = D.map i' b)
    {C : Type u'} [Category.{v'} C] (Φ : Type w ⥤ C) : Nonempty (IsColimit (Φ.mapCocone c)) := by
  let σ : c.pt ⟶ D.obj o := ↾Function.surjInv hsurj
  have hσ : σ ≫ c.ι.app o = 𝟙 _ := by
    ext t
    exact Function.surjInv_eq hsurj t
  choose e he he' using fun a => hker a (σ (c.ι.app o a)) (Function.surjInv_eq hsurj _).symm
  let ε : D.obj o ⟶ D.obj m := ↾e
  have ho (s : Cocone (D ⋙ Φ)) :
      s.ι.app o = Φ.map (c.ι.app o ≫ σ) ≫ s.ι.app o := by
    have h : ε ≫ D.map p = D.map i := by
      ext a
      exact he a
    have h' : ε ≫ D.map p' = (c.ι.app o ≫ σ) ≫ D.map i' := by
      ext a
      exact he' a
    have e₁ := s.w i
    have e₂ := s.w p
    have e₃ := s.w p'
    have e₄ := s.w i'
    simp only [Functor.comp_map] at e₁ e₂ e₃ e₄
    calc s.ι.app o = Φ.map (D.map i) ≫ s.ι.app l := e₁.symm
      _ = Φ.map ε ≫ s.ι.app m := by rw [← h, Φ.map_comp, Category.assoc, e₂]
      _ = Φ.map (c.ι.app o ≫ σ) ≫ s.ι.app o := by
        rw [← e₃, ← Category.assoc, ← Φ.map_comp, h', Φ.map_comp, Category.assoc, e₄]
  have hx (s : Cocone (D ⋙ Φ)) (x : J) : Φ.map (c.ι.app x) ≫ Φ.map σ ≫ s.ι.app o = s.ι.app x := by
    obtain ⟨y, z, f, g, k, hg⟩ := hmove x
    let τ : D.obj y ⟶ D.obj z := ↾Function.surjInv hg
    have hτ : τ ≫ D.map g = 𝟙 _ := by
      ext t
      exact Function.surjInv_eq hg t
    let t : D.obj x ⟶ D.obj o := D.map f ≫ τ ≫ D.map k
    have h₁ : t ≫ c.ι.app o = c.ι.app x := by
      simp only [t, Category.assoc, c.w]
      rw [← c.w g, reassoc_of% hτ, c.w]
    have h₂ : Φ.map t ≫ s.ι.app o = s.ι.app x := by
      have e₁ := s.w f
      have e₂ := s.w g
      have e₃ := s.w k
      simp only [Functor.comp_map] at e₁ e₂ e₃
      simp only [t, Φ.map_comp, Category.assoc]
      rw [e₃, ← e₂, ← Category.assoc (Φ.map τ), ← Φ.map_comp, hτ, Φ.map_id, Category.id_comp, e₁]
    calc Φ.map (c.ι.app x) ≫ Φ.map σ ≫ s.ι.app o
        = Φ.map t ≫ Φ.map (c.ι.app o ≫ σ) ≫ s.ι.app o := by
          rw [← h₁]
          simp only [Φ.map_comp, Category.assoc]
      _ = s.ι.app x := by rw [← ho, h₂]
  exact ⟨{
    desc := fun s => Φ.map σ ≫ s.ι.app o
    fac := hx
    uniq := fun s m' hm => by
      rw [← hm o]
      change m' = Φ.map σ ≫ Φ.map (c.ι.app o) ≫ m'
      rw [← Category.assoc, ← Φ.map_comp, hσ, Φ.map_id, Category.id_comp] }⟩

end Checks.AbsoluteColimit
