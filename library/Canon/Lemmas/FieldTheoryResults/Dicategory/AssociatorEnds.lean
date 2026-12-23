/-
The horizontal associator of a dicategory object can be set beside a fourth 1-cell.
-/
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# The ends of the horizontal associator

The pentagon of the horizontal associator sets the associator of three 1-cells beside a fourth one,
on its right and on its left.  An arrow of 1-cells can be set beside a further 1-cell exactly when
its end there is an identity.

* `FieldTheoryResults.Dicategory.Operations.exists_beside_right_iff` and
  `FieldTheoryResults.Dicategory.Operations.exists_beside_left_iff`: any arrow of 1-cells.
* `FieldTheoryResults.Dicategory.AssociatorTransformations.exists_hassoc_beside`: the associator.
-/

universe u v

namespace FieldTheoryResults.Dicategory

open CategoryTheory ConcreteTwoCategory

variable {K : ConcreteTwoCategory.{u, v}} {O : Operations K}

/-- An arrow of 1-cells can be set beside a further 1-cell on its right, which stays as it is,
exactly when its target is an identity. -/
theorem Operations.exists_beside_right_iff {D D' : O.C₁.carrier} (f : D ⟶ D') (G : O.C₁.carrier)
    (e : O.tgt₀ D = O.src₀ G) (e' : O.tgt₀ D' = O.src₀ G) :
    (∃ m : (⟨D, G, e⟩ : O.H.carrier) ⟶ ⟨D', G, e'⟩, m.fst = f ∧ m.snd = 𝟙 G) ↔
      IsEqToHom (Hom.map O.t₀ f) := by
  constructor
  · rintro ⟨m, rfl, hm⟩
    have w := m.w
    rw [hm, Functor.map_id, Category.comp_id] at w
    exact ⟨e.trans e'.symm, (cancel_mono (eqToHom e')).1 (w.trans (eqToHom_trans _ _).symm)⟩
  · rintro ⟨h, hf⟩
    refine ⟨⟨f, 𝟙 G, ?_⟩, rfl, rfl⟩
    rw [Functor.map_id, Category.comp_id]
    exact (congrArg (· ≫ eqToHom e') hf).trans (eqToHom_trans h e')

/-- An arrow of 1-cells can be set beside a further 1-cell on its left, which stays as it is,
exactly when its source is an identity. -/
theorem Operations.exists_beside_left_iff {D D' : O.C₁.carrier} (f : D ⟶ D') (A : O.C₁.carrier)
    (e : O.tgt₀ A = O.src₀ D) (e' : O.tgt₀ A = O.src₀ D') :
    (∃ m : (⟨A, D, e⟩ : O.H.carrier) ⟶ ⟨A, D', e'⟩, m.fst = 𝟙 A ∧ m.snd = f) ↔
      IsEqToHom (Hom.map O.s₀ f) := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have w := m.w
    rw [hm, Functor.map_id, Category.id_comp] at w
    exact ⟨e.symm.trans e', (cancel_epi (eqToHom e)).1 (w.symm.trans (eqToHom_trans _ _).symm)⟩
  · rintro ⟨h, hf⟩
    refine ⟨⟨𝟙 A, f, ?_⟩, rfl, rfl⟩
    rw [Functor.map_id, Category.id_comp]
    exact ((congrArg (eqToHom e ≫ ·) hf).trans (eqToHom_trans e h)).symm

/-- The horizontal associator of three 1-cells can be set beside a fourth, on its right and on its
left, as the pentagon axiom does. -/
theorem AssociatorTransformations.exists_hassoc_beside (C : AssociatorTransformations O)
    (A D E F G : O.C₁.carrier) (a : O.tgt₀ A = O.src₀ D) (e : O.tgt₀ D = O.src₀ E)
    (e' : O.tgt₀ E = O.src₀ F) (e'' : O.tgt₀ F = O.src₀ G) :
    (∃ m : (⟨O.compH (O.compH D E e) F (Operations.compH_left e e'), G,
          (O.tgt₀_compH _ _ _).trans e''⟩ : O.H.carrier) ⟶
        ⟨O.compH D (O.compH E F e') (Operations.compH_right e e'), G,
          (O.tgt₀_compH _ _ _).trans ((O.tgt₀_compH _ _ _).trans e'')⟩,
      m.fst = (C.hassoc D E F e e').hom ∧ m.snd = 𝟙 G) ∧
    ∃ m : (⟨A, O.compH (O.compH D E e) F (Operations.compH_left e e'),
          a.trans ((O.src₀_compH _ _ _).trans (O.src₀_compH _ _ _)).symm⟩ : O.H.carrier) ⟶
        ⟨A, O.compH D (O.compH E F e') (Operations.compH_right e e'),
          a.trans (O.src₀_compH _ _ _).symm⟩,
      m.fst = 𝟙 A ∧ m.snd = (C.hassoc D E F e e').hom :=
  ⟨(Operations.exists_beside_right_iff _ _ _ _).2 (C.hassoc_target D E F e e'),
    (Operations.exists_beside_left_iff _ _ _ _).2 (C.hassoc_source D E F e e')⟩

end FieldTheoryResults.Dicategory
