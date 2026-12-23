import Canon.Lemmas.IntegralTransform.FreeComparison

/-!
# Equivalences over a conservative right adjoint

An endofunctor `φ` with a right adjoint of a category with a conservative right adjoint `P` to a
base, with `φ ⋙ P ≅ P`, is an equivalence as soon as the induced maps of free objects are
invertible at objects whose maps detect isomorphisms in the base.  This is
`InfinityCat.TwoCells.isEquivalence_of_forgetful` for categories, stated without bicategories.

## Main results

* `CategoryTheory.Adjunction.isEquivalence_of_forgetful`: the criterion.
-/

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {P : D ⥤ C} {φ r : D ⥤ D}

/-- The mate of an isomorphism over the forgetful functor, as a map of free functors. -/
def forgetfulMate (adj : L ⊣ P) (γ : P ≅ φ ⋙ P) : L ⟶ L ⋙ φ where
  app x := (adj.homEquiv x _).symm (adj.unit.app x ≫ γ.hom.app (L.obj x))
  naturality x x' f := by
    refine (adj.homEquiv x _).injective ?_
    simp [homEquiv_unit, homEquiv_counit]
    have h := γ.hom.naturality (L.map f)
    dsimp at h
    rw [← h, unit_naturality_assoc]

/-- **The criterion.** -/
theorem isEquivalence_of_forgetful (adj : L ⊣ P) (adj' : φ ⊣ r) [P.ReflectsIsomorphisms]
    (γ : P ≅ φ ⋙ P) (G : Set C)
    (hG : ∀ ⦃a b : C⦄ (e : a ⟶ b),
      (∀ x ∈ G, Function.Bijective fun s : x ⟶ a => s ≫ e) → IsIso e)
    (hm : ∀ x ∈ G, IsIso ((forgetfulMate adj γ).app x)) : φ.IsEquivalence := by
  have hν : IsIso (forgetfulMate adj γ) :=
    adj.isIso_of_detects (adj.comp adj') _ G hG hm
  let c := conjugateEquiv (adj.comp adj') adj (forgetfulMate adj γ)
  have : IsIso c := inferInstance
  have hc : ∀ y : D, P.map (adj'.unit.app y) ≫ c.app (φ.obj y) = γ.hom.app y := fun y => by
    have h₁ := γ.hom.naturality (adj.counit.app y)
    have h₂ : adj.unit.app (P.obj y) ≫ P.map ((forgetfulMate adj γ).app (P.obj y)) =
        adj.unit.app (P.obj y) ≫ γ.hom.app (L.obj (P.obj y)) :=
      (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    dsimp at h₁ h₂
    simp only [c, conjugateEquiv_apply_app, comp_counit_app, Functor.comp_obj,
      ← Functor.map_comp]
    have h₃ : L.map (P.map (adj'.unit.app y)) ≫ (forgetfulMate adj γ).app _ ≫
        φ.map (adj.counit.app _) ≫ adj'.counit.app (φ.obj y) =
        (forgetfulMate adj γ).app (P.obj y) ≫ φ.map (adj.counit.app y) := by
      dsimp
      rw [(forgetfulMate adj γ).naturality_assoc, Functor.comp_map, ← Functor.map_comp_assoc φ,
        counit_naturality, Functor.map_comp φ, Category.assoc, adj'.left_triangle_components,
        Category.comp_id]
    dsimp at h₃ ⊢
    rw [← unit_naturality_assoc, ← Functor.map_comp, h₃, Functor.map_comp, reassoc_of% h₂, ← h₁,
      right_triangle_components_assoc]
  have : IsIso adj'.unit := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun y => by
    have : IsIso (P.map (adj'.unit.app y)) := by
      rw [(IsIso.eq_comp_inv (c.app (φ.obj y))).2 (hc y)]
      infer_instance
    exact isIso_of_reflects_iso _ P
  have hrefl : r.ReflectsIsomorphisms := ⟨fun {z z'} g hg => by
    have h₀ : IsIso ((r ⋙ P).map g) := by dsimp; infer_instance
    have : IsIso (P.map g) := (NatIso.isIso_map_iff (asIso c) g).1 h₀
    exact isIso_of_reflects_iso g P⟩
  have : IsIso adj'.counit := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun z => by
    have : IsIso (r.map (adj'.counit.app z)) := by
      rw [(IsIso.eq_inv_comp (adj'.unit.app (r.obj z))).2 (adj'.right_triangle_components z)]
      erw [Category.comp_id]
      infer_instance
    exact isIso_of_reflects_iso _ r
  exact adj'.toEquivalence.isEquivalence_functor

end CategoryTheory.Adjunction
