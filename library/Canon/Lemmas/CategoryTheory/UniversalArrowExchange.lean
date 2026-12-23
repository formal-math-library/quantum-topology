import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Universal arrows and base change for right adjoints

In a strict square `G ⋙ v = u ⋙ G'` let every object `W` have an arrow `ε : u P ⟶ W` that is
final among arrows out of values of `u`, and whose image in the square is final among arrows out
of values of `v` to `G' W`: base change for the right adjoints of `u` and `v`.  Then `v` carries
universal arrows to `G` to universal arrows to `G'`.  The same is true for a square that commutes up
to a natural transformation.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.map_of_final`: universal arrows are kept.
* `CategoryTheory.Functor.IsUniversalArrowTo.map_of_mate`: natural transformations.
-/

namespace CategoryTheory.Functor.IsUniversalArrowTo

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {G : D ⥤ C} {G' : D' ⥤ C'} {v : C ⥤ C'} {u : D ⥤ D'}

/-- **Base change for right adjoints keeps universal arrows.** -/
theorem map_of_final (sq : G ⋙ v = u ⋙ G') {M : C} {N : D} {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η)
    (h : ∀ W : D', ∃ (P : D) (ε : u.obj P ⟶ W),
      (∀ N₀ : D, Function.Bijective fun ψ : N₀ ⟶ P => u.map ψ ≫ ε) ∧
      ∀ M₀ : C, Function.Bijective fun g : M₀ ⟶ G.obj P =>
        v.map g ≫ eqToHom (congr_obj sq P) ≫ G'.map ε) :
    G'.IsUniversalArrowTo (v.map η ≫ eqToHom (congr_obj sq N)) := by
  intro W
  obtain ⟨P, ε, hu, hv⟩ := h W
  have e : (fun φ : u.obj N ⟶ W => (v.map η ≫ eqToHom (congr_obj sq N)) ≫ G'.map φ) ∘
      (fun ψ : N ⟶ P => u.map ψ ≫ ε) =
      (fun g : M ⟶ G.obj P => v.map g ≫ eqToHom (congr_obj sq P) ≫ G'.map ε) ∘
        fun ψ : N ⟶ P => η ≫ G.map ψ := funext fun ψ => by
    have hn := congr_hom sq ψ
    dsimp at hn
    simp [hn]
  exact (Function.Bijective.of_comp_iff _ (hu N)).1 (e ▸ (hv M).comp (hη P))

/-- Let `e : G ⋙ v ⟶ u ⋙ G'` be the mate of an isomorphism between compositions with right adjoints
of `u` and `v`. Then universal arrows to `G` induce universal arrows to `G'`. -/
theorem map_of_mate {u' : D' ⥤ D} {v' : C' ⥤ C} (adj₁ : u ⊣ u') (adj₂ : v ⊣ v')
    (β : TwoSquare u' G' G v') [∀ W, IsIso (β.app W)] {M : C} {N : D} {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η) :
    G'.IsUniversalArrowTo (v.map η ≫ ((mateEquiv adj₁ adj₂).symm β).app N) := fun W ↦ by
  have h : adj₂.homEquiv M (G'.obj W) ∘
      (fun φ ↦ (v.map η ≫ ((mateEquiv adj₁ adj₂).symm β).app N) ≫ G'.map φ) =
        (asIso (β.app W)).homToEquiv ∘ (fun φ ↦ η ≫ G.map φ) ∘ adj₁.homEquiv N W :=
    funext fun φ ↦ by
      have h₁ := unit_mateEquiv_symm adj₁ adj₂ β N
      have h₂ := β.naturality φ
      simp only [Function.comp_apply, Iso.homToEquiv_apply, asIso_hom, Adjunction.homEquiv_unit,
        Functor.comp_map, Functor.map_comp, Category.assoc, Functor.comp_obj] at h₁ h₂ ⊢
      rw [h₂, reassoc_of% h₁]
      simp
  rw [← (adj₂.homEquiv M (G'.obj W)).comp_bijective, h, Equiv.comp_bijective, Equiv.bijective_comp]
  exact hη _

end CategoryTheory.Functor.IsUniversalArrowTo
