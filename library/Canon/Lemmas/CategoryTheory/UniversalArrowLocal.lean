import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Universality of an arrow is local on the category of targets

Let `G` have a universal arrow `η₀` out of `M`, and let squares into a family of functors `G a`,
whose functors on the targets jointly reflect isomorphisms, push both `η₀` and an arrow `η` out of
`M` to universal arrows.  Then the comparison of `η₀` with `η` is locally invertible, so `η` is
universal.

For strict squares this says that pushing along a square keeps universality as soon as pushing
along the composites with a jointly conservative family of squares does.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.of_local`: the criterion.
* `CategoryTheory.Functor.IsUniversalArrowTo.map_horizontal_iff`: pushing along composed squares.
* `CategoryTheory.Functor.IsUniversalArrowTo.map_of_local`: the criterion for strict squares.
-/

namespace CategoryTheory.Functor.IsUniversalArrowTo

open Category

variable {C D : Type*} [Category* C] [Category* D] {G : D ⥤ C} {A : Type*} {C' D' : A → Type*}
  [∀ a, Category* (C' a)] [∀ a, Category* (D' a)] {G' : ∀ a, D' a ⥤ C' a}
  {v : ∀ a, C ⥤ C' a} {u : ∀ a, D ⥤ D' a}

/-- **Universality is local on the targets.** -/
theorem of_local (e : ∀ a, G ⋙ v a ≅ u a ⋙ G' a)
    (hu : ∀ {N N' : D} (φ : N ⟶ N'), (∀ a, IsIso ((u a).map φ)) → IsIso φ) {M : C} {N₀ N : D}
    {η₀ : M ⟶ G.obj N₀} (hη₀ : G.IsUniversalArrowTo η₀) {η : M ⟶ G.obj N}
    (h₀ : ∀ a, (G' a).IsUniversalArrowTo ((v a).map η₀ ≫ (e a).hom.app N₀))
    (h : ∀ a, (G' a).IsUniversalArrowTo ((v a).map η ≫ (e a).hom.app N)) :
    G.IsUniversalArrowTo η := by
  obtain ⟨φ, hφ : η₀ ≫ G.map φ = η⟩ := (hη₀ N).2 η
  have : IsIso φ := hu φ fun a => by
    have hpush : ((v a).map η₀ ≫ (e a).hom.app N₀) ≫ (G' a).map ((u a).map φ) =
        (v a).map η ≫ (e a).hom.app N := by
      have hn := (e a).hom.naturality φ
      dsimp at hn
      rw [assoc, ← hn, ← Functor.map_comp_assoc, hφ]
    obtain ⟨ψ, hψ : ((v a).map η ≫ (e a).hom.app N) ≫ (G' a).map ψ =
        (v a).map η₀ ≫ (e a).hom.app N₀⟩ := (h a _).2 ((v a).map η₀ ≫ (e a).hom.app N₀)
    refine ⟨ψ, (h₀ a _).1 ?_, (h a _).1 ?_⟩
    · dsimp only
      rw [Functor.map_comp, ← assoc, hpush, hψ, Functor.map_id, comp_id]
    · dsimp only
      rw [Functor.map_comp, ← assoc, hψ, hpush, Functor.map_id, comp_id]
  exact hφ ▸ (postcomp_iff φ η₀).2 hη₀

section Strict

variable {C₁ D₁ C₂ D₂ : Type*} [Category* C₁] [Category* D₁] [Category* C₂] [Category* D₂]
  {G₁ : D₁ ⥤ C₁} {G₂ : D₂ ⥤ C₂} {w : C ⥤ C₁} {z : D ⥤ D₁} {w' : C₁ ⥤ C₂} {z' : D₁ ⥤ D₂}

/-- Pushing along composed strict squares is pushing twice. -/
theorem map_horizontal_iff (e : G ⋙ w = z ⋙ G₁) (e' : G₁ ⋙ w' = z' ⋙ G₂) {w₂ : C ⥤ C₂}
    {z₂ : D ⥤ D₂} (hw : w₂ = w ⋙ w') (hz : z₂ = z ⋙ z') (e₂ : G ⋙ w₂ = z₂ ⋙ G₂) {M : C}
    {N : D} (η : M ⟶ G.obj N) :
    G₂.IsUniversalArrowTo (w₂.map η ≫ eqToHom (congr_obj e₂ N)) ↔
      G₂.IsUniversalArrowTo (w'.map (w.map η ≫ eqToHom (congr_obj e N)) ≫
        eqToHom (congr_obj e' (z.obj N))) := by
  subst hw hz
  simp [eqToHom_map]

/-- **Pushing along a strict square is local**: it keeps universality as soon as the composites
with squares whose functors on the targets jointly reflect isomorphisms do, if these keep the
universal arrow out of the pushed object. -/
theorem map_of_local (e : G ⋙ w = z ⋙ G₁) {G' : ∀ a, D' a ⥤ C' a} {v : ∀ a, C₁ ⥤ C' a}
    {u : ∀ a, D₁ ⥤ D' a} (e' : ∀ a, G₁ ⋙ v a = u a ⋙ G' a)
    (hu : ∀ {N N' : D₁} (φ : N ⟶ N'), (∀ a, IsIso ((u a).map φ)) → IsIso φ)
    {v₂ : ∀ a, C ⥤ C' a} {u₂ : ∀ a, D ⥤ D' a} (hv₂ : ∀ a, v₂ a = w ⋙ v a)
    (hu₂ : ∀ a, u₂ a = z ⋙ u a) (e₂ : ∀ a, G ⋙ v₂ a = u₂ a ⋙ G' a)
    {M : C} {N : D} {η : M ⟶ G.obj N} {N₁ : D₁} {η₁ : w.obj M ⟶ G₁.obj N₁}
    (hη₁ : G₁.IsUniversalArrowTo η₁)
    (h₁ : ∀ a, (G' a).IsUniversalArrowTo ((v a).map η₁ ≫ eqToHom (congr_obj (e' a) N₁)))
    (h : ∀ a, (G' a).IsUniversalArrowTo ((v₂ a).map η ≫ eqToHom (congr_obj (e₂ a) N))) :
    G₁.IsUniversalArrowTo (w.map η ≫ eqToHom (congr_obj e N)) :=
  of_local (fun a => eqToIso (e' a)) hu hη₁ (fun a => by simpa using h₁ a) fun a => by
    simpa using (map_horizontal_iff e (e' a) (hv₂ a) (hu₂ a) (e₂ a) η).1 (h a)

end Strict

end CategoryTheory.Functor.IsUniversalArrowTo
