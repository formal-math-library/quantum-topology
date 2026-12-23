/-
Paths of arrows with moving ends as arrows of paths with given ends.
-/
import Canon.FusionFieldTheory.Proofs.Powers.HoPullback
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Paths of arrows with moving ends

A path in the homotopy pullback of the ends of arrows along the pairs of ends gives a point of
the homotopy pullback of path spaces over the two paths of ends, with the given values at the
two vertices.

* `HigherFusion.exists_point_of_path`: the point.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {A C T : SSet.{0}} (s t : A ⟶ C) (d : T ⟶ C)

/-- A path of pairs of arrows with moving ends is an arrow of paths with given ends. -/
theorem exists_point_of_path (ρ : Δ[1] ⟶ hoPullback (lift s t) (d ⊗ₘ d))
    (γ δ : Δ[0] ⟶ pathSpace C)
    (hγ : pathSpace.ofHom (ρ ≫ hoPullback.snd _ _ ≫ fst _ _) ≫ (ihom Δ[1]).map d = γ)
    (hδ : pathSpace.ofHom (ρ ≫ hoPullback.snd _ _ ≫ snd _ _) ≫ (ihom Δ[1]).map d = δ) :
    ∃ w : Δ[0] ⟶ hoPullback (lift ((ihom Δ[1]).map s) ((ihom Δ[1]).map t)) (lift γ δ),
      ∀ (i : Fin 2) (x y : Δ[0] ⟶ C) (v : Δ[0] ⟶ hoPullback (lift s t) (lift x y))
        (b : Δ[0] ⟶ T ⊗ T) (hb : lift x y ≫ 𝟙 (C ⊗ C) = b ≫ (d ⊗ₘ d))
        (_ : v ≫ hoPullback.map (f := lift s t) (f' := lift s t) (𝟙 A) b (𝟙 (C ⊗ C)) (by simp) hb
          = intervalVertex i ≫ ρ)
        (h₁ : lift ((ihom Δ[1]).map s) ((ihom Δ[1]).map t) ≫
          (pathSpace.ev C i ⊗ₘ pathSpace.ev C i) = pathSpace.ev A i ≫ lift s t)
        (h₂ : lift γ δ ≫ (pathSpace.ev C i ⊗ₘ pathSpace.ev C i) = 𝟙 _ ≫ lift x y),
        w ≫ hoPullback.map (pathSpace.ev A i) (𝟙 Δ[0]) (pathSpace.ev C i ⊗ₘ pathSpace.ev C i)
          h₁ h₂ = v := by
  let c : (ihom Δ[1]).obj (C ⊗ C) ⟶ (ihom Δ[1]).obj C ⊗ (ihom Δ[1]).obj C :=
    lift ((ihom Δ[1]).map (fst C C)) ((ihom Δ[1]).map (snd C C))
  let π := pathSpace.ofHom (ρ ≫ hoPullback.path _ _) ≫
    FusionFieldTheory.powerPath Δ[1] (C ⊗ C)
  have hπ : ∀ i, π ≫ pathSpace.ev _ i =
      pathSpace.ofHom (ρ ≫ hoPullback.path _ _ ≫ pathSpace.ev _ i) := fun i => by
    rw [Category.assoc, FusionFieldTheory.powerPath_ev, pathSpace.ofHom_map, Category.assoc]
  refine ⟨hoPullback.mk (pathSpace.ofHom (ρ ≫ hoPullback.fst _ _)) (𝟙 _)
    (π ≫ (ihom Δ[1]).map c) ?_ ?_, fun i x y v b hb hv h₁ h₂ => ?_⟩
  · rw [Category.assoc, pathSpace.map_ev, reassoc_of% hπ, ← hoPullback.condition₀,
      ← Category.assoc ρ, ← pathSpace.ofHom_map, Category.assoc]
    simp only [c, pathSpace.ofHom_map, Category.assoc, comp_lift, ← Functor.map_comp,
      lift_fst, lift_snd]
  · rw [Category.assoc, pathSpace.map_ev, reassoc_of% hπ, ← hoPullback.condition₁,
      ← Category.assoc ρ, ← pathSpace.ofHom_map, Category.id_comp, Category.assoc]
    rw [comp_lift, ← Functor.map_comp, ← Functor.map_comp, tensorHom_fst, tensorHom_snd,
      comp_lift]
    rw [← hγ, ← hδ]
    simp only [pathSpace.ofHom_map, Category.assoc]
  · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, pathSpace.ofHom_ev,
        ← Category.assoc, ← hv, Category.assoc, hoPullback.map_fst, Category.comp_id]
    · have hc : c ≫ (pathSpace.ev C i ⊗ₘ pathSpace.ev C i) = pathSpace.ev (C ⊗ C) i := by
        rw [lift_map, pathSpace.map_ev, pathSpace.map_ev]
        ext : 1 <;> simp
      rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, Category.assoc,
        ← Functor.map_comp, hc]
      have he : FusionFieldTheory.powerPath Δ[1] (C ⊗ C) ≫
          (ihom Δ[1]).map (pathSpace.ev (C ⊗ C) i) = pathSpace.ev (pathSpace (C ⊗ C)) i :=
        FusionFieldTheory.powerPath_evalVertex _ (SSet.stdSimplex.obj₀Equiv.symm i)
      rw [Category.assoc, he, pathSpace.ofHom_ev, ← Category.assoc, ← hv, Category.assoc,
        hoPullback.map_path]
      erw [(ihom Δ[1]).map_id, Category.comp_id]

end HigherFusion
