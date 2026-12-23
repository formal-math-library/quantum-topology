import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.Cotensor

/-!
# Homotopies of maps through fibrations

Homotopies lift along Kan fibrations, homotopic images under trivial fibrations come from
homotopic maps, and an edge of maps whose image is degenerate is a homotopy relative to a map.
-/

open Canon Canon.SimplicialSpace
open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion

variable {K X Y Z : SSet.{u}}

theorem ihomVertex_injective : Function.Injective (ihomVertex : (X ⟶ Z) → _) := fun v w h ↦ by
  have e := congrArg (fun f ↦ lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) ≫ f)
    (curry_injective (SSet.yonedaEquiv.injective h))
  simpa using e

/-- Maps lift along a trivial fibration. -/
theorem exists_comp_eq_of_rlp {p : X ⟶ Y} (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    (w : K ⟶ Y) : ∃ v : K ⟶ X, v ≫ p = w := by
  have := hp ((⊥ : K.Subcomplex).ι) (inferInstanceAs (Mono _))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to X) (⊥ : K.Subcomplex).ι p w :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

namespace IsHomotopic

open Canon.IsHomotopic

/-- Maps with homotopic images under a trivial fibration are homotopic. -/
theorem of_rlp {p : X ⟶ Y} (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    {v w : K ⟶ X} (h : IsHomotopic (v ≫ p) (w ≫ p)) : IsHomotopic v w := by
  refine (mapπ₀_bijective_of_rlp _ (rlp_monomorphisms_ihom_map hp K)).1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ihom_map_ihomVertex, ihom_map_ihomVertex]
  exact h

/-- Homotopies lift along Kan fibrations. -/
theorem exists_lift [SSet.KanComplex Y] (p : X ⟶ Y) [Fibration p] (v : K ⟶ X) {w : K ⟶ Y}
    (h : IsHomotopic (v ≫ p) w) : ∃ v' : K ⟶ X, v' ≫ p = w ∧ IsHomotopic v v' := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq h
  obtain ⟨r, hr, hp⟩ := exists_lift_edge ((ihom K).map p) (ihomVertex v) 1 e.edge
    (e.src_eq.trans (ihom_map_ihomVertex p v).symm)
  obtain ⟨v', hv'⟩ := ihomVertex_surjective (((ihom K).obj X).δ 0 r)
  refine ⟨v', ihomVertex_injective ?_, SSet.π₀.sound (SSet.Edge.mk r hr hv'.symm)⟩
  rw [← ihom_map_ihomVertex, hv', SSet.δ_naturality_apply, hp, e.tgt_eq]

end IsHomotopic

/-- An edge of maps whose image is degenerate gives a homotopy over a map. -/
theorem exists_homotopy_of_edge {p : X ⟶ Y} {v w : K ⟶ X} {c : K ⟶ Y}
    (r : SSet.Edge (ihomVertex v) (ihomVertex w))
    (hr : ((ihom K).map p).app _ r.edge = (SSet.Edge.id (ihomVertex c)).edge) :
    ∃ H : K ⊗ Δ[1] ⟶ X, SSet.ι₀ ≫ H = v ∧ SSet.ι₁ ≫ H = w ∧ H ≫ p = fst _ _ ≫ c := by
  let H : K ⊗ Δ[1] ⟶ X := uncurry (SSet.yonedaEquiv.symm r.edge)
  have hc : ∀ (i : Fin 2) (u : K ⟶ X) (ι : K ⟶ K ⊗ Δ[1]),
      fst K Δ[0] ≫ ι = K ◁ SSet.stdSimplex.δ i →
      ((ihom K).obj X).δ i r.edge = ihomVertex u → ι ≫ H = u := by
    intro i u ι hι hu
    have hz : fst K Δ[0] ≫ ι ≫ H = fst K Δ[0] ≫ u := by
      rw [← Category.assoc, hι, ← uncurry_natural_left,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hu, ihomVertex, Equiv.symm_apply_apply,
        uncurry_curry]
    simpa using lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫= hz
  have δ₁ : SSet.stdSimplex.δ (1 : Fin 2) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) :=
    SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  have δ₀ : SSet.stdSimplex.δ (0 : Fin 2) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) :=
    SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  refine ⟨H, hc 1 v _ ?_ r.src_eq, hc 0 w _ ?_ r.tgt_eq, ?_⟩
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [δ₁])
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [δ₀])
  · have e : SSet.yonedaEquiv.symm r.edge ≫ (ihom K).map p =
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
          SSet.yonedaEquiv.symm (ihomVertex c) := by
      rw [SSet.yonedaEquiv_symm_comp, hr]
      exact SSet.yonedaEquiv_symm_naturality_left (SimplexCategory.σ (0 : Fin 1))
        (ihomVertex c) |>.symm
    rw [← uncurry_natural_right, e, uncurry_natural_left, ihomVertex, Equiv.symm_apply_apply,
      uncurry_curry, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

end HigherFusion
