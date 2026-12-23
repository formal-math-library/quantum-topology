import Canon.Lemmas.CobordismGeneral.Localisation.MappingSpaceHom

/-!
# Components of mapping spaces

Two vertices of a mapping space of a quasicategory that name edges with one class in the homotopy
category lie in one path component.

## Main results

* `CobordismGeneral.Localisation.π₀_mk_eq_of_homMk_edge_eq`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

namespace CobordismGeneral.Localisation

variable {X : SSet.{u}} {x y : X _⦋0⦌}

/-- A square on the collapsed triangle gives an edge of the mapping space between its sides. -/
theorem exists_arrows_collapse (σ : Δ[2] ⟶ X) (g g' : Δ[0] ⟶ X.mapSpace x y)
    (h₂ : stdSimplex.δ 2 ≫ σ = lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ mapSpace.arrows g)
    (h₁ : stdSimplex.δ 1 ≫ σ =
      lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ mapSpace.arrows g')
    (h₀ : stdSimplex.δ 0 ≫ σ = SSet.const y) :
    ∃ q : Δ[1] ⟶ X.mapSpace x y, stdSimplex.δ 1 ≫ q = g ∧ stdSimplex.δ 0 ≫ q = g' := by
  have hp : ∀ (p : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) (s : Fin 3),
      yonedaEquiv (p ≫ collapseSquare.{u}) = yonedaEquiv (stdSimplex.δ s) →
      p ≫ collapseSquare ≫ σ = stdSimplex.δ s ≫ σ := fun p s h => by
    rw [← Category.assoc, yonedaEquiv.injective h]
  have e₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      collapseSquare = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun a => ?_
    apply stdSimplex.objEquiv.injective
    ext i
    rfl
  have e₁ : yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      collapseSquare) = yonedaEquiv (stdSimplex.δ 0) := by
    apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl
  have hx : σ.app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
    have h := congrArg (stdSimplex.δ 1 ≫ ·) h₂
    simp only [stdSimplex.δ_one_eq_const] at h
    rw [← Category.assoc, ← Category.assoc, const_comp_lift_id_from,
      mapSpace.lift_const_zero_comp_arrows, SSet.const_comp, SSet.const_comp] at h
    have h' := congrArg yonedaEquiv h
    rw [yonedaEquiv_const, yonedaEquiv_const] at h'
    exact h'
  refine ⟨mapSpace.ofArrows (collapseSquare ≫ σ) ?_ ?_, ?_, ?_⟩
  · rw [← Category.assoc, e₀, SSet.const_comp, hx]
  · rw [hp _ _ e₁, h₀]
  · refine mapSpace.hom_ext ?_
    rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows]
    have e : yonedaEquiv ((lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
        Δ[1] ◁ stdSimplex.δ 1) ≫ collapseSquare.{u}) = yonedaEquiv (stdSimplex.δ 2) := by
      apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
    have h := (hp _ _ e).trans h₂
    rw [Category.assoc] at h
    rw [← Category.id_comp (Δ[1] ◁ _ ≫ _), ← Category.id_comp (mapSpace.arrows g),
      ← fst_comp_lift_id_from, Category.assoc, Category.assoc, h]
  · refine mapSpace.hom_ext ?_
    rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows]
    have e : yonedaEquiv ((lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
        Δ[1] ◁ stdSimplex.δ 0) ≫ collapseSquare.{u}) = yonedaEquiv (stdSimplex.δ 1) := by
      apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
    have h := (hp _ _ e).trans h₁
    rw [Category.assoc] at h
    rw [← Category.id_comp (Δ[1] ◁ _ ≫ _), ← Category.id_comp (mapSpace.arrows g'),
      ← fst_comp_lift_id_from, Category.assoc, Category.assoc, h]

/-- Vertices of a mapping space that name edges with one class in the homotopy category lie in
one path component. -/
theorem π₀_mk_eq_of_homMk_edge_eq [Quasicategory X] (v v' : (X.mapSpace x y) _⦋0⦌)
    (h : Truncated.HomotopyCategory.homMk (mapSpace.edge (yonedaEquiv.symm v)).toTruncated =
      Truncated.HomotopyCategory.homMk (mapSpace.edge (yonedaEquiv.symm v')).toTruncated) :
    SSet.π₀.mk v = SSet.π₀.mk v' := by
  obtain ⟨τ⟩ := InfinityCat.homotopicL_of_homMk_eq h
  let τ' := Edge.CompStruct.ofTruncated τ
  have h₂ : stdSimplex.δ 2 ≫ yonedaEquiv.symm τ'.simplex =
      lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ mapSpace.arrows (yonedaEquiv.symm v) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    exact (congrArg yonedaEquiv.symm τ'.d₂).trans (yonedaEquiv.symm_apply_apply _)
  have h₁ : stdSimplex.δ 1 ≫ yonedaEquiv.symm τ'.simplex =
      lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ mapSpace.arrows (yonedaEquiv.symm v') := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    exact (congrArg yonedaEquiv.symm τ'.d₁).trans (yonedaEquiv.symm_apply_apply _)
  have h₀ : stdSimplex.δ 0 ≫ yonedaEquiv.symm τ'.simplex = SSet.const y := by
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    exact τ'.d₀.trans (yonedaEquiv_const_one y).symm
  obtain ⟨q, hq₁, hq₀⟩ := exists_arrows_collapse _ _ _ h₂ h₁ h₀
  refine SSet.π₀.sound (Edge.mk (yonedaEquiv q) ?_ ?_)
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hq₁, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hq₀, Equiv.apply_symm_apply]

end CobordismGeneral.Localisation
