import Canon.Lemmas.Checks.PointedMorita.FlagConstructible
import Canon.Lemmas.Checks.Proofs.PointedMorita.GridFamilies

/-!
# Inert morphisms of flag grids

Every inert morphism over the globular morphisms to a shape comes from a morphism of flag grids that
only forgets some of the boxes.

## Main results

* `FactorizationHomology.FlagGrid.exists_isCoCartesianEdge_toFam`
-/

universe u

open CategoryTheory Opposite SSet Simplicial InfinityCat

namespace FactorizationHomology.FlagGrid

variable {n : ℕ} {K : Fin n → SimplexCategory} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}

/-- Every inert morphism comes from a morphism of flag grids that keeps the boxes of the cells that
it does not forget. -/
theorem exists_isInertEdgeOver_toFam (g : FlagGrid.{u} K a b) {Y : Globular.{u} K}
    (f : g.base ⟶ Y) (hf : DeltaN.IsInert f.1.unop) :
    ∃ (s : FlagGrid.{u} K a b) (φ : g ⟶ s),
      ComposableArrows.mk₁ (toBase.map φ) = ComposableArrows.mk₁ f ∧
        IsInertEdgeOver (OpenFam.proj (ULift.{u} (Fin n → ℝ)))
          (ComposableArrows.mk₁ (toFam.map φ)) := by
  choose κ h₀ h₁ using fun d => Grid.exists_step_of_isInertMap (hf d)
  have hcut : ∀ d l l', HigherCat.cutIndex (f.1.unop d).toOrderHom l.succ = l'.succ → l = κ d l' :=
    fun d l l' h => by
      obtain ⟨e₀, e₁⟩ := (HigherCat.cutIndex_eq_succ_iff _ _ _).1 h
      rw [h₀] at e₀
      rw [h₁] at e₁
      exact le_antisymm (Fin.succ_le_succ_iff.1 e₁) (Fin.le_castSucc_iff.2 e₀)
  let s : FlagGrid.{u} K a b :=
    { base := Y
      lo := fun d l => g.lo d (κ d l)
      hi := fun d l => g.hi d (κ d l)
      lo_lt_hi := fun d l => g.lo_lt_hi d _
      hi_lt_lo := fun d l l' hl => g.hi_lt_lo d _ _ (by
        have := (f.1.unop d).toOrderHom.monotone (show l.succ ≤ l'.castSucc from hl)
        rwa [h₀, h₁] at this)
      fits := by
        obtain ⟨r, hr, hfit⟩ := g.fits
        refine ⟨f.1.unop ≫ r, Eq.trans (congrArg (ConcreteCategory.hom
          ((globularMaps.{u} K).map f.1)) hr) f.2, fun d hd l => ?_⟩
        · have := hfit d (fun e he ⟨v, hv⟩ => hd e he ⟨v, ?_⟩) (κ d l)
          · rwa [← h₀, ← h₁] at this
          · exact (congrArg (f.1.unop e ≫ ·) hv).trans rfl }
  refine ⟨s, ⟨f, fun d l l' h => hcut d l l' h ▸ ⟨le_rfl, le_rfl⟩⟩, rfl,
    OpenFam.isInertEdgeOver_of_keeps _ (DeltaN.existsUnique_cut_map_eq_some_of_isInert hf)
      fun i j h => ?_⟩
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  have hi : (DeltaN.cellEquiv g.base.1.unop.shape).symm i = fun d => κ d (c d) := funext fun d => by
    have := (DeltaN.cutCell_eq_some_iff f.1.unop _ c).1 hc d
    exact le_antisymm (Fin.succ_le_succ_iff.1 (this.2.trans_eq (h₁ d (c d))))
      (Fin.castSucc_le_castSucc_iff.1 ((h₀ d (c d)).symm.trans_le this.1))
  change s.box ((DeltaN.cellEquiv Y.1.unop.shape).symm (DeltaN.cellEquiv Y.1.unop.shape c)) =
    g.box ((DeltaN.cellEquiv g.base.1.unop.shape).symm i)
  rw [hi, Equiv.symm_apply_apply]
  rfl

/-- Every inert morphism comes from a morphism of flag grids that an algebra on the open subsets of
`ℝⁿ` sends to a coCartesian edge. -/
theorem exists_isCoCartesianEdge_toFam
    (hne : ∀ X : Globular.{u} K, ∃ g : FlagGrid.{u} K a b, g.base = X)
    {V : SSet.{u}} {q : V ⟶ NFin.{u}} {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V}
    (hF : IsOperadMap (OpenFam.proj _) q F) {e : (nerve (Globular.{u} K)) _⦋1⦌}
    (he : NDelta.IsInertEdge ((nerveMap (CategoryOfElements.π (globularMaps.{u} K))).app _ e)) :
    ∃ d : (nerve (FlagGrid.{u} K a b)) _⦋1⦌, (nerveMap toBase).app _ d = e ∧
      IsCoCartesianEdge q ((nerveMap toFam ≫ F).app _ d) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨g, rfl⟩ := hne X
  obtain ⟨s, φ, h, hφ⟩ := g.exists_isInertEdgeOver_toFam f he
  refine ⟨ComposableArrows.mk₁ φ, (nerveMap_app_mk₁ _ _).trans h, ?_⟩
  exact (congrArg (fun d => IsCoCartesianEdge q (F.app _ d)) (nerveMap_app_mk₁ toFam φ)).mpr
    (hF.2 _ hφ).2

end FactorizationHomology.FlagGrid
