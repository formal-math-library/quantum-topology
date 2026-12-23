import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.RestrictBoxes
import Canon.Lemmas.FactorizationHomology.GridChains

/-!
# The boxes of a grid as families of open subsets

A grid of boxes over a shape `K` gives a finite family of open subsets of `ℝⁿ`, its boxes.  Every
inert morphism over `K` comes from a morphism of grids that only forgets some of the boxes.

## Main definitions and results

* `FactorizationHomology.Grid.toFam`: the functor from grids to families of open subsets.
* `FactorizationHomology.Grid.exists_over_eq`: there is a grid over every object over `K`.
* `FactorizationHomology.Grid.exists_isCoCartesianEdge_toFam`: algebras on open subsets send some
  morphism of grids over every inert morphism to a coCartesian edge.
-/

universe u

open CategoryTheory Opposite SSet Simplicial InfinityCat

namespace FactorizationHomology.Grid

variable {n : ℕ} {K : Fin n → SimplexCategory} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}

/-- The functor from grids to families of open subsets of `ℝⁿ` that sends a grid to its boxes. -/
noncomputable def toFam : Grid.{u} K a b ⥤ OpenFam (ULift.{u} (Fin n → ℝ)) where
  obj g := ⟨DeltaN.numCells g.shape, fun i =>
    ⟨ULift.down ⁻¹' g.box i, (g.isOpen_box i).preimage continuous_uliftDown⟩⟩
  map {g _} f := ⟨cells.map f, fun _ _ h _ hx => box_subset f h hx,
    fun _ _ _ _ _ hne => (g.disjoint_box hne).preimage _⟩
  map_id g := Subtype.ext (cells.map_id g)
  map_comp f g := Subtype.ext (cells.map_comp f g)

/-- There is a grid over every object over `K`. -/
theorem exists_over_eq (hab : ∀ d k, a d k < b d k) (ha : ∀ d, Monotone (a d))
    (hb : ∀ d, Monotone (b d)) (X : Over (DeltaN.of.{u} K)) : ∃ g : Grid.{u} K a b, g.over = X := by
  obtain ⟨⟨c, hc⟩⟩ := (isContractible_nerve_chainLift (ComposableArrows.mk₀ (ULiftHom.objUp (op X)))
    hab ha hb).1
  exact ⟨ULiftHom.objDown (c.obj 0), congrArg (fun X => (ULiftHom.objDown X).unop)
    (Functor.congr_obj hc 0)⟩

/-- The elementary interval that an inert map sends an elementary interval to. -/
theorem exists_step_of_isInertMap {I J : SimplexCategory} {f : I ⟶ J} (hf : IsInertMap f)
    (l : Fin I.len) : ∃ k : Fin J.len, f.toOrderHom l.castSucc = k.castSucc ∧
      f.toOrderHom l.succ = k.succ := by
  have h₀ := hf l.castSucc
  have h₁ := hf l.succ
  rw [Fin.val_castSucc] at h₀
  rw [Fin.val_succ] at h₁
  have := (f.toOrderHom l.succ).isLt
  exact ⟨⟨f.toOrderHom l.castSucc, by omega⟩, rfl, Fin.ext (by simp only [Fin.val_succ]; omega)⟩

/-- Every inert morphism over `K` comes from a morphism of grids that keeps the boxes of the cells
that it does not forget. -/
theorem exists_isInertEdgeOver_toFam (g : Grid.{u} K a b) {Y : Over (DeltaN.of.{u} K)}
    (f : Y ⟶ g.over) (hf : DeltaN.IsInert f.left) : ∃ (s : Grid.{u} K a b) (φ : g ⟶ s),
      ComposableArrows.mk₁ (toOver.map φ) = ComposableArrows.mk₁ f.op ∧
        IsInertEdgeOver (OpenFam.proj (ULift.{u} (Fin n → ℝ)))
          (ComposableArrows.mk₁ (toFam.map φ)) := by
  choose κ h₀ h₁ using fun d => exists_step_of_isInertMap (hf d)
  have hw : ∀ d i, (Y.hom d).toOrderHom i =
      (g.over.hom d).toOrderHom ((f.left d).toOrderHom i) := fun d i =>
    congrArg (fun φ : Y.left ⟶ DeltaN.of K => (φ d).toOrderHom i) (Over.w f).symm
  have hcut : ∀ d l l', HigherCat.cutIndex (f.left d).toOrderHom l.succ = l'.succ → l = κ d l' :=
    fun d l l' h => by
      obtain ⟨e₀, e₁⟩ := (HigherCat.cutIndex_eq_succ_iff _ _ _).1 h
      rw [h₀] at e₀
      rw [h₁] at e₁
      exact le_antisymm (Fin.succ_le_succ_iff.1 e₁) (Fin.le_castSucc_iff.2 e₀)
  let s : Grid.{u} K a b := ⟨⟨Y, fun d l => g.lo d (κ d l), fun d l => g.hi d (κ d l)⟩,
    fun d l => by
      have := g.2.1 d (κ d l)
      rwa [← h₀, ← h₁, ← hw, ← hw] at this,
    fun d l l' hl => g.hi_lt_lo d (by
      have := (f.left d).toOrderHom.monotone (show l.succ ≤ l'.castSucc from hl)
      rwa [h₀, h₁] at this)⟩
  refine ⟨s, ⟨f, fun d l l' h => hcut d l l' h ▸ ⟨le_rfl, le_rfl⟩⟩, rfl,
    OpenFam.isInertEdgeOver_of_keeps _ (DeltaN.existsUnique_cut_map_eq_some_of_isInert hf)
      fun i j h => ?_⟩
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  have hi : (DeltaN.cellEquiv g.shape).symm i = fun d => κ d (c d) := funext fun d => by
    have := (DeltaN.cutCell_eq_some_iff f.left _ c).1 hc d
    exact le_antisymm (Fin.succ_le_succ_iff.1 (this.2.trans_eq (h₁ d (c d))))
      (Fin.castSucc_le_castSucc_iff.1 ((h₀ d (c d)).symm.trans_le this.1))
  have hc' : (DeltaN.cellEquiv s.shape).symm (DeltaN.cellEquiv s.shape c) = c :=
    Equiv.symm_apply_apply _ _
  have hs : s.box (DeltaN.cellEquiv s.shape c) = g.box i := by
    simp only [box, cellLo, cellHi, hi, hc']
    rfl
  exact TopologicalSpace.Opens.ext (congrArg (fun S => ULift.down ⁻¹' S) hs)

/-- Every inert morphism over `K` comes from a morphism of grids that an algebra on the open subsets
of `ℝⁿ` sends to a coCartesian edge. -/
theorem exists_isCoCartesianEdge_toFam (hab : ∀ d k, a d k < b d k) (ha : ∀ d, Monotone (a d))
    (hb : ∀ d, Monotone (b d)) {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V} (hF : IsOperadMap (OpenFam.proj _) q F)
    {e : (NDelta.over.{u} K) _⦋1⦌} (he : NDelta.IsInertEdge ((NDelta.overProj _).app _ e)) :
    ∃ d : (nerve (Grid.{u} K a b)) _⦋1⦌, (nerveMap toOver).app _ d = e ∧
      IsCoCartesianEdge q ((nerveMap toFam ≫ F).app _ d) := by
  obtain ⟨⟨X⟩, ⟨Y⟩, ⟨f⟩, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨g, rfl⟩ := exists_over_eq hab ha hb X
  obtain ⟨s, φ, h, hφ⟩ := g.exists_isInertEdgeOver_toFam f he
  refine ⟨ComposableArrows.mk₁ φ, (nerveMap_app_mk₁ _ _).trans h, ?_⟩
  exact (congrArg (fun d => IsCoCartesianEdge q (F.app _ d)) (nerveMap_app_mk₁ toFam φ)).mpr
    (hF.2 _ hφ).2

end FactorizationHomology.Grid
