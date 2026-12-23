/-
Families of pinned edges moved along homotopies.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PathCells
import Canon.FusionFieldTheory.Proofs.RotationSphere.Detection

/-!
# Pinned edges along homotopies

A homotopy between two families of points of level zero of a Segal space gives at every parameter
the arrow of its path, and these arrows commute with the arrows of the paths of the parameters.
So a homotopy between two families of pinned edges moves each 1-morphism of the first family to
the one of the second by an invertible cell, naturally in the paths of the parameters.

## Main definitions and results

* `HigherCat.HoPoint.pathCell_comp_pathCell_of_square`: **squares of paths commute.**
* `FusionFieldTheory.Handles.moveCell`: the cell of a homotopy at a parameter.
* `FusionFieldTheory.Handles.comp_moveCell`: **it is natural along paths.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.RotationSphere (lowerTriangle upperTriangle triangle_edges)

noncomputable section

namespace HigherCat

/-- The ends of an equal path. -/
theorem pathEnd_eq_of_comp_eq {Y : SSet.{0}} {γ : Δ[1] ⟶ Y} {i : Fin 2} {x : Y _⦋0⦌}
    (h : intervalVertex i ≫ γ = SSet.const x) : pathEnd γ i = x :=
  (congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _)

namespace HoPoint

variable {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}

/-- **The arrows of the paths round a square commute.** -/
theorem pathCell_comp_pathCell_of_square (S : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Z _⦋0⦌)
    {b r l t : Δ[1] ⟶ Z _⦋0⦌}
    (hb : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ S = b)
    (hr : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S = r)
    (hl : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S = l)
    (ht : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ S = t)
    {p q p' q' : HoPoint hZ} (b₀ : pathEnd b 0 = p.point) (b₁ : pathEnd b 1 = q.point)
    (r₀ : pathEnd r 0 = q.point) (r₁ : pathEnd r 1 = q'.point)
    (l₀ : pathEnd l 0 = p.point) (l₁ : pathEnd l 1 = p'.point)
    (t₀ : pathEnd t 0 = p'.point) (t₁ : pathEnd t 1 = q'.point) :
    pathCell b b₀ b₁ ≫ pathCell r r₀ r₁ = pathCell l l₀ l₁ ≫ pathCell t t₀ t₁ := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := triangle_edges.{0}
  let d := lift (𝟙 _) (𝟙 _) ≫ S
  have hv : ∀ (i : Fin 2) (u : Δ[1] ⟶ (Δ[1] : SSet.{0}) ⊗ Δ[1]),
      intervalVertex i ≫ u = intervalVertex i ≫ lift (𝟙 _) (𝟙 _) →
        pathEnd (u ≫ S) i = pathEnd d i := fun i u h ↦
    congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ S) h).trans (Category.assoc _ _ _)))
  have d₀ : pathEnd d 0 = p.point := by
    rw [← b₀, ← hb]
    refine (hv 0 _ ?_).symm
    simp [comp_lift, intervalVertex, SSet.comp_const]
  have d₁ : pathEnd d 1 = q'.point := by
    rw [← t₁, ← ht]
    refine (hv 1 _ ?_).symm
    simp [comp_lift, intervalVertex, SSet.comp_const]
  have edge : ∀ (a : Fin 3) (T : Δ[2] ⟶ (Δ[1] : SSet.{0}) ⊗ Δ[1])
      {u : Δ[1] ⟶ (Δ[1] : SSet.{0}) ⊗ Δ[1]} {γ : Δ[1] ⟶ Z _⦋0⦌} {x y : HoPoint hZ}
      (h₀ : pathEnd γ 0 = x.point) (h₁ : pathEnd γ 1 = y.point),
      SSet.stdSimplex.δ a ≫ T = u → u ≫ S = γ →
        arrow (pathCell γ h₀ h₁) =
          (pathArrow (SSet.stdSimplex.δ a ≫ T ≫ S)).map (constMap Z) := by
    rintro a T u γ x y h₀ h₁ rfl rfl
    rw [arrow_pathCell, Category.assoc]
  refine (comp_eq_of_pathTriangle (lowerTriangle ≫ S) _ _ (pathCell d d₀ d₁)
    (edge 2 lowerTriangle b₀ b₁ ?_ hb) (edge 0 lowerTriangle r₀ r₁ ?_ hr)
    (edge 1 lowerTriangle d₀ d₁ ?_ rfl)).trans
    (comp_eq_of_pathTriangle (upperTriangle ≫ S) _ _ (pathCell d d₀ d₁)
      (edge 2 upperTriangle l₀ l₁ ?_ hl) (edge 0 upperTriangle t₀ t₁ ?_ ht)
      (edge 1 upperTriangle d₀ d₁ ?_ rfl)).symm
  all_goals simp only [lowerTriangle, upperTriangle, comp_lift, e₁, e₂, e₃, e₄, e₅, e₆]

end HoPoint

end HigherCat

namespace FusionFieldTheory.Handles

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {K : SSet.{0}}
  (H : Δ[1] ⊗ K ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋0⦌))
  {Q Q' : K ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋0⦌)}
  (h₀ : pathSpace.incl K 0 ≫ H = Q) (h₁ : pathSpace.incl K 1 ≫ H = Q')

/-- The path of a homotopy at a parameter. -/
def memberPath (c : K _⦋0⦌) : Δ[1] ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  lift (𝟙 _) (SSet.const c) ≫ H

/-- The ends of the path at a parameter. -/
theorem pathEnd_memberPath {e : Fin 2} {R : K ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋0⦌)}
    (hR : pathSpace.incl K e ≫ H = R) (c : K _⦋0⦌) :
    pathEnd (memberPath H c) e = R.app (op ⦋0⦌) c := by
  refine pathEnd_eq_of_comp_eq (Eq.trans ?_ (SSet.const_comp (X := Δ[0]) c R))
  rw [← hR, memberPath, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ H) ?_
  simp [pathSpace.incl, comp_lift, intervalVertex, SSet.comp_const]

variable {a b : MarkedBicat h} {f f' : a ⟶ b} {c : K _⦋0⦌}

/-- **The cell of a homotopy of pinned edges at a parameter.** -/
def moveCell (hf : f.edge = Q.app (op ⦋0⦌) c) (hf' : f'.edge = Q'.app (op ⦋0⦌) c) : f ⟶ f' :=
  HoPoint.pathCell (p := f.point) (q := f'.point) (memberPath H c)
    ((pathEnd_memberPath H h₀ c).trans hf.symm) ((pathEnd_memberPath H h₁ c).trans hf'.symm)

/-- It is invertible. -/
theorem isIso_moveCell (hf : f.edge = Q.app (op ⦋0⦌) c) (hf' : f'.edge = Q'.app (op ⦋0⦌) c) :
    IsIso (moveCell H h₀ h₁ hf hf') := by
  let e := @asIso (HoPoint (h.isPinned.segal 1)) _ f.point f'.point
    (HoPoint.pathCell (memberPath H c) ((pathEnd_memberPath H h₀ c).trans hf.symm)
      ((pathEnd_memberPath H h₁ c).trans hf'.symm)) (HoPoint.isPath_pathCell _ _ _).isIso
  exact ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- **The cells of a homotopy are natural along paths of parameters.** -/
theorem comp_moveCell {c' : K _⦋0⦌} {g g' : a ⟶ b} (δ : Δ[1] ⟶ K)
    (u₀ : intervalVertex 0 ≫ δ = SSet.const c) (u₁ : intervalVertex 1 ≫ δ = SSet.const c')
    (hf : f.edge = Q.app (op ⦋0⦌) c) (hf' : f'.edge = Q'.app (op ⦋0⦌) c)
    (hg : g.edge = Q.app (op ⦋0⦌) c') (hg' : g'.edge = Q'.app (op ⦋0⦌) c') (η : f ⟶ g)
    (η' : f' ⟶ g')
    (hη : HoPoint.arrow (hZ := h.isPinned.segal 1) η = (pathArrow (δ ≫ Q)).map (constMap _))
    (hη' : HoPoint.arrow (hZ := h.isPinned.segal 1) η' =
      (pathArrow (δ ≫ Q')).map (constMap _)) :
    η ≫ moveCell H h₀ h₁ hg hg' = moveCell H h₀ h₁ hf hf' ≫ η' := by
  have hend : ∀ {R : K ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋0⦌)} {i : Fin 2} {d : K _⦋0⦌},
      intervalVertex i ≫ δ = SSet.const d → pathEnd (δ ≫ R) i = R.app (op ⦋0⦌) d :=
    fun hd ↦ pathEnd_eq_of_comp_eq ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hd).trans (SSet.const_comp _ _)))
  obtain rfl : η = HoPoint.pathCell (p := f.point) (q := g.point) (δ ≫ Q)
      ((hend u₀).trans hf.symm) ((hend u₁).trans hg.symm) :=
    HoPoint.arrow_injective (hη.trans (HoPoint.arrow_pathCell _ _ _).symm)
  obtain rfl : η' = HoPoint.pathCell (p := f'.point) (q := g'.point) (δ ≫ Q')
      ((hend u₀).trans hf'.symm) ((hend u₁).trans hg'.symm) :=
    HoPoint.arrow_injective (hη'.trans (HoPoint.arrow_pathCell _ _ _).symm)
  refine (HoPoint.pathCell_comp_pathCell_of_square (Δ[1] ◁ δ ≫ H) ?_ ?_ ?_ ?_
    _ _ _ _ _ _ _ _).symm
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ H) ?_)
    rw [lift_whiskerLeft, SSet.const_comp]
    exact congrArg (fun z ↦ lift (𝟙 _) (SSet.const z))
      (eq_of_const_eq ((SSet.const_comp _ δ).symm.trans u₀))
  · rw [← h₁, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    simp [pathSpace.incl, comp_lift, SSet.comp_const]
  · rw [← h₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    simp [pathSpace.incl, comp_lift, SSet.comp_const]
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ H) ?_)
    rw [lift_whiskerLeft, SSet.const_comp]
    exact congrArg (fun z ↦ lift (𝟙 _) (SSet.const z))
      (eq_of_const_eq ((SSet.const_comp _ δ).symm.trans u₁))

end FusionFieldTheory.Handles
