/-
Exact cubes from an idle box with a given value.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactCubes
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactSquares
import Canon.FusionFieldTheory.Proofs.Extension.RowIdle
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TrianglePaths

/-!
# Exact cubes out of idle triangles

In the pinned space of an injectively fibrant diagram a box over a first side, with a square from
an idle edge to its second side, has at the other end of a slab over that square the box of the
idle triangle with a square from the first side to the same edge: its value is the square beside
the first side followed by the value of the box. All the columns stand still.

## Main results

* `FusionFieldTheory.BicatCoslice.exists_loweredCube`: **exact cubes out of idle triangles.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat.Bridge HomotopicalAlgebra
open HigherCat hiding cellIndex
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Extension
open CobordismGeneral.Algebras
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

variable {Z : Local.Diagram 2} (hF : Canon.IsInjectivelyFibrant Z)
  (hrows : ∀ a, IsSegalSpace ((diagramCells Z).obj a))
  (hcols : ∀ b, IsSegalSpace (diagramCells Z ⋙ (evaluation _ _).obj b))

include hF in
/-- **Exact cubes out of idle triangles.** -/
theorem exists_loweredCube (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {o b : MarkedBicat (isMarked_pinned hrows hcols)} {Fa Fb : o ⟶ b} {f₀ g₀ : b ⟶ b}
    {x : Fin 2 → levelPoint (pinned (diagramCells Z)) 0}
    (hFa : ∀ i, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) Fa.edge = x i)
    (hf₀ : f₀.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) (x 1))
    (θ : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hθs : edgeSource (pinned (diagramCells Z) _⦋1⦌) θ = f₀.edge)
    (hθt : edgeTarget (pinned (diagramCells Z) _⦋1⦌) θ = g₀.edge)
    (hθ : ∀ i, columnAt i θ = degenerateColumn 1 (x 1))
    (ω₁ : levelPoint (pinned (diagramCells Z)) 2)
    (k₁ : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (a₁ : edgeOf _ ω₁ 0 1 = Fa.edge) (b₁ : edgeOf _ ω₁ 1 2 = g₀.edge)
    (hs₁ : edgeSource (pinned (diagramCells Z) _⦋1⦌) k₁ = edgeOf _ ω₁ 0 2)
    (ht₁ : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k₁ = Fb.edge)
    (hk₁ : ∀ i, columnAt i k₁ = degenerateColumn 1 (x i)) :
    ∃ (k₀ : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (hs₀ : edgeSource (pinned (diagramCells Z) _⦋1⦌) k₀ = Fa.edge)
      (ht₀ : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k₀ = Fb.edge)
      (Θ : ((diagramCells Z _⦋2⦌) _⦋1⦌) _⦋0⦌) (τ : ((diagramCells Z _⦋1⦌) _⦋2⦌) _⦋0⦌),
      (∀ i, columnAt i k₀ = degenerateColumn 1 (x i)) ∧
      (HoPoint.edgeHom (p := Fa.point) (q := Fb.point) k₀ hs₀ ht₀ : Fa ⟶ Fb) =
        (ρ_ Fa).inv ≫ Fa ◁ ((idleIso f₀ hf₀).inv ≫
          (HoPoint.edgeHom (p := f₀.point) (q := g₀.point) θ hθs hθt : f₀ ⟶ g₀)) ≫
          triangleValue (F := Fa) (g := g₀) (F' := Fb) (ω := ω₁) (i := 0) (j := 1) (k := 2)
            (by decide) (by decide) (eqToHom (congrArg HoPoint.mk a₁))
            (eqToHom (congrArg HoPoint.mk b₁))
            (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k₁ hs₁ ht₁) ∧
      faceAt (SimplexCategory.δ (2 : Fin 3)) Θ =
        rowAt (SimplexCategory.σ (0 : Fin 1)) (mapPoint (pinnedι (diagramCells Z)) Fa.edge) ∧
      faceAt (SimplexCategory.δ (0 : Fin 3)) Θ = imageAt (pinnedι (diagramCells Z)) θ ∧
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) Θ =
        mapPoint (pinnedι (diagramCells Z)) (triangleOf _ Fa.edge 0 1 1) ∧
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) Θ = mapPoint (pinnedι (diagramCells Z)) ω₁ ∧
      rowAt (SimplexCategory.δ (2 : Fin 3)) τ = faceAt (SimplexCategory.δ (1 : Fin 3)) Θ ∧
      rowAt (SimplexCategory.δ (0 : Fin 3)) τ = imageAt (pinnedι (diagramCells Z)) k₁ ∧
      rowAt (SimplexCategory.δ (1 : Fin 3)) τ = imageAt (pinnedι (diagramCells Z)) k₀ ∧
      ∀ i, columnAt i τ = degenerateColumn 2 (imageAt (pinnedι (diagramCells Z)) (x i)) := by
  let P := pinned (diagramCells Z)
  have hFb : ∀ i, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) Fb.edge = x i := fun i =>
    (congrArg (columnAt i) ht₁).symm.trans ((columnAt_rowAt _ i k₁).trans
      ((congrArg (rowAt _) (hk₁ i)).trans
        ((rowAt_degenerateColumn _ _).trans (degenerateColumn_zero _))))
  obtain ⟨k₀, hs₀, ht₀, hk₀, hβ⟩ := exists_exactEdgeHom hF hrows hcols hFa hFb
    ((ρ_ Fa).inv ≫ Fa ◁ ((idleIso f₀ hf₀).inv ≫
      (HoPoint.edgeHom (p := f₀.point) (q := g₀.point) θ hθs hθt : f₀ ⟶ g₀)) ≫
      triangleValue (F := Fa) (g := g₀) (F' := Fb) (ω := ω₁) (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (eqToHom (congrArg HoPoint.mk a₁))
        (eqToHom (congrArg HoPoint.mk b₁))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k₁ hs₁ ht₁))
  -- the idle triangle and its sides
  obtain ⟨s₀, s₁, s₂⟩ := edgeOf_triangleOf_sides Fa.edge (by decide : (0 : Fin 2) ≤ 1)
    (le_refl (1 : Fin 2))
  have e₁₁ : edgeOf P Fa.edge 1 1 = f₀.edge := by
    refine (levelMap_σ_vertex Fa.edge 1).symm.trans ?_
    rw [hFa 1, hf₀]
  have a₀ : edgeOf P (triangleOf P Fa.edge 0 1 1) 0 1 = Fa.edge := s₀.trans (edgeOf_self _)
  have b₀ : edgeOf P (triangleOf P Fa.edge 0 1 1) 1 2 = f₀.edge := s₁.trans e₁₁
  have c₀ : edgeOf P (triangleOf P Fa.edge 0 1 1) 0 2 = Fa.edge := s₂.trans (edgeOf_self _)
  have hs₀' : edgeSource (P _⦋1⦌) k₀ = edgeOf P (triangleOf P Fa.edge 0 1 1) 0 2 :=
    hs₀.trans c₀.symm
  -- its value
  let kd : ((P _⦋1⦌) _⦋1⦌) _⦋0⦌ := ((P _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) Fa.edge
  have hkd : ∀ l, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) kd = Fa.edge := fun l =>
    rowAt_const_rowAt_σ l Fa.edge
  have hkds : edgeSource (P _⦋1⦌) kd = edgeOf P (triangleOf P Fa.edge 0 1 1) 0 2 :=
    (hkd 0).trans c₀.symm
  obtain ⟨_, hidle⟩ := edgeHom_idle (hZ := (isMarked_pinned hrows hcols).isPinned.segal 1)
    (p := ⟨edgeOf P (triangleOf P Fa.edge 0 1 1) 0 2⟩) (q := Fa.point) (k := kd) rfl hkds (hkd 1)
  have hv : triangleValue (F := Fa) (g := f₀) (F' := Fb) (ω := triangleOf P Fa.edge 0 1 1)
      (i := 0) (j := 1) (k := 2) (by decide) (by decide) (eqToHom (congrArg HoPoint.mk a₀))
      (eqToHom (congrArg HoPoint.mk b₀)) (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k₀ hs₀' ht₀) =
      (Fa ◁ (idleIso f₀ hf₀).hom ≫ (ρ_ Fa).hom) ≫
        (HoPoint.edgeHom (p := Fa.point) (q := Fb.point) k₀ hs₀ ht₀ : Fa ⟶ Fb) := by
    rw [← triangleValue_idle hf₀ (hFa 1) rfl rfl a₀ b₀ hkds (hkd 1), ← triangleValue_comp, hidle,
      eqToHom_comp_edgeHom]
  obtain ⟨Θ, τ, h⟩ := exists_exactCube hF hrows hcols hZ (Fa := Fa) (f₀ := f₀) (g₀ := g₀)
    (Fb := Fb) θ hθs hθt
    ((hθ 0).trans (Eq.symm ((columnAt_rowAt _ _ Fa.edge).trans
      ((congrArg (rowAt _) (hFa 1)).trans
        (congrArg (rowAt · (x 1)) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))))))
    (triangleOf P Fa.edge 0 1 1) ω₁ k₀ k₁ a₀ b₀ hs₀' ht₀ a₁ b₁ hs₁ ht₁ x
    ((columnAt_rowAt _ _ Fa.edge).trans ((congrArg (rowAt _) (hFa 0)).trans
      (congrArg (rowAt · (x 0)) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))))
    (hθ 1) hk₀ hk₁ (by rw [hv, hβ]; simp)
  exact ⟨k₀, hs₀, ht₀, Θ, τ, hk₀, hβ, h⟩

end FusionFieldTheory.BicatCoslice

end
