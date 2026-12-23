import Canon.CobordismGeneral.Values.Proofs.CapGood.ValueClass
import Canon.CobordismGeneral.Values.Proofs.Forced.CounitSquares
import Canon.CobordismGeneral.Values.Proofs.Reversed.AdjointCells

/-!
# Adjoint squares carry counits

When the 1-morphisms of the fibres over edges have right adjoints, a square of the plane carrying
a unit is itself, as a 1-morphism of the fibre over a loop, a left adjoint, and every square with
the cell of its right adjoint carries the counit of the reversed adjunction.

## Main results

* `CobordismGeneral.Values.exists_counit_cell`: the cell of the right adjoint and its counit.
* `CobordismGeneral.Values.IsRightAdjointCell.exists_valueArr_adjunction`: a cell which is a
  square, as an edge of the fibre with a right adjoint.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismGeneral.Exchange
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  (hW : IsTripleSegal W)
  (hcomp : ∀ c p, IsCompleteSegalSpace (((chainFibre W).obj c).obj p))

/-- An edge with a cell to a 1-morphism of the plane has the marks of its ends. -/
theorem marksOf_eq_of_planeCell {a b : PlaneBicat hW} {f : a ⟶ b}
    {s : levelPoint (pinned (plane W)) 1} (φ : edgePoint hW s ⟶ edgePoint hW f.edge) :
    marksOf s = ![a.mark, b.mark] := by
  obtain ⟨h₀, h₁⟩ := markOf_eq_of_cell (h := isMarked_plane hW) φ
  funext v
  fin_cases v
  · exact (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) s 0).symm.trans (h₀.trans f.start_eq)
  · exact (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) s 0).symm.trans (h₁.trans f.end_eq)

include hcomp in
/-- **The right adjoint of a unit is a counit.**  The cell of a square carrying a unit has an
adjoint cell, and every square with that cell, followed by any invertible cell, carries a
counit. -/
theorem exists_counit_cell
    (hadj : ∀ (x y : Objects W) {a b : FibreBicat hW (edgeShape x y)} (A : a ⟶ b),
      ∃ B : b ⟶ a, Nonempty (A ⊣ B))
    {U : ((plane W _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint (plane W) 2}
    (hU : IsUnitSquare (isSegalSpace_plane_row hW) (isSegalSpace_plane_column hW) U z) :
    ∃ (L : levelPoint (pinned (plane W)) 2) (P : levelPoint (pinned (plane W)) 1)
      (k : ((pinned (plane W) _⦋1⦌) _⦋1⦌) _⦋0⦌) (x : Objects W)
      (w : edgePoint hW (edgeOf (pinned (plane W)) P 0 1) ⟶
        edgePoint hW (edgeOf (pinned (plane W)) L 0 2))
      (w' : edgePoint hW (edgeOf (pinned (plane W)) L 0 2) ⟶
        edgePoint hW (edgeOf (pinned (plane W)) P 0 1)),
      mapPoint (pinnedι (plane W)) L = z ∧ imageAt (pinnedι (plane W)) k = U ∧
      HoPoint.arrow w = HoArrow.ofEdge k ∧ IsRightAdjointCell hW x x w w' ∧
      ∀ (Q : levelPoint (pinned (plane W)) 1) (k' : ((pinned (plane W) _⦋1⦌) _⦋1⦌) _⦋0⦌)
        (θ : edgePoint hW (edgeOf (pinned (plane W)) P 0 1) ⟶
          edgePoint hW (edgeOf (pinned (plane W)) Q 0 1)),
        IsIso θ → HoPoint.arrow (w' ≫ θ) = HoArrow.ofEdge k' →
          IsCounitSquare (isSegalSpace_plane_row hW) (isSegalSpace_plane_column hW)
            (imageAt (pinnedι (plane W)) k') z := by
  obtain ⟨L, P, k, w, a, b, f, g, i, j, φ, adj, hz, hk, hw, hi, hj, hφ, hη⟩ := hU
  obtain ⟨adj', hc, -⟩ := exists_reversed_adjunction hcomp hadj adj
  let B := bracket (i := 0) (j := 1) (k := 2) (ω := L) (f := f) (g := g) (by decide) (by decide)
    i j
  have : IsIso B := isIso_bracket _ _
  have hP := marksOf_eq_of_planeCell hW (f := idArr a) φ
  have hL := marksOf_eq_of_planeCell hW (f := compArr f g) B
  have hw' : IsRightAdjointCell hW a.mark a.mark w
      (B ≫ adj'.counit ≫ inv φ) := by
    have e : w = φ ≫ adj.unit ≫ inv B := by
      rw [← Category.assoc, IsIso.eq_comp_inv]
      exact hη
    rw [e, ← Category.assoc B]
    exact IsRightAdjointCell.comp hcomp (.of_iso hcomp hP (marksOf_planeEdge (hW := hW) (idArr a))
      (asIso φ)) (IsRightAdjointCell.comp hcomp hc
        (.of_iso hcomp (marksOf_planeEdge (hW := hW) (compArr f g)) hL (asIso B).symm))
  refine ⟨L, P, k, a.mark, w, _, hz, hk, hw, hw', fun Q k' θ hθ hk' => ?_⟩
  refine ⟨L, Q, k', (B ≫ adj'.counit ≫ inv φ) ≫ θ, b, a, g, f, i, j, inv θ ≫ φ, adj', hz, rfl,
    hk', hi, hj, inferInstance, ?_⟩
  simp [B]

/-- A cell which is a square, as an edge of the fibre over its marks with a right adjoint. -/
theorem IsRightAdjointCell.exists_valueArr_adjunction {x y : Objects W}
    {s t : levelPoint (pinned (plane W)) 1} {α : edgePoint hW s ⟶ edgePoint hW t}
    {β : edgePoint hW t ⟶ edgePoint hW s} {k : ((pinned (plane W) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hcomp : ∀ c p, IsCompleteSegalSpace (((chainFibre W).obj c).obj p))
    (hk : HoPoint.arrow α = HoArrow.ofEdge k) (h : IsRightAdjointCell hW x y α β) :
    ∃ (u : levelPoint ((chainFibre W).obj (edgeShape x y)) 1)
      (B : (⟨endOf u⟩ : FibreBicat hW (edgeShape x y)) ⟶ ⟨startOf u⟩),
      ((sectionCells (edgeShape x y)).app (op ⦋1⦌)).app (op ⦋0⦌) u = k ∧
      Nonempty (valueArr ((isSegalFamily_chainFibre hW).row _)
        ((isSegalFamily_chainFibre hW).column _) u rfl rfl ⊣ B) ∧
      HoPoint.arrow (fibreClass (c := edgeShape x y) hW B) = HoPoint.arrow β := by
  obtain ⟨⟨z₀⟩, ⟨z₁⟩, A, B, ⟨adj⟩, hA, hB⟩ := h
  have hr := (isSegalFamily_chainFibre hW).row (edgeShape x y)
  have hc := (isSegalFamily_chainFibre hW).column (edgeShape x y)
  obtain ⟨hs, ht⟩ := sectionPoint_eq_of_arrow_eq hW hA
  have e₀ : edgeSource _ k = sectionPoint (edgeShape x y) z₀ :=
    (congrArg HoArrow.src hk).symm.trans hs.symm
  have e₁ : edgeTarget _ k = sectionPoint (edgeShape x y) z₁ :=
    (congrArg HoArrow.tgt hk).symm.trans ht.symm
  obtain ⟨u, hu⟩ := containsArrows_sectionCells (edgeShape x y) k ⟨z₀, e₀.symm⟩ ⟨z₁, e₁.symm⟩
  have inj := (isComponentInclusion_sectionCells (edgeShape x y) (op ⦋0⦌)).injective (op ⦋0⦌)
  obtain rfl : startOf u = z₀ := (edgeSource_zeroColumn u).1.symm.trans
    (inj ((edgeSource_map _ u).symm.trans (hu ▸ e₀)))
  obtain rfl : endOf u = z₁ := (edgeSource_zeroColumn u).2.symm.trans
    (inj ((edgeTarget_map _ u).symm.trans (hu ▸ e₁)))
  have hu' : HoPoint.arrow (fibreClass (c := edgeShape x y) hW (valueArr hr hc u rfl rfl)) =
      HoArrow.ofEdge k := by
    refine (arrow_fibreClass hW _).trans ((congrArg (HoArrow.map _)
      (arrow_edgeClass_valueArr hr hc u rfl rfl)).trans ?_)
    exact (HoArrow.map_ofEdge _ u).trans (congrArg HoArrow.ofEdge hu)
  obtain ⟨e⟩ : Nonempty (A ≅ valueArr hr hc u rfl rfl) :=
    (fibreClass_eq_iff hW hcomp).1 (HoPoint.arrow_injective (hA.trans (hk.trans hu'.symm)))
  exact ⟨u, B, hu, ⟨adj.ofIsoLeft e⟩, hB⟩

end CobordismGeneral.Values
