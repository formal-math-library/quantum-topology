/-
A surface moved along fixed values and brought to the row of a step: its parts and its vector.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.FixedParts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedPastings

/-!
# Surfaces at the rows of a step

Let a surface over four vertices be moved along values with constant vertices to a second one,
whose row is carried to the hub and moved by cells to a row of a step.  Then the three parts of
the surface, moved by both, paste to one cell at the row of the step, and this cell is read as
the cell of the surface followed by that of its long side.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.rowEdgeIso`, `rowLastIso`: the edges of a row.
* `FusionFieldTheory.Handles.Tower.StepRows.exists_colouredRowVector`: **the parts and the
  vector.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart TensorCat
open FusionFieldTheory.Codiagonal (IsBelow)
open FusionFieldTheory.Dualizable (pt isMarked_cells)
open scoped CategoryTheory.Bicategory

universe w v v₁

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y) {N : ℕ}
  {hW : IsMarked (pinnedMark (stepSpace Y))} (D : RectangleData F ⦋N⦌)

/-- An edge of the row of the last vertices is the side read at its later vertex. -/
abbrev rowEdgeIso (i j : Fin (N + 1)) (hij : i ≤ j)
    [IsIso (V.moveSide (hW := hW) D j (Fin.last N) i j (Fin.le_last j) hij le_rfl)]
    {a b : MarkedBicat hW} (ha : V.circleObj D i = a) (hb : V.circleObj D j = b) :
    (⟨(SimplexFamily.ofPoint (V.lastRow D)).edge hij⟩ : HoPoint (hW.isPinned.segal 1)) ≅
      (V.sideHomAt D i j hij ha hb).point :=
  SimplexFamily.reindexIso (h := hW) _ (V.simplex_lastRow D) hij
    (V.lastStartIso (hW := hW) D i j hij ≪≫
      (asIso (V.moveSide (hW := hW) D j (Fin.last N) i j (Fin.le_last j) hij le_rfl)).symm)

/-- An edge to the last vertex in the row is the side. -/
abbrev rowLastIso (i : Fin (N + 1)) {a b : MarkedBicat hW} (ha : V.circleObj D i = a)
    (hb : V.circleObj D (Fin.last N) = b) :
    (⟨(SimplexFamily.ofPoint (V.lastRow D)).edge (Fin.le_last i)⟩ :
        HoPoint (hW.isPinned.segal 1)) ≅
      (V.sideHomAt D i (Fin.last N) (Fin.le_last i) ha hb).point :=
  SimplexFamily.reindexIso (h := hW) _ (V.simplex_lastRow D) (Fin.le_last i)
    (V.lastStartIso (hW := hW) D i (Fin.last N) (Fin.le_last i))

end FusionFieldTheory.CosliceTwo.SquareValues

namespace FusionFieldTheory.Handles.Tower.StepRows

open CosliceTwo SimplexFamily

variable {X : NUpleSimplicialSpace.{0} 2} {hX : IsCompleteNFoldSegal X}
  {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : X.Obj}
  {hu : c ≫ l = X.objPoint u ≫ (curryMap (𝟙 X)).app (op ⦋0⦌)}
  {R₀ : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌} {a' b' : hoCat (legsHom l l)} {f : a' ⟶ b'}
  (r : StepRows hX hu R₀ f) {o : MarkedBicat (isMarked_cells hX)}
  {k : Type w} [Field k] {C E : FinTensorCat.{w, v, v₁} k} {b Q₂ : FinBimodCat k C E}
  (R : HomReading (r.pts o) (slabCats b Q₂))
  (Λ' : hoCat (legsHom l l) ⥤ (b ⟶ b))
  (ω : R.hom (some 0) (some 3) ≅ legsLoops hX hu ⋙ Λ')
  {G Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues G Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} (M : MarkMap hW (isMarked_cells hX))
  {a₀ a₁ a₂ a₃ e : MarkedBicat hW}
  (h₀ : M.pseudofunctor.obj a₀ = r.pts o (some 0)) (h₁ : M.pseudofunctor.obj a₁ = r.pts o (some 1))
  (h₂ : M.pseudofunctor.obj a₂ = r.pts o (some 2)) (h₃ : M.pseudofunctor.obj a₃ = r.pts o (some 3))
  (he : M.pseudofunctor.obj e = r.pts o none)
  {D D' : RectangleData G ⦋3⦌} {Rv : RectangleMaps Y Δ[1] ⦋3⦌}
  {μ : (⦋0⦌ ⟶ ⦋3⦌) → levelPoint (stepSpace Y) 0} (hR : Rv.HasVertices μ)
  (k₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (g : b' ⟶ ⦋3⦌) (h : IsBelow f g),
    intervalVertex 0 ≫ Rv.map f g h =
      SSet.const (V.rectValue D (SimplexCategory.const b' ⦋1⦌ 0) f g h))
  (k₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (g : b' ⟶ ⦋3⦌) (h : IsBelow f g),
    intervalVertex 1 ≫ Rv.map f g h =
      SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
  [IsIso (V.moveSide (hW := hW) D 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D 1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D' 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D' 1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)]

/-- **The parts and the vector of a surface at the row of a step.** See the module's doc. -/
theorem exists_colouredRowVector
    (e₀ : V.circleObj D 0 = a₀) (e₁ : V.circleObj D 1 = a₁) (e₂ : V.circleObj D 2 = a₂)
    (e₃ : V.circleObj D (Fin.last 3) = a₃) (e₀' : V.circleObj D' 0 = a₀)
    (e₁' : V.circleObj D' 1 = a₁) (e₂' : V.circleObj D' 2 = a₂)
    (e₃' : V.circleObj D' (Fin.last 3) = a₃) (ho : V.lastObj D = e)
    {x : a₀ ⟶ e} {b₁ : a₁ ⟶ e} {b₂ : a₂ ⟶ e} {c₃ : a₃ ⟶ e}
    (hf₀ : x.edge = (V.circleArr (hW := hW) D 0 0 le_rfl).edge)
    (hf₁ : b₁.edge = (V.circleArr (hW := hW) D 1 1 le_rfl).edge)
    (hf₂ : b₂.edge = (V.circleArr (hW := hW) D 2 2 le_rfl).edge)
    (hf₃ : c₃.edge = (V.circleArr (hW := hW) D (Fin.last 3) (Fin.last 3) le_rfl).edge)
    -- the cells to the row of the step
    {G' : SimplexFamily (pinned (X.cells 1)) (Fin 4)}
    (m : CellFamily (isMarked_cells hX) ((ofPoint (V.lastRow D')).image M.space) G')
    {t' : pt hX u ⟶ pt hX u} {f' : r.pts o (some 0) ⟶ r.pts o (some 1)}
    {g' : r.pts o (some 1) ⟶ r.pts o (some 2)} {k' : r.pts o (some 2) ⟶ r.pts o (some 3)}
    (θ' : (⟨G'.edge ((by decide : (0 : Fin 4) ≤ 1).trans ((by decide : (1 : Fin 4) ≤ 2).trans
      (Fin.le_last 2)))⟩ : HoPoint ((isMarked_cells hX).isPinned.segal 1)) ≅ t'.point)
    (α' : (⟨G'.edge (by decide : (0 : Fin 4) ≤ 1)⟩ : HoPoint _) ≅ f'.point)
    (β' : (⟨G'.edge (by decide : (1 : Fin 4) ≤ 2)⟩ : HoPoint _) ≅ g'.point)
    (γ' : (⟨G'.edge (Fin.le_last (2 : Fin 4))⟩ : HoPoint _) ≅ k'.point)
    {x' : r.pts o (some 0) ⟶ r.pts o none} {b₁' : r.pts o (some 1) ⟶ r.pts o none}
    {b₂' : r.pts o (some 2) ⟶ r.pts o none} {c₃' : r.pts o (some 3) ⟶ r.pts o none}
    (hx : x'.edge = (M.arr x).edge) (hb₁ : b₁'.edge = (M.arr b₁).edge)
    (hb₂ : b₂'.edge = (M.arr b₂).edge) (hc₃ : c₃'.edge = (M.arr c₃).edge)
    -- the readings
    (u₃ : (R.hom (some 3) none).obj c₃' ≅ 𝟙 b) (u₀ : 𝟙 b ⟶ (R.hom (some 0) none).obj x')
    {z' : hoCat (legsHom l l)} (κ : (legsLoops hX hu).obj t' ≅ z')
    (s : (legsLoops hX hu).obj
      ((homMap M h₀ h₃).obj (V.sideHomAt D' 0 (Fin.last 3) (Fin.le_last _) e₀' e₃')) ⟶ z')
    (key : s = (legsLoops hX hu).map
      (movedLong M h₀ h₃ (ofPoint (V.lastRow D')) m _ (V.rowLastIso D' 0 e₀' e₃') θ') ≫ κ.hom)
    {y : b ⟶ b} (εz : Λ'.obj z' ≅ y) :
    ∃ v : x' ⟶ t' ≫ c₃',
      v ≫ (G'.cutEndIso c₃' _ (by decide : (1 : Fin 4) ≤ 2) _ θ' α' β' γ').hom =
          (ofPoint (V.lastRow D')).movedPart M m h₀ h₁ he hx hb₁ _
              (V.rowEdgeIso D' 0 1 _ e₀' e₁') α'
              (V.surfaceHomAt D 0 1 (by decide) e₀ e₁ ho hf₀ hf₁ ≫
                V.fixedHomAt hR k₀ k₁ 0 1 (by decide) e₀ e₁ e₀' e₁' ▷ b₁) ≫
            f' ◁ ((ofPoint (V.lastRow D')).movedPart M m h₁ h₂ he hb₁ hb₂ _
                (V.rowEdgeIso D' 1 2 _ e₁' e₂') β'
                (V.surfaceHomAt D 1 2 (by decide) e₁ e₂ ho hf₁ hf₂ ≫
                  V.fixedHomAt hR k₀ k₁ 1 2 (by decide) e₁ e₂ e₁' e₂' ▷ b₂) ≫
              g' ◁ (ofPoint (V.lastRow D')).movedPart M m h₂ h₃ he hb₂ hc₃ _
                (V.rowLastIso D' 2 e₂' e₃') γ'
                (V.surfaceHomAt D 2 (Fin.last 3) (Fin.le_last _) e₂ e₃ ho hf₂ hf₃ ≫
                  V.fixedHomAt hR k₀ k₁ 2 (Fin.last 3) (Fin.le_last _) e₂ e₃ e₂' e₃' ▷ c₃)) ∧
        (u₀ ≫ (R.hom (some 0) none).map
            (eqToHom (MarkedArr.ext' (hx.trans (homMap_obj_edge M h₀ he x).symm)))) ≫
          (homMap M h₀ he ⋙ R.hom (some 0) none).map
              (V.surfaceHomAt D 0 (Fin.last 3) (Fin.le_last _) e₀ e₃ ho hf₀ hf₃) ≫
            (mappedRead M R h₀ h₃ he hc₃ u₃).app _ ≫
              (R.hom (some 0) (some 3)).map ((homMap M h₀ h₃).map
                  (V.fixedHomAt hR k₀ k₁ 0 (Fin.last 3) (Fin.le_last _) e₀ e₃ e₀' e₃')) ≫
                ω.hom.app _ ≫ Λ'.map s ≫ εz.hom =
          ((u₀ ≫ (R.hom (some 0) none).map v ≫ (R.legIso (y := some 0) u₃ t').hom) ≫ (ρ_ _).hom) ≫
            (ω.app t' ≪≫ Λ'.mapIso κ ≪≫ εz).hom :=
  r.exists_rowVector R Λ' ω M h₀ h₁ h₂ h₃ he (ofPoint (V.lastRow D')) m
    (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 2) (Fin.le_last (2 : Fin 4))
    (V.rowLastIso D' 0 e₀' e₃') (V.rowEdgeIso D' 0 1 _ e₀' e₁')
    (V.rowEdgeIso D' 1 2 _ e₁' e₂') (V.rowLastIso D' 2 e₂' e₃') θ' α' β' γ' hc₃ hx hb₁
    hb₂ _ _ _ _ _
    (V.surfaceHomAt_fixedHomAt hR k₀ k₁ 0 1 2 _ _ e₀ e₁ e₂ e₃ e₀' e₁' e₂' e₃'
      ho hf₀ hf₁ hf₂ hf₃)
    u₃ u₀ κ s key εz

end FusionFieldTheory.Handles.Tower.StepRows
