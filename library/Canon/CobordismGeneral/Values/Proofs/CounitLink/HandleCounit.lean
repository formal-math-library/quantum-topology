import Canon.CobordismGeneral.Values.Proofs.CounitLink.CounitPaths
import Canon.CobordismGeneral.Values.Proofs.CounitLink.MirroredEnd
import Canon.CobordismGeneral.Values.Proofs.CounitLink.HandleValues
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SheetValues
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.CutRows
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.StandardSheet
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.TriangleFace

/-!
# The handle of the exchange carries a counit

At the parameter `1` the parts of sheets of the exchange between the left end and the middle cut,
over the rows on the two sides of zero and over those with the row at zero between them at the
lower level, have the intervals of the handle.  The handle is in the component of a part of a
mirrored configuration in the shifted placement, so in every theory with adjoints the values of
these parts, and their images in the fibres over two objects, carry a counit.

## Main results

* `CobordismGeneral.Values.exchangePart_eq_handleGrid`: the intervals.
* `CobordismGeneral.Values.isCounitSquare_planarValue_exchangeSheet`: **the counit**, by values.
* `CobordismGeneral.Values.isCounitSquare_imageAt_exchangeSheet`: in the fibres over two objects.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Matrix HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open CobordismLow.Sites (intervalReading)
open CobordismGeneral.Generation
open CobordismGeneral.Exchange
open CobordismLow.Local (pairIndex)
open CobordismGeneral (CriticalData)
open Canon.Bordism
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

/-- A face with given vertices lies in the part of the handle when it avoids the first cut and
level, and the middle cut or the upper level. -/
theorem pairFace_mem_handleShape {p q : ℕ} {α : ⦋p⦌ ⟶ ⦋3⦌} {β : ⦋q⦌ ⟶ ⦋2⦌}
    (h₀ : ∀ x, α.toOrderHom x ≠ 0) (h₁ : ∀ x, β.toOrderHom x ≠ 0)
    (h₂ : (∀ x, α.toOrderHom x ≠ 2) ∨ ∀ x, β.toOrderHom x ≠ 2) :
    Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex p q)) (pairFace α β) ∈
      handleShape := by
  refine ⟨⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨_, ha, hb⟩ ↦ ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact (by decide : ∀ v : Fin 4, v ≠ 0 → v ∈ ({1, 2, 3} : Finset (Fin 4))) _ (h₀ x)
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact (by decide : ∀ v : Fin 3, v ≠ 0 → v ∈ ({1, 2} : Finset (Fin 3))) _ (h₁ x)
  · rcases h₂ with h | h
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (ha (Finset.mem_singleton_self _))
      exact h x hx
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (hb (Finset.mem_singleton_self _))
      exact h x hx

section Intervals

variable {j c : ℕ} {Q : CriticalData (j + 2 + 1) → Prop} {ι : Type} {O : ObjectModels j c Q ι}
  {P T : Type} [TopologicalSpace P] [TopologicalSpace T]
  {A G E m n : ℕ} {S : Sheet O P A G E} {p : P} {t : T}
  {D : MovingGrid T fun r ↦ (pairIndex r).len} {X Y : MovingGrid T fun _ : Fin 1 ↦ 1}

/-- A part of a sheet over an edge has the intervals of a saddle grid at the vertices of a cell
when each of its directions has. -/
theorem part_eq_saddleGrid {f₁ : ⦋1⦌ ⟶ ⦋A⦌} {g : ⦋m⦌ ⟶ ⦋G⦌} {k : ⦋n⦌ ⟶ ⦋E⦌}
    (α : ⦋m⦌ ⟶ ⦋3⦌) (β : ⦋n⦌ ⟶ ⦋2⦌)
    (hlow : ∀ r : Fin (j + 3), (r : ℕ) < j → ∀ x,
      S.grid.lo r x p = X.lo 0 (sideVertex x) t ∧ S.grid.hi r x p = X.hi 0 (sideVertex x) t)
    (hcut : ∀ i : Fin 2, S.cutLo (f₁.toOrderHom i) p = Y.lo 0 i t ∧
      S.cutHi (f₁.toOrderHom i) p = Y.hi 0 i t)
    (hrow : ∀ i, S.rowLo (g.toOrderHom i) p = D.lo 0 (α.toOrderHom i) t ∧
      S.rowHi (g.toOrderHom i) p = D.hi 0 (α.toOrderHom i) t)
    (htime : ∀ i, S.timeLo (k.toOrderHom i) p = D.lo 1 (β.toOrderHom i) t ∧
      S.timeHi (k.toOrderHom i) p = D.hi 1 (β.toOrderHom i) t)
    (r : Fin (j + 3)) (i : Fin (levelLens j ⦋1⦌ ⦋m⦌ ⦋n⦌ r + 1))
    (v : Fin ((cubePairIndex (j + 1) r).len + 1)) (hv : IsFaceVertex j α β r i v) :
    (S.part f₁ g k).lo r i p = (saddleGrid D X Y j).lo r v t ∧
      (S.part f₁ g k).hi r i p = (saddleGrid D X Y j).hi r v t := by
  obtain ⟨hv₀, hv₁, hv₂⟩ := hv
  obtain ⟨hf, hg, hk⟩ := levelFace_vertices (j := j) f₁ g k
  obtain ⟨ec, er, et⟩ := exists_vertices (j := j) (A := 1) (G := m) (E := n)
  rcases (show (r : ℕ) < j ∨ (r : ℕ) = j ∨ (r : ℕ) = j + 1 ∨ (r : ℕ) = j + 2 by omega) with
    hr | hr | hr | hr
  · have e : sideVertex (levelFace j f₁ g k r i) = sideVertex v := by
      simp only [sideVertex, hv₀ (by omega), val_levelFace_of_lt f₁ g k hr i]
    simp only [MovingGrid.reindex, (hlow r hr _).1, (hlow r hr _).2, e, saddleGrid, if_pos hr,
      and_self]
  · obtain rfl : r = (planeDir j 0).castSucc := Fin.ext (by simp [hr])
    obtain ⟨i', rfl⟩ := ec i
    have e : sideVertex v = i' := by
      simp only [sideVertex, hv₀ (by simp), Exchange.cutVertex]
      fin_cases i' <;> rfl
    simp only [MovingGrid.reindex, hf i', saddleGrid,
      if_neg (show ¬((planeDir j 0).castSucc : ℕ) < j by omega),
      if_pos hr, e]
    exact hcut i'
  · obtain rfl : r = (planeDir j 1).castSucc := Fin.ext (by simp [hr])
    obtain ⟨i', rfl⟩ := er i
    obtain ⟨el, eh⟩ := prefixGrid_of_eq D (j + 1) _ (0 : Fin 2) hr v t (α.toOrderHom i')
      (hv₁ hr i' rfl).symm
    simp only [MovingGrid.reindex, hg i', saddleGrid,
      if_neg (show ¬((planeDir j 1).castSucc : ℕ) < j by omega),
      if_neg (show ¬((planeDir j 1).castSucc : ℕ) = j by omega), el, eh]
    exact hrow i'
  · obtain rfl : r = Fin.last (j + 2) := Fin.ext hr
    obtain ⟨i', rfl⟩ := et i
    obtain ⟨el, eh⟩ := prefixGrid_of_eq D (j + 1) (Fin.last (j + 2)) (1 : Fin 2) (by simp) v t
      (β.toOrderHom i') (hv₂ hr i' rfl).symm
    simp only [MovingGrid.reindex, hk i', saddleGrid,
      if_neg (show ¬(Fin.last (j + 2) : ℕ) < j by omega),
      if_neg (show ¬(Fin.last (j + 2) : ℕ) = j by omega), el, eh]
    exact htime i'

end Intervals

variable {j c : ℕ} {hc : c ≤ j + 1} {B₀ : FramingSpace (c + 2) (j + 3)}
  {P₁ P₂ : Type} [TopologicalSpace P₁] [T2Space P₁] [TopologicalSpace P₂] [T2Space P₂]
  {σ₁ : C(P₁, ℝ)} {σ₂ : C(P₂, ℝ)} {hσ₁ : ∀ p, |σ₁ p| ≤ 1} {hσ₂ : ∀ p, |σ₂ p| ≤ 1}
  {Bs₁ Bs₂ : Strips} {p₁ : P₁} {p₂ : P₂}

omit [T2Space P₁] in
/-- At one a part of the exchange between the left end and the middle cut, over rows of the
strips cut at zero, has the intervals of the handle at the vertices of a cell. -/
theorem exchangePart_eq_handleGrid (hp : σ₁ p₁ = 1) {m n : ℕ} {f₁ : ⦋1⦌ ⟶ ⦋3⦌}
    (hf : f₁.toOrderHom 0 = 0 ∧ f₁.toOrderHom 1 = 2) {g : ⦋m⦌ ⟶ ⦋3⦌} (α : ⦋m⦌ ⟶ ⦋3⦌)
    (hα : ∀ i, Bs₁.lo (g.toOrderHom i) = cutRows.lo (α.toOrderHom i) ∧
      Bs₁.hi (g.toOrderHom i) = cutRows.hi (α.toOrderHom i))
    {k : ⦋n⦌ ⟶ ⦋1⦌} (β : ⦋n⦌ ⟶ ⦋2⦌) (hβ : ∀ i, (β.toOrderHom i : ℕ) = k.toOrderHom i + 1)
    (r : Fin (j + 3)) (i : Fin (levelLens j ⦋1⦌ ⦋m⦌ ⦋n⦌ r + 1))
    (v : Fin ((cubePairIndex (j + 1) r).len + 1)) (hv : IsFaceVertex j α β r i v) :
    ((exchangeSheet hc B₀ Bs₁ σ₁ hσ₁).part f₁ g k).lo r i p₁ =
        (saddleGrid (handleGrid I) (exchangeEdge I) (handleEdge I) j).lo r v 0 ∧
      ((exchangeSheet hc B₀ Bs₁ σ₁ hσ₁).part f₁ g k).hi r i p₁ =
        (saddleGrid (handleGrid I) (exchangeEdge I) (handleEdge I) j).hi r v 0 := by
  refine part_eq_saddleGrid α β (fun r hr x ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) r i v hv
  · simp only [exchangeSheet, stripGrid, ContinuousMap.coe_mk, hp, directionStrips_of_lt hr,
      sideVertex]
    split_ifs with h <;> norm_num [exchangeEdge, edgeGrid, farStrips, Strips.two, h]
  · obtain ⟨⟨h₁, h₂⟩, -⟩ :=
      exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := Bs₁) (hσ := hσ₁) p₁
        (f₁.toOrderHom i) 0 0
    rw [h₁, h₂, hp]
    fin_cases i <;> norm_num [hf.1, hf.2, handleEdge, edgeGrid, rightCuts, Strips.four]
  · obtain ⟨-, ⟨h₁, h₂⟩, -⟩ :=
      exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := Bs₁) (hσ := hσ₁) p₁ 0
        (g.toOrderHom i) 0
    rw [h₁, h₂, (hα i).1, (hα i).2]
    generalize α.toOrderHom i = u
    fin_cases u <;> norm_num [handleGrid, Sites.Exchange.boxGrid, cutRows, Strips.four]
  · obtain ⟨-, -, h₁, h₂⟩ :=
      exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := Bs₁) (hσ := hσ₁) p₁ 0 0
        (k.toOrderHom i)
    rw [h₁, h₂]
    have e := hβ i
    revert e
    generalize k.toOrderHom i = u
    generalize β.toOrderHom i = w
    intro e
    fin_cases u <;> fin_cases w <;> simp at e <;>
      norm_num [handleGrid, Sites.Exchange.boxGrid, lastStrips, Strips.two]

variable {g₁ : ⦋1⦌ ⟶ ⦋3⦌} {g₂ : ⦋2⦌ ⟶ ⦋3⦌}
  (hg₁ : ∀ i, Bs₁.lo (g₁.toOrderHom i) =
      cutRows.lo ((SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).toOrderHom i) ∧
    Bs₁.hi (g₁.toOrderHom i) =
      cutRows.hi ((SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).toOrderHom i))
  (hg₂ : ∀ i, Bs₂.lo (g₂.toOrderHom i) = cutRows.lo
      ((SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)).toOrderHom i) ∧
    Bs₂.hi (g₂.toOrderHom i) = cutRows.hi
      ((SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)).toOrderHom i))
  (hb : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0)
  (hp₁ : σ₁ p₁ = 1) (hp₂ : σ₂ p₂ = 1)
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}
  (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ)))
  (f : (filtration (j + 2) (c + 2)).toDiagram ⟶ Local.model C)

include hg₁ hg₂ hb hp₁ hp₂ hA in
/-- **The handle of the exchange and the triangle on its source carry a counit** in every theory
with adjoints: the parts at one between the left end and the middle cut over the rows below and
above zero, and over the three rows at the lower level. -/
theorem isCounitSquare_planarValue_exchangeSheet {f₁ f₂ : ⦋1⦌ ⟶ ⦋3⦌}
    (hf₁ : f₁.toOrderHom 0 = 0 ∧ f₁.toOrderHom 1 = 2)
    (hf₂ : f₂.toOrderHom 0 = 0 ∧ f₂.toOrderHom 1 = 2)
    (h₁ : (exchangeSheet hc B₀ Bs₁ σ₁ hσ₁).IsPiece f₁ g₁ (𝟙 ⦋1⦌))
    (h₂ : (exchangeSheet hc B₀ Bs₂ σ₂ hσ₂).IsPiece f₂ g₂ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) :
    IsCounitSquare (isSegalSpace_cells_row (isSymmetricMonoidalComplete_edge_model hC) (1 : ℕ))
      (isSegalSpace_cells_column (isSymmetricMonoidalComplete_edge_model hC) (1 : ℕ))
      (imageAt (sliceIso (lastThree j ⋙ Local.model C)).hom
        (SSet.yonedaEquiv (parameterPoint p₁ ≫ planarValue f h₁.isModel h₁.hasCritical)))
      (mapPoint (sliceIso (lastThree j ⋙ Local.model C)).hom
        (SSet.yonedaEquiv (parameterPoint p₂ ≫ planarValue f h₂.isModel h₂.hasCritical))) :=
  have hzero : ∀ {R : Type} [TopologicalSpace R] (φ : C(R, ℝ)) (r : R), φ r = 1 → ∀ z,
      exchangeProfile φ (z, r) = bentProfile 1 0 (z, (0 : I)) := fun φ r hr z ↦ by
    rw [bentProfile_of_zero (Or.inl rfl) (z, (0 : I)) rfl
      (show (1 : C(I, ℝ)) (0 : I) = 1 from rfl)]
    simp [exchangeProfile, hr]
  have htag : ∀ {R : Type} [TopologicalSpace R] (r : R) (u : Coord (j + 3)),
      saddleLabel (ContinuousMap.const R B₀) (exchangeCovector R) (u, r) =
        saddleLabel (ContinuousMap.const I B₀) (turningCovector bendTime) (u, (0 : I)) :=
    fun r u ↦ funext fun i ↦ by
      simp [saddleLabel, exchangeCovector, turningCovector, bendTime]
  (isSaddleModel_handleTurn (B := ContinuousMap.const I B₀) hc).isCounitSquare_planarValue hC hA f
    (saddleLabel _ _) (saddleLabel_apply _ _) (fun _ ↦ hb) intervalReading
    (read_pathVertex 0) (ContinuousMap.const I B₀) hc (fun _ ↦ hb) intervalReading (pathVertex 1)
    h₁.hasCritical p₁ h₂.hasCritical p₂ handleShape_le_mirrorRegion
    (π₀_mk_toLastTwo_exchangeHandle hc B₀ hb)
    (pairFace_mem_handleShape (by decide) (by decide) (by decide))
    (pairFace_mem_handleShape (by decide) (by decide) (by decide))
    (exchangePart_eq_handleGrid hp₁ hf₁ _ hg₁ _ fun i ↦ by fin_cases i <;> rfl)
    (hzero σ₁ p₁ hp₁) rfl (htag p₁)
    (exchangePart_eq_handleGrid hp₂ hf₂ _ hg₂ _ fun i ↦ rfl)
    (hzero σ₂ p₂ hp₂) rfl (htag p₂)

include hg₁ hg₂ hb hp₁ hp₂ hA in
/-- **At the images in the fibres over two objects**: the handle and the triangle as points of
sheets of the exchange, pushed to the first and the middle cut. -/
theorem isCounitSquare_imageAt_exchangeSheet {a : ℕ} {f₁ f₂ : ⦋a⦌ ⟶ ⦋3⦌}
    (h₁ : (exchangeSheet hc B₀ Bs₁ σ₁ hσ₁).IsPiece f₁ g₁ (𝟙 ⦋1⦌))
    (h₂ : (exchangeSheet hc B₀ Bs₂ σ₂ hσ₂).IsPiece f₂ g₂ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Local.model C))}
    (hmk₁ : ∀ i, (exchangeObjects hc B₀).object f
      ((exchangeSheet hc B₀ Bs₁ σ₁ hσ₁).word (f₁.toOrderHom i)) = mk i)
    (hmk₂ : ∀ i, (exchangeObjects hc B₀).object f
      ((exchangeSheet hc B₀ Bs₂ σ₂ hσ₂).word (f₂.toOrderHom i)) = mk i)
    {o o' : Objects (diagramTriple (lastThree j ⋙ Local.model C))}
    (θ : (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Local.model C)))) ⟶
      edgeShape o o')
    (hθ₁ : (ChainShape.Hom.index θ ≫ f₁).toOrderHom 0 = 0 ∧
      (ChainShape.Hom.index θ ≫ f₁).toOrderHom 1 = 2)
    (hθ₂ : (ChainShape.Hom.index θ ≫ f₂).toOrderHom 0 = 0 ∧
      (ChainShape.Hom.index θ ≫ f₂).toOrderHom 1 = 2) :
    IsCounitSquare (isSegalSpace_cells_row (isSymmetricMonoidalComplete_edge_model hC) (1 : ℕ))
      (isSegalSpace_cells_column (isSymmetricMonoidalComplete_edge_model hC) (1 : ℕ))
      (imageAt (forgetEdge o o')
        (imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Local.model C))).map θ)
          (Sheet.point f h₁ p₁ hmk₁)))
      (mapPoint (forgetEdge o o')
        (mapPoint ((chainFibre (diagramTriple (lastThree j ⋙ Local.model C))).map θ)
          (Sheet.point f h₂ p₂ hmk₂))) := by
  have h₁' := h₁.comp (ChainShape.Hom.index θ) (𝟙 _) (𝟙 _)
  have h₂' := h₂.comp (ChainShape.Hom.index θ) (𝟙 _) (𝟙 _)
  simp only [Category.id_comp] at h₁' h₂'
  have e₁ := (congrArg (imageAt (forgetEdge o o')) (Sheet.imageAt_point f h₁ p₁ hmk₁ θ h₁'
    fun i ↦ (hmk₁ _).trans (ChainShape.Hom.mark_eq θ i))).trans
      (Sheet.imageAt_forgetEdge_point f h₁' p₁ fun i ↦ (hmk₁ _).trans (ChainShape.Hom.mark_eq θ i))
  have e₂ := (congrArg (imageAt (forgetEdge o o')) (Sheet.imageAt_point f h₂ p₂ hmk₂ θ h₂'
    fun i ↦ (hmk₂ _).trans (ChainShape.Hom.mark_eq θ i))).trans
      (Sheet.imageAt_forgetEdge_point f h₂' p₂ fun i ↦ (hmk₂ _).trans (ChainShape.Hom.mark_eq θ i))
  change IsCounitSquare _ _ _ (imageAt (forgetEdge o o') (imageAt _ (Sheet.point f h₂ p₂ hmk₂)))
  rw [e₁, e₂]
  exact isCounitSquare_planarValue_exchangeSheet hg₁ hg₂ hb hp₁ hp₂ hC hA f hθ₁ hθ₂ h₁' h₂'

end CobordismGeneral.Values
