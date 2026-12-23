import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairCorner
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ConfigurationPoint
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitSlab
import Canon.CobordismLow.Powers.Proofs.Completeness

/-!
# Universal caps

A square onto the composite of two edges carries a unit when it has a strict lift to the pinned
space which, after an invertible cell from an identity to its bottom and read on the composite of
the two edges, is the unit of an adjunction between them.  A map out of the corner of a pair has a
universal cap when its square carries a unit over the triangle on its top; these are the chosen
components of the cap.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.IsUnitSquare`, with `IsUnitSquare.map`.
* `CobordismLow.DimensionTwo.DualPart.cornerBox`, `cornerTop`, `IsUnitCorner`.
* `CobordismLow.Local.capClasses`: the chosen components.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

section

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}
  (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- The square `U` onto the long edge of `z` carries the unit of an adjunction between the two
short edges of `z`. -/
def IsUnitSquare (U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌) (z : levelPoint Y 2) : Prop :=
  ∃ (L : levelPoint (pinned Y) 2) (P : levelPoint (pinned Y) 1)
    (k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1)
      (edgeOf (pinned Y) L 0 2))
    (a b : MarkedBicat (isMarked_pinned hrows hcols)) (f : a ⟶ b) (g : b ⟶ a)
    (i₀₁ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) f.edge)
    (i₁₂ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) g.edge)
    (φ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1) (idArr a).edge)
    (adj : Bicategory.Adjunction f g),
    mapPoint (pinnedι Y) L = z ∧ (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U ∧
      HoPoint.arrow w = HoArrow.ofEdge k ∧ IsIso i₀₁ ∧ IsIso i₁₂ ∧ IsIso φ ∧
      w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide) i₀₁ i₁₂ =
        φ ≫ adj.unit

variable {hrows hcols}

/-- Maps of bisimplicial spaces keep squares carrying units. -/
theorem IsUnitSquare.map {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : IsUnitSquare hrows hcols U z) (φ : Y ⟶ Y') (hrows' : ∀ a, IsSegalSpace (Y'.obj a))
    (hcols' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)) :
    IsUnitSquare hrows' hcols' (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (mapPoint φ z) := by
  obtain ⟨L, P, k, w, a, b, f, g, i₀₁, i₁₂, ψ, adj, rfl, rfl, hw, hi, hj, hψ, hη⟩ := hU
  let h := isMarked_pinned hrows hcols
  let h' := isMarked_pinned hrows' hcols'
  let F : MarkMap h h' := pinnedMarkMap φ hrows hcols hrows' hcols'
  have := F.isIso_toArr i₀₁
  have := F.isIso_toArr i₁₂
  have := F.isIso_toArr ψ
  let w' := h.isPinned.mapCell h'.isPinned F.space (IsPinned.mapPoint_edgeOf F.space P 0 1)
    (IsPinned.mapPoint_edgeOf F.space L 0 2) w
  refine ⟨mapPoint F.space L, mapPoint F.space P,
    ((F.space.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k, w', F.obj a, F.obj b, F.mapHom f,
    F.mapHom g, F.toArr i₀₁, F.toArr i₁₂, F.toArr ψ ≫ F.idCell a,
    F.pseudofunctor.mapAdjunction adj, mapPoint_pinnedMap φ L, ?_, ?_, inferInstance,
    inferInstance, inferInstance, ?_⟩
  · exact congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k)
      (pinnedMap_comp_pinnedι φ)
  · refine (h.isPinned.arrow_mapCell h'.isPinned F.space w).trans ?_
    rw [hw, HoArrow.map_ofEdge]
  · have e : w' ≫ F.toArr (bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide)
        (by decide) i₀₁ i₁₂) = F.toArr ψ ≫ F.cell (f := idArr a) (g := compArr f g) adj.unit :=
      (h.isPinned.mapCell_comp h'.isPinned F.space _ _).symm.trans
        ((congrArg F.toArr hη).trans (F.toArr_comp ψ _))
    rw [← F.toArr_bracket, ← Category.assoc, e, Category.assoc, Category.assoc]
    refine congrArg (F.toArr ψ ≫ ·) ?_
    rw [Pseudofunctor.mapAdjunction]
    exact (IsIso.hom_inv_id_assoc (F.idCell a) _).symm

end

/-- A face of the configuration lies in the corner when its vertices are those of the corner and
it misses the cut at the bottom. -/
theorem pairFace_mem_corner {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h₀ : ∀ x, α.toOrderHom x ≠ 0) (h₁ : ∀ x, β.toOrderHom x ≠ 2)
    (h₂ : (∀ x, α.toOrderHom x ≠ 2) ∨ ∀ x, β.toOrderHom x ≠ 0) :
    Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ Local.pairCorner := by
  refine ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, fun ⟨_, hs, ht⟩ => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact (by decide : ∀ y : Fin 4, y ≠ 0 → y ∈ ({1, 2, 3} : Finset (Fin 4))) _ (h₀ x)
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact (by decide : ∀ y : Fin 3, y ≠ 2 → y ∈ ({0, 1} : Finset (Fin 3))) _ (h₁ x)
  · rcases h₂ with h | h
    · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (hs (Finset.mem_singleton_self _))
      exact h q hq
    · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (ht (Finset.mem_singleton_self _))
      exact h q hq

section Values

variable {Z Z' : Local.Diagram 2} (y : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌)

/-- The square of a map out of the corner. -/
noncomputable def cornerBox : ((diagramCells Z _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  cellValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (2 : Fin 3))
    (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide)))

/-- The triangle on the top of a map out of the corner. -/
noncomputable def cornerTop : levelPoint (diagramCells Z) 2 :=
  cellValue y (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
    (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))

variable (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

/-- The square carries the unit of an adjunction between the two short edges on the top. -/
def IsUnitCorner : Prop :=
  IsUnitSquare (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
    (cornerBox y) (cornerTop y)

variable {y hZ}

/-- Maps of diagrams keep unit corners. -/
theorem IsUnitCorner.postcomp (h : IsUnitCorner y hZ) (φ : Z ⟶ Z')
    (hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj Z')) :
    IsUnitCorner ((mapSpace.postcomp _ φ).app _ y) hZ' :=
  h.map (cellsMap 1 ((Functor.curry.map φ).app (1 : ℕ))) (isSegalSpace_cells_row hZ' (1 : ℕ))
    (isSegalSpace_cells_column hZ' (1 : ℕ))

end Values

end CobordismLow.DimensionTwo.DualPart

namespace CobordismLow.Local

open DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The components of maps out of the corner with a universal cap among their maps. -/
def capClasses (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ (mapSpace (part pairCorner).toDiagram (model C))) :=
  {c | ∃ o, SSet.π₀.mk o = c ∧ IsUnitCorner o (isSymmetricMonoidalComplete_curry_model hC)}

end CobordismLow.Local
