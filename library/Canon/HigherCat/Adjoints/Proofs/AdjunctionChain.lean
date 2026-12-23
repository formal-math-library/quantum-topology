import Canon.HigherCat.Adjoints.Proofs.AdjointPairs

/-!
# Adjunction cells are chains of adjoint 1-morphisms

A 4-simplex of morphisms that presents an adjunction (`HigherCat.AdmitsAdjoints.IsAdjunctionCell`)
has the sides `g`, `f`, `g`, `f` for a left adjoint `f` of `g`. In a complete n-fold Segal space the
4-simplices of `(k + 1)`-morphisms that present adjunctions are exactly, up to paths, the chains
`g`, `f`, `g`, `f` of two adjoint 1-morphisms `f ⊣ g` of the homotopy 2-category of the space of
morphisms of a tower of `k` parallel pairs.

## Main definitions and results

* `CobordismLurie.HomotopyBicategory.IsChain f g ω`: the 4-simplex `ω` is a chain of `f` and `g`.
* `HigherCat.isAdjunctionCell_cells_iff_exists_isChain`: the comparison.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.AdmitsAdjoints
open CobordismLow.DimensionTwo.DualPart

namespace HigherCat.AdmitsAdjoints

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ}

/-- A side of a simplex of a marked space, isomorphic to an edge between marks. -/
noncomputable def isoOfEdgeEq {a b : MarkedBicat h} {f f' : a ⟶ b} {x : levelPoint W 1}
    (e : x = MarkedArr.edge f) (i : f ≅ f') :
    (⟨x⟩ : HoPoint (h.isPinned.segal 1)) ≅ MarkedArr.point f' :=
  eqToIso (congrArg HoPoint.mk e) ≪≫ ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩

/-- A 4-simplex of a marked space whose sides are, up to invertible cells, `g`, `f`, `g` and `f`
presents an adjunction when `f` is left adjoint to `g`. -/
theorem isAdjunctionCell_of_adjunction {a b : MarkedBicat h} {f f₁ f₃ : a ⟶ b}
    {g g₀ g₂ : b ⟶ a} (adj : Bicategory.Adjunction f g) {ω : levelPoint W 4}
    (e₀ : edgeOf W ω 0 1 = MarkedArr.edge g₀) (i₀ : g₀ ≅ g)
    (e₁ : edgeOf W ω 1 2 = MarkedArr.edge f₁) (i₁ : f₁ ≅ f)
    (e₂ : edgeOf W ω 2 3 = MarkedArr.edge g₂) (i₂ : g₂ ≅ g)
    (e₃ : edgeOf W ω 3 4 = MarkedArr.edge f₃) (i₃ : f₃ ≅ f) : IsAdjunctionCell W ω :=
  h.isPinned.isAdjunctionCell_of_isTriangleData _ _ _ _
    ((isTriangleData_on_iff (isoOfEdgeEq e₀ i₀) (isoOfEdgeEq e₁ i₁) (isoOfEdgeEq e₂ i₂)
      (isoOfEdgeEq e₃ i₃) adj.unit adj.counit).2
      ((triangles_iff adj.unit adj.counit).1 ⟨adj.left_triangle, adj.right_triangle⟩))

end HigherCat.AdmitsAdjoints

namespace CobordismLurie.HomotopyBicategory

open IsSegalDiagram LabelledSimplex

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}

/-- A 4-simplex `ω` of 1-morphisms of `X` is, up to a path, a chain `g`, `f`, `g`, `f` of two
1-morphisms `f` from `a` to `b` and `g` from `b` to `a` of the homotopy 2-category: a 4-simplex `W`
over the objects `b`, `a`, `b`, `a`, `b`, a point of the homotopy fibre over them, has sides
isomorphic to `g`, `f`, `g` and `f`, and the 4-simplex of `X` beneath `W` is joined to `ω` by a
path. The sides of `ω` alone do not say how they are glued at the objects where they meet. -/
def IsChain {a b : HomotopyBicategory X hX} (f : a ⟶ b) (g : b ⟶ a)
    (ω : ((X.cells 1 _⦋4⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  ∃ W : level (simplexDiagram hX).toFunctor (.quintuple b.obj a.obj b.obj a.obj b.obj),
    Nonempty ((pr (simplexDiagram hX).toFunctor (LabelledSimplex.edge _ 0 1)).obj W ≅ g) ∧
    Nonempty ((pr (simplexDiagram hX).toFunctor (LabelledSimplex.edge _ 1 2)).obj W ≅ f) ∧
    Nonempty ((pr (simplexDiagram hX).toFunctor (LabelledSimplex.edge _ 2 3)).obj W ≅ g) ∧
    Nonempty ((pr (simplexDiagram hX).toFunctor (LabelledSimplex.edge _ 3 4)).obj W ≅ f) ∧
    SSet.π₀.mk ((cellsPointIso X ⦋4⦌).inv.app (op ⦋0⦌)
      ((hoPullback.fst _ _).app (op ⦋0⦌) (FirstHoCat.obj W))) = SSet.π₀.mk ω

section Sides

variable {s : LabelledSimplex X.Obj} (W : level (simplexDiagram hX).toFunctor s)

/-- The simplex of pinned cells of a simplex over objects. -/
noncomputable abbrev pinnedSimplex : levelPoint (pinned (X.cells 1)) s.len :=
  (((cellsReading hX).real s).obj W).point

/-- The simplex of pinned cells lies over the simplex of `X`. -/
theorem mapPoint_pinnedSimplex :
    mapPoint (pinnedι (X.cells 1)) (pinnedSimplex W) = (cellsPointIso X ⦋s.len⦌).inv.app (op ⦋0⦌)
      ((hoPullback.fst _ _).app (op ⦋0⦌) (FirstHoCat.obj W)) :=
  mapPoint_pinnedι_simplexToPinned X s.vert _

variable {i j : Fin (s.len + 1)} {hij : i ≤ j}

/-- The sides of the simplex of pinned cells are the edges of the sides. -/
theorem edgeOf_pinnedSimplex {a b : HomotopyBicategory X hX} {ha : s.vert i = a.obj}
    {hb : s.vert j = b.obj} :
    edgeOf _ (pinnedSimplex W) i j = MarkedArr.edge ((cellsComparison hX).edge (a := a) (b := b)
      ((pr (simplexDiagram hX).toFunctor (s.edge i j hij ha hb)).obj W)) := by
  have e : (s.edge i j hij ha hb).1 = SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => (sup_of_le_right hij).symm))
  exact (congrArg (fun θ => levelMap θ (pinnedSimplex W)) e.symm).trans
    (congrArg HoPoint.point ((cellsReading hX).edgeAt_eq (s.edge i j hij ha hb) W))

end Sides

variable {a b : HomotopyBicategory X hX}

/-- A chain of two adjoint 1-morphisms presents an adjunction. -/
theorem IsChain.isAdjunctionCell {f : a ⟶ b} {g : b ⟶ a} {ω : levelPoint (X.cells 1) 4}
    (h : IsChain f g ω) (adj : Bicategory.Adjunction f g) : IsAdjunctionCell (X.cells 1) ω := by
  obtain ⟨W, ⟨i₀⟩, ⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩, e⟩ := h
  rw [← mapPoint_pinnedSimplex W] at e
  let F := (cellsComparison hX).pseudofunctor
  exact isAdjunctionCell_of_π₀_eq (fun a b => (isSegalSpace_cellsOne_row hX a).kanComplex_obj b) e
    (UnitCounitCell.map (pinnedι (X.cells 1)) (isAdjunctionCell_of_adjunction (F.mapAdjunction adj)
      (edgeOf_pinnedSimplex W) (F.map₂Iso i₀) (edgeOf_pinnedSimplex W) (F.map₂Iso i₁)
      (edgeOf_pinnedSimplex W) (F.map₂Iso i₂) (edgeOf_pinnedSimplex W) (F.map₂Iso i₃)))

/-- 1-morphisms with edges joined by an invertible cell are isomorphic. -/
theorem nonempty_iso_of_cell {f g : a ⟶ b} {x y : levelPoint (pinned (X.cells 1)) 1}
    (hx : x = MarkedArr.edge ((cellsComparison hX).edge f))
    (hy : y = MarkedArr.edge ((cellsComparison hX).edge g))
    (φ : (isMarked_pinnedCells hX).isPinned.Cell x y) [IsIso φ] : Nonempty (f ≅ g) := by
  subst hx hy
  have := isEquivalence_hom_cellsComparison hX a b
  exact ⟨((cellsComparison hX).hom a b).preimageIso (isoOfCell (asIso φ))⟩

/-- In a complete space a 4-simplex of 1-morphisms that presents an adjunction is a chain of two
adjoint 1-morphisms of the homotopy 2-category. -/
theorem exists_isChain (hc : IsCompleteNFoldSegal X) {z : levelPoint (X.cells 1) 4}
    (hz : IsAdjunctionCell (X.cells 1) z) :
    ∃ (a b : HomotopyBicategory X hX) (f : a ⟶ b) (g : b ⟶ a),
      Nonempty (Bicategory.Adjunction f g) ∧ IsChain f g z := by
  obtain ⟨_, _, c, hcz⟩ := CobordismGeneral.Algebras.exists_markedArr_over
    (isSegalSpace_cellsOne_row hX) (isSegalSpace_cellsOne_column hX) (edgeOf (X.cells 1) z 2 3)
  obtain ⟨ω, α, β, _, _, η, ε, rfl, -, hd⟩ := exists_pinned_adjunction
    (isSegalSpace_cellsOne_row hX) (isSegalSpace_cellsOne_column hX)
    (isCompleteSegalSpace_cellsOne_row hc _) hz (MarkedArr.edge c) (congrArg SSet.π₀.mk hcz)
  obtain ⟨a', b', f', g', hf, hg, adj⟩ := exists_adjunction (h := isMarked_pinnedCells hX) hd
  obtain ⟨a, rfl⟩ := surjective_obj_cellsComparison hX a'
  obtain ⟨b, rfl⟩ := surjective_obj_cellsComparison hX b'
  let γ : (isMarked_pinnedCells hX).isPinned.Cell (edgeOf _ ω 2 3) (MarkedArr.edge g') :=
    eqToHom (congrArg HoPoint.mk hg.symm)
  have marks : pinnedMarks (X.cells 1) ω =
      cellMark X ∘ ![b.obj, a.obj, b.obj, a.obj, b.obj] := funext fun i => by
    rw [pinnedMarks_apply]
    fin_cases i
    · exact (markAt_eq_of_cell (by decide) (β ≫ γ)).1
    · exact (markAt_eq_of_cell (by decide) (β ≫ γ)).2
    · exact (markAt_eq_of_cell (by decide) γ).1
    · exact (markAt_eq_of_cell (by decide) γ).2
    · exact (markAt_eq_of_cell (f := f') (by decide)
        (inv α ≫ eqToHom (congrArg HoPoint.mk hf.symm))).2
  obtain ⟨w, hw⟩ :=
    exists_simplexToPinned_eq X ![b.obj, a.obj, b.obj, a.obj, b.obj] (b := 0) ω marks
  obtain ⟨W₀, rfl⟩ := (bijective_objZero _).2 w
  let W : level (simplexDiagram hX).toFunctor (.quintuple b.obj a.obj b.obj a.obj b.obj) :=
    (⟨W₀⟩ : FirstHoCat (simplexSpace X _) (isSegalSpace_simplexSpace hX _))
  obtain rfl : pinnedSimplex W = ω := hw
  refine ⟨a, b, (pr (simplexDiagram hX).toFunctor (LabelledSimplex.edge _ 1 2)).obj W,
    (pr (simplexDiagram hX).toFunctor (LabelledSimplex.edge _ 2 3)).obj W, ?_, W, ?_,
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ?_, congrArg SSet.π₀.mk (mapPoint_pinnedSimplex W).symm⟩
  · have := isEquivalence_hom_cellsComparison hX
    exact (nonempty_adjunction_map_iff (cellsComparison hX).pseudofunctor).1
      (nonempty_adjunction_congr
        (isoOfCell (eqToIso (congrArg HoPoint.mk (hf.trans (edgeOf_pinnedSimplex W)))))
        (isoOfCell (eqToIso (congrArg HoPoint.mk (hg.trans (edgeOf_pinnedSimplex W))))) adj)
  · exact nonempty_iso_of_cell (edgeOf_pinnedSimplex W) (edgeOf_pinnedSimplex W) β
  · exact nonempty_iso_of_cell (edgeOf_pinnedSimplex W) (edgeOf_pinnedSimplex W) (inv α)

end CobordismLurie.HomotopyBicategory

namespace HigherCat

open CobordismLurie

variable {n k : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2 + k)}

/-- **Adjunction cells are chains of adjoint 1-morphisms.** A 4-simplex `ω` of `(k + 1)`-morphisms
of a complete `(n + 2 + k)`-fold Segal space `X` presents an adjunction, with a unit, a counit and
the two triangle identities, if and only if there are a tower `S` of `k` pairs of parallel morphisms
of `X` and two 1-morphisms `f` and `g` of the homotopy 2-category of its space of morphisms with
`f ⊣ g` such that `ω` is joined by a path to the 4-simplex beneath a chain `g`, `f`, `g`, `f`. For
`k = 0` the space of morphisms is `X` itself. -/
theorem isAdjunctionCell_cells_iff_exists_isChain (hX : IsCompleteNFoldSegal X)
    {ω : ((X.cells (k + 1) _⦋4⦌) _⦋0⦌) _⦋0⦌} :
    IsAdjunctionCell (X.cells (k + 1)) ω ↔
      ∃ (S : ParallelTower k X)
        (a b : HomotopyBicategory S.homSpace (S.isCompleteNFoldSegal_homSpace hX).1)
        (f : a ⟶ b) (g : b ⟶ a) (w : ((S.homSpace.cells 1 _⦋4⦌) _⦋0⦌) _⦋0⦌),
        Nonempty (Bicategory.Adjunction f g) ∧ HomotopyBicategory.IsChain f g w ∧
          SSet.π₀.mk (mapPoint S.cells w) = SSet.π₀.mk ω := by
  refine ⟨fun h => ?_, fun ⟨S, a, b, f, g, w, ⟨adj⟩, hw, e⟩ => ?_⟩
  · obtain ⟨S, w, hw, e⟩ := ParallelTower.exists_isAdjunctionCell hX h
    obtain ⟨a, b, f, g, adj, hc⟩ := HomotopyBicategory.exists_isChain
      (hX := (S.isCompleteNFoldSegal_homSpace hX).1) (S.isCompleteNFoldSegal_homSpace hX) hw
    exact ⟨S, a, b, f, g, w, adj, hc, e⟩
  · exact isAdjunctionCell_of_π₀_eq (fun a b => (isCompleteSegalSpace_cells_row hX
      (show k + 1 < n + 2 + k by omega) a).1.kanComplex_obj b) e
        (UnitCounitCell.map S.cells (hw.isAdjunctionCell adj))

end HigherCat
